/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# Local parametric transversality for compactly supported Hamiltonian variations

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data on the
cylinder and `w` a reference map. Local parametric transversality for Floer cylinders
(`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`)
perturbs `K_s` by finitely many variations `δK₁, …, δK_N` and asks, besides the hypotheses on the
data `(J, K_s, K_t)` themselves, that the zeroth-order term `G_i = -X_{K_s + δK_i} - J X_{K_t}` of
each perturbed Floer operator have a derivative `G_i'` in the target which is continuous, bounded
and uniformly equicontinuous. This file derives these hypotheses for the variations actually used
to achieve transversality: smooth variations of compact support in `(z, y)`, the Hamiltonian
variations `TauCeti.SymplecticForm.hamiltonianVariations`.

* **The zeroth-order term of a variation.** Where `K_s(z)` and `δK(z)` are differentiable, the
  zeroth-order term of `(J, K_s + δK, K_t)` is that of `(J, K_s, K_t)` minus the Hamiltonian
  vector field of `δK(z)` (`TauCeti.SymplecticForm.floerZerothOrder_add_apply`, in
  `TauCeti.Geometry.Symplectic.Floer.Linearization.Basic`). So it is continuous in `(z, y)` when
  that of `(J, K_s, K_t)` is (`TauCeti.SymplecticForm.continuous_floerZerothOrder_add`), and its
  target derivative is `G' - dX_{δK}` (`TauCeti.SymplecticForm.hasFDerivAt_floerZerothOrder_add`).
* **Compactly supported variations.** For a jointly `C²` family `δK` of compact support, the target
  derivatives `dX_{δK(z)}(y)` of the Hamiltonian vector fields are continuous with compact support
  in `(z, y)`, so they are bounded
  (`TauCeti.SymplecticForm.exists_bound_fderiv_hamiltonianVectorField`), and uniformly
  equicontinuous in `y` over all `z`
  (`TauCeti.SymplecticForm.uniformEquicontinuous_fderiv_hamiltonianVectorField`, both in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport`). So
  `G_i' = G' - dX_{δK_i}` inherits from the derivative `G'` of the zeroth-order term of
  `(J, K_s, K_t)` all the properties local parametric transversality asks of it.
* **Local transversality for compactly supported variations.** Hence, for `2 < p < ∞`, if `D_w`
  is Fredholm of index at most `0` on `W^{1,p}` and its range together with the classes `dᵢ`
  spans `Lᵖ`, then for jointly `C²` variations `δKᵢ` of compact support there are a neighbourhood
  `U` of `(0, 0)` and a nowhere dense set `N` of weights such that for every `c ∉ N` every zero of
  the perturbed Floer section in `U` is regular
  (`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_hasCompactSupport`, in
  the namespace `TauCeti.SymplecticForm`). The variations enter only through their smoothness and
  compact support.
* **Selection of the variations.** The Hamiltonian variations supported in a neighbourhood `W` of
  the graph of `w` over a nonempty open subset of the open strip `ℝ × (0, 1)` detect the whole
  cokernel of `D_w`
  (`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`), and
  since `D_w` is Fredholm finitely many of them suffice. Taking these as the `δKᵢ`, with
  `dᵢ` the classes of the changes `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer
  operator, gives local parametric transversality with smooth variations of compact support in
  `W`, chosen from the data alone
  (`exists_hamiltonianVariations_isNowhereDense_forall_surjective_fderiv_floerSection`,
  in the namespace `TauCeti.SymplecticForm`). When `w` is a Floer cylinder, the zeros of the
  perturbed Floer section at `c` are then the weak Floer cylinders of
  `(J, K_s + ∑ cᵢ δKᵢ, K_t)` near `w`
  (`TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`).

As in `TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric`, the Fredholm property of
`D_w` on `W^{1,p}` is a hypothesis, and the index is at most `0` because the parametric section is
only known to be `C¹`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard–Smale theorem).
-/

public section

open MeasureTheory Filter Topology Function Set
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The zeroth-order term of a compactly supported variation -/

section Variation

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {δK : ℝ × ℝ → V → ℝ}

/-- **The zeroth-order term of a variation is continuous.** If the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` of `(J, K_s, K_t)` is continuous in `(z, y)` and `K_s(z)` is
differentiable, then so is the zeroth-order term `G - X_{δK}` of `(J, K_s + δK, K_t)`, for a jointly
`C¹` variation `δK`. -/
theorem continuous_floerZerothOrder_add (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 1 (uncurry δK)) :
    Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt)) := by
  have hδKd (z : ℝ × ℝ) : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have hGeq : ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt =
      fun z y ↦ ω.floerZerothOrder J Ks Kt z y - ω.hamiltonianVectorField (δK z) y :=
    funext₂ fun z y ↦ ω.floerZerothOrder_add_apply J Kt (hKs z y) (hδKd z y)
  rw [hGeq]
  exact hGc.sub (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hδK)).continuous

/-- **The target derivative of the zeroth-order term of a variation.** If the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` of `(J, K_s, K_t)` has the target derivative `G'(z, y)` at every `y` and
`K_s(z)` is differentiable, then for a jointly `C²` variation `δK` the zeroth-order term of
`(J, K_s + δK, K_t)` has the target derivative `G'(z, y) - dX_{δK(z)}(y)`. -/
theorem hasFDerivAt_floerZerothOrder_add {G' : V → V →L[ℝ] V} {z : ℝ × ℝ}
    (hG : ∀ y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' y) y)
    (hKs : Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 2 (uncurry δK)) (y : V) :
    HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt z)
      (G' y - fderiv ℝ (ω.hamiltonianVectorField (δK z)) y) y := by
  have hX := ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hδK z
  have hδKd : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have hGeq : ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt z =
      fun y ↦ ω.floerZerothOrder J Ks Kt z y - ω.hamiltonianVectorField (δK z) y :=
    funext fun y ↦ ω.floerZerothOrder_add_apply J Kt (hKs y) (hδKd y)
  rw [hGeq]
  exact (hG y).sub (hX y).hasFDerivAt

end Variation

/-! ### Local parametric transversality on the cylinder -/

section Cylinder

open CylinderSobolev (continuousValue)
open StripSobolev (stripMeasure)

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {d : ι → Lp V p stripMeasure}

/-- **Local parametric transversality for compactly supported variations.** Let `2 < p < ∞`, and
let the Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the hypotheses of
`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`
that concern them: `J` is continuous and bounded, the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` is continuous, their target derivatives `J'` and `G'` are continuous,
bounded and uniformly equicontinuous, `∂t w` is bounded, and the Hamiltonian vector fields are
differentiable along `w`. Let `δKᵢ` be finitely many jointly `C²` variations of `K_s` with compact
support in `(z, y)`. If the linearized
Floer operator `D_w` on `W^{1,p}` of the cylinder is Fredholm of index at most `0` and its range
together with the classes `dᵢ` spans `Lᵖ`, then there are a neighbourhood `U` of `(0, 0)` and a
nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x` of the perturbed Floer
section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the Floer section around `w`
of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_hasCompactSupport
    (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hδK : ∀ i, ContDiff ℝ 2 (uncurry (δK i))) (hδKc : ∀ i, HasCompactSupport (uncurry (δK i)))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index ≤ 0)
    (hd : (ω.floerSobolevOperator p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) = ⊤) :
    ∃ U ∈ 𝓝 (0 : CylinderSobolev.W1p V p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U →
        ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 → c ∉ N →
          Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  have hδKd (i : ι) (z : ℝ × ℝ) : Differentiable ℝ (δK i z) :=
    ((hδK i).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  -- The derivatives `dX_{δKᵢ}` are bounded, since they are continuous with compact support.
  choose M hM using fun i ↦ ω.exists_bound_fderiv_hamiltonianVectorField (hδK i) (hδKc i)
  exact exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection hp hpt
    (Gs' := fun i z y ↦ G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y)
    (Ls := fun i ↦ L + M i) hJc hGc
    (fun i ↦ continuous_floerZerothOrder_add hGc hKs ((hδK i).of_le one_le_two)) hJ'c hG'c
    (fun i ↦ hG'c.sub (ω.continuous_fderiv_hamiltonianVectorField_uncurry (hδK i))) hw hwB hJC hJ
    hJ'K hJ'u hG hG'K hG'u
    (fun i z y ↦ hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) (hδK i) y)
    (fun i z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM i z y)))
    (fun i ↦ hG'u.sub (ω.uniformEquicontinuous_fderiv_hamiltonianVectorField (hδK i) (hδKc i)))
    hKs hδKd hXs hXt hFred hind hd

/-- **Local parametric transversality with Hamiltonian variations.** Let `2 < p < ∞`, let `V` be
uniformly convex, and let the Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the
hypotheses of local parametric transversality for compactly supported variations on them, and, along
`w` over the open strip `ℝ × (0, 1)`, those under which finitely many Hamiltonian variations make
`D_w` onto: `J` is `C²` with `J² = -1`, `K_s` and `K_t` are `C³`, `w` is `C²`, and the coefficient
field of `D_w` is essentially bounded. Suppose that the linearized Floer operator `D_w` on `W^{1,p}`
of the cylinder is Fredholm of index at most `0`. Let `W` be a neighbourhood of the graph of `w`
over a nonempty open subset of the open strip. Then there are finitely many smooth variations `δKᵢ`
of `K_s`, of compact support in `W`, with classes `dᵢ` of the changes
`F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator, a neighbourhood `U` of
`(0, 0)` and a nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x` of the
perturbed Floer section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the Floer
section around `w` of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto. -/
theorem exists_hamiltonianVariations_isNowhereDense_forall_surjective_fderiv_floerSection
    [UniformConvexSpace V] (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hJw : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, w z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z) ∘L J z (w z) = -ContinuousLinearMap.id ℝ V)
    (hKsw : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, w z))
    (hKtw : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, w z))
    (hw₂ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt w) ∞ stripMeasure)
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index ≤ 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, w z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p stripMeasure),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∧
        d i =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
          ω.floerOperator J Ks Kt w z) ∧
      ∃ U ∈ 𝓝 (0 : CylinderSobolev.W1p V p × (Fin n → ℝ)), ∃ N : Set (Fin n → ℝ),
        IsNowhereDense N ∧ ∀ x c, (x, c) ∈ U →
          ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 → c ∉ N →
            Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
              (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  -- Finitely many Hamiltonian variations in `W` span `Lᵖ` together with the range of `D_w`.
  obtain ⟨t, ht, htop⟩ :=
    exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top
      (ENNReal.one_lt_two.trans hp) hpt hJw hJJ hKsw hKtw hw₂ hM
      hFred.isClosed_range hFred.finite_coker hO hOne hOΩ hW
  -- Enumerate them, and choose a smooth compactly supported variation `δKᵢ` behind each.
  set e := t.equivFin
  choose δK hδK using fun i ↦ (mem_hamiltonianVariations (ω := ω)).1 (ht (e.symm i).property)
  have hrange : Set.range (fun i ↦ ((e.symm i : t) : Lp V p stripMeasure)) =
      (t : Set (Lp V p stripMeasure)) := by
    ext g
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hg ↦ ⟨e ⟨g, hg⟩, by simp⟩⟩
  refine ⟨t.card, δK, fun i ↦ e.symm i, hδK, ?_⟩
  exact exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection_of_hasCompactSupport
    hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs
    (fun i ↦ (hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)) (fun i ↦ (hδK i).2.1) hXs hXt hFred hind
    (by rwa [hrange])

end Cylinder

end TauCeti.SymplecticForm
