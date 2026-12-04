/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.Stabilization.Compact
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Symplectic.Floer.Transversality.CompactSupport
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# One finite family of Hamiltonian variations for a compact set of Floer cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data and `w` a
reference map. The Floer cylinders near `w` are the zeros of the Floer section `S` around `w`
(`TauCeti.SymplecticForm.floerSection`), on a complete space `X` of increments such as
`W^{1,p}(ℝ × S¹, V)`. Transversality perturbs `K_s` by finitely many variations `δK₁, …, δK_N`,
with classes `dᵢ`, and studies the parametric Floer section
`(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` (`TauCeti.SymplecticForm.perturbedFloerSection`). Its zeros at the
weights `c` in a set `U` where its derivative, the universal operator, is onto are regular for
residually many `c`
(`mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Finitely many variations make the universal operator onto only near
one zero. This file chooses one finite family that works near a whole compact set of zeros.

At an increment `x` and the weights `0`, the universal operator is
`(h, k) ↦ D_x h + ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)`, where `D_x` is the derivative of `S` at `x` and `Sᵢ`
is the Floer section of `(J, K_s + δKᵢ, K_t)` around `w`; it is onto exactly when the directions
`Sᵢ(x) - S(x) + dᵢ` span `Lᵖ` together with the range of `D_x`
(`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerSection_iff`). Let `𝒱` be a set of
admissible variations `δ`, each with a class `d(δ)`, whose Floer sections are `C¹`. The directions
`S_δ(x) - S(x) + d(δ)` then depend continuously on `x`, and so does `D_x`.

* **One family over a compact set.** Let `Z` be a compact set of increments such that at each
  `x ∈ Z` finitely many variations in `𝒱` make the universal operator at `(x, 0)` onto. Then one
  finite family `δK₁, …, δK_N` in `𝒱` makes the universal operator onto at every `(x, c)` near
  `Z × {0}`
  (`TauCeti.SymplecticForm.exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`).
  Near each point of `Z` the family of that point works, since surjectivity between Banach spaces
  is an open condition; finitely many of these neighbourhoods cover `Z`, and the union of their
  families works near all of `Z`
  (`ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`).
* **Cokernel detection along the cylinders near `w`.** On `W^{1,p}` of the cylinder,
  `2 < p < ∞`, let `x = (ξ, ξ_s, ξ_t)` be an increment at which `u = w + ξ` is a `C²` map whose
  linearized Floer operator `D_u` is Fredholm. The derivative of `S` at `x` is `D_u`
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerSobolevOperator`). If `d(δ)` is
  the class of the change `F(J, K_s + δ, K_t)(w) - F(J, K_s, K_t)(w) = -X_δ(w)` of the Floer
  operator at `w`, the direction `S_δ(x) - S(x) + d(δ)` of a variation `δ` is `-X_δ(u)`
  (`TauCeti.SymplecticForm.floerSection_sub_floerSection_add_ae_eq`), the change of the Floer
  operator at `u`, and finitely many smooth variations of compact support detect the cokernel of
  `D_u` in this way
  (`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`, in the
  namespace `TauCeti.SymplecticForm`). So at `x` finitely many smooth variations of compact
  support, in any neighbourhood of the graph of `u` over a nonempty open subset of the open strip
  `ℝ × (0, 1)`, make the universal operator at `(x, 0)` onto
  (`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerSection_sup_span_eq_top`).
* **One family of Hamiltonian variations over a compact set.** Hence, if every point of a compact
  set `Z` of increments is of this kind, one finite family of smooth variations `δKᵢ` of compact
  support, with `dᵢ` the classes of the changes `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of
  the Floer operator at `w`, makes the universal operator onto near `Z × {0}`
  (`exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`, in
  the namespace `TauCeti.SymplecticForm`). The variations are chosen from the data alone: the
  hypotheses that the first result asks of the admissible variations hold for smooth variations
  of compact support.

With `Z` a compact moduli space of Floer cylinders, this neighbourhood is a set `U` meeting the
surjectivity hypothesis `htotal` of the residual theorem
(`mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Its other hypotheses are not supplied here and remain to be checked:
`X` second countable, the Floer sections of class `Cⁿ` with `n` above the index of `D_x` at the
zeros in `U`, `D_x` Fredholm at those zeros, and the bounds on the derivatives of `J` and of the
zeroth-order terms. Once they hold, for residually many small weights every perturbed cylinder near
`Z` is regular. The compactness of the moduli space, and the regularity and the Fredholm property
of `D_u` at each of its points, are hypotheses.

## Main results

* `TauCeti.SymplecticForm.exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`: one
  finite family of variations makes the universal operator onto near a compact set of increments
  at which finitely many variations do so pointwise.
* `TauCeti.SymplecticForm.exists_finset_range_fderiv_floerSection_sup_span_eq_top`: at an
  increment where `w + ξ` is a `C²` map with Fredholm linearized operator, finitely many smooth
  compactly supported variations make the universal operator onto.
* `exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`, in
  the namespace `TauCeti.SymplecticForm`: one finite family of smooth compactly supported
  variations makes the universal operator onto near a compact set of such increments.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space and the choice of
  finitely many perturbations over a compact moduli space).
-/

public section

open MeasureTheory Filter Topology Function Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **One finite family of variations for a compact set of Floer cylinders.** Let `X` be complete,
as `W^{1,p}` of the cylinder is, and let the data `(J, K_s, K_t)` satisfy the hypotheses of
`TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, with a `C¹` Floer section `S` around
`w`. Let `𝒱` be a set of variations `δ` of `K_s`, each differentiable in the target, with
zeroth-order term continuous and Lipschitz in the target, a `C¹` Floer section `S_δ` of
`(J, K_s + δ, K_t)` around `w`, and a class `d(δ)`. Let `Z` be a compact set of increments such
that at each `x ∈ Z` the range of the derivative of `S` at `x` and the directions
`S_δ(x) - S(x) + d(δ)` of finitely many `δ ∈ 𝒱` together span `Lᵖ`.

Then there are finitely many variations `δK₁, …, δK_N` in `𝒱` such that at every increment and
weights `(x, c)` near `Z × {0}` the universal operator of the family, the derivative of the
parametric Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ d(δKᵢ)`, is onto. -/
theorem exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hS : ContDiff ℝ 1 (ω.floerSection e J Ks Kt w))
    {𝒱 : Set (ℝ × ℝ → V → ℝ)} {d : (ℝ × ℝ → V → ℝ) → Lp V p μ}
    (hGδc : ∀ δ ∈ 𝒱,
      Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δ z y) Kt)))
    (hGδL : ∀ δ ∈ 𝒱, ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerZerothOrder J (fun z y ↦ Ks z y + δ z y) Kt z))
    (hδ : ∀ δ ∈ 𝒱, ∀ z, Differentiable ℝ (δ z))
    (hSδ : ∀ δ ∈ 𝒱, ContDiff ℝ 1 (ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w))
    {Z : Set X} (hZ : IsCompact Z)
    (hspan : ∀ x ∈ Z, ∃ t : Finset (ℝ × ℝ → V → ℝ), ↑t ⊆ 𝒱 ∧
      LinearMap.range (fderiv ℝ (ω.floerSection e J Ks Kt w) x : X →ₗ[ℝ] Lp V p μ) ⊔
        Submodule.span ℝ ((fun δ ↦ ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d δ) '' t) = ⊤) :
    ∃ (N : ℕ) (δK : Fin N → ℝ × ℝ → V → ℝ), (∀ i, δK i ∈ 𝒱) ∧
      ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
        Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w fun i ↦ d (δK i)) xc) := by
  set S := ω.floerSection e J Ks Kt w
  set Sδ := fun δ : ℝ × ℝ → V → ℝ ↦ ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w
  -- One finite set `t ⊆ 𝒱` of variations spans the cokernel of `D_x` at every `x ∈ Z`.
  obtain ⟨t, ht𝒱, htZ⟩ :=
    ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top
      (T := fderiv ℝ S) (v := fun δ x ↦ Sδ δ x - S x + d δ) hZ
      (fun x _ ↦ (hS.continuous_fderiv one_ne_zero).continuousAt)
      (fun δ hδ𝒱 x _ ↦
        (((hSδ δ hδ𝒱).continuous.sub hS.continuous).add continuous_const).continuousAt)
      hspan
  -- Enumerate `t` as `δK₁, …, δK_N`.
  set δK : Fin t.card → ℝ × ℝ → V → ℝ := fun i ↦ (t.equivFin.symm i : ℝ × ℝ → V → ℝ)
  have hδK𝒱 (i : Fin t.card) : δK i ∈ 𝒱 := ht𝒱 (t.equivFin.symm i).property
  choose! Lδ hLδ using hGδL
  set f := ω.perturbedFloerSection e J Ks Kt δK w fun i ↦ d (δK i)
  -- The parametric section is affine in the weights, hence `C¹`.
  have hf_eq : f = fun xc ↦ S xc.1 + ∑ i, xc.2 i • (Sδ (δK i) xc.1 - S xc.1 + d (δK i)) :=
    funext fun xc ↦ perturbedFloerSection_eq_add_sum he hJc hGc
      (fun i ↦ hGδc _ (hδK𝒱 i)) hw hwB hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs
      (fun i ↦ hδ _ (hδK𝒱 i)) xc.1 xc.2
  have hSi (i : Fin t.card) : ContDiff ℝ 1 (Sδ (δK i)) := hSδ _ (hδK𝒱 i)
  have hf : ContDiff ℝ 1 f := by
    rw [hf_eq]
    fun_prop
  -- Its derivative is onto on an open set, which contains `Z × {0}`.
  have hopen : IsOpen {xc | Surjective (fderiv ℝ f xc)} :=
    TauCeti.isOpen_setOf_surjective_of_completeSpace.preimage
      (hf.continuous_fderiv one_ne_zero)
  refine ⟨t.card, δK, hδK𝒱, hopen.mem_nhdsSet.2 ?_⟩
  rintro ⟨x, c⟩ ⟨hx, rfl : c = 0⟩
  refine (surjective_fderiv_perturbedFloerSection_iff he hJc hGc (fun i ↦ hGδc _ (hδK𝒱 i)) hw hwB
    hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs (fun i ↦ hδ _ (hδK𝒱 i))
    (hf.differentiable one_ne_zero _)).2 ?_
  have h0 : (fun z y ↦ Ks z y + ∑ i, (0 : Fin t.card → ℝ) i * δK i z y) = Ks := by
    funext z y
    simp
  have hrange : (Set.range fun i ↦ Sδ (δK i) x - S x + d (δK i)) =
      (fun δ ↦ Sδ δ x - S x + d δ) '' t := by
    rw [Set.image_eq_range]
    -- The subtypes of `t` as a finset and as a set agree: `Finset.mem_coe` is `Iff.rfl`.
    exact t.equivFin.symm.surjective.range_comp fun j : t ↦ Sδ j x - S x + d j
  rw [h0, hrange]
  exact htZ.self_of_nhdsSet x hx

/-! ### Hamiltonian variations along the Floer cylinders of a compact set -/

section Cylinder

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

/-- The change of the Floer operator at a map `v` when `K_s` is replaced by `K_s + δK`, with
`K_s(z)` and `δK(z)` differentiable, is `-X_{δK}(v)`. -/
private theorem floerOperator_add_sub_floerOperator (hKs : ∀ z, Differentiable ℝ (Ks z))
    {δK : ℝ × ℝ → V → ℝ} (hδK : ∀ z, Differentiable ℝ (δK z)) (v : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt v z - ω.floerOperator J Ks Kt v z =
      -ω.hamiltonianVectorField (δK z) (v z) := by
  have h := ω.floerOperator_add_const_mul_left J Ks Kt δK v z (hKs z _) (hδK z _) 1
  simp only [one_mul, one_smul] at h
  rw [h, sub_sub_cancel_left]

omit [Fact (1 ≤ p)] in
/-- Over an open set `O` of the cylinder on which `w` is continuous, the changes
`F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at `w`, for the jointly `C¹`
variations `δK` of `K_s` of compact support over `O`, lie in `Lᵖ`, and have classes `d(δK)` chosen
as one function of the variation. -/
private theorem exists_forall_ae_eq_floerOperator_add_sub {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hKs : ∀ z ∈ O, DifferentiableAt ℝ (Ks z) (w z)) (hwO : ContinuousOn w O) :
    ∃ d : (ℝ × ℝ → V → ℝ) → Lp V p stripMeasure, ∀ δK : ℝ × ℝ → V → ℝ,
      ContDiff ℝ 1 (uncurry δK) → HasCompactSupport (uncurry δK) →
        tsupport (uncurry δK) ⊆ O ×ˢ univ → d δK =ᵐ[stripMeasure] fun z ↦
          ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt w z -
            ω.floerOperator J Ks Kt w z := by
  classical
  refine ⟨fun δK ↦ if h : MemLp (fun z ↦
    ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt w z - ω.floerOperator J Ks Kt w z) p
      stripMeasure then h.toLp _ else 0, fun δK hδK hδKc hδKO ↦ ?_⟩
  have hmem := memLp_floerOperator_add_sub (ω := ω) (J := J) (Kt := Kt) hO hKs hwO hδK hδKc hδKO p
  simp only [hmem, ↓reduceDIte]
  exact hmem.coeFn_toLp

/-- At an increment `x = (ξ, ξ_s, ξ_t)` of `W^{1,p}` of the cylinder, the direction
`S_δ(x) - S(x) + d` of a jointly `C²` variation `δK` of compact support, with `d` the class of the
change `F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at `w`, is the class of
its change at `u = w + ξ`. -/
private theorem floerSection_sub_floerSection_add_eq (hp : 2 < p) (hpt : p ≠ ∞)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ}
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    {d : Lp V p stripMeasure} (hd : d =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt w z - ω.floerOperator J Ks Kt w z)
    (x : CylinderSobolev.W1p V p) {g : Lp V p stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt (fun z ↦ w z + continuousValue p x z) z -
        ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p x z) z) :
    ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK z y) Kt w x -
      ω.floerSection (continuousValue p) J Ks Kt w x + d = g := by
  obtain ⟨M, hM⟩ := ω.exists_bound_fderiv_hamiltonianVectorField hδK hδKc
  have hδKd (z : ℝ × ℝ) : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  -- Both changes of the Floer operator are `-X_{δK}`, at `w` and at `u`.
  have hF := floerOperator_add_sub_floerOperator (ω := ω) (J := J) (Kt := Kt) hKs hδKd
  refine Lp.ext ((floerSection_sub_floerSection_add_ae_eq (fst_ae_eq_continuousValue hp hpt)
    hJc hGc (continuous_floerZerothOrder_add hGc hKs (hδK.of_le one_le_two)) hw hwB hJC hJL
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z))
    (Lδ := L + M) (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le
      (hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) hδK)
      fun y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y)))
    hKs hδKd (hd.trans (.of_forall (hF w))) x).trans ?_)
  filter_upwards [hg] with z hz
  rw [hz, hF]

/-- **Hamiltonian variations detect the cokernel at a regular cylinder near `w`.** Let
`2 < p < ∞`, let `V` be uniformly convex, and let the Floer data `(J, K_s, K_t)` and the reference
map `w` satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerSobolevOperator`, with `K_s(z)`
differentiable. Let `x = (ξ, ξ_s, ξ_t)` be an increment in `W^{1,p}` of the cylinder
at which `u = w + ξ` has `∂t u = ∂t w + ξ_t` almost everywhere, essentially bounded, and along which
over the open strip `ℝ × (0, 1)` the map `u` and `J` are `C²`, `J² = -1`, and `K_s`, `K_t` are
`C³`. Suppose that the linearized Floer operator `D_u` on `W^{1,p}` is Fredholm. Let `W` be a
neighbourhood of the graph of `u` over a nonempty open subset `O` of the open strip, and let
`d(δK)` be the class of the change `F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer
operator at `w`, for every smooth variation `δK` of compact support over `O`.

Then finitely many smooth variations `δK` of `K_s`, of compact support in `W` over `O`, make the
derivative at `x` of the Floer section `S` around `w` onto together with their directions
`S_δ(x) - S(x) + d(δK)`, where `S_δ` is the Floer section of `(J, K_s + δK, K_t)` around `w`. The
derivative at `x` is `D_u`, and these directions are the changes `-X_{δK}(u)` of the Floer operator
at `u`, so this is the detection of the cokernel of `D_u` by Hamiltonian variations along `u`
(`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`, in the
namespace `TauCeti.SymplecticForm`), read in the universal operator of the variations around `w`. -/
theorem exists_finset_range_fderiv_floerSection_sup_span_eq_top [UniformConvexSpace V]
    (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (x : W1p V p)
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x z))
    (hx : ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2)
    (hxB : ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p x z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z + continuousValue p x z) ∘L
      J z (w z + continuousValue p x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p x z))
    (hKtu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p x z))
    (hu : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (w + ⇑(continuousValue p x)) z)
    (hFred : (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).IsFredholm)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p x z))
    {d : (ℝ × ℝ → V → ℝ) → Lp V p stripMeasure}
    (hd : ∀ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) →
      HasCompactSupport (uncurry δK) → tsupport (uncurry δK) ⊆ O ×ˢ univ →
        d δK =ᵐ[stripMeasure] fun z ↦
        ω.floerOperator J (fun z' y ↦ Ks z' y + δK z' y) Kt w z - ω.floerOperator J Ks Kt w z) :
    ∃ t : Finset (ℝ × ℝ → V → ℝ), (∀ δK ∈ t, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧
        HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∩ O ×ˢ univ) ∧
      LinearMap.range (fderiv ℝ (ω.floerSection (continuousValue p) J Ks Kt w) x :
          W1p V p →ₗ[ℝ] Lp V p stripMeasure) ⊔
        Submodule.span ℝ ((fun δK ↦
          ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK z y) Kt w x -
            ω.floerSection (continuousValue p) J Ks Kt w x + d δK) '' t) = ⊤ := by
  set u := w + ⇑(continuousValue p x)
  -- The derivative of the Floer section at `x` is `D_u`, whose coefficients are bounded.
  have hSx : fderiv ℝ (ω.floerSection (continuousValue p) J Ks Kt w) x =
      ω.floerSobolevOperator p J Ks Kt u :=
    (hasStrictFDerivAt_floerSection_floerSobolevOperator hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u x hXs hXt hx hxB).hasFDerivAt.fderiv
  have hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure :=
    ω.memLp_top_floerJetCoeff hJc hJ'c hG'c
      (hw.add (continuousValue p x).continuous.aestronglyMeasurable) hJC hJ'K hG'K
      (fun z ↦ hJ z _) (fun z ↦ hG z _) hXs hXt hxB
  -- Finitely many Hamiltonian variations along `u`, in `W` over `O`, span a complement of the
  -- range of `D_u`.
  have hW' (z : ℝ × ℝ) (hz : z ∈ O) : W ∩ O ×ˢ univ ∈ 𝓝 (z, u z) :=
    inter_mem (hW z hz) (prod_mem_nhds (hO.mem_nhds hz) univ_mem)
  obtain ⟨t, ht, htop⟩ :=
    exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top
      (ENNReal.one_lt_two.trans hp) hpt hJu hJJ hKsu hKtu hu hM hFred.isClosed_range
      hFred.finite_coker hO hOne hOΩ hW'
  choose δK hδK using fun g : t ↦ (mem_hamiltonianVariations (ω := ω)).1 (ht g.property)
  -- The direction of the variation `δK g` at `x` is `g`.
  have hdir (g : t) : ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK g z y) Kt w x -
      ω.floerSection (continuousValue p) J Ks Kt w x + d (δK g) = g := by
    obtain ⟨hδ, hδc, hδW, hg⟩ := hδK g
    have hδ₂ : ContDiff ℝ 2 (uncurry (δK g)) := hδ.of_le (WithTop.coe_le_coe.2 le_top)
    exact floerSection_sub_floerSection_add_eq hp hpt hJc hGc hw hwB hJC
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)) hG hG'K hKs hδ₂ hδc
      (hd _ hδ hδc (hδW.trans inter_subset_right)) x hg
  classical
  refine ⟨t.attach.image δK, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hδ
    exact ⟨(hδK g).1, (hδK g).2.1, (hδK g).2.2.1⟩
  · rw [hSx, eq_top_iff, ← htop]
    refine sup_le_sup_left (Submodule.span_le.2 fun g hg ↦ Submodule.subset_span ?_) _
    exact ⟨δK ⟨g, hg⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hdir _⟩

/-- **One finite family of Hamiltonian variations for a compact set of Floer cylinders.** Let
`2 < p < ∞`, let `V` be uniformly convex, and let the Floer data `(J, K_s, K_t)` and the reference
map `w` satisfy the hypotheses of `TauCeti.SymplecticForm.contDiff_floerSection`, with `K_s(z)`
differentiable. Let `Z` be a compact set of increments in `W^{1,p}` of the cylinder, such as a
compact moduli space of Floer cylinders near `w`, at each point `x = (ξ, ξ_s, ξ_t)` of which the
map `u = w + ξ` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerSection_sup_span_eq_top`: the Hamiltonian
vector fields are differentiable along `u`, `∂t u = ∂t w + ξ_t` almost everywhere and is
essentially bounded, over the open strip `ℝ × (0, 1)` the map `u` and `J` are `C²` along `u` with
`J² = -1` and `K_s`, `K_t` are `C³` along `u`, and the linearized Floer operator `D_u` on `W^{1,p}`
is Fredholm. Let `W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open
subset `O` of the open strip.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W`, with
classes `dᵢ` of the changes `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator,
such that at every increment and weights `(x, c)` near `Z × {0}` the universal operator of the
family, the derivative of the parametric Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto. -/
theorem exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection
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
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (W1p V p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ,
      ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z + continuousValue p x z) ∘L
      J z (w z + continuousValue p x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (w + ⇑(continuousValue p x)) z)
    (hFred : ∀ x ∈ Z,
      (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).IsFredholm)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p stripMeasure),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∧
        d i =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
          ω.floerOperator J Ks Kt w z) ∧
      ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
        Surjective (fderiv ℝ (ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d) xc) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [empty_prod, nhdsSet_empty]
    exact eventually_bot
  -- `w` is continuous over `O`, since `w + ξ` is for `x ∈ Z`.
  have hwO : ContinuousOn w O := by
    have h : ContinuousOn (w + ⇑(continuousValue p x₀)) O := fun z hz ↦
      (hu x₀ hx₀ z (hOΩ hz)).continuousAt.continuousWithinAt
    simpa using h.sub (continuousValue p x₀).continuous.continuousOn
  -- The classes `d(δK)` of the changes of the Floer operator at `w`, for variations over `O`.
  obtain ⟨d, hd⟩ := exists_forall_ae_eq_floerOperator_add_sub (ω := ω) (J := J) (Kt := Kt)
    (p := p) hO (fun z _ ↦ hKs z (w z)) hwO
  -- The admissible variations are the smooth ones of compact support in `W` over `O`; their
  -- zeroth-order terms have the regularity the Floer section asks for.
  let 𝒱 : Set (ℝ × ℝ → V → ℝ) := {δK | ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧
    HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∩ O ×ˢ univ}
  have h𝒱₂ (δK : ℝ × ℝ → V → ℝ) (h : δK ∈ 𝒱) : ContDiff ℝ 2 (uncurry δK) :=
    h.1.of_le (WithTop.coe_le_coe.2 le_top)
  choose M hM using fun δK (h : δK ∈ 𝒱) ↦
    ω.exists_bound_fderiv_hamiltonianVectorField (h𝒱₂ δK h) h.2.1
  have hGδK (δK : ℝ × ℝ → V → ℝ) (h : δK ∈ 𝒱) (z : ℝ × ℝ) (y : V) :
      ‖G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK z)) y‖ ≤ (L + M δK h : ℝ≥0) :=
    (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM δK h z y))
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  -- At each point of `Z`, finitely many admissible variations detect the cokernel.
  obtain ⟨n, δK, hδK𝒱, hev⟩ := exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection
    he hJc hGc hw hwB hJC (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) hKs
    (contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u)
    (𝒱 := 𝒱) (d := d)
    (fun δK h ↦ continuous_floerZerothOrder_add hGc hKs ((h𝒱₂ δK h).of_le one_le_two))
    (fun δK h ↦ ⟨_, fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le
      (hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) (h𝒱₂ δK h)) (hGδK δK h z)⟩)
    (fun δK h z ↦ ((h𝒱₂ δK h).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    (fun δK h ↦ contDiff_floerSection he hJc
      (continuous_floerZerothOrder_add hGc hKs ((h𝒱₂ δK h).of_le one_le_two)) hJ'c
      (G' := fun z y ↦ G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK z)) y)
      (hG'c.sub (ω.continuous_fderiv_hamiltonianVectorField_uncurry (h𝒱₂ δK h))) hw hwB hJC hJ
      hJ'K hJ'u (fun z ↦ hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) (h𝒱₂ δK h))
      (hGδK δK h)
      (hG'u.sub (ω.uniformEquicontinuous_fderiv_hamiltonianVectorField (h𝒱₂ δK h) h.2.1)))
    hZ fun x hxZ ↦ by
      obtain ⟨B', hB'⟩ := hxB x hxZ
      exact exists_finset_range_fderiv_floerSection_sup_span_eq_top hp hpt hJc hGc hJ'c hG'c hw
        hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs x (hXs x hxZ) (hXt x hxZ) (hx x hxZ) hB'
        (hJu x hxZ) (hJJ x hxZ) (hKsu x hxZ) (hKtu x hxZ) (hu x hxZ) (hFred x hxZ) hO hOne hOΩ
        (hW x hxZ) fun δK hδK ↦ hd δK (hδK.of_le (WithTop.coe_le_coe.2 le_top))
  refine ⟨n, δK, fun i ↦ d (δK i), fun i ↦ ⟨(hδK𝒱 i).1, (hδK𝒱 i).2.1,
    (hδK𝒱 i).2.2.trans inter_subset_left, ?_⟩, hev⟩
  exact hd _ ((h𝒱₂ _ (hδK𝒱 i)).of_le one_le_two) (hδK𝒱 i).2.1
    ((hδK𝒱 i).2.2.trans inter_subset_right)

end Cylinder

end TauCeti.SymplecticForm
