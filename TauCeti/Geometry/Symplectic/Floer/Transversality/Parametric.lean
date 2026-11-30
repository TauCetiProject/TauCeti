/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The Floer section over finitely many Hamiltonian variations

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data and `w`
a reference map of the cylinder. The Floer cylinders near `w` are the zeros of the Floer section
`TauCeti.SymplecticForm.floerSection` around `w`, defined on `W^{1,p}(ℝ × S¹, V)` for
`2 < p < ∞`. Transversality perturbs the data: for finitely many Hamiltonian variations
`δK₁, …, δK_N` and weights `c ∈ ℝᴺ`, the perturbed data are `(J, K_s + ∑ cᵢ δKᵢ, K_t)`. This file
studies the perturbed Floer sections as one map of the increment and the weights together, and
proves that for weights outside a nowhere dense set every zero near `w` is regular.

**The parametric Floer section.** For classes `dᵢ` in `Lᵖ`, the **parametric Floer section**
(`TauCeti.SymplecticForm.parametricFloerSection`) sends `(x, c)` to

`S_c(x) + ∑ cᵢ dᵢ`,

where `S_c` is the Floer section of the perturbed data around `w`. When `w` is a Floer cylinder of
the unperturbed data and `dᵢ` is the class of the Hamiltonian variation
`F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator `F` at `w`, as in
`TauCeti.SymplecticForm.hamiltonianVariations`, then `∑ cᵢ dᵢ` is the Floer operator of the
perturbed data at `w`. So the zeros of the parametric section at `c` are the weak Floer cylinders
`w + ξ` of the perturbed data (`TauCeti.SymplecticForm.parametricFloerSection_eq_zero_iff`).

* **Affine in the weights.** The zeroth-order term `G = -X_{K_s} - J X_{K_t}` of the Floer
  operator is affine in `K_s`, since the Hamiltonian vector field is linear in the Hamiltonian
  (`TauCeti.SymplecticForm.floerZerothOrder_add_sum_mul`). The quasilinear section is affine in
  its zeroth-order term (`TauCeti.quasilinearSection_add_sum_smul_sub`). Hence
  `S_c = S_0 + ∑ cᵢ (Sᵢ - S_0)`, where `Sᵢ` is the Floer section of `(J, K_s + δKᵢ, K_t)`
  (`TauCeti.SymplecticForm.parametricFloerSection_eq_add_sum`).
* **`C¹` dependence.** Each of `S_0` and `Sᵢ` is `C¹`
  (`TauCeti.SymplecticForm.contDiff_floerSection`), so the parametric section is a `C¹` map of
  `(x, c)` (`TauCeti.SymplecticForm.contDiff_parametricFloerSection`).
* **The derivative at the reference map.** At `(0, 0)` its derivative is
  `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`, the linearized Floer operator `D_w` along `w` together with the
  variation classes (`TauCeti.SymplecticForm.hasFDerivAt_parametricFloerSection_zero`). This is
  the universal linearized operator of the family. It is onto exactly when the range of `D_w` and
  the span of the `dᵢ` together exhaust `Lᵖ`. When `D_w` has closed range of finite codimension,
  finitely many Hamiltonian variations achieve this, by
  `exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top` in the
  namespace `TauCeti.SymplecticForm`.
* **Local parametric transversality.**
  If moreover `D_w` is Fredholm of index at most `0`, there are a neighbourhood `U` of `(0, 0)` and
  a nowhere dense set `N` of weights such that, for every `c ∉ N`, every zero `x` of the
  parametric section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the Floer
  section of the perturbed data is onto
  (`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`).
  This is the local Sard–Smale theorem
  `TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl` applied to the
  parametric section. The parametric section is only known to be `C¹`, and the Sard–Smale theorem
  asks a `C^k` map with `k` greater than the index, which is why the index is at most `0` here.
  This covers the rigid problems of index `0`, such as continuation cylinders.

The Fredholm property of `D_w` on `W^{1,p}` is a hypothesis, as in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet`.

## Main definitions

* `TauCeti.SymplecticForm.parametricFloerSection`: the Floer section of the data
  `(J, K_s + ∑ cᵢ δKᵢ, K_t)` around `w`, plus `∑ cᵢ dᵢ`, as a map of `(x, c)`.

## Main results

* `TauCeti.SymplecticForm.floerZerothOrder_add_sum_mul`: the zeroth-order term of the Floer
  operator is affine in `K_s`.
* `TauCeti.SymplecticForm.parametricFloerSection_eq_add_sum`: the parametric section is affine in
  the weights.
* `TauCeti.SymplecticForm.parametricFloerSection_eq_zero_iff`: its zeros are the weak Floer
  cylinders of the perturbed data.
* `TauCeti.SymplecticForm.contDiff_parametricFloerSection`: it is `C¹`.
* `TauCeti.SymplecticForm.hasFDerivAt_parametricFloerSection_zero`: its derivative at `(0, 0)` is
  the universal operator `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`.
* `TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection`:
  local parametric transversality.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.3 (parametric transversality).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-! ### Varying `K_s` along finitely many directions -/

/-- **The zeroth-order term of the Floer operator is affine in `K_s`.** If `K_s(z)` and the
variations `δKᵢ(z)` are differentiable at `y`, then the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` of the data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` at `(z, y)` is
`G + ∑ cᵢ (Gᵢ - G)`, where `Gᵢ` is the zeroth-order term of `(J, K_s + δKᵢ, K_t)`. -/
theorem floerZerothOrder_add_sum_mul (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    {Ks : ℝ × ℝ → V → ℝ} (Kt : ℝ × ℝ → V → ℝ) {δK : ι → ℝ × ℝ → V → ℝ} (c : ι → ℝ)
    {z : ℝ × ℝ} {y : V} (hKs : DifferentiableAt ℝ (Ks z) y)
    (hδK : ∀ i, DifferentiableAt ℝ (δK i z) y) :
    ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z y =
      ω.floerZerothOrder J Ks Kt z y + ∑ i, c i •
        (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerZerothOrder J Ks Kt z y) := by
  have hc (i : ι) : DifferentiableAt ℝ (fun y ↦ c i * δK i z y) y := (hδK i).const_mul (c i)
  have hX : ω.hamiltonianVectorField (fun y ↦ Ks z y + ∑ i, c i * δK i z y) y =
      ω.hamiltonianVectorField (Ks z) y + ∑ i, c i • ω.hamiltonianVectorField (δK i z) y := by
    rw [← Pi.add_def (Ks z) fun y ↦ ∑ i, c i * δK i z y,
      ω.hamiltonianVectorField_add hKs (DifferentiableAt.fun_sum fun i _ ↦ hc i),
      ω.hamiltonianVectorField_fun_sum fun i _ ↦ hc i]
    simp only [hamiltonianVectorField_const_mul]
  have hXi (i : ι) : ω.hamiltonianVectorField (fun y ↦ Ks z y + δK i z y) y =
      ω.hamiltonianVectorField (Ks z) y + ω.hamiltonianVectorField (δK i z) y :=
    ω.hamiltonianVectorField_add hKs (hδK i)
  have hi (i : ι) : -(ω.hamiltonianVectorField (Ks z) y + ω.hamiltonianVectorField (δK i z) y) -
        J z y (ω.hamiltonianVectorField (Kt z) y) -
      (-ω.hamiltonianVectorField (Ks z) y - J z y (ω.hamiltonianVectorField (Kt z) y)) =
        -ω.hamiltonianVectorField (δK i z) y := by
    abel
  simp only [floerZerothOrder_def, hX, hXi, hi, smul_neg, Finset.sum_neg_distrib]
  abel

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}

/-- **The parametric Floer section.** For Floer data `(J, K_s, K_t)`, variations `δKᵢ` of `K_s`,
a reference map `w` and classes `dᵢ ∈ Lᵖ`, the map sending an increment `x` and weights `c` to
`S_c(x) + ∑ cᵢ dᵢ`, where `S_c` is the Floer section around `w` of the data
`(J, K_s + ∑ cᵢ δKᵢ, K_t)`. When `w` is a Floer cylinder of `(J, K_s, K_t)` and `dᵢ` is the class
of `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)`, the term `∑ cᵢ dᵢ` is the Floer operator of the
perturbed data at `w`, and the zeros at `c` are the weak Floer cylinders of the perturbed data near
`w`. -/
def parametricFloerSection (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) (d : ι → Lp V p μ) (xc : X × (ι → ℝ)) : Lp V p μ :=
  ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, xc.2 i * δK i z y) Kt w xc.1 + ∑ i, xc.2 i • d i

variable {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {d : ι → Lp V p μ}

/-- The parametric Floer section at `(x, c)` is the Floer section of the perturbed data at `x`
plus `∑ cᵢ dᵢ`. -/
theorem parametricFloerSection_apply (x : X) (c : ι → ℝ) :
    ω.parametricFloerSection e J Ks Kt δK w d (x, c) =
      ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x + ∑ i, c i • d i :=
  (rfl)

/-- The parametric Floer section vanishes at the reference map with zero weights. -/
@[simp]
theorem parametricFloerSection_zero : ω.parametricFloerSection e J Ks Kt δK w d 0 = 0 := by
  simp [parametricFloerSection]

/-- **The parametric Floer section is affine in the weights.** Under the hypotheses of
`TauCeti.SymplecticForm.floerSection_apply_ae` for the data `(J, K_s, K_t)` and for every
`(J, K_s + δKᵢ, K_t)`, and with `K_s(z)` and `δKᵢ(z)` differentiable, the parametric section at
`(x, c)` is `S(x) + ∑ cᵢ (Sᵢ(x) - S(x) + dᵢ)`, where `S` and `Sᵢ` are the Floer sections of
`(J, K_s, K_t)` and of `(J, K_s + δKᵢ, K_t)` around `w`. -/
theorem parametricFloerSection_eq_add_sum
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) (x : X)
    (c : ι → ℝ) :
    ω.parametricFloerSection e J Ks Kt δK w d (x, c) =
      ω.floerSection e J Ks Kt w x + ∑ i, c i •
        (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d i) := by
  have hG : ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt =
      fun z y ↦ ω.floerZerothOrder J Ks Kt z y + ∑ i, c i •
        (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerZerothOrder J Ks Kt z y) :=
    funext₂ fun z y ↦ ω.floerZerothOrder_add_sum_mul J Kt c (hKs z y) fun i ↦ hδK i z y
  have hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) μ := by
    borelize V
    exact (measurable_fderiv_apply_const ℝ w (0, 1)).aestronglyMeasurable
  rw [parametricFloerSection_apply, floerSection_def, hG,
    quasilinearSection_add_sum_smul_sub he hJc hGc hGsc hw hb hwB hJC hJL hGL hGsL c x]
  simp only [floerSection_def, smul_add, Finset.sum_add_distrib, add_assoc]

/-- **The zeros of the parametric Floer section are the perturbed Floer cylinders.** Under the
hypotheses of `TauCeti.SymplecticForm.parametricFloerSection_eq_add_sum`, let `w` solve the Floer
equation of `(J, K_s, K_t)` almost everywhere, and let each `dᵢ` represent the Hamiltonian
variation `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at `w`. Then the
parametric section vanishes at `(x, c)` exactly when `u = w + ξ`, with `ξ` the value of
`x = (ξ, ξ_s, ξ_t)`, solves the Floer equation of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)`
almost everywhere, with the weak derivatives `∂s w + ξ_s` and `∂t w + ξ_t` in place of `∂s u` and
`∂t u`. -/
theorem parametricFloerSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hGsL : ∀ i z,
      LipschitzWith (Ls i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hw₀ : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0)
    (hd : ∀ i, d i =ᵐ[μ] fun z ↦
      ω.floerOperator J (fun z y ↦ Ks z y + δK i z y) Kt w z - ω.floerOperator J Ks Kt w z)
    (x : X) (c : ι → ℝ) :
    ω.parametricFloerSection e J Ks Kt δK w d (x, c) = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (fun y ↦ Ks z y + ∑ i, c i * δK i z y) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  set G := ω.floerZerothOrder J Ks Kt
  set Gs := fun i ↦ ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt
  have hG : ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt =
      fun z y ↦ G z y + ∑ i, c i • (Gs i z y - G z y) :=
    funext₂ fun z y ↦ ω.floerZerothOrder_add_sum_mul J Kt c (hKs z y) fun i ↦ hδK i z y
  -- The perturbed zeroth-order term is continuous and Lipschitz in `y`.
  have hGcc : Continuous (uncurry (ω.floerZerothOrder J
      (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt)) := by
    rw [hG]
    exact hGc.add (continuous_finsetSum _ fun i _ ↦ continuous_const.smul ((hGsc i).sub hGc))
  have hGcL (z : ℝ × ℝ) : LipschitzWith (L + ∑ i, ‖c i‖₊ * (Ls i + L))
      (ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z) := by
    rw [hG]
    refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
    simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm]
    have hsplit :
        G z y + ∑ i, c i • (Gs i z y - G z y) - (G z y' + ∑ i, c i • (Gs i z y' - G z y')) =
          (G z y - G z y') + ∑ i, c i • ((Gs i z y - Gs i z y') - (G z y - G z y')) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hsplit, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)))
    · simpa [dist_eq_norm] using (hGL z).dist_le_mul y y'
    · rw [norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [add_mul]
      exact add_le_add (by simpa [dist_eq_norm] using (hGsL i z).dist_le_mul y y')
        (by simpa [dist_eq_norm] using (hGL z).dist_le_mul y y')
  -- `∑ cᵢ dᵢ` is the Floer operator of the perturbed data at `w`.
  have hdc : (∑ i, c i • d i : Lp V p μ) =ᵐ[μ]
      ω.floerOperator J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w := by
    filter_upwards [hw₀, ae_all_iff.2 hd, Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ c i • d i,
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (d i)] with z h₀ hdz hsum hsmul
    rw [hsum]
    simp only [hsmul, Pi.smul_apply, hdz, floerOperator_eq_add_floerZerothOrder, hG,
      add_sub_add_left_eq_sub]
    rw [floerOperator_eq_add_floerZerothOrder] at h₀
    rw [← add_assoc, h₀, zero_add]
  rw [parametricFloerSection_apply, add_comm]
  exact add_floerSection_eq_zero_iff he hJc hGcc hw hwB hJC hJL hGcL hdc x

/-- The affine formula `TauCeti.SymplecticForm.parametricFloerSection_eq_add_sum` as an identity of
maps, with the Lipschitz bounds read off from bounded derivatives. -/
private theorem parametricFloerSection_eq_fun
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ω.parametricFloerSection e J Ks Kt δK w d = fun xc ↦
      ω.floerSection e J Ks Kt w xc.1 + ∑ i, xc.2 i •
        (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w xc.1 -
          ω.floerSection e J Ks Kt w xc.1 + d i) :=
  funext fun xc ↦ parametricFloerSection_eq_add_sum he hJc hGc hGsc hw hwB hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z))
    (fun i z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGs i z) (hGs'K i z)) hKs hδK xc.1 xc.2

/-- **The parametric Floer section is `C¹`.** Under the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerSection` for the data `(J, K_s, K_t)`, with zeroth-order
derivative `G'`, and for every `(J, K_s + δKᵢ, K_t)`, with zeroth-order derivative `Gᵢ'`, and with
`K_s(z)` and `δKᵢ(z)` differentiable, the parametric Floer section is a `C¹` map of the increment
and the weights together. -/
theorem contDiff_parametricFloerSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ContDiff ℝ 1 (ω.parametricFloerSection e J Ks Kt δK w d) := by
  have hS := contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
  have hSs (i : ι) := contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K
    hJ'u (hGs i) (hGs'K i) (hGs'u i)
  rw [parametricFloerSection_eq_fun he hJc hGc hGsc hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK]
  fun_prop

/-! ### The universal operator and local parametric transversality on the cylinder -/

section Cylinder

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {d : ι → Lp V p stripMeasure}

/-- **The derivative of the parametric Floer section at the reference map is the universal
operator.** Let `2 < p < ∞`. Under the hypotheses of
`TauCeti.SymplecticForm.contDiff_parametricFloerSection` on `W^{1,p}` of the cylinder, and with the
Hamiltonian vector fields of `K_s` and `K_t` differentiable along `w`, the derivative of the
parametric Floer section at `(0, 0)` is `(h, k) ↦ D_w h + ∑ kᵢ dᵢ`, where `D_w` is the Sobolev
realization of the linearized Floer operator along `w`. -/
theorem hasFDerivAt_parametricFloerSection_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasFDerivAt (ω.parametricFloerSection (continuousValue p) J Ks Kt δK w d)
      ((ω.floerSobolevOperator p J Ks Kt w).coprod
        (∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (d i))) 0 := by
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  have h0 : (0 : W1p V p × (ι → ℝ)).1 = 0 := rfl
  have hS : HasFDerivAt (fun xc : W1p V p × (ι → ℝ) ↦
      ω.floerSection (continuousValue p) J Ks Kt w xc.1)
      ((ω.floerSobolevOperator p J Ks Kt w).comp (ContinuousLinearMap.fst ℝ _ _)) 0 := by
    refine HasFDerivAt.comp (0 : W1p V p × (ι → ℝ)) ?_ hasFDerivAt_fst
    rw [h0]
    exact (hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K
      hJ'u hG hG'K hG'u hXs hXt).hasFDerivAt
  -- The coefficient `Sᵢ - S + dᵢ` of the weight `cᵢ` is `C¹` and takes the value `dᵢ` at `0`.
  have hS₀ := contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
  have hTd (i : ι) : ContDiff ℝ 1 fun x ↦
      ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK i z y) Kt w x -
        ω.floerSection (continuousValue p) J Ks Kt w x + d i := by
    have := contDiff_floerSection he hJc (hGsc i) hJ'c (hGs'c i) hw hwB hJC hJ hJ'K hJ'u (hGs i)
      (hGs'K i) (hGs'u i)
    fun_prop
  have hT (i : ι) := (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (W1p V p) (ι → ℝ))).hasFDerivAt (x := 0)).smul
      (((hTd i).differentiable one_ne_zero ((0 : W1p V p × (ι → ℝ)).1)).hasFDerivAt.comp
        (0 : W1p V p × (ι → ℝ)) hasFDerivAt_fst)
  rw [parametricFloerSection_eq_fun he hJc hGc hGsc hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK]
  convert hS.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hT i) using 1
  · funext xc
    simp
  · refine ContinuousLinearMap.ext fun ⟨h, k⟩ ↦ ?_
    simp

/-- **Local parametric transversality for Floer cylinders.** Let `2 < p < ∞`, and let the data
satisfy the hypotheses of `TauCeti.SymplecticForm.hasFDerivAt_parametricFloerSection_zero`. Suppose
that the linearized Floer operator `D_w` on `W^{1,p}` of the cylinder is Fredholm of index at most
`0`, and that its range together with the classes `dᵢ` spans `Lᵖ`. Then there are a neighbourhood
`U` of `(0, 0)` and a nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x`
of the parametric Floer section at `c` with `(x, c) ∈ U` is regular: the derivative at `x` of the
Floer section around `w` of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto.

The parametric section is `C¹`, so Smale's threshold `1 > index` asks the index to be at most
`0`. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerSection (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index ≤ 0)
    (hd : (ω.floerSobolevOperator p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) = ⊤) :
    ∃ U ∈ 𝓝 (0 : W1p V p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U →
        ω.parametricFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 → c ∉ N →
          Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  set f := ω.parametricFloerSection (continuousValue p) J Ks Kt δK w d
  set D := ω.floerSobolevOperator p J Ks Kt w
  set T : (ι → ℝ) →L[ℝ] Lp V p stripMeasure :=
    ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (d i)
  have hf : ContDiff ℝ 1 f := contDiff_parametricFloerSection (fst_ae_eq_continuousValue hp hpt)
    hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK
  have hf0 : fderiv ℝ f 0 = D.coprod T :=
    (hasFDerivAt_parametricFloerSection_zero hp hpt hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hXs hXt).fderiv
  have hinl : (D.coprod T).comp (ContinuousLinearMap.inl ℝ (W1p V p) (ι → ℝ)) = D := by
    ext h : 1
    simp
  -- The universal operator `(h, k) ↦ D_w h + ∑ kᵢ dᵢ` is onto.
  have hsurj : Surjective (D.coprod T) := by
    intro y
    obtain ⟨a, ⟨h, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 (hd ▸ Submodule.mem_top (x := y))
    obtain ⟨k, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hb
    exact ⟨(h, k), by simp [T]⟩
  have hn : (((((fderiv ℝ f ((⟨0, parametricFloerSection_zero⟩ : {z | f z = 0}) :
      W1p V p × (ι → ℝ))).comp (ContinuousLinearMap.inl ℝ (W1p V p) (ι → ℝ))).index.toNat + 1 :
        ℕ) : WithTop ℕ∞) ≤ 1) := by
    simp [hf0, hinl, Int.toNat_eq_zero.2 hind]
  obtain ⟨Q, hQ, N, hN, hQN⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (⟨0, parametricFloerSection_zero⟩ : {z | f z = 0}) hf.contDiffAt
    (by simpa [hf0, hinl] using hFred) (by simpa [hf0] using hsurj) hn
  obtain ⟨U, hU, hUQ⟩ := (mem_nhds_subtype _ _ _).1 hQ
  refine ⟨U, hU, N, hN, fun x c hxc hzero hcN ↦ ?_⟩
  by_contra hns
  refine hcN (hQN ⟨(x, c), hzero⟩ (hUQ hxc) fun hs ↦ hns ?_)
  -- The derivative of `f` in the increment at `(x, c)` is that of the perturbed Floer section.
  have hcomp := (hf.differentiable one_ne_zero (x, c)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x c)
  have hfx : f ∘ (fun x' ↦ (x', c)) = fun x' ↦ ω.floerSection (continuousValue p) J
      (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x' + ∑ i, c i • d i :=
    funext fun x' ↦ parametricFloerSection_apply x' c
  rw [hfx] at hcomp
  rwa [← fderiv_add_const (∑ i, c i • d i), hcomp.fderiv]

end Cylinder

end TauCeti.SymplecticForm
