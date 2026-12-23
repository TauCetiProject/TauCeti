/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import TauCeti.NumberTheory.ModularForms.Derivative.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.ImagAxis
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
import TauCeti.NumberTheory.ModularForms.ResToImagAxis

/-!
# Rigidity of vector-valued forms with nonnegative coefficients

Let `F : ℍ → ℂ^ι` be a function whose components have complete expansions
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with real nonnegative coefficients `a_j(n)` and
positive widths `N_j`, and suppose that `F` transforms under `S = ![![0, -1], ![1, 0]]` in integral
weight `k` by some complex matrix `M`, that is `F_j ∣[k] S = (M F)_j` for every component. No
unitarity, congruence kernel, or independence of the components is assumed: for a representation
`ρ` of `SL₂(ℤ)` one takes `M = ρ(S)`.

* If every constant coefficient `a_j(0)` vanishes, then every coefficient vanishes and `F = 0`
  (`TauCeti.VectorValuedModularForm.eq_zero_of_nonneg_coeff`).
* In weight `0`, without that premise, `F` is the constant `(a_j(0))_j`
  (`TauCeti.VectorValuedModularForm.eq_const_of_nonneg_coeff`), and this constant is fixed by the
  matrix of every `γ ∈ SL₂(ℤ)` under which `F` transforms
  (`TauCeti.VectorValuedModularForm.mulVec_coeff_zero_eq_of_nonneg_coeff`), so it lies in the
  invariants of the representation.

On the imaginary axis the series `F_j(it) = ∑ a_j(n) exp(-2π n t / N_j)` is a sum of nonnegative
terms. When `a_j(0) = 0` it decays exponentially as `t → ∞`, and the `S`-transformation turns this
into decay as `t → 0⁺`; since every term is bounded by the sum, every coefficient vanishes. In
weight `0` the same argument applies to the normalized derivative `D F`, which transforms in weight
`2` under the same matrix and has nonnegative coefficients `(n / N_j) a_j(n)` with zero constant
terms.

## Main declarations

* `TauCeti.VectorValuedModularForm.coeff_eq_zero_of_nonneg_coeff`: nonnegative coefficients with
  zero constant terms vanish identically.
* `TauCeti.VectorValuedModularForm.eq_zero_of_nonneg_coeff`: such a form is zero.
* `TauCeti.VectorValuedModularForm.normalizedDerivOfComplex_SL_slash_eq_mulVec`: the normalized
  derivative of a weight-zero form transforms in weight `2` under the same matrix.
* `TauCeti.VectorValuedModularForm.eq_const_of_nonneg_coeff`: in weight `0` such a form is
  constant.
* `TauCeti.VectorValuedModularForm.mulVec_coeff_zero_eq_of_nonneg_coeff`: its value is invariant.

## References

* M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
  Acta Arith. 110 (2003), 117–124, Lemma 4.2.
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane Complex Filter Topology Matrix ModularGroup ModularForm
  Derivative
open scoped MatrixGroups Manifold Real

namespace TauCeti.VectorValuedModularForm

/-! ### Vanishing of cuspidal forms with nonnegative coefficients -/

variable {ι : Type*} [Fintype ι]

/-- The `S`-transformation `F_j ∣[k] S = (M F)_j` bounds `‖F_j(it)‖` by
`∑_l ‖M j l‖ t^{-k} ‖F_l(i / t)‖`. -/
private lemma norm_resToImagAxis_le_of_slash_S {k : ℤ} {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[k] S) τ = (M *ᵥ F τ) j) (j : ι) (t : ℝ) :
    ‖resToImagAxis (fun z ↦ F z j) t‖ ≤
      ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) * ‖resToImagAxis (fun z ↦ F z l) t⁻¹‖) := by
  rcases le_or_gt t 0 with ht | ht
  · -- Off the imaginary axis both sides vanish.
    simp [resToImagAxis_of_nonpos _ ht, resToImagAxis_of_nonpos _ (inv_nonpos.mpr ht)]
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  -- At `t⁻¹`, the `S`-law reads `(M F(i / t))_j = i^(-k) t^k F_j(i t)`.
  have h := resToImagAxis_slash_S (fun z ↦ F z j) k t⁻¹
  rw [one_div, inv_inv, resToImagAxis_of_pos _ hti, hS, mulVec, dotProduct] at h
  -- Taking norms, `t⁻¹ ^ (-k) ‖F_j(it)‖ = ‖∑ l, M j l F_l(i / t)‖`.
  have hnorm : t⁻¹ ^ (-(k : ℝ)) * ‖resToImagAxis (fun z ↦ F z j) t‖ =
      ‖∑ l, M j l * F ⟨I * t⁻¹, by simpa using hti⟩ l‖ := by
    rw [h]
    simp only [norm_mul, norm_inv, norm_zpow, Complex.norm_I, _root_.one_zpow, inv_one, one_mul,
      Complex.norm_of_nonneg hti.le, Real.rpow_neg hti.le, Real.rpow_intCast, _root_.zpow_neg]
  have hle : ‖∑ l, M j l * F ⟨I * t⁻¹, by simpa using hti⟩ l‖ ≤
      ∑ l, ‖M j l‖ * ‖resToImagAxis (fun z ↦ F z l) t⁻¹‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_mul, resToImagAxis_of_pos _ hti]
  calc ‖resToImagAxis (fun z ↦ F z j) t‖
      = t⁻¹ ^ (k : ℝ) * (t⁻¹ ^ (-(k : ℝ)) * ‖resToImagAxis (fun z ↦ F z j) t‖) := by
        rw [← mul_assoc, ← Real.rpow_add hti, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ t⁻¹ ^ (k : ℝ) * ∑ l, ‖M j l‖ * ‖resToImagAxis (fun z ↦ F z l) t⁻¹‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hti.le _)
    _ = ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) * ‖resToImagAxis (fun z ↦ F z l) t⁻¹‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Nonnegative coefficients with zero constant terms vanish.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[k] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. If every
`a_j(0)` vanishes, then every coefficient `a_j(n)` vanishes. -/
theorem coeff_eq_zero_of_nonneg_coeff {k : ℤ} {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[k] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ} (hN : ∀ j, 0 < N j)
    {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) (j : ι) (n : ℕ) : a j n = 0 := by
  have hlim : Tendsto (fun t ↦ ∑ l, ‖M j l‖ * (t⁻¹ ^ (k : ℝ) *
      ‖resToImagAxis (fun z ↦ F z l) t⁻¹‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun l _ ↦
      (((tendsto_rpow_mul_norm_resToImagAxis_of_hasSum_cexp (hN l) (by simp [h0 l]) (hexp l)
        k).comp tendsto_inv_nhdsGT_zero).const_mul ‖M j l‖)
  have hj : Tendsto (resToImagAxis fun z ↦ F z j) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    exact Eventually.of_forall (norm_resToImagAxis_le_of_slash_S hS j)
  exact coeff_eq_zero_of_tendsto_resToImagAxis (ha j) (hexp j) hj n

/-- **A cuspidal form with nonnegative coefficients is zero.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[k] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. If every
`a_j(0)` vanishes, then `F = 0`. -/
theorem eq_zero_of_nonneg_coeff {k : ℤ} {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[k] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ} (hN : ∀ j, 0 < N j)
    {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (h0 : ∀ j, a j 0 = 0) : F = 0 := by
  funext τ j
  refine (hexp j τ).unique ?_
  simp [coeff_eq_zero_of_nonneg_coeff hS hN ha hexp h0 j]

/-! ### Weight zero: constancy and invariance -/

/-- **The normalized derivative of a weight-zero form transforms in weight `2`.** If each
component of `F : ℍ → ℂ^ι` is holomorphic and `F_j ∣[0] γ = (M F)_j` for some `γ ∈ SL₂(ℤ)` and
complex matrix `M`, then `(D F_j) ∣[2] γ = (M D F)_j`. -/
theorem normalizedDerivOfComplex_SL_slash_eq_mulVec {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hF : ∀ l, MDiff fun z ↦ F z l) {γ : SL(2, ℤ)}
    (hγ : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] γ) τ = (M *ᵥ F τ) j) (τ : ℍ) (j : ι) :
    ((D fun w ↦ F w j) ∣[(2 : ℤ)] γ) τ = (M *ᵥ fun l ↦ D (fun w ↦ F w l) τ) j := by
  have h : (D fun w ↦ F w j) ∣[(2 : ℤ)] γ = D ((fun z ↦ F z j) ∣[(0 : ℤ)] γ) := by
    rw [normalizedDerivOfComplex_SL_slash (hF j)]
    ext z
    simp
  have hfun : (fun z ↦ F z j) ∣[(0 : ℤ)] γ = ∑ l, M j l • fun z ↦ F z l := by
    ext z
    simp [hγ z j, mulVec, dotProduct]
  rw [h, hfun, normalizedDerivOfComplex_sum _ fun l _ ↦ (hF l).const_smul (M j l)]
  simp [normalizedDerivOfComplex_smul _ _ (hF _), mulVec, dotProduct]

/-- **A weight-zero form with nonnegative coefficients is constant.** Let `F : ℍ → ℂ^ι` satisfy
`F_j ∣[0] S = (M F)_j` for a complex matrix `M`, and let each component have a complete expansion
`F_j(τ) = ∑_{n ≥ 0} a_j(n) exp(2πi n τ / N_j)` with `N_j > 0` and real `a_j(n) ≥ 0`. Then `F` is
the constant function with value `(a_j(0))_j`. -/
theorem eq_const_of_nonneg_coeff {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ}
    (hN : ∀ j, 0 < N j) {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    (τ : ℍ) : F τ = fun j ↦ (a j 0 : ℂ) := by
  have hF := fun j ↦ mdifferentiable_of_hasSum_cexp (hN j) (hexp j)
  have hD : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ ((n / N j * a j n : ℝ) : ℂ) *
      cexp (2 * π * I * n * τ / N j)) (D (fun w ↦ F w j) τ) := fun j τ ↦ by
    simpa using hasSum_normalizedDerivOfComplex_of_hasSum_cexp (hN j) (hexp j) τ
  have hb' : ∀ j n, 0 ≤ n / N j * a j n := fun j n ↦
    mul_nonneg (div_nonneg n.cast_nonneg (hN j).le) (ha j n)
  have hb := coeff_eq_zero_of_nonneg_coeff (normalizedDerivOfComplex_SL_slash_eq_mulVec hF hS) hN
    hb' hD (fun j ↦ by simp)
  funext j
  refine (hexp j τ).unique ?_
  convert hasSum_single (f := fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) 0
    fun n hn ↦ ?_ using 1
  · simp
  · have h := hb j n
    rw [mul_eq_zero, div_eq_zero_iff] at h
    simp [h.resolve_left (by simp [hn, (hN j).ne'])]

/-- **The constant value is invariant.** Under the hypotheses of `eq_const_of_nonneg_coeff`, if
moreover `F_j ∣[0] γ = (A F)_j` for some `γ ∈ SL₂(ℤ)` and complex matrix `A`, then `A` fixes the
constant value `(a_j(0))_j` of `F`. For a representation `ρ` of `SL₂(ℤ)` under which `F`
transforms, this value therefore lies in the invariants of `ρ`. -/
theorem mulVec_coeff_zero_eq_of_nonneg_coeff {M : Matrix ι ι ℂ} {F : ℍ → ι → ℂ}
    (hS : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] S) τ = (M *ᵥ F τ) j) {N : ι → ℝ}
    (hN : ∀ j, 0 < N j) {a : ι → ℕ → ℝ} (ha : ∀ j n, 0 ≤ a j n)
    (hexp : ∀ j (τ : ℍ), HasSum (fun n : ℕ ↦ (a j n : ℂ) * cexp (2 * π * I * n * τ / N j)) (F τ j))
    {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hγ : ∀ τ j, ((fun z ↦ F z j) ∣[(0 : ℤ)] γ) τ = (A *ᵥ F τ) j) :
    A *ᵥ (fun j ↦ (a j 0 : ℂ)) = fun j ↦ (a j 0 : ℂ) := by
  have hF := eq_const_of_nonneg_coeff hS hN ha hexp
  funext j
  have h := hγ UpperHalfPlane.I j
  rw [SL_slash_apply, hF, hF] at h
  simpa using h.symm

end TauCeti.VectorValuedModularForm
