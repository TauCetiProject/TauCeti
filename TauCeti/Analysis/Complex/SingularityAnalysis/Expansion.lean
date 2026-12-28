/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.LogFactor
public import TauCeti.Analysis.Complex.SingularityAnalysis.Transfer

/-!
# Transfer of a singular expansion at one dominant singularity

Suppose a generating function has a finite expansion in powers and logarithms at a point
`ζ ≠ 0` on its circle of convergence. Each term `standardFn α β (z / ζ) • c` contributes
`(ζ⁻¹ ^ n * standardCoeff α β n) • c` to the coefficient of degree `n`. Theorems
`TauCeti.coeff_sub_isBigO_of_singularExpansion` and
`TauCeti.coeff_sub_isLittleO_of_singularExpansion` bound the error after subtracting these
contributions. No ordering of the terms or non-cancellation hypothesis is needed.

The standard functions are holomorphic on a common Δ-domain `Δ(φ', R₀)` for every
`φ' ≥ 0` and some fixed `R₀ > 1`. Adapting the rescaling argument of
`TauCeti.coeff_isEquivalent_of_isEquivalent`, we move the singularity to `1` and work on
`Δ(max φ 0, min R R₀)`. For seminormed spaces we apply transfer to the remainder in the
separation quotient, which preserves norms.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.4, p. 393 and the discussion of little-o errors on p. 398.
-/

public section

open Asymptotics Filter Metric Set
open scoped Real Topology

namespace TauCeti

variable {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {φ R A B : ℝ} {ζ : ℂ} {f : ℂ → E} {a : ℕ → E}
  (s : Finset ι) (c : ι → E) (α β : ι → ℂ)

/-- The rescaled remainder is holomorphic on a smaller Δ-domain, with the expected
coefficients on the unit disc. -/
private theorem exists_deltaDomain_singularExpansion_remainder (hR : 1 < R) (hζ : ζ ≠ 0)
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z)) :
    ∃ r > 1, Tendsto (ζ * ·) (𝓝[deltaDomain (max φ 0) r] 1) (𝓝[deltaDomainAt ζ φ R] ζ) ∧
      DifferentiableOn ℂ (fun w ↦ SeparationQuotient.mkCLM ℂ E
        (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k))
        (deltaDomain (max φ 0) r) ∧
      ∀ w ∈ ball (0 : ℂ) 1, HasSum
        (fun n ↦ w ^ n • SeparationQuotient.mkCLM ℂ E
          (ζ ^ n • a n - ∑ k ∈ s, standardCoeff (α k) (β k) n • c k))
        (SeparationQuotient.mkCLM ℂ E (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k)) := by
  obtain ⟨S, hS, hd⟩ := exists_one_lt_differentiableOn_standardFn_deltaDomain
  have hm : MapsTo (ζ * ·) (deltaDomain (max φ 0) (min R S)) (deltaDomainAt ζ φ R) :=
    fun _ hw ↦ (mul_mem_deltaDomainAt_iff hζ).2
      (deltaDomain_subset_deltaDomain (le_max_left _ _) (min_le_left _ _) hw)
  let q := SeparationQuotient.mkCLM ℂ E
  refine ⟨min R S, lt_min hR hS, ?_, ?_, fun w hw ↦ ?_⟩
  · simpa only [mul_one] using
      ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin hm
  · simp only [map_sub, map_sum, map_smul]
    exact (q.differentiable.comp_differentiableOn (hf.comp (by fun_prop) hm)).sub
      (DifferentiableOn.fun_sum fun k _ ↦
        ((hd (α k) (β k) (le_max_right φ 0)).mono
          (deltaDomain_subset_deltaDomain le_rfl (min_le_right R S))).smul_const (q (c k)))
  · have hw' := mem_ball_zero_iff.1 hw
    have hzw : ζ * w ∈ ball (0 : ℂ) ‖ζ‖ := by
      rw [mem_ball_zero_iff, norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hζ) hw'
    have hs := hasSum_sum (s := s) fun k _ ↦
      (hasSum_standardFn (α k) (β k) hw').smul_const (c k)
    have h : HasSum (fun n ↦ w ^ n • (ζ ^ n • a n - ∑ k ∈ s, standardCoeff (α k) (β k) n • c k))
        (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k) := by
      simpa only [smul_sub, Finset.smul_sum, smul_smul, mul_pow, mul_comm (w ^ _)] using
        (ha _ hzw).sub hs
    simpa only [Function.comp_def, map_smul] using h.map q q.continuous

/-- **Singularity analysis at one dominant singularity** (Flajolet–Sedgewick, Theorem VI.4).
A finite expansion in standard functions at `ζ` with error
`O(|1 - z/ζ|^(-A) log^B(1/|1 - z/ζ|))` gives the corresponding coefficient expansion
with error `O(|ζ|^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isBigO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =O[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =O[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨r, hr, ht, hd, hs⟩ :=
    exists_deltaDomain_singularExpansion_remainder s c α β hR hζ hf ha
  have h := coeff_isBigO_of_isBigO (α := A) (β := B) (max_lt hφ Real.pi_div_two_pos) hr hd hs
    (by simpa only [Function.comp_def, mul_div_cancel_left₀ _ hζ] using
      ((SeparationQuotient.mkCLM ℂ E).isBigO_comp _ _).trans (hexp.comp_tendsto ht))
  apply isBigO_norm_left.1
  simpa only [SeparationQuotient.mkCLM_apply, ← SeparationQuotient.mk_smul,
    SeparationQuotient.norm_mk, smul_sub, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hζ),
    norm_inv, norm_pow, smul_eq_mul, mul_assoc] using
    ((isBigO_refl (fun n : ℕ ↦ ζ⁻¹ ^ n) atTop).norm_right.smul h).norm_left

/-- **Singularity analysis with a little-o remainder** at one dominant singularity.
An error `o(|1 - z/ζ|^(-A) log^B(1/|1 - z/ζ|))` in the singular expansion gives an error
`o(|ζ|^(-n) n^(A-1) log^B n)` in the coefficient expansion. -/
theorem coeff_sub_isLittleO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =o[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =o[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨r, hr, ht, hd, hs⟩ :=
    exists_deltaDomain_singularExpansion_remainder s c α β hR hζ hf ha
  have h := coeff_isLittleO_of_isLittleO (α := A) (β := B) (max_lt hφ Real.pi_div_two_pos) hr hd hs
    (by simpa only [Function.comp_def, mul_div_cancel_left₀ _ hζ] using
      ((SeparationQuotient.mkCLM ℂ E).isBigO_comp _ _).trans_isLittleO (hexp.comp_tendsto ht))
  apply isLittleO_norm_left.1
  simpa only [SeparationQuotient.mkCLM_apply, ← SeparationQuotient.mk_smul,
    SeparationQuotient.norm_mk, smul_sub, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hζ),
    norm_inv, norm_pow, smul_eq_mul, mul_assoc] using
    ((isBigO_refl (fun n : ℕ ↦ ζ⁻¹ ^ n) atTop).norm_right.smul_isLittleO h).norm_left

end TauCeti
