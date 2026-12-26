/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.LogFactor
import TauCeti.Analysis.Complex.SingularityAnalysis.Transfer

/-!
# Singularity analysis at one dominant singularity

Let `f z = ∑ zⁿ • aₙ` on the disc `‖z‖ < ‖ζ‖`, where `ζ ≠ 0` and the coefficients lie in a
complex seminormed space, and suppose that `f` extends holomorphically to the Δ-domain at `ζ` with
angle `φ < π / 2` and ratio `1 < R`. If, as `z → ζ` in that domain, `f` is a finite combination
`σ(z / ζ) = ∑ₖ standardFn αₖ βₖ (z / ζ) • cₖ` of standard functions up to an error
`O(|1 - z / ζ| ^ (-A) * log (1 / |1 - z / ζ|) ^ B)`, then the coefficients of `f` are those of
`σ(z / ζ)` up to an error `O(‖ζ‖ ^ (-n) * n ^ (A - 1) * log n ^ B)`:
`aₙ - ζ ^ (-n) • ∑ₖ standardCoeff αₖ βₖ n • cₖ = O(‖ζ‖ ^ (-n) * n ^ (A - 1) * log n ^ B)`.
The same holds with `o` in place of `O` in hypothesis and conclusion.

The proof rescales `f` to `w ↦ f (ζ w)`, whose singularity is at `1`, and subtracts `σ`. The
standard functions are holomorphic on the open unit disc, where they are the sums of their Taylor
series (`TauCeti.hasSum_standardCoeff_mul_pow`), and on the Δ-domains at `1` of some fixed ratio
`R₀ > 1` (`TauCeti.exists_one_lt_differentiableOn_standardFn_deltaDomain`). The difference is
therefore holomorphic on a Δ-domain at `1`, and the transfer theorems
`TauCeti.coeff_isBigO_of_isBigO` and `TauCeti.coeff_isLittleO_of_isLittleO` apply to its image in
the separation quotient of the coefficient space, which has the same norms.

## Main results

* `TauCeti.coeff_sub_isBigO_of_singularExpansion`: singularity analysis at one dominant
  singularity, with `O`.
* `TauCeti.coeff_sub_isLittleO_of_singularExpansion`: the same with `o`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.4, p. 393, Figure VI.7, p. 394, and the discussion of Theorem VI.5, p. 398.
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology Real

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {φ R : ℝ} {f : ℂ → E} {a : ℕ → E}
  {ζ : ℂ} {ι : Type*}

/-- The rescaled function `w ↦ f (ζ w)` minus a finite combination of standard functions is
holomorphic on a Δ-domain at `1` of angle below `π / 2` and ratio above `1`, which `w ↦ ζ w` maps
into the Δ-domain at `ζ`, and its coefficients on the unit disc are those of the rescaled function
minus those of the combination. The conclusions are stated in the separation quotient of `E`, a
normed space, where the transfer theorems apply. -/
private theorem exists_deltaDomain_sub_standardFn (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (s : Finset ι) (c : ι → E) (α β : ι → ℂ) (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z)) :
    ∃ φ' R', φ' < π / 2 ∧ 1 < R' ∧
      DifferentiableOn ℂ (fun w ↦ SeparationQuotient.mkCLM ℂ E
        (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k)) (deltaDomain φ' R') ∧
      (∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ w ^ n • SeparationQuotient.mkCLM ℂ E
          (ζ ^ n • a n - ∑ k ∈ s, standardCoeff (α k) (β k) n • c k))
        (SeparationQuotient.mkCLM ℂ E (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k))) ∧
      Tendsto (ζ * ·) (𝓝[deltaDomain φ' R'] 1) (𝓝[deltaDomainAt ζ φ R] ζ) := by
  obtain ⟨R₀, hR₀, hdiff⟩ := exists_one_lt_differentiableOn_standardFn_deltaDomain
  have hsub : deltaDomain (max φ 0) (min R R₀) ⊆ deltaDomain φ R :=
    deltaDomain_subset_deltaDomain (le_max_left _ _) (min_le_left _ _)
  have hmaps : MapsTo (ζ * ·) (deltaDomain (max φ 0) (min R R₀)) (deltaDomainAt ζ φ R) :=
    fun w hw ↦ (mul_mem_deltaDomainAt_iff hζ).2 (hsub hw)
  set q := SeparationQuotient.mkCLM ℂ E
  have hd : DifferentiableOn ℂ (fun w ↦ q (f (ζ * w)) - ∑ k ∈ s, standardFn (α k) (β k) w • q (c k))
      (deltaDomain (max φ 0) (min R R₀)) :=
    (q.differentiable.comp_differentiableOn (hf.comp (by fun_prop) hmaps)).sub
      (DifferentiableOn.fun_sum fun k _ ↦ ((hdiff (α k) (β k) (le_max_right φ 0)).mono
        (deltaDomain_subset_deltaDomain le_rfl (min_le_right _ _))).smul_const (q (c k)))
  refine ⟨max φ 0, min R R₀, max_lt hφ Real.pi_div_two_pos, lt_min hR hR₀,
    by simpa only [map_sub, map_sum, map_smul] using hd, fun w hw ↦ ?_, ?_⟩
  · have hw' : ζ * w ∈ ball (0 : ℂ) ‖ζ‖ := by
      rw [mem_ball_zero_iff, norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hζ) (mem_ball_zero_iff.1 hw)
    have hσ : HasSum (fun n ↦ w ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
        (∑ k ∈ s, standardFn (α k) (β k) w • c k) := by
      simpa only [Finset.smul_sum, smul_smul, mul_comm (w ^ _)] using
        hasSum_sum fun k _ ↦ (hasSum_standardCoeff_mul_pow (α k) (β k) hw).smul_const (c k)
    have h : HasSum (fun n ↦ w ^ n • (ζ ^ n • a n - ∑ k ∈ s, standardCoeff (α k) (β k) n • c k))
        (f (ζ * w) - ∑ k ∈ s, standardFn (α k) (β k) w • c k) := by
      simpa only [smul_sub, mul_pow, mul_comm (ζ ^ _), mul_smul] using (ha _ hw').sub hσ
    simpa only [Function.comp_def, map_smul] using h.map q q.continuous
  · have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin hmaps
    rwa [mul_one] at h

/-- `x - ζ ^ (-n) • y` is `ζ ^ (-n)` times `ζ ^ n • x - y`, in norm, and the norm is that of the
image in the separation quotient. -/
private theorem norm_sub_inv_pow_smul (hζ : ζ ≠ 0) (n : ℕ) (x y : E) :
    ‖x - ζ⁻¹ ^ n • y‖ = ‖ζ‖⁻¹ ^ n * ‖SeparationQuotient.mkCLM ℂ E (ζ ^ n • x - y)‖ := by
  rw [SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk, ← norm_inv, ← norm_pow,
    ← norm_smul, smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_smul]

/-- **Singularity analysis at one dominant singularity** (Flajolet–Sedgewick, Theorem VI.4): let
`ζ ≠ 0`, and let `f` be holomorphic on the Δ-domain at `ζ` with angle `φ < π / 2` and ratio
`1 < R`, with coefficients `aₙ` on the disc `‖z‖ < ‖ζ‖`. If, as `z → ζ` in that domain,
`f z - ∑ₖ standardFn αₖ βₖ (z / ζ) • cₖ = O(|1 - z / ζ| ^ (-A) * log (1 / |1 - z / ζ|) ^ B)`, then
`aₙ - ζ ^ (-n) • ∑ₖ standardCoeff αₖ βₖ n • cₖ = O(‖ζ‖ ^ (-n) * n ^ (A - 1) * log n ^ B)`. -/
theorem coeff_sub_isBigO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (s : Finset ι) (c : ι → E) (α β : ι → ℂ) {A B : ℝ}
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =O[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =O[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨φ', R', hφ', hR', hd, hs, ht⟩ :=
    exists_deltaDomain_sub_standardFn hφ hR hζ s c α β hf ha
  have hb := coeff_isBigO_of_isBigO hφ' hR' hd hs
    (by simpa only [Function.comp_def, mul_div_cancel_left₀ _ hζ] using
      ((SeparationQuotient.mkCLM ℂ E).isBigO_comp _ _).trans (hexp.comp_tendsto ht))
  refine isBigO_norm_left.1 ((((isBigO_refl (fun n : ℕ ↦ ‖ζ‖⁻¹ ^ n) atTop).mul
    hb.norm_left).congr_left fun n ↦ (norm_sub_inv_pow_smul hζ n _ _).symm).congr_right
      fun n ↦ ?_)
  rw [mul_assoc]

/-- **Singularity analysis at one dominant singularity, little-o form**: let `ζ ≠ 0`, and let `f`
be holomorphic on the Δ-domain at `ζ` with angle `φ < π / 2` and ratio `1 < R`, with coefficients
`aₙ` on the disc `‖z‖ < ‖ζ‖`. If, as `z → ζ` in that domain,
`f z - ∑ₖ standardFn αₖ βₖ (z / ζ) • cₖ = o(|1 - z / ζ| ^ (-A) * log (1 / |1 - z / ζ|) ^ B)`, then
`aₙ - ζ ^ (-n) • ∑ₖ standardCoeff αₖ βₖ n • cₖ = o(‖ζ‖ ^ (-n) * n ^ (A - 1) * log n ^ B)`. -/
theorem coeff_sub_isLittleO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (s : Finset ι) (c : ι → E) (α β : ι → ℂ) {A B : ℝ}
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =o[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =o[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨φ', R', hφ', hR', hd, hs, ht⟩ :=
    exists_deltaDomain_sub_standardFn hφ hR hζ s c α β hf ha
  have hb := coeff_isLittleO_of_isLittleO hφ' hR' hd hs
    (by simpa only [Function.comp_def, mul_div_cancel_left₀ _ hζ] using
      ((SeparationQuotient.mkCLM ℂ E).isBigO_comp _ _).trans_isLittleO (hexp.comp_tendsto ht))
  refine isLittleO_norm_left.1 ((((isBigO_refl (fun n : ℕ ↦ ‖ζ‖⁻¹ ^ n) atTop).mul_isLittleO
    hb.norm_left).congr_left fun n ↦ (norm_sub_inv_pow_smul hζ n _ _).symm).congr_right
      fun n ↦ ?_)
  rw [mul_assoc]

end TauCeti
