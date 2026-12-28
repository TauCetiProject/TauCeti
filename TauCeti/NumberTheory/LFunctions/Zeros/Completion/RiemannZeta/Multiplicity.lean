/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.CriticalLine

import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Divisor
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# The zero multiset of the completed Riemann zeta function

`TauCeti.LFunctions.zetaZeroMult ρ` is the multiplicity of `ρ` as a zero of Mathlib's completed
Riemann zeta function `Λ(s) = π^(-s/2) Γ(s/2) ζ(s)`: the positive part of the divisor of `Λ` on
`ℂ`. It is the weight with which a nontrivial zero of `ζ` enters a sum over the zeros.

Taking the positive part discards the two poles of `Λ` at `0` and `1`, where the divisor is `-1`.
At the trivial zeros `-2(n + 1)` of `riemannZeta` the function `Λ` is regular and nonzero, so
they carry multiplicity `0` as well. Thus `zetaZeroMult ρ ≠ 0` exactly at the zeros of `ζ` that
`RiemannHypothesis` constrains, and every such `ρ` lies in the open critical strip.

The multiplicity is also the order of vanishing of the entire function `zetaEntireCompletion`
(twice Riemann's ξ-function), which is how its symmetries and the summability of the zeros are
read off: the zero multiset is invariant under `ρ ↦ 1 - ρ` (the functional equation) and under
`ρ ↦ conj ρ` (`Λ` is real on the real axis), hence under the reflection `ρ ↦ 1 - conj ρ` in the
critical line; it is finite on bounded sets; and since `zetaEntireCompletion` has order at most
`1`, the families `zetaZeroMult ρ / (1 + ‖ρ‖)²` and `zetaZeroMult ρ (1 + |Re ρ|) / (1 + ‖ρ‖)²`
are summable over `ℂ`.

## Main definitions

* `TauCeti.LFunctions.zetaZeroMult`: the zero multiplicity of `completedRiemannZeta`.

## Main results

* `TauCeti.LFunctions.zetaZeroMult_eq_analyticOrderNatAt`: it is the order of vanishing of
  `zetaEntireCompletion`.
* `TauCeti.LFunctions.meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult`: it is the
  meromorphic order of `completedRiemannZeta` away from the two poles.
* `TauCeti.LFunctions.zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero`: the points of positive
  multiplicity are the zeros of `riemannZeta` other than the trivial zeros and the pole `1`.
* `TauCeti.LFunctions.zetaZeroMult_ne_zero_iff_completedRiemannZeta_eq_zero`: they are the zeros
  of `completedRiemannZeta`.
* `TauCeti.LFunctions.zetaZeroMult_one_sub`, `TauCeti.LFunctions.zetaZeroMult_conj`,
  `TauCeti.LFunctions.zetaZeroMult_one_sub_conj`: the symmetries of the zero multiset.
* `TauCeti.LFunctions.summable_zetaZeroMult_smul_one_sub_conj_iff`,
  `TauCeti.LFunctions.tsum_zetaZeroMult_smul_one_sub_conj`: reindexing a sum over the zeros by
  the reflection `ρ ↦ 1 - conj ρ`.
* `TauCeti.LFunctions.re_mem_Ioo_of_zetaZeroMult_ne_zero`: the zeros lie in `0 < Re ρ < 1`.
* `Bornology.IsBounded.finite_inter_support_zetaZeroMult`: finitely many zeros in a bounded set.
* `TauCeti.LFunctions.zetaZerosWithinHeight`: the distinct zeros in a closed ordinate window.
* `TauCeti.LFunctions.sum_zetaZerosWithinHeight_eq_finsum`: the multiplicity-weighted sum over
  those zeros is the finite-support sum over the corresponding rectangle.
* `TauCeti.LFunctions.summable_zetaZeroMult_div_one_add_norm_sq`,
  `TauCeti.LFunctions.summable_zetaZeroMult_mul_one_add_abs_re_div_one_add_norm_sq`: summability
  of the zeros.
* `TauCeti.LFunctions.summable_zetaZeroMult_mul_norm_inv_rpow`: the weights `‖ρ‖⁻ᵖ`, `p > 1`, are
  summable over the zeros, counted with multiplicity.
* `TauCeti.LFunctions.summable_zetaZeroMult_smul_of_isBigO_rpow`,
  `TauCeti.LFunctions.summable_zetaZeroMult_smul_of_isBigO`: a family that is `O(‖ρ‖⁻ᵖ)` for some
  `p > 1`, for instance `O(‖ρ‖⁻²)`, at infinity is summable over the zeros, counted with
  multiplicity.
* `TauCeti.LFunctions.conj_finsum_mem_zetaZeroMult_mul`: a multiplicity-weighted sum over a set
  stable under conjugation, of a function commuting with conjugation, is real.
* `TauCeti.LFunctions.tendsto_finsum_norm_le_of_hasSum`,
  `TauCeti.LFunctions.tendsto_finsum_norm_le_zetaZeroMult_mul`: sums over the zeros in the discs
  `‖ρ‖ ≤ T` tend, as `T → ∞`, to the sum over all zeros; for a function commuting with
  conjugation, the weighted sums tend to the sum of the weighted real parts.
* `TauCeti.LFunctions.riemannZeta_zeros_summable_ordinate`: the weights
  `1 / (1 + (Im ρ) ^ 2)` are summable over the zeros of `completedRiemannZeta`, counted with
  multiplicity.
* `TauCeti.LFunctions.summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le`: hence so is
  every family `F` with `(1 + |Im s|)² ‖F s‖` bounded at the zeros.
* `TauCeti.LFunctions.summable_zetaZeroMult_div_im_sq`: the inverse squares of the ordinates
  are summable over the zeros, counted with multiplicity.
* `TauCeti.LFunctions.riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero`: the Riemann
  hypothesis in terms of the zero multiset.
* `TauCeti.LFunctions.one_sub_conj_eq_of_riemannHypothesis`: under the Riemann hypothesis every
  zero is fixed by the reflection `ρ ↦ 1 - conj ρ`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §11 and §12.
* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), for sums over the zeros weighted by these multiplicities.
-/

public section

open Complex ComplexConjugate Set

namespace TauCeti.LFunctions

/-- The multiplicity of `ρ` as a zero of the completed Riemann zeta function: the positive part of
the divisor of `completedRiemannZeta` on `ℂ`. It vanishes at the poles `0` and `1` and at the
trivial zeros of `riemannZeta`. -/
noncomputable def zetaZeroMult (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor completedRiemannZeta univ ρ).toNat

theorem zetaZeroMult_def (ρ : ℂ) :
    zetaZeroMult ρ = (MeromorphicOn.divisor completedRiemannZeta univ ρ).toNat := (rfl)

/-- Clearing the poles of `completedRiemannZeta` does not change any zero multiplicity: the zero
multiplicity is read equally from the divisor of `zetaEntireCompletion`. -/
theorem zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion (ρ : ℂ) :
    zetaZeroMult ρ = (MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat := by
  rw [zetaZeroMult_def]
  simpa only [riemannZetaData_entireCompletion, riemannZetaData_completed] using
    (riemannZetaData_hasMeromorphicContinuation.toNat_divisor_entireCompletion ρ).symm

/-- The zero multiplicity is the order of vanishing of the entire function
`zetaEntireCompletion`. -/
theorem zetaZeroMult_eq_analyticOrderNatAt (ρ : ℂ) :
    zetaZeroMult ρ = analyticOrderNatAt zetaEntireCompletion ρ := by
  rw [zetaZeroMult_def]
  simpa only [riemannZetaData_entireCompletion, riemannZetaData_completed] using
    (riemannZetaData_hasMeromorphicContinuation
      |>.analyticOrderNatAt_entireCompletion_eq_toNat_divisor_completed ρ).symm

/-- Away from the poles at `0` and `1`, the meromorphic order of the completed zeta function
is its zero multiplicity. -/
theorem meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    meromorphicOrderAt completedRiemannZeta s = ((zetaZeroMult s : ℤ) : WithTop ℤ) := by
  have hnonneg := (analyticAt_completedRiemannZeta h₀ h₁).meromorphicOrderAt_nonneg
  rw [zetaZeroMult_def, meromorphic_completedRiemannZeta.meromorphicOn.divisor_apply (mem_univ s),
    Int.toNat_of_nonneg (WithTop.untop₀_nonneg.mpr hnonneg)]
  exact (WithTop.coe_untop₀_of_ne_top (meromorphicOrderAt_completedRiemannZeta_ne_top s)).symm

/-- A point has positive zero multiplicity exactly where the divisor of `completedRiemannZeta` is
positive. -/
theorem zetaZeroMult_ne_zero_iff {ρ : ℂ} :
    zetaZeroMult ρ ≠ 0 ↔ 0 < MeromorphicOn.divisor completedRiemannZeta univ ρ := by
  rw [zetaZeroMult_def, ne_eq, Int.toNat_eq_zero, not_le]

/-- A point has positive zero multiplicity exactly where `zetaEntireCompletion` vanishes. -/
theorem zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero {ρ : ℂ} :
    zetaZeroMult ρ ≠ 0 ↔ zetaEntireCompletion ρ = 0 := by
  have hf : AnalyticOnNhd ℂ zetaEntireCompletion univ :=
    fun z _ ↦ differentiable_zetaEntireCompletion.analyticAt z
  have hnn : 0 ≤ MeromorphicOn.divisor zetaEntireCompletion univ ρ :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf ρ
  have h0 := hf.divisor_apply_eq_zero_iff isPreconnected_univ (mem_univ 0) (by simp) (mem_univ ρ)
  rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, ne_eq, Int.toNat_eq_zero, not_le]
  refine ⟨fun hpos ↦ ?_, fun hz ↦ ?_⟩
  · by_contra hne
    have := h0.2 hne
    omega
  · by_contra hle
    exact h0.1 (by omega) hz

/-- A point has positive zero multiplicity exactly at the zeros of `riemannZeta` that are neither
trivial zeros `-2(n + 1)` nor the pole `1`, the zeros constrained by `RiemannHypothesis`. -/
theorem zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero {ρ : ℂ} :
    zetaZeroMult ρ ≠ 0 ↔ riemannZeta ρ = 0 ∧ (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  rw [zetaZeroMult_ne_zero_iff, zero_lt_divisor_completedRiemannZeta_iff]

/-- The pole of `completedRiemannZeta` at `0` carries zero multiplicity `0`. -/
@[simp]
theorem zetaZeroMult_zero : zetaZeroMult 0 = 0 := by
  simp [zetaZeroMult_def, divisor_completedRiemannZeta_zero]

/-- The pole of `completedRiemannZeta` at `1` carries zero multiplicity `0`, although the divisor
there is `-1`. -/
@[simp]
theorem zetaZeroMult_one : zetaZeroMult 1 = 0 := by
  simp [zetaZeroMult_def, divisor_completedRiemannZeta_one]

/-- The trivial zeros `-2(n + 1)` of `riemannZeta` carry zero multiplicity `0`. -/
theorem zetaZeroMult_neg_two_mul_nat_add_one (n : ℕ) : zetaZeroMult (-2 * (n + 1)) = 0 := by
  by_contra h
  exact (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.1 h).2.1 ⟨n, rfl⟩

open Filter in
open scoped Topology in
/-- Off the poles of the real gamma factor, the completed zeta multiplicity is the analytic order
of `riemannZeta`. At `1` both sides are zero, with the analytic order taking its default value. -/
theorem zetaZeroMult_eq_analyticOrderNatAt_riemannZeta {z : ℂ} (hg : Gammaℝ z ≠ 0) :
    zetaZeroMult z = analyticOrderNatAt riemannZeta z := by
  rcases eq_or_ne z 1 with rfl | h₁
  · simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr riemannZeta_one_ne_zero)]
  have h₀ : z ≠ 0 := by
    rintro rfl
    exact hg (Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩)
  have hG := differentiable_Gammaℝ_inv.analyticAt z
  have hord := hG.analyticOrderAt_eq_zero.2 (inv_ne_zero hg)
  have heq : riemannZeta =ᶠ[𝓝 z] completedRiemannZeta * (fun s ↦ (Gammaℝ s)⁻¹) := by
    filter_upwards [eventually_ne_nhds h₀] with s hs
    simpa only [Pi.mul_apply, div_eq_mul_inv] using riemannZeta_def_of_ne_zero hs
  have hΛ := analyticAt_completedRiemannZeta h₀ h₁
  have hΛord : zetaZeroMult z = analyticOrderNatAt completedRiemannZeta z := by
    simp only [zetaZeroMult_def,
      meromorphic_completedRiemannZeta.meromorphicOn.divisor_eq_analyticOrderNatAt hΛ (mem_univ z),
      Int.toNat_natCast]
  have hζord : analyticOrderAt riemannZeta z = analyticOrderAt completedRiemannZeta z := by
    calc
      _ = analyticOrderAt (completedRiemannZeta * (fun s ↦ (Gammaℝ s)⁻¹)) z :=
        analyticOrderAt_congr heq
      _ = _ := by simp only [analyticOrderAt_mul hΛ hG, hord, add_zero]
  simpa only [analyticOrderNatAt, hζord] using hΛord

/-- Every point of positive zero multiplicity lies in the open critical strip `0 < Re ρ < 1`. -/
theorem re_mem_Ioo_of_zetaZeroMult_ne_zero {ρ : ℂ} (hρ : zetaZeroMult ρ ≠ 0) :
    ρ.re ∈ Ioo 0 1 :=
  re_mem_Ioo_of_zetaEntireCompletion_eq_zero
    (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.1 hρ)

/-- A point has positive zero multiplicity exactly where `completedRiemannZeta` vanishes. At the
poles `0` and `1` neither holds: Mathlib's totalized values `Λ(0) = Λ(1)` are nonzero. -/
theorem zetaZeroMult_ne_zero_iff_completedRiemannZeta_eq_zero {s : ℂ} :
    zetaZeroMult s ≠ 0 ↔ completedRiemannZeta s = 0 := by
  have hΛ₁ : completedRiemannZeta 1 ≠ 0 := completedRiemannZeta_ne_zero_of_one_le_re (by simp)
  rcases eq_or_ne s 0 with rfl | h₀
  · have hΛ₀ : completedRiemannZeta 0 = completedRiemannZeta 1 := by
      simpa using completedRiemannZeta_one_sub 1
    rw [zetaZeroMult_zero, hΛ₀]
    exact iff_of_false (fun h ↦ h rfl) hΛ₁
  rcases eq_or_ne s 1 with rfl | h₁
  · rw [zetaZeroMult_one]
    exact iff_of_false (fun h ↦ h rfl) hΛ₁
  rw [zetaZeroMult_ne_zero_iff]
  exact meromorphic_completedRiemannZeta.meromorphicOn.zero_lt_divisor_iff_of_analyticAt
    (analyticAt_completedRiemannZeta h₀ h₁) (mem_univ s)
    (meromorphicOrderAt_completedRiemannZeta_ne_top s)

/-- **The Riemann hypothesis** says exactly that every point of positive zero multiplicity of the
completed Riemann zeta function lies on the critical line. -/
theorem riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero :
    RiemannHypothesis ↔ ∀ ρ, zetaZeroMult ρ ≠ 0 → ρ.re = 1 / 2 := by
  simp only [← allOnCriticalLine_completedRiemannZeta_iff, allOnCriticalLine_iff, mem_univ,
    true_imp_iff, zetaZeroMult_ne_zero_iff]

/-- Under the Riemann hypothesis, every point of positive zero multiplicity is fixed by the
reflection `ρ ↦ 1 - conj ρ` in the critical line. -/
theorem one_sub_conj_eq_of_riemannHypothesis (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : zetaZeroMult ρ ≠ 0) : 1 - conj ρ = ρ := by
  have hre := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp hRH ρ hρ
  apply Complex.ext <;> norm_num [hre]

/-! ### Symmetries -/

/-- The functional equation `Λ(1 - s) = Λ(s)` makes the zero multiset invariant under
`ρ ↦ 1 - ρ`. -/
@[simp]
theorem zetaZeroMult_one_sub (ρ : ℂ) : zetaZeroMult (1 - ρ) = zetaZeroMult ρ := by
  have h := riemannZetaData_hasFunctionalEquation.divisor_entireCompletion_one_sub
    riemannZetaData_hasMeromorphicContinuation ρ
  simp only [riemannZetaData_dual, riemannZetaData_entireCompletion] at h
  rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
    zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, h]

/-- The conjugation symmetry `Λ(conj s) = conj Λ(s)` makes the zero multiset invariant under
`ρ ↦ conj ρ`. -/
@[simp]
theorem zetaZeroMult_conj (ρ : ℂ) : zetaZeroMult (conj ρ) = zetaZeroMult ρ := by
  have h := riemannZetaData_hasMeromorphicContinuation.divisor_dual_entireCompletion_conj ρ
  simp only [riemannZetaData_dual, riemannZetaData_entireCompletion] at h
  rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
    zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, h]

/-- The zero multiset is invariant under the reflection `ρ ↦ 1 - conj ρ` in the critical line. -/
theorem zetaZeroMult_one_sub_conj (ρ : ℂ) : zetaZeroMult (1 - conj ρ) = zetaZeroMult ρ := by
  rw [zetaZeroMult_one_sub, zetaZeroMult_conj]

/-- A multiplicity-weighted family over the zeros is summable if and only if its reindexing by the
reflection `ρ ↦ 1 - conj ρ` in the critical line is. -/
theorem summable_zetaZeroMult_smul_one_sub_conj_iff {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {f : ℂ → M} :
    (Summable fun ρ ↦ zetaZeroMult ρ • f (1 - conj ρ)) ↔ Summable fun ρ ↦ zetaZeroMult ρ • f ρ := by
  have h : Function.Involutive fun ρ : ℂ ↦ 1 - conj ρ := fun ρ ↦ by simp
  simpa only [Function.comp_def, Function.Involutive.coe_toPerm, zetaZeroMult_one_sub_conj] using
    (h.toPerm _).summable_iff (f := fun ρ ↦ zetaZeroMult ρ • f ρ)

/-- Reindexing a multiplicity-weighted sum over the zeros by the reflection `ρ ↦ 1 - conj ρ` in
the critical line does not change it. -/
theorem tsum_zetaZeroMult_smul_one_sub_conj {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℂ → M) : ∑' ρ, zetaZeroMult ρ • f (1 - conj ρ) = ∑' ρ, zetaZeroMult ρ • f ρ := by
  have h : Function.Involutive fun ρ : ℂ ↦ 1 - conj ρ := fun ρ ↦ by simp
  simpa only [Function.Involutive.coe_toPerm, zetaZeroMult_one_sub_conj] using
    (h.toPerm _).tsum_eq fun ρ ↦ zetaZeroMult ρ • f ρ

/-! ### Summability -/

/-- The zeros of the completed Riemann zeta function, counted with multiplicity, satisfy
`∑ zetaZeroMult ρ / (1 + ‖ρ‖)² < ∞`. -/
theorem summable_zetaZeroMult_div_one_add_norm_sq :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / (1 + ‖ρ‖) ^ 2 := by
  -- The order-one bound gives `∑ m_ρ ‖ρ⁻¹‖² < ∞` over the divisor support of the entire
  -- completion; extend it by zero to `ℂ` and compare termwise.
  have hsub := orderLE_zetaEntireCompletion.summable_divisor_toNat_mul_norm_inv_sq
    differentiable_zetaEntireCompletion one_lt_two
  have hall : Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * ‖ρ⁻¹‖ ^ 2 := by
    refine (Function.Injective.summable_iff
      (g := fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦ (ρ : ℂ))
      Subtype.val_injective fun ρ hρ ↦ ?_).1 ?_
    · have : MeromorphicOn.divisor zetaEntireCompletion univ ρ = 0 := by
        simpa using fun h ↦ hρ ⟨⟨ρ, h⟩, rfl⟩
      simp [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, this]
    · simpa only [Function.comp_def, zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion] using hsub
  refine hall.of_nonneg_of_le (fun ρ ↦ by positivity) fun ρ ↦ ?_
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  rw [norm_inv, inv_pow, ← div_eq_mul_inv]
  have : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  gcongr
  linarith

/-- The zeros of the completed Riemann zeta function, counted with multiplicity, satisfy
`∑ zetaZeroMult ρ ‖ρ‖⁻ᵖ < ∞` for every real `p > 1`: their exponent of convergence is at most
`1`. -/
theorem summable_zetaZeroMult_mul_norm_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * ‖ρ‖⁻¹ ^ p := by
  have h := orderLE_zetaEntireCompletion.summable_analyticOrderNatAt_mul_norm_inv_rpow
    differentiable_zetaEntireCompletion hp
  simp only [← zetaZeroMult_eq_analyticOrderNatAt] at h
  -- The only point outside `{ρ // ρ ≠ 0}` is the pole `0`, of multiplicity `0`.
  refine (Function.Injective.summable_iff Subtype.val_injective fun ρ hρ ↦ ?_).1 h
  obtain rfl : ρ = 0 := by_contra fun h0 ↦ hρ ⟨⟨ρ, h0⟩, rfl⟩
  simp

/-- The zeros of the completed Riemann zeta function, counted with multiplicity, satisfy
`∑ zetaZeroMult ρ (1 + |Re ρ|) / (1 + ‖ρ‖)² < ∞`. -/
theorem summable_zetaZeroMult_mul_one_add_abs_re_div_one_add_norm_sq :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * (1 + |ρ.re|) / (1 + ‖ρ‖) ^ 2 := by
  -- On the support `|Re ρ| < 1`, so each term is at most twice the term of
  -- `summable_zetaZeroMult_div_one_add_norm_sq`.
  refine (summable_zetaZeroMult_div_one_add_norm_sq.mul_left 2).of_nonneg_of_le
    (fun ρ ↦ by positivity) fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with h | h
  · simp [h]
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero h
  rw [mul_div_assoc', mul_comm (2 : ℝ)]
  gcongr
  rw [abs_of_pos h0]
  linarith

/-- The zeros of `completedRiemannZeta`, counted with multiplicity, have summable weights
`1 / (1 + (Im ρ) ^ 2)`. -/
theorem riemannZeta_zeros_summable_ordinate :
    Summable fun ρ : ℂ ↦
      ((MeromorphicOn.divisor completedRiemannZeta Set.univ ρ).toNat : ℝ) / (1 + ρ.im ^ 2) := by
  simp only [← zetaZeroMult_def]
  refine (summable_zetaZeroMult_div_one_add_norm_sq.mul_left 4).of_nonneg_of_le
    (fun ρ ↦ by positivity) fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hρ | hρ
  · simp [hρ]
  obtain ⟨hre₀, hre₁⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ
  have hre : ρ.re ^ 2 ≤ 1 := pow_le_one₀ hre₀.le hre₁.le
  have hden : (1 + ‖ρ‖) ^ 2 ≤ 4 * (1 + ρ.im ^ 2) := by
    nlinarith only [Complex.sq_norm_sub_sq_im ρ, hre, sq_nonneg (‖ρ‖ - 1), sq_nonneg ρ.im]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (zetaZeroMult ρ : ℝ) * (1 + ‖ρ‖) ^ 2 ≤
        (zetaZeroMult ρ : ℝ) * (4 * (1 + ρ.im ^ 2)) := by gcongr
    _ = _ := by ring

/-- A family `F` with `(1 + |Im s|)² ‖F s‖ ≤ C` at the zeros of `completedRiemannZeta` is summable
over them, counted with multiplicity. The zeros lie in the open critical strip
(`re_mem_Ioo_of_zetaZeroMult_ne_zero`), so a bound on that strip suffices. -/
theorem summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le {E : Type*}
    [SeminormedAddCommGroup E] [CompleteSpace E] {F : ℂ → E} {C : ℝ}
    (hF : ∀ s : ℂ, zetaZeroMult s ≠ 0 → (1 + |s.im|) ^ 2 * ‖F s‖ ≤ C) :
    Summable fun ρ ↦ zetaZeroMult ρ • F ρ := by
  have hs : Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / (1 + ρ.im ^ 2) := by
    simpa only [← zetaZeroMult_def] using riemannZeta_zeros_summable_ordinate
  refine (hs.mul_left C).of_norm_bounded fun ρ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hρ | hρ
  · simp [hρ]
  have hCρ := hF ρ hρ
  have hA : 1 + ρ.im ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by nlinarith [abs_nonneg ρ.im, sq_abs ρ.im]
  refine norm_nsmul_le.trans ?_
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc (zetaZeroMult ρ : ℝ) * ‖F ρ‖ * (1 + ρ.im ^ 2) =
        zetaZeroMult ρ * ((1 + ρ.im ^ 2) * ‖F ρ‖) := by ring
    _ ≤ zetaZeroMult ρ * ((1 + |ρ.im|) ^ 2 * ‖F ρ‖) := by gcongr
    _ ≤ zetaZeroMult ρ * C := by gcongr
    _ = C * zetaZeroMult ρ := by ring

end TauCeti.LFunctions

open TauCeti.LFunctions in
/-- A bounded set contains only finitely many points of positive zero multiplicity. -/
theorem Bornology.IsBounded.finite_inter_support_zetaZeroMult {S : Set ℂ}
    (hS : Bornology.IsBounded S) : (S ∩ Function.support zetaZeroMult).Finite := by
  refine (MeromorphicOn.divisor_finite_inter_support (f := completedRiemannZeta) hS
    (subset_univ _)).subset ?_
  rintro ρ ⟨hρS, hρ⟩
  exact ⟨hρS, (zetaZeroMult_ne_zero_iff.1 hρ).ne'⟩

namespace TauCeti.LFunctions

/-- The nontrivial zeros in the closed ordinate window `[-T, T]`, without repetitions.
Use `zetaZeroMult` to weight sums over this set. -/
noncomputable def zetaZerosWithinHeight (T : ℝ) : Finset ℂ :=
  have h : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  h.isBounded.finite_inter_support_zetaZeroMult.toFinset

/-- Membership in the closed ordinate window is tested by the multiplicity and absolute height. -/
@[simp] theorem mem_zetaZerosWithinHeight {T : ℝ} {s : ℂ} :
    s ∈ zetaZerosWithinHeight T ↔ zetaZeroMult s ≠ 0 ∧ |s.im| ≤ T := by
  simp only [zetaZerosWithinHeight, Set.Finite.mem_toFinset, mem_inter_iff, mem_reProdIm,
    mem_Icc, Function.mem_support, ← abs_le]
  exact ⟨fun ⟨⟨_, h⟩, hz⟩ ↦ ⟨hz, h⟩,
    fun ⟨hz, h⟩ ↦ ⟨⟨⟨(re_mem_Ioo_of_zetaZeroMult_ne_zero hz).1.le,
      (re_mem_Ioo_of_zetaZeroMult_ne_zero hz).2.le⟩, h⟩, hz⟩⟩

/-- The inverse squares of the ordinates are summable over all nontrivial zeta zeros,
counted with multiplicity. -/
theorem summable_zetaZeroMult_div_im_sq :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 := by
  have hs := riemannZeta_zeros_summable_ordinate
  simp only [← zetaZeroMult_def] at hs
  refine (hs.mul_left 2).of_norm_bounded_eventually ?_
  -- Outside a finite window, the regularized weight loses at most a factor of two.
  filter_upwards [(zetaZerosWithinHeight 1).finite_toSet.eventually_cofinite_notMem] with ρ hρ
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hm : zetaZeroMult ρ = 0
  · simp [hm]
  have h : 1 < |ρ.im| := lt_of_not_ge fun h ↦ hρ (mem_zetaZerosWithinHeight.mpr ⟨hm, h⟩)
  have hsquare : 1 < ρ.im ^ 2 := (one_lt_sq_iff_one_lt_abs _).mpr h
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity), mul_assoc,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A multiplicity-weighted sum over the closed zero window is the finite-support sum over the
corresponding rectangle in the critical strip. -/
theorem sum_zetaZerosWithinHeight_eq_finsum {A : Type*} [AddCommMonoid A] (T : ℝ) (f : ℂ → A) :
    ∑ z ∈ zetaZerosWithinHeight T, zetaZeroMult z • f z =
      ∑ᶠ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-T) T, zetaZeroMult z • f z := by
  symm
  refine finsum_mem_eq_sum_of_subset _ ?_ ?_
  · intro z hz
    refine mem_zetaZerosWithinHeight.mpr ⟨?_, abs_le.mpr hz.1.2⟩
    exact fun h ↦ hz.2 (by simp [h])
  · intro z hz
    obtain ⟨hm, hT⟩ := mem_zetaZerosWithinHeight.mp hz
    exact ⟨⟨(re_mem_Ioo_of_zetaZeroMult_ne_zero hm).1.le,
      (re_mem_Ioo_of_zetaZeroMult_ne_zero hm).2.le⟩, abs_le.mp hT⟩

/-- A family decaying like `‖ρ‖⁻ᵖ` at infinity, for some real `p > 1`, is summable over the zeros
of the completed Riemann zeta function, counted with multiplicity. -/
theorem summable_zetaZeroMult_smul_of_isBigO_rpow {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℂ → E} {p : ℝ} (hp : 1 < p)
    (hf : f =O[Bornology.cobounded ℂ] fun ρ ↦ ‖ρ‖⁻¹ ^ p) :
    Summable fun ρ ↦ zetaZeroMult ρ • f ρ := by
  obtain ⟨C, -, hCf⟩ := hf.exists_pos
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    hCf.bound
  refine ((summable_zetaZeroMult_mul_norm_inv_rpow hp).mul_left C).of_norm_bounded_eventually ?_
  -- Off the finitely many zeros in the closed ball of radius `R`, compare termwise.
  filter_upwards [(Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R))
    |>.finite_inter_support_zetaZeroMult.eventually_cofinite_notMem] with ρ hρ
  by_cases hm : zetaZeroMult ρ = 0
  · simp [hm]
  have hb := hR (x := ρ) fun h ↦ hρ ⟨h, hm⟩
  rw [Real.norm_of_nonneg (by positivity)] at hb
  calc ‖zetaZeroMult ρ • f ρ‖ ≤ zetaZeroMult ρ * (C * ‖ρ‖⁻¹ ^ p) :=
        norm_nsmul_le.trans (by gcongr)
    _ = C * (zetaZeroMult ρ * ‖ρ‖⁻¹ ^ p) := by ring

/-- A family decaying like `‖ρ‖⁻²` at infinity is summable over the zeros of the completed
Riemann zeta function, counted with multiplicity. -/
theorem summable_zetaZeroMult_smul_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℂ → E} (hf : f =O[Bornology.cobounded ℂ] fun ρ ↦ ρ⁻¹ ^ 2) :
    Summable fun ρ ↦ zetaZeroMult ρ • f ρ :=
  summable_zetaZeroMult_smul_of_isBigO_rpow one_lt_two <| hf.trans <|
    Asymptotics.isBigO_of_le _ fun ρ ↦ by simp

section DiscLimit

open Filter Topology

/-- Let `S` be a set mapped into itself by complex conjugation, and let `f` commute with
conjugation. Then the multiplicity-weighted sum of `f` over the zeros in `S` is real: it is its
own conjugate. -/
theorem conj_finsum_mem_zetaZeroMult_mul {S : Set ℂ} (hS : ∀ z ∈ S, conj z ∈ S) {f : ℂ → ℂ}
    (hf : ∀ z, f (conj z) = conj (f z)) :
    conj (∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ) = ∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ := by
  have hbij : BijOn conj S S :=
    ⟨fun z hz ↦ hS z hz, star_injective.injOn,
      fun z hz ↦ ⟨conj z, hS z hz, conj_conj z⟩⟩
  calc
    conj (∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ) =
        ∑ᶠ ρ ∈ S, (zetaZeroMult (conj ρ) : ℂ) * f (conj ρ) := by
      -- Conjugation is an additive equivalence, so it commutes with `finsum` without any
      -- finiteness assumption.
      have hstar (x : ℂ) : conj x = starAddEquiv x := by
        rw [starRingEnd_apply, starAddEquiv_apply]
      simp_rw [hstar, AddEquivClass.map_finsum, ← hstar, map_mul, map_natCast, hf,
        zetaZeroMult_conj]
    _ = _ := finsum_mem_eq_of_bijOn conj hbij fun _ _ ↦ rfl

/-- A family vanishing off the zeros of the completed Riemann zeta function has finite support in
each disc `‖ρ‖ ≤ T`. -/
theorem finite_setOf_norm_le_inter_support_of_zetaZeroMult {M : Type*} [Zero M] {f : ℂ → M}
    (hf : ∀ ρ, zetaZeroMult ρ = 0 → f ρ = 0) (T : ℝ) :
    ({z : ℂ | ‖z‖ ≤ T} ∩ Function.support f).Finite :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := T)).finite_inter_support_zetaZeroMult.subset
    fun ρ ⟨hρT, hρ⟩ ↦ ⟨by simpa using hρT, fun hm ↦ hρ (hf ρ hm)⟩

/-- Let `f` vanish off the zeros of the completed Riemann zeta function. If `f` has sum `a`, then
its sums over the zeros with `‖ρ‖ ≤ T` tend to `a` as `T → ∞`. -/
theorem tendsto_finsum_norm_le_of_hasSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℂ → M} {a : M} (hf : HasSum f a) (hf₀ : ∀ ρ, zetaZeroMult ρ = 0 → f ρ = 0) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, f ρ) atTop (𝓝 a) :=
  hf.tendsto_finsum_mem (fun _ _ hTT' _ hz ↦ le_trans hz hTT')
    (finite_setOf_norm_le_inter_support_of_zetaZeroMult hf₀)
    fun ρ _ ↦ mem_iUnion.2 ⟨‖ρ‖, le_refl ‖ρ‖⟩

/-- If the multiplicity-weighted family `ρ ↦ m_ρ • f ρ` has sum `a`, then its sums over the zeros
of height at most `T` tend to `a` as `T → ∞`. -/
theorem tendsto_sum_zetaZerosWithinHeight_of_hasSum {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {f : ℂ → M} {a : M} (hf : HasSum (fun ρ ↦ zetaZeroMult ρ • f ρ) a) :
    Tendsto (fun T : ℝ ↦ ∑ z ∈ zetaZerosWithinHeight T, zetaZeroMult z • f z) atTop (𝓝 a) := by
  simp_rw [sum_zetaZerosWithinHeight_eq_finsum]
  refine hf.tendsto_finsum_mem (fun T T' hTT' z hz ↦ ⟨hz.1, Icc_subset_Icc (neg_le_neg hTT') hTT'
    hz.2⟩) (fun T ↦ ?_) fun ρ hρ ↦ ?_
  · refine (isCompact_Icc.reProdIm isCompact_Icc).isBounded.finite_inter_support_zetaZeroMult.subset
      fun z ⟨hz, hm⟩ ↦ ⟨hz, fun h ↦ hm (by simp [h])⟩
  · have hm : zetaZeroMult ρ ≠ 0 := fun h ↦ hρ (by simp [h])
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    exact mem_iUnion.2 ⟨|ρ.im|, ⟨h0.le, h1.le⟩, abs_le.1 le_rfl⟩

/-- Let `h` commute with complex conjugation, and let the multiplicity-weighted real parts of `h`
be summable over the zeros. Then the multiplicity-weighted sums of `h` over the zeros with
`‖ρ‖ ≤ T` tend to the sum of those real parts as `T → ∞`. -/
theorem tendsto_finsum_norm_le_zetaZeroMult_mul {h : ℂ → ℂ} (hh : ∀ z, h (conj z) = conj (h z))
    (hs : Summable fun ρ ↦ (zetaZeroMult ρ : ℝ) * (h ρ).re) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * h ρ) atTop
      (𝓝 (∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (h ρ).re : ℝ)) := by
  refine (tendsto_finsum_norm_le_of_hasSum hs.hasSum fun ρ hm ↦ by simp [hm]).ofReal.congr
    fun T ↦ ?_
  -- By conjugation symmetry, each disc sum is the real number given by its real part.
  have hconj := conj_finsum_mem_zetaZeroMult_mul (S := {z : ℂ | ‖z‖ ≤ T})
    (fun z hz ↦ by simpa using hz) hh
  rw [← conj_eq_iff_re.1 hconj, ofReal_inj]
  simpa using (reAddGroupHom.map_finsum_mem' (f := fun ρ ↦ (zetaZeroMult ρ : ℂ) * h ρ)
    (finite_setOf_norm_le_inter_support_of_zetaZeroMult (fun ρ hm ↦ by simp [hm]) T)).symm

end DiscLimit

end TauCeti.LFunctions

