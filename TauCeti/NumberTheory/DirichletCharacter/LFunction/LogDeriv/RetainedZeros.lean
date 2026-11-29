/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.Topology.LocallyFinsupp.Multiset

/-!
# Retained zeros in the Deuring–Heilbronn argument

For the pair of characters `χ, χψ`, count zeros of the pole-cleared L-functions in a closed
local disc. When the pair contains a principal character, remove one copy of the real zero
of `ψ` if it belongs to the disc. The resulting multiset gives the reciprocal power sums
that remain after cancellation. A zero of `χ` survives unless it is the removed simple zero
of `ψ`; in particular another copy of a multiple zero still contributes to repulsion.

This is the local zero bookkeeping in Levent Alpöge's four-logarithmic-derivative argument
in his [formalization of the Riemann hypothesis for Dirichlet L-functions][alpoege]. It uses
`DirichletCharacter.norm_ite_inv_pow_add_finsum_sub_single_restrict_le` for the pole error.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Complex Metric MeromorphicOn Function.locallyFinsuppWithin

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

local notation "𝒟(" χ ", " z ")" => divisor (entireLFunction χ) (closedBall z 3)

open Classical in
/-- The divisor of the pair `χ, χψ` in the closed disc of radius three, less a single copy
of `β` if the pair has a principal factor and `β` lies in the disc. -/
private noncomputable def retainedZeroDivisor (χ ψ : DirichletCharacter ℂ N) (z β : ℂ) :
    Function.locallyFinsuppWithin (closedBall z 3) ℤ :=
  𝒟(χ, z) + 𝒟(χ * ψ, z) - if χ = 1 ∨ χ = ψ then
    (single β (1 : ℤ)).restrict (Set.subset_univ (closedBall z 3)) else 0

/-- The local zeros of `χ` and `χψ` with multiplicity, deleting at most one copy of `β` to
pair with the pole. For nonprincipal quadratic `ψ`, the deletion is made exactly when `β`
is in the disc and one of the two characters is principal. -/
noncomputable def retainedZeroMultiset (χ ψ : DirichletCharacter ℂ N) (z β : ℂ) : Multiset ℂ :=
  (retainedZeroDivisor χ ψ z β).positiveMultiset (isCompact_closedBall z 3)

open Classical in
/-- The multiplicity in the retained multiset is the combined local order less the one copy
used for cancellation, truncated at zero. -/
@[simp] theorem count_retainedZeroMultiset (χ ψ : DirichletCharacter ℂ N) (z β w : ℂ) :
    (χ.retainedZeroMultiset ψ z β).count w =
      (𝒟(χ, z) w + 𝒟(χ * ψ, z) w -
        if (χ = 1 ∨ χ = ψ) ∧ w ∈ closedBall z 3 ∧ w = β then 1 else 0).toNat := by
  classical
  rw [retainedZeroMultiset, count_positiveMultiset]
  simp only [retainedZeroDivisor, coe_sub, coe_add, Pi.sub_apply, Pi.add_apply]
  by_cases hχ : χ = 1 ∨ χ = ψ <;> by_cases hw : w ∈ closedBall z 3 <;>
    simp [hχ, hw, restrict_apply, single_apply]

private theorem retainedZeroDivisor_nonneg (χ ψ : DirichletCharacter ℂ N)
    (hquad : ψ.IsQuadratic) {z β : ℂ} (hβ : ψ.entireLFunction β = 0) :
    0 ≤ retainedZeroDivisor χ ψ z β := by
  classical
  have hχ₀ : 0 ≤ 𝒟(χ, z) := AnalyticOnNhd.divisor_nonneg
    (fun w _ ↦ χ.analyticAt_entireLFunction w)
  have hχψ₀ : 0 ≤ 𝒟(χ * ψ, z) := AnalyticOnNhd.divisor_nonneg
    (fun w _ ↦ (χ * ψ).analyticAt_entireLFunction w)
  have hsingle := AnalyticOnNhd.single_restrict_le_divisor (U := closedBall z 3)
    (fun w _ ↦ ψ.analyticAt_entireLFunction w) hβ (ψ.analyticOrderAt_entireLFunction_ne_top β)
  rw [retainedZeroDivisor, sub_nonneg]
  split_ifs with h
  · rcases h with h | h
    · subst χ
      rw [one_mul] at hχψ₀ ⊢
      exact hsingle.trans (le_add_of_nonneg_left hχ₀)
    · subst χ
      rw [← pow_two, hquad.sq_eq_one]
      exact hsingle.trans (le_add_of_nonneg_right
        (by simpa [← pow_two, hquad.sq_eq_one] using hχψ₀))
  · exact add_nonneg hχ₀ hχψ₀

/-- The number of retained copies is at most the sum of the two local zero counts. -/
theorem card_retainedZeroMultiset_le (χ ψ : DirichletCharacter ℂ N) (z β : ℂ) :
    ((χ.retainedZeroMultiset ψ z β).card : ℤ) ≤
      (∑ᶠ w, 𝒟(χ, z) w) + ∑ᶠ w, 𝒟(χ * ψ, z) w := by
  classical
  let hU := isCompact_closedBall z 3
  let D := retainedZeroDivisor χ ψ z β
  let A := 𝒟(χ, z) + 𝒟(χ * ψ, z)
  have hA : 0 ≤ A := add_nonneg
    (AnalyticOnNhd.divisor_nonneg (fun w _ ↦ χ.analyticAt_entireLFunction w))
    (AnalyticOnNhd.divisor_nonneg (fun w _ ↦ (χ * ψ).analyticAt_entireLFunction w))
  have hDA : D ≤ A := by
    dsimp only [D, A]
    rw [retainedZeroDivisor, sub_le_self_iff]
    split_ifs
    · simpa only [restrict_zero] using
        (restrict_mono (Set.subset_univ (closedBall z 3))
          (single_nonneg.mpr (zero_le_one : (0 : ℤ) ≤ 1) : 0 ≤ single β (1 : ℤ)))
    · exact le_rfl
  have hcard : ((χ.retainedZeroMultiset ψ z β).card : ℤ) = ∑ᶠ w, ((D w).toNat : ℤ) := by
    simpa only [retainedZeroMultiset, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one] using D.sum_map_positiveMultiset hU (fun _ ↦ (1 : ℤ))
  rw [hcard, ← finsum_add_distrib ((𝒟(χ, z)).finiteSupport hU) ((𝒟(χ * ψ, z)).finiteSupport hU)]
  refine finsum_le_finsum ((D.finiteSupport hU).subset ?_) (A.finiteSupport hU) ?_
  · intro w hw
    rw [Function.mem_support] at hw ⊢
    exact fun h ↦ hw (by simp [h])
  · intro w
    by_cases h : 0 ≤ D w
    · exact (Int.toNat_of_nonneg h).trans_le (hDA w)
    · simpa only [Int.toNat_of_nonpos (le_of_not_ge h), Int.natCast_zero,
        coe_zero, Pi.zero_apply, A, coe_add, Pi.add_apply] using hA w

/-- A zero of the first character in the disc remains unless it is the distinguished zero
of the distinguished character with multiplicity one. -/
theorem mem_retainedZeroMultiset (χ ψ : DirichletCharacter ℂ N) {z β ρ : ℂ}
    (hβ : ψ.entireLFunction β = 0) (hρz : ρ ∈ closedBall z 3)
    (hρ : 0 < analyticOrderNatAt χ.entireLFunction ρ)
    (hother : χ ≠ ψ ∨ ρ ≠ β ∨ 1 < analyticOrderNatAt χ.entireLFunction ρ) :
    ρ ∈ χ.retainedZeroMultiset ψ z β := by
  classical
  rw [← Multiset.count_pos, count_retainedZeroMultiset]
  have hχan : AnalyticOnNhd ℂ χ.entireLFunction (closedBall z 3) :=
    fun w _ ↦ χ.analyticAt_entireLFunction w
  rw [hχan.meromorphicOn.divisor_eq_analyticOrderNatAt (χ.analyticAt_entireLFunction ρ) hρz]
  have h₂ : 0 ≤ 𝒟(χ * ψ, z) ρ :=
    (AnalyticOnNhd.divisor_nonneg (fun w _ ↦ (χ * ψ).analyticAt_entireLFunction w)) ρ
  split_ifs with he
  · rcases he with ⟨hχ | hχ, _, rfl⟩
    · subst χ
      rw [one_mul]
      have hψρ : 1 ≤ 𝒟(ψ, z) ρ := by
        have hs := AnalyticOnNhd.single_restrict_le_divisor (U := closedBall z 3)
          (fun w _ ↦ ψ.analyticAt_entireLFunction w) hβ
          (ψ.analyticOrderAt_entireLFunction_ne_top ρ) ρ
        simpa [restrict_apply, single_apply, hρz] using hs
      omega
    · subst χ
      simp at hother
      omega
  · omega

/-- At `z = 2 + i Im ρ`, a zero `ρ` of real part at least `-1` that was not removed gives the
reciprocal `1 / (2 - Re ρ)` in the power-sum multiset. -/
theorem inv_two_sub_re_mem_map_retainedZeroMultiset (χ ψ : DirichletCharacter ℂ N) {β ρ : ℂ}
    (hβ : ψ.entireLFunction β = 0) (hre : -1 ≤ ρ.re)
    (hρ : 0 < analyticOrderNatAt χ.entireLFunction ρ)
    (hother : χ ≠ ψ ∨ ρ ≠ β ∨ 1 < analyticOrderNatAt χ.entireLFunction ρ) :
    (((2 - ρ.re)⁻¹ : ℝ) : ℂ) ∈
      (χ.retainedZeroMultiset ψ (2 + ρ.im * I) β).map (fun w ↦ (2 + ρ.im * I - w)⁻¹) := by
  have hlt : ρ.re < 1 := lt_of_not_ge fun h ↦ χ.entireLFunction_ne_zero_of_one_le_re h
    (apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ.ne')
  have hdiff : 2 + (ρ.im : ℂ) * I - ρ = ((2 - ρ.re : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_ofNat]
    linear_combination ρ.re_add_im
  have hdisc : ρ ∈ closedBall (2 + (ρ.im : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_comm, dist_eq_norm, hdiff, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 2 - ρ.re)]
    linarith
  have hm := Multiset.mem_map_of_mem (fun w : ℂ ↦ (2 + (ρ.im : ℂ) * I - w)⁻¹)
    (χ.mem_retainedZeroMultiset ψ hβ hdisc hρ hother)
  simpa only [hdiff, ofReal_inv] using hm

open Classical in
/-- The retained reciprocal power sum replaces the sum over both zero divisors and both
principal-pole terms. The resulting error is bounded by the real-zero gap and the contribution
of a far-away pole. -/
theorem norm_poles_sub_zeroSums_add_sum_retainedZeroMultiset_le
    (χ ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hquad : ψ.IsQuadratic)
    {z : ℂ} (hz : 2 ≤ z.re) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hzero : ψ.entireLFunction β = 0) (j : ℕ) :
    ‖(if χ = 1 then ((z - 1) ^ j)⁻¹ else 0) +
      (if χ * ψ = 1 then ((z - 1) ^ j)⁻¹ else 0) -
      (∑ᶠ w, (𝒟(χ, z) w : ℂ) / (z - w) ^ j) -
      (∑ᶠ w, (𝒟(χ * ψ, z) w : ℂ) / (z - w) ^ j) +
      ((χ.retainedZeroMultiset ψ z β).map (fun w ↦ (z - w)⁻¹ ^ j)).sum‖ ≤
      (j : ℝ) * (1 - β) + (2⁻¹ : ℝ) ^ j := by
  classical
  let D := retainedZeroDivisor χ ψ z β
  have hD : 0 ≤ D := χ.retainedZeroDivisor_nonneg ψ hquad hzero
  have hsum : ((χ.retainedZeroMultiset ψ z β).map (fun w ↦ (z - w)⁻¹ ^ j)).sum =
      ∑ᶠ w, (D w : ℂ) / (z - w) ^ j := by
    rw [retainedZeroMultiset, sum_map_positiveMultiset]
    refine congrArg _root_.finsum (funext fun w ↦ ?_)
    rw [nsmul_eq_mul, div_eq_mul_inv, inv_pow, ← Int.cast_natCast, Int.toNat_of_nonneg (hD w)]
  have hfin (E : Function.locallyFinsuppWithin (closedBall z 3) ℤ) :
      (fun w ↦ (E w : ℂ) / (z - w) ^ j).HasFiniteSupport :=
    (E.finiteSupport (isCompact_closedBall z 3)).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact fun h ↦ hw (by simp [h])
  rw [hsum, sub_sub, ← finsum_add_distrib (hfin 𝒟(χ, z)) (hfin 𝒟(χ * ψ, z))]
  simp_rw [← add_div, ← Int.cast_add, ← Pi.add_apply, ← coe_add]
  refine (χ.norm_ite_inv_pow_add_finsum_sub_single_restrict_le ψ hψ hquad hz hβ j
    (𝒟(χ, z) + 𝒟(χ * ψ, z))).trans ?_
  have hgap : 0 ≤ (j : ℝ) * (1 - β) := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hβ.2)
  have hsmall : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
  split_ifs
  · exact le_add_of_nonneg_right hsmall
  · exact le_add_of_nonneg_left hgap
  · exact add_nonneg hgap hsmall

end DirichletCharacter
