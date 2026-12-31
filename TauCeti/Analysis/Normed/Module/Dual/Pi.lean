/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.RingOpNorm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Functionals on sup-normed coordinate spaces

The dual norm of the sup norm on a finite coordinate space `ι → 𝕜` is the `ℓ¹` norm: a continuous
linear functional `f` has operator norm `∑ i, ‖f (Pi.single i 1)‖`, the `ℓ¹` norm of its values on
the standard basis vectors. The upper bound is `LinearMap.norm_pi_apply_le_sum`; the lower bound
evaluates `f` at a vector of sup norm at most `1` whose coordinates rotate each value
`f (Pi.single i 1)` to its norm. This is the finite-dimensional case of the duality between
`ℓ^∞` and `ℓ¹`, and computes, for instance, the dual norm of a row of a matrix acting on
sup-normed vectors.

With the Hahn-Banach theorem this represents a linear functional `f` on a vector space, bounded by
`M` times the maximum of finitely many functionals `p ↦ ‖g p i‖`, as a linear combination of the
functionals `g · i` whose coefficients have `ℓ¹` norm at most `M`.

## Main results

* `StrongDual.norm_eq_sum_norm_apply_single`: on the sup-normed space `ι → 𝕜`, the operator norm
  of a functional is the `ℓ¹` norm of its values on the standard basis vectors.
* `LinearMap.exists_sum_norm_le_forall_eq_sum_mul`: representation of a functional by finitely many
  functionals that dominate it, with an `ℓ¹` bound on the coefficients.
-/

public section

open RCLike

namespace StrongDual

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- On the coordinate space `ι → 𝕜` with its sup norm, the operator norm of a functional is the
`ℓ¹` norm of its values on the standard basis vectors. -/
theorem norm_eq_sum_norm_apply_single (f : StrongDual 𝕜 (ι → 𝕜)) :
    ‖f‖ = ∑ i, ‖f (Pi.single i 1)‖ := by
  refine le_antisymm (f.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (f : (ι → 𝕜) →ₗ[𝕜] 𝕜).norm_pi_apply_le_sum) ?_
  -- Rotate each coordinate so that `f` takes the value `∑ i, ‖f (Pi.single i 1)‖` on a vector of
  -- sup norm at most `1`.
  choose a ha hfa using fun i ↦ exists_norm_eq_mul_self (f (Pi.single i 1))
  have hval : f a = ((∑ i, ‖f (Pi.single i 1)‖ : ℝ) : 𝕜) := by
    rw [f.apply_eq_sum_smul_single, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_eq_mul _ _).trans (hfa i).symm
  have hle : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (ha i).le
  calc ∑ i, ‖f (Pi.single i 1)‖ = ‖f a‖ := by
        rw [hval, norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖f‖ := f.unit_le_opNorm a hle

end StrongDual

namespace LinearMap

variable {𝕜 ι P : Type*} [RCLike 𝕜] [Fintype ι] [AddCommGroup P] [Module 𝕜 P]

/-- **Representation by finitely many functionals with an `ℓ¹` bound.** If a linear functional `f`
is bounded by `M` times the maximum of the finitely many functionals `p ↦ ‖g p i‖`, then
`f = ∑ i, u i * g · i` for some coefficients with `∑ i, ‖u i‖ ≤ M`. -/
theorem exists_sum_norm_le_forall_eq_sum_mul (f : P →ₗ[𝕜] 𝕜) (g : P →ₗ[𝕜] ι → 𝕜) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ p, ‖f p‖ ≤ M * ‖g p‖) :
    ∃ u : ι → 𝕜, ∑ i, ‖u i‖ ≤ M ∧ ∀ p, f p = ∑ i, u i * g p i := by
  classical
  -- `f` factors through the range of `g`; extend the factor by the Hahn-Banach theorem.
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have hgs (y : range g) : g (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  let φ : StrongDual 𝕜 (range g) := (f ∘ₗ s).mkContinuous M fun y ↦ by
    simpa [hgs] using h (s y)
  obtain ⟨G, hG, hGnorm⟩ := exists_extension_norm_eq (range g) φ
  refine ⟨fun i ↦ G (Pi.single i 1), ?_, fun p ↦ ?_⟩
  · rw [← StrongDual.norm_eq_sum_norm_apply_single, hGnorm]
    exact mkContinuous_norm_le _ hM _
  · have hker : f (p - s (g.rangeRestrict p)) = 0 := by
      simpa [hgs] using h (p - s (g.rangeRestrict p))
    calc f p = φ (g.rangeRestrict p) := by simpa [sub_eq_zero, φ] using hker
      _ = G (g p) := (hG _).symm
      _ = ∑ i, G (Pi.single i 1) * g p i := by
        rw [G.apply_eq_sum_smul_single]
        simp [mul_comm]

end LinearMap
