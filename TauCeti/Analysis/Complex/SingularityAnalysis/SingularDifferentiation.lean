/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Singular differentiation

If `g` is holomorphic on a Δ-domain `Δ(φ, R)` with `R > 1` and `g(z) = O(|1 - z|^A)` as `z → 1`
in it, then `g'(z) = O(|1 - z|^(A - 1))` as `z → 1` in every narrower Δ-domain `Δ(φ', R)`,
`φ < φ'` (Flajolet–Sedgewick, Theorem VI.8). The exponent `A` is any real number.

The proof is Cauchy's estimate on the circle of radius `κ |1 - z|` about `z`: near `1` these
discs lie in `Δ(φ, R)` (`TauCeti.exists_pos_closedBall_subset_deltaDomain`), and on them
`|1 - w|` lies between `|1 - z| / 2` and `2 |1 - z|`, so `|1 - w|^A ≤ 2^|A| |1 - z|^A`.

## Main results

* `TauCeti.deriv_isBigO_of_isBigO`: singular differentiation, for functions with values in a
  complex normed space.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.8, p. 419, proof pp. 419–420.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Singular differentiation** (Flajolet–Sedgewick, Theorem VI.8). Let `φ < φ'` and `1 < R`. If
`g` is holomorphic on `Δ(φ, R)` and `g(z) = O(|1 - z|^A)` as `z → 1` in `Δ(φ, R)`, then
`g'(z) = O(|1 - z|^(A - 1))` as `z → 1` in `Δ(φ', R)`. -/
theorem deriv_isBigO_of_isBigO {φ φ' R A : ℝ} (hφφ' : φ < φ') (hR : 1 < R) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) :
    deriv g =O[𝓝[deltaDomain φ' R] 1] fun z ↦ ‖1 - z‖ ^ (A - 1) := by
  obtain ⟨κ, hκ, hκ2, δ, hδ, hball⟩ := exists_pos_closedBall_subset_deltaDomain hφφ' hR
  obtain ⟨C, hC, hOC⟩ := hO.exists_pos
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhdsWithin_iff.1 hOC.bound
  refine IsBigO.of_bound (2 ^ |A| * C / κ) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (lt_min hδ (half_pos hε)))] with z hz hzb
  rw [mem_ball, dist_eq_norm, norm_sub_rev, lt_min_iff] at hzb
  have hz0 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  have hsub := hball z hz hzb.1
  -- On the disc `|1 - w|` is comparable to `|1 - z|`.
  have hcomp (w : ℂ) (hw : w ∈ closedBall z (κ * ‖1 - z‖)) :
      ‖1 - z‖ / 2 ≤ ‖1 - w‖ ∧ ‖1 - w‖ ≤ 2 * ‖1 - z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_le_norm_sub_add_norm_sub 1 w z
    have h2 := norm_sub_le_norm_sub_add_norm_sub 1 z w
    rw [norm_sub_rev z w] at h2
    have h3 := mul_le_mul_of_nonneg_right hκ2 hz0.le
    constructor <;> linarith
  have hd := norm_deriv_le_of_forall_mem_closedBall_norm_le hg (mul_pos hκ hz0) hsub
    (M := C * (2 ^ |A| * ‖1 - z‖ ^ A)) fun w hw => by
      have hc := hcomp w hw
      have hwε : w ∈ ball (1 : ℂ) ε := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        linarith
      calc ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖ := hεC ⟨hwε, hsub hw⟩
        _ = C * ‖1 - w‖ ^ A := by rw [Real.norm_of_nonneg (by positivity)]
        _ ≤ C * (2 ^ |A| * ‖1 - z‖ ^ A) :=
          mul_le_mul_of_nonneg_left (rpow_le_two_rpow_abs_mul hc.1 hc.2) hC.le
  refine hd.trans_eq ?_
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hz0, Real.rpow_one]
  field_simp

end TauCeti
