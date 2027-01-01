/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Barrier.Basic
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Minimizer
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Sum

/-!
# The gap under approximate centering

Let `F` be a `ν`-self-concordant barrier for `U` with `ν ≥ 0`, and let `c` be a continuous linear
functional. Suppose `t > 0`. A minimizer `xt` of `t c + F` over `U` satisfies `c xt - c y ≤ ν / t`
for every `y ∈ U` (`TauCeti.centralPath_gap`). Path-following methods compute `xt` only
approximately, and measure the error by the Newton decrement of `t c + F`. If this decrement is at
most `β < 1` at a point `x ∈ U` where the second derivative of `F` is invertible, then

`c x - c y ≤ (ν + (β + √ν) β / (1 - β)) / t` for every `y ∈ U`.

It is not assumed that `t c + F` has a minimizer on `U`, or that `F` tends to infinity at the
frontier of `U`: the minimizer over the segment from `x` to `y` takes the place of the central
point. No completeness or finite dimension is needed.

The hypothesis `β < 1` cannot be weakened to `β ≤ 1`. For `F = -log` on `(0, ∞)`, where `ν = 1`,
and `c x = x`, `t = 1`, the Newton decrement of `x - log x` at `x` is `|x - 1|`. It is `1` at
`x = 2`, and `c x - c y` is then larger than `1` for `0 < y < 1`, while the right-hand side for
`β = 1` is `1`, because of the division by `0`.

## Main results

* `TauCeti.approxCentering_gap`: the bound on `c x - c y`.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Theorem 5.3.10, (5.3.24), p. 379.
-/

public section

open Set

namespace TauCeti

/-- **The gap under approximate centering** (Nesterov, Theorem 5.3.10, (5.3.24)). Let `F` be a
`ν`-self-concordant barrier for `U` with `ν ≥ 0`, let `c` be a continuous linear functional and
`t > 0`. If the second derivative of `F` at `x ∈ U` is invertible and the Newton decrement of
`t c + F` at `x` is at most `β < 1`, then `c x - c y ≤ (ν + (β + √ν) β / (1 - β)) / t` for every
`y ∈ U`. In finite dimension a positive definite second derivative is invertible, by
`ContinuousLinearMap.isInvertible_of_pos`. -/
theorem approxCentering_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    {U : Set E} {ν t β : ℝ} (h : IsSelfConcordantBarrier F U ν) (hν : 0 ≤ ν) (c : E →L[ℝ] ℝ)
    (ht : 0 < t) {x : E} (hx : x ∈ U) (hH : (fderiv ℝ (fderiv ℝ F) x).IsInvertible) (hβ : β < 1)
    (hlam : newtonDecrement (fun z ↦ t * c z + F z) x ≤ β) :
    ∀ y ∈ U, c x - c y ≤ (ν + (β + √ν) * β / (1 - β)) / t := by
  intro y hy
  have hdF {z : E} (hz : z ∈ U) : DifferentiableAt ℝ F z :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by norm_num)
  -- The function `g = t c + F` is self-concordant and has the same second derivative as `F`.
  have hg : SelfConcordantOn (fun z ↦ t * c z + F z) U := by
    simpa using ((t • c).selfConcordantOn_add_const 0 h.isOpen h.convex).add h.toSelfConcordantOn
  have hd {z : E} (hz : z ∈ U) :
      fderiv ℝ (fun z ↦ t * c z + F z) z = t • c + fderiv ℝ F z :=
    ((t • c).hasFDerivAt.add (hdF hz).hasFDerivAt).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ fun z ↦ t * c z + F z) x = fderiv ℝ (fderiv ℝ F) x := by
    rw [(Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hx) fun z hz ↦ hd hz).fderiv_eq,
      fderiv_const_add]
  have hnorm (v : E) : localNorm (fun z ↦ t * c z + F z) x v = localNorm F x v := by
    simp only [localNorm_def, hd2]
  -- Let `z` minimize `g` over the segment from `x` to `y`.
  have hsub : segment ℝ x y ⊆ U := h.convex.segment_subset hx hy
  obtain ⟨z, hz, hmin⟩ := (isCompact_segment ℝ x y).exists_isMinOn ⟨x, left_mem_segment ℝ x y⟩
    (hg.contDiffOn.continuousOn.mono hsub)
  have hzy := h.sub_le_div_of_isMinOn_segment hν c ht (hsub hz) hy
    (hmin.of_subset ((convex_segment x y).segment_subset hz (right_mem_segment ℝ x y)))
  -- The local distance from `x` to `z` is at most `β / (1 - β)`.
  have hβ0 := (newtonDecrement_nonneg _ x).trans hlam
  have hr : localNorm F x (z - x) ≤ β / (1 - β) := by
    rw [← hnorm]
    exact (hg.localNorm_sub_le_of_isMinOn_segment hx (hsub hz) (hd2 ▸ hH) (hlam.trans_lt hβ)
      (hmin.of_subset ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz))).trans
        (div_le_div₀ hβ0 hlam (sub_pos.2 hβ) (sub_le_sub_left hlam 1))
  -- `t c = Dg(x) - DF(x)`, and both derivatives are bounded by the local norm.
  have h1 := neg_le_of_abs_le <| abs_fderiv_apply_le_newtonDecrement_mul_localNorm
    (hd2 ▸ hH) (hg.fderiv_fderiv_self_nonneg hx) (z - x)
  have h2 := le_of_abs_le (h.abs_fderiv_apply_le_sqrt_mul_localNorm hx (z - x))
  rw [hd hx, hnorm] at h1
  simp only [add_apply, smul_apply, smul_eq_mul, map_sub] at h1 h2
  have h3 : (β + √ν) * localNorm F x (z - x) ≤ (β + √ν) * β / (1 - β) := by
    rw [mul_div_assoc]
    gcongr
  have h4 := mul_le_mul_of_nonneg_right hlam (localNorm_nonneg F x (z - x))
  rw [le_div_iff₀ ht] at hzy ⊢
  linarith

end TauCeti
