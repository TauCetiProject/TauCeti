/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Algebra.Order.Field

/-!
# The derivative of a crossing point

Let `F` have a positive derivative `d` at `q`, and let `G` be continuous at `q`. For small `t`,
let `Q t` be a point where the perturbed function `F + t G` crosses the level `F q` from below:
`F + t G` is at least `F q` at `Q t` and below `F q` at every point left of `Q t`. If `Q t → q`,
then `Q` has derivative `-G q / d` at `0`. No continuity or monotonicity of `F` away from `q` is
needed, so this applies to generalized inverses of distribution functions with atoms.

## Main results

* `HasDerivAt.hasDerivAt_crossing`: the derivative `-G q / d` of the crossing point.
-/

public section

open Filter Topology

/-- **The derivative of a crossing point.** Let `F` have a positive derivative `d` at `q`, let `G`
be continuous at `q`, and let `Q t → q` as `t → 0`. Suppose that for `t` near `0` the function
`F + t G` is at least `F q` at `Q t` and below `F q` at every point left of `Q t`. Then `Q` has
derivative `-G q / d` at `0`. -/
theorem HasDerivAt.hasDerivAt_crossing {F G Q : ℝ → ℝ} {q d : ℝ} (hF : HasDerivAt F d q)
    (hd : 0 < d) (hG : ContinuousAt G q) (hQ : Tendsto Q (𝓝 0) (𝓝 q))
    (hle : ∀ᶠ t in 𝓝 0, F q ≤ F (Q t) + t * G (Q t))
    (hlt : ∀ᶠ t in 𝓝 0, ∀ y < Q t, F y + t * G y < F q) :
    HasDerivAt Q (-G q / d) 0 := by
  set m := dslope F q
  have hQ0 : Q 0 = q := tendsto_nhds_unique (tendsto_pure_nhds Q 0) (hQ.mono_left (pure_le_nhds 0))
  have hm {u : ℝ → ℝ} (hu : Tendsto u (𝓝 0) (𝓝 q)) : Tendsto (fun t ↦ m (u t)) (𝓝 0) (𝓝 d) := by
    have h := (continuousAt_dslope_same.2 hF.differentiableAt).tendsto.comp hu
    rwa [dslope_same, hF.deriv] at h
  have hlim {u : ℝ → ℝ} (hu : Tendsto u (𝓝 0) (𝓝 q)) :
      Tendsto (fun t ↦ -G (u t) / m (u t)) (𝓝 0) (𝓝 (-G q / d)) :=
    (hG.tendsto.comp hu).neg.div (hm hu) hd.ne'
  have hy : Tendsto (fun t ↦ Q t - t ^ 2) (𝓝 0) (𝓝 q) := by
    simpa using hQ.sub ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp))
  have hb : Tendsto (fun t ↦ t + -G (Q t - t ^ 2) / m (Q t - t ^ 2)) (𝓝 0) (𝓝 (-G q / d)) := by
    simpa using tendsto_id.add (hlim hy)
  -- The slope at `t` lies between `-G (Q t) / m (Q t)` and `t - G (y) / m (y)`, `y = Q t - t²`.
  have hkey : ∀ᶠ t in 𝓝[≠] 0,
      min (-G (Q t) / m (Q t)) (t + -G (Q t - t ^ 2) / m (Q t - t ^ 2)) ≤ t⁻¹ • (Q (0 + t) - Q 0) ∧
      t⁻¹ • (Q (0 + t) - Q 0) ≤
        max (-G (Q t) / m (Q t)) (t + -G (Q t - t ^ 2) / m (Q t - t ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hle.and hlt).and
      (((hm hQ).eventually (lt_mem_nhds hd)).and ((hm hy).eventually (lt_mem_nhds hd))))]
      with t (ht : t ≠ 0) ⟨⟨hA, hB⟩, hm1, hm2⟩
    have hd1 := sub_smul_dslope F q (Q t)
    have hd2 := sub_smul_dslope F q (Q t - t ^ 2)
    have hB2 := hB _ (sub_lt_self _ (sq_pos_of_ne_zero ht))
    rw [smul_eq_mul] at hd1 hd2
    rw [zero_add, hQ0, smul_eq_mul, inv_mul_eq_div]
    set a := -G (Q t) / m (Q t)
    set b := -G (Q t - t ^ 2) / m (Q t - t ^ 2)
    have h1 : a * t * m (Q t) = -(t * G (Q t)) := by
      simp only [a]
      field_simp
    have h2 : b * t * m (Q t - t ^ 2) = -(t * G (Q t - t ^ 2)) := by
      simp only [b]
      field_simp
    have hA' : a * t ≤ Q t - q := le_of_mul_le_mul_right (by linarith) hm1
    have hB' : Q t - t ^ 2 - q ≤ b * t := le_of_mul_le_mul_right (by linarith) hm2
    have hB'' : Q t - q ≤ (t + b) * t := by linarith
    rcases ht.lt_or_gt with htn | htp
    · exact ⟨min_le_of_right_le ((le_div_iff_of_neg htn).2 hB''),
        le_max_of_le_left ((div_le_iff_of_neg htn).2 hA')⟩
    · exact ⟨min_le_of_left_le ((le_div_iff₀ htp).2 hA'),
        le_max_of_le_right ((div_le_iff₀ htp).2 hB'')⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((min_self (-G q / d) ▸ (hlim hQ).min hb).mono_left nhdsWithin_le_nhds)
    ((max_self (-G q / d) ▸ (hlim hQ).max hb).mono_left nhdsWithin_le_nhds)
    (hkey.mono fun _ h ↦ h.1) (hkey.mono fun _ h ↦ h.2)
