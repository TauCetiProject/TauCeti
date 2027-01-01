/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tortoise coordinates for static black holes

A tortoise coordinate has derivative equal to the reciprocal of the function `D`
in `-D dt² + D⁻¹ dr²`. Factoring the Reissner–Nordström coefficient
by its roots gives two logarithms for distinct horizons. When the roots coalesce,
a pole replaces one of the logarithms.

The formulas use the real logarithm of the absolute value, so the derivative identities
also apply between horizons.
-/

public section

open Real

namespace TauCeti.Manifold

/-- The Schwarzschild tortoise coordinate, including the flat and negative mass cases. -/
theorem hasDerivAt_schwarzschildTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ 2 * M) :
    HasDerivAt (fun x => x + 2 * M * log (x - 2 * M)) (1 - 2 * M / r)⁻¹ r := by
  convert (hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M)) using 1
  rw [one_sub_div hr, inv_div]
  have := sub_ne_zero.mpr h
  field_simp
  ring

/-- The finite central limit of the Schwarzschild tortoise formula.
For negative mass this endpoint is accessible from the exterior. -/
theorem tendsto_schwarzschildTortoise_zero (M : ℝ) :
    Filter.Tendsto (fun x => x + 2 * M * log (x - 2 * M)) (nhds 0)
      (nhds (2 * M * log (2 * M))) := by
  by_cases h : M = 0
  · simp only [h, mul_zero, zero_mul, add_zero]
    exact Filter.tendsto_id
  have hc : ContinuousAt (fun x : ℝ => x + 2 * M * log (x - 2 * M)) 0 :=
    continuousAt_id.add (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).log (by simp [h])))
  simpa using hc.tendsto

/-- The subextremal Reissner–Nordström tortoise coordinate in terms of the two
distinct horizon radii `a` and `b`. -/
theorem hasDerivAt_reissnerNordstromTortoise {a b r : ℝ}
    (hab : a ≠ b) (ha : r ≠ a) (hb : r ≠ b) :
    HasDerivAt (fun x => x + a ^ 2 / (a - b) * log (x - a) -
      b ^ 2 / (a - b) * log (x - b)) (((r - a) * (r - b) / r ^ 2)⁻¹) r := by
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift ha).const_mul
    (a ^ 2 / (a - b)))).sub ((hasDerivAt_log_shift hb).const_mul (b ^ 2 / (a - b))) using 1
  rw [inv_div]
  have := sub_ne_zero.mpr hab
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  field_simp
  ring

/-- The extremal Reissner–Nordström tortoise coordinate at a double horizon. -/
theorem hasDerivAt_extremalReissnerNordstromTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ M) :
    HasDerivAt (fun x => x + 2 * M * log (x - M) - M ^ 2 / (x - M))
      ((1 - M / r) ^ 2)⁻¹ r := by
  have hn := sub_ne_zero.mpr h
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M))).sub
    ((hasDerivAt_const r (M ^ 2)).div ((hasDerivAt_id' r).sub_const M) hn) using 1
  rw [one_sub_div hr, div_pow, inv_div]
  field_simp
  ring

open Filter Set Topology

/-- At a lower horizon, every tortoise coordinate diverges to negative infinity.
Differentiability of the metric coefficient at its zero suffices even for a multiple root. -/
theorem tendsto_tortoise_atBot {D f : ℝ → ℝ} {a : ℝ} (ha : D a = 0)
    (hd : DifferentiableAt ℝ D a) (hp : ∀ᶠ x in 𝓝[>] a, 0 < D x)
    (hf : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (D x)⁻¹ x) :
    Tendsto f (𝓝[>] a) atBot := by
  obtain ⟨C, hc⟩ := exists_gt (max 0 (deriv D a))
  obtain ⟨hc₀, hc'⟩ := max_lt_iff.mp hc
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).eventually (gt_mem_nhds hc')
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hp.and hf).and (hs.filter_mono (nhdsGT_le_nhdsNE a)))
  -- Subtract a logarithm whose derivative is bounded above by the reciprocal of D.
  let g := fun x => f x - C⁻¹ * log (x - a)
  have hg (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt g ((D x)⁻¹ - C⁻¹ * (1 / (x - a))) x :=
    (hb hx).1.2.sub ((hasDerivAt_log_shift hx.1.ne').const_mul _)
  have hm : MonotoneOn g (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    have he : slope D a x < C := (hb h).2
    rw [slope_def_field, ha, sub_zero, div_lt_iff₀ (sub_pos.mpr h.1)] at he
    rw [(hg x h).deriv, sub_nonneg, one_div, ← mul_inv]
    exact inv_anti₀ (hb h).1.1 he.le
  obtain ⟨y, hay, hyb⟩ := exists_between (show a < b from hab)
  have ht : Tendsto (fun x => x - a) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, mem_of_superset self_mem_nhdsWithin
      (fun x hx => sub_pos.mpr hx)⟩
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hi.sub (tendsto_const_nhds (x := a))
  refine tendsto_atBot_mono' _ ?_ (((tendsto_log_nhdsGT_zero.comp ht).const_mul_atBot
    (inv_pos.mpr hc₀)).atBot_add (tendsto_const_nhds (x := g y)))
  filter_upwards [Ioo_mem_nhdsGT hay] with x hx
  exact sub_le_iff_le_add'.mp (hm ⟨hx.1, hx.2.trans hyb⟩ ⟨hay, hyb⟩ hx.2.le)

/-- At an upper horizon the tortoise coordinate diverges to positive infinity.
Reflecting the radial variable exchanges the two endpoint problems. -/
theorem tendsto_tortoise_atTop {D f : ℝ → ℝ} {a : ℝ} (ha : D a = 0)
    (hd : DifferentiableAt ℝ D a) (hp : ∀ᶠ x in 𝓝[<] a, 0 < D x)
    (hf : ∀ᶠ x in 𝓝[<] a, HasDerivAt f (D x)⁻¹ x) :
    Tendsto f (𝓝[<] a) atTop := by
  have ht : Tendsto (fun x => -f (-x)) (𝓝[>] (-a)) atBot := by
    refine tendsto_tortoise_atBot (D := fun x => D (-x)) (by simpa)
      (DifferentiableAt.comp (-a) (by simpa using hd) differentiableAt_id.neg)
      (tendsto_neg_nhdsGT_neg.eventually hp) ?_
    filter_upwards [tendsto_neg_nhdsGT_neg.eventually hf] with x hx
    simpa [Function.comp_def, Pi.neg_def] using (hx.comp x (hasDerivAt_id' x).neg).neg
  simpa [Function.comp_def] using (tendsto_neg_atBot_iff.mp ht).comp tendsto_neg_nhdsLT

end TauCeti.Manifold
