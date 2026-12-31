/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniformly small finite families of increments

Uniform continuity sends finite families of pairs with uniformly vanishing distances to
families of increments with vanishing sup norm. The finite index type may vary along any
filter. In particular, this controls continuous-path increments along vanishing-mesh grids
in a compact time interval, as needed in Taylor remainder estimates for Itô's formula.

On the whole space, the oscillation `sup {‖f x - f y‖ₑ | dist x y < r}` of a uniformly continuous
function tends to `0` as `r → 0+` (`UniformContinuous.tendsto_iSup_enorm_sub`).

A uniformly continuous function with bounded image, for instance a continuous function on a compact
set, has for every `ε > 0` a modulus of continuity of the form `t ↦ ε + A t`
(`UniformContinuousOn.exists_dist_le_add_mul_dist`). Integrating this bound controls the mean
distance of two compositions by the mean distance of the inner functions.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace UniformContinuousOn

/-- Uniform continuity controls the sup norm of a varying finite family of increments when
all endpoints eventually lie in the domain and their distances vanish uniformly. -/
theorem tendsto_norm_sub_of_dist_le {X E ι : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {s : Set X} {f : X → E} (hf : UniformContinuousOn f s)
    {l : Filter ι} {n : ι → ℕ} {x y : ∀ k, Fin (n k) → X} {δ : ι → ℝ}
    (hx : ∀ᶠ k in l, ∀ i, x k i ∈ s) (hy : ∀ᶠ k in l, ∀ i, y k i ∈ s)
    (hxy : ∀ᶠ k in l, ∀ i, dist (y k i) (x k i) ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ‖fun i ↦ f (y k i) - f (x k i)‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1 hf (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_order.1 hδ).2 η hη, hx, hy, hxy] with k hk hxk hyk hxyk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).2
  intro i
  simpa only [dist_eq_norm] using (hosc _ (hyk i) _ (hxk i) ((hxyk i).trans_lt hk)).le

/-- **Affine modulus of continuity.** If `f` is uniformly continuous on `s` with bounded image, then
for every `ε > 0` there is an `A ≥ 0` with `dist (f a) (f b) ≤ ε + A * dist a b` on `s`. -/
theorem exists_dist_le_add_mul_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {f : X → Y} (hf : UniformContinuousOn f s) (hb : Bornology.IsBounded (f '' s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ ε + A * dist a b := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hf ε hε
  refine ⟨Metric.diam (f '' s) / δ, by positivity, fun a ha b hb' ↦ ?_⟩
  rcases lt_or_ge (dist a b) δ with hab | hab
  · exact (hfδ a ha b hb' hab).le.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left hε.le)
    calc dist (f a) (f b) ≤ Metric.diam (f '' s) :=
          Metric.dist_le_diam_of_mem hb (mem_image_of_mem f ha) (mem_image_of_mem f hb')
      _ ≤ Metric.diam (f '' s) / δ * dist a b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        gcongr

end UniformContinuousOn

/-- The oscillation `sup {‖f x - f y‖ₑ | dist x y < r}` of a uniformly continuous `f` tends to `0`
as `r → 0+`. -/
theorem UniformContinuous.tendsto_iSup_enorm_sub {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {f : X → E} (hf : UniformContinuous f) :
    Tendsto (fun r : ℝ => ⨆ (x : X) (y : X) (_ : dist x y < r), ‖f x - f y‖ₑ) (𝓝[>] 0)
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.uniformContinuous_iff.1 hf ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine iSup₂_le fun x y => iSup_le fun hxy => ?_
  rw [← ofReal_norm, ← dist_eq_norm, ← ENNReal.ofReal_toReal hεtop]
  exact ENNReal.ofReal_le_ofReal (hδf (hxy.trans hr.2)).le
