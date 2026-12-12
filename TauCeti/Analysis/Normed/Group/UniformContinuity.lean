/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniformly small finite families of increments

Uniform continuity sends finite families of pairs with uniformly vanishing distances to
families of increments with vanishing sup norm. The finite index type may vary along any
filter. In particular, this controls continuous-path increments along vanishing-mesh grids
in a compact time interval, as needed in Taylor remainder estimates for Itô's formula
(`ContinuousOn.tendsto_norm_sub_of_monotoneOn`).

On the whole space, the oscillation `sup {‖f x - f y‖ₑ | dist x y < r}` of a uniformly continuous
function tends to `0` as `r → 0+` (`UniformContinuous.tendsto_iSup_enorm_sub`).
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

end UniformContinuousOn

open scoped NNReal in
/-- Increments of a function continuous on `[a, b]` in nonnegative time, along grids in `[a, b]`
that are monotone through their final endpoint and have vanishing mesh, vanish uniformly. -/
theorem ContinuousOn.tendsto_norm_sub_of_monotoneOn {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {n : ι → ℕ} {t : ι → ℕ → ℝ≥0} {a b : ℝ≥0} {y : ℝ≥0 → E}
    (hy : ContinuousOn y (Icc a b)) (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (hmem : ∀ k, ∀ i ≤ n k, t k i ∈ Icc a b)
    {δ : ι → ℝ} (hmesh : ∀ k, ∀ i < n k, (t k (i + 1) : ℝ) - t k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ‖fun i : Fin (n k) ↦ y (t k ((i : ℕ) + 1)) - y (t k i)‖) l (𝓝 0) :=
  (isCompact_Icc.uniformContinuousOn_of_continuous hy).tendsto_norm_sub_of_dist_le
    (x := fun k (i : Fin (n k)) ↦ t k i) (y := fun k (i : Fin (n k)) ↦ t k ((i : ℕ) + 1))
    (.of_forall fun k i ↦ hmem k i i.isLt.le) (.of_forall fun k i ↦ hmem k (i + 1) i.isLt)
    (.of_forall fun k i ↦ by
      have hle : t k i ≤ t k (i + 1) :=
        ht k (mem_Iic.2 i.isLt.le) (mem_Iic.2 i.isLt) (Nat.le_succ i)
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hle))]
      exact hmesh k i i.isLt) hδ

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
