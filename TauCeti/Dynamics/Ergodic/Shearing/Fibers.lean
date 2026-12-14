/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Doubling.Pairs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Group.Prod

/-!
# Pairs of orbit parameters with bounded relative displacement

A compact set in the ambient group bounds the volume of the reverse
fibers. A small neighborhood in the acting subgroup gives a lower bound
for the forward fibers. Both bounds are independent of the starting
displacement and of the averaging scale.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {U : Subgroup G} [MeasurableSpace U] [BorelSpace U] (m : Measure U)
  [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]

omit [T2Space G] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
private theorem reverse_fiber_le (K : Set G) (g : G) (v : U) :
    m {u : U | u.val * g * v.val⁻¹ ∈ K} ≤
      m ((Subtype.val : U → G) ⁻¹' (K * K⁻¹)) := by
  let A := {u : U | u.val * g * v.val⁻¹ ∈ K}
  rcases A.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · change m A ≤ _
    rw [h, measure_empty]
    exact zero_le
  rw [← measure_preimage_mul_right m w⁻¹ ((Subtype.val : U → G) ⁻¹' (K * K⁻¹)),
    ← image_mul_right]
  apply measure_mono
  intro u hu
  refine ⟨u * w⁻¹, ?_, inv_mul_cancel_right _ _⟩
  change u.val * w.val⁻¹ ∈ K * K⁻¹
  have he : u.val * w.val⁻¹ = u.val * g * v.val⁻¹ * (w.val * g * v.val⁻¹)⁻¹ := by group
  rw [he]
  exact mul_mem_mul hu (inv_mem_inv.mpr hw)

omit [T2Space G] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
private theorem forward_fiber_le {W : Set G} {B T : Set U} {g : G} {u v : U}
    (hv : u.val * g * v.val⁻¹ ∈ W) (ht : ∀ w ∈ B, w * v ∈ T) :
    m B ≤ m {z : U | z ∈ T ∧ u.val * g * z.val⁻¹ ∈ W * (Subtype.val '' B)⁻¹} := by
  rw [← measure_preimage_mul_right m v⁻¹ B, ← image_mul_right]
  apply measure_mono
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨ht w hw, ?_⟩
  change u.val * g * (w.val * v.val)⁻¹ ∈ _
  rw [mul_inv_rev, ← mul_assoc]
  exact mul_mem_mul hv (inv_mem_inv.mpr (mem_image_of_mem _ hw))

variable [SecondCountableTopology U]

/-- A compact enlargement of `W` suffices at all scales. The subset `S`
of the parameter set `T` can be small, provided the tolerance is chosen
using a bound `L` on the volume ratio. -/
theorem exists_displacement_pairs (hU : IsClosed (U : Set G))
    {W : Set G} (hw : IsCompact W) {B : Set U} (hb : IsCompact B) (hB : B ∈ 𝓝 1) :
    ∃ K : Set G, IsCompact K ∧ ∀ L : ℝ≥0∞, L ≠ ∞ → ∃ r : ℝ≥0∞, 0 < r ∧
      ∀ (g : G) (S T A A' : Set U), MeasurableSet S → MeasurableSet T →
        m S ≠ 0 → m S ≠ ∞ → m T ≤ L * m S →
        m A ≤ r * m T → m A' ≤ r * m T →
        (∀ u ∈ S, ∃ v : U, u.val * g * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) →
        ∃ u ∈ S, ∃ v ∈ T, u ∉ A ∧ v ∉ A' ∧ u.val * g * v.val⁻¹ ∈ K := by
  have := hb.locallyCompactSpace_of_mem_nhds_of_group hB
  let K := W * (Subtype.val '' B)⁻¹
  have hk : IsCompact K := hw.mul (hb.image continuous_subtypeVal).inv
  let P := (Subtype.val : U → G) ⁻¹' (K * K⁻¹)
  have hp : IsCompact P := hU.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.mul hk.inv)
  refine ⟨K, hk, fun L hl ↦ ?_⟩
  obtain ⟨r, hr, htol⟩ := exists_pair_tolerance (m.measure_pos_of_mem_nhds hB).ne'
    hb.measure_lt_top.ne (hp.measure_lt_top (μ := m)).ne hl
  refine ⟨r, hr, fun g S T A A' hs ht hs0 hs' hratio hA hA' hmove ↦ ?_⟩
  let E : Set (U × U) := {p | p.2 ∈ T ∧ p.1.val * g * p.2.val⁻¹ ∈ K}
  have he : MeasurableSet E := (ht.preimage measurable_snd).inter
    (hk.isClosed.preimage (show Continuous (fun p : U × U ↦ p.1.val * g * p.2.val⁻¹)
      by fun_prop)).measurableSet
  have hf (u) (hu : u ∈ S) : m B ≤ m (Prod.mk u ⁻¹' E) := by
    obtain ⟨v, hv, ht⟩ := hmove u hu
    exact forward_fiber_le m hv ht
  have hg (v) : m ((fun u ↦ (u, v)) ⁻¹' E) ≤ m P := by
    apply le_trans _ (reverse_fiber_le m K g v)
    exact measure_mono fun _ h ↦ h.2
  obtain ⟨u, hu, v, ⟨hv, hm⟩, ha, ha'⟩ := exists_pair_of_fiber_bounds he hs hf hg
    (htol hs0 hs' hratio hA hA')
  exact ⟨u, hu, v, hv, ha, ha', hm⟩

end MeasureTheory
