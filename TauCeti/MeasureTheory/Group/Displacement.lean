/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Prod.Pairs
public import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Pairs of orbit parameters with bounded relative displacement

The theorem `exists_displacement_pairs` gives two parameters outside the
exceptional sets with relative displacement in a fixed compact set.
This is the pair selection step in the shearing argument.

A compact set in the ambient group bounds the volume of the reverse
fibers. A small neighborhood in the acting subgroup gives a lower bound
for the forward fibers. Both bounds are independent of the starting
displacement and of the averaging scale.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

namespace Measure

variable {G : Type*} [Group G] {U : Subgroup G} [MeasurableSpace U] [MeasurableMul U]
  (m : Measure U) [m.IsMulRightInvariant]

/-- If `g * v⁻¹ ∈ W` and `B * {v} ⊆ T`, the set of `z ∈ T` with
`g * z⁻¹ ∈ W * (Subtype.val '' B)⁻¹` has measure at least `m B`. -/
theorem le_measure_mul_inv_mem_mul {W : Set G} {B T : Set U} {g : G} {v : U}
    (hv : g * v.val⁻¹ ∈ W) (ht : ∀ w ∈ B, w * v ∈ T) :
    m B ≤ m {z : U | z ∈ T ∧ g * z.val⁻¹ ∈ W * (Subtype.val '' B)⁻¹} := by
  rw [← measure_preimage_mul_right m v⁻¹ B, ← image_mul_right]
  apply measure_mono
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨ht w hw, ?_⟩
  rw [Subgroup.coe_mul, mul_inv_rev, ← mul_assoc]
  exact mul_mem_mul hv (inv_mem_inv.mpr (mem_image_of_mem _ hw))

end Measure

/-- For finite `a, b, L` with `a ≠ 0` there is a positive tolerance `r`.
If `s` is positive and finite, `t ≤ L * s` and both `x` and `y` are at most
`r * t`, then `a * x + b * y < a * s`. This supplies the strict bound in
`exists_pair_of_fiber_bounds`. -/
private theorem exists_pos_forall_mul_add_mul_lt_mul {a b L : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞)
    (hb : b ≠ ∞) (hL : L ≠ ∞) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ {s t x y : ℝ≥0∞}, s ≠ 0 → s ≠ ∞ → t ≤ L * s →
      x ≤ r * t → y ≤ r * t → a * x + b * y < a * s := by
  obtain ⟨r, hr, hm⟩ := ENNReal.exists_pos_mul_lt
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ha', hb⟩) hL) ha
  refine ⟨r, hr, fun {s t x y} hs hs' hle hx hy ↦ ?_⟩
  calc
    a * x + b * y ≤ a * (r * t) + b * (r * t) := by gcongr
    _ = (a + b) * (r * t) := (add_mul _ _ _).symm
    _ ≤ (a + b) * (r * (L * s)) := by gcongr
    _ = r * ((a + b) * L) * s := by ac_rfl
    _ < a * s := ENNReal.mul_lt_mul_left hs hs' hm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {U : Subgroup G}

variable [MeasurableSpace U] [BorelSpace U] (m : Measure U)
  [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]

variable [SecondCountableTopology U]

/-- Fix a compact set `W` and a compact identity neighborhood `B` in `U`.
There is a compact set `K` for these data. For each finite `L` there is
one positive tolerance `r` for all `g, S, T, A, A'`. Suppose `T` is measurable,
`m S` is positive and finite, `m T ≤ L * m S` and `m A, m A' ≤ r * m T`.
For each `u ∈ S` suppose that some `v` satisfies `u * g * v⁻¹ ∈ W` and
`B * {v} ⊆ T`. Then some `u ∈ S` and `v ∈ T` avoid `A` and `A'` respectively
and satisfy `u * g * v⁻¹ ∈ K`. -/
theorem exists_displacement_pairs
    {W : Set G} (hw : IsCompact W) {B : Set U} (hb : IsCompact B) (hB : B ∈ 𝓝 1) :
    ∃ K : Set G, IsCompact K ∧ ∀ L : ℝ≥0∞, L ≠ ∞ → ∃ r : ℝ≥0∞, 0 < r ∧
      ∀ (g : G) (S T A A' : Set U), MeasurableSet T →
        m S ≠ 0 → m S ≠ ∞ → m T ≤ L * m S →
        m A ≤ r * m T → m A' ≤ r * m T →
        (∀ u ∈ S, ∃ v : U, u.val * g * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) →
        ∃ u ∈ S, ∃ v ∈ T, u ∉ A ∧ v ∉ A' ∧ u.val * g * v.val⁻¹ ∈ K := by
  have hlc := hb.locallyCompactSpace_of_mem_nhds_of_group hB
  have hU := U.isClosed_of_weaklyLocallyCompactSpace
  let K := W * (Subtype.val '' B)⁻¹
  have hk : IsCompact K := hw.mul (hb.image continuous_subtypeVal).inv
  let P := (Subtype.val : U → G) ⁻¹' (K * K⁻¹)
  have hp : IsCompact P := hU.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.mul hk.inv)
  refine ⟨K, hk, fun L hl ↦ ?_⟩
  obtain ⟨r, hr, htol⟩ := exists_pos_forall_mul_add_mul_lt_mul (m.measure_pos_of_mem_nhds hB).ne'
    hb.measure_lt_top.ne (hp.measure_lt_top (μ := m)).ne hl
  refine ⟨r, hr, fun g S T A A' ht hs0 hs' hratio hA hA' hmove ↦ ?_⟩
  let E : Set (U × U) := {p | p.2 ∈ T ∧ p.1.val * g * p.2.val⁻¹ ∈ K}
  have hc : Continuous (fun p : U × U ↦ p.1.val * g * p.2.val⁻¹) := by fun_prop
  have he : MeasurableSet E := (ht.preimage measurable_snd).inter
    (hk.isClosed.preimage hc).measurableSet
  have hf (u) (hu : u ∈ S) : m B ≤ m (Prod.mk u ⁻¹' E) := by
    obtain ⟨v, hv, ht⟩ := hmove u hu
    exact m.le_measure_mul_inv_mem_mul hv ht
  have hg (v) : m ((fun u ↦ (u, v)) ⁻¹' E) ≤ m P := by
    apply le_trans _ (m.measure_mul_mem_le_preimage_mul_inv K (g * v.val⁻¹))
    apply measure_mono
    intro u h
    rw [mem_ofPred_eq, ← mul_assoc]
    exact h.2
  obtain ⟨u, hu, v, ⟨hv, hm⟩, ha, ha'⟩ := exists_pair_of_fiber_bounds he hf hg
    (htol hs0 hs' hratio hA hA')
  exact ⟨u, hu, v, hv, ha, ha', hm⟩

end MeasureTheory
