/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitSection
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lifting an orbit measure through a discrete stabilizer

Count all the lifts of each point in the orbit. Integration of these
counts gives a locally finite measure on the acting group. It is invariant
under right multiplication by the stabilizer. Left invariance passes in
both directions through this construction.
-/

@[expose] public section

open Filter Set MeasureTheory MulAction Topology
open scoped ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [MulAction G X] {y : X} {μ : Measure X}

/-- A measurable choice of orbit representatives and a measure carried by
the orbit. -/
structure OrbitLift (G : Type*) [Group G] [MeasurableSpace G] [MulAction G X]
    (y : X) (μ : Measure X) where
  /-- A representative for each point in the orbit. -/
  repr : X → G
  /-- The representative function is Borel. -/
  measurable : Measurable repr
  /-- Each chosen representative realizes its orbit point. -/
  repr_smul : ∀ x ∈ orbit G y, repr x • y = x
  /-- The orbit carries the measure. -/
  full : μ (orbit G y)ᶜ = 0

namespace OrbitLift

variable (a : OrbitLift G y μ)

/-- The original measure, counted once for each lift through the orbit map. -/
noncomputable def measure : Measure G :=
  Measure.sum fun s : stabilizer G y ↦ μ.map (fun x ↦ a.repr x * s.val)

/-- Sum a nonnegative function over all representatives of an orbit point. -/
noncomputable def periodize (f : G → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' s : stabilizer G y, f (a.repr x * s.val)

/-- The periodization can use any representative of the point. -/
theorem periodize_smul (f : G → ℝ≥0∞) (g : G) :
    a.periodize f (g • y) = ∑' s : stabilizer G y, f (g * s.val) := by
  let k : stabilizer G y :=
    ⟨g⁻¹ * a.repr (g • y), by
      change (g⁻¹ * a.repr (g • y)) • y = y
      rw [mul_smul, a.repr_smul _ ⟨g, rfl⟩, inv_smul_smul]⟩
  rw [← (Equiv.mulLeft k).tsum_eq (fun s : stabilizer G y ↦ f (g * s.val))]
  simp [periodize, k, ← mul_assoc]

variable [Countable (stabilizer G y)] [MeasurableMul G]

theorem measurable_periodize {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (a.periodize f) :=
  Measurable.tsum fun s : stabilizer G y ↦ hf.comp (a.measurable.mul_const s.val)

/-- Integration against the lift is integration of the sum over each fiber. -/
theorem lintegral_measure {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂a.measure = ∫⁻ x, a.periodize f x ∂μ := by
  rw [measure, lintegral_sum_measure]
  unfold periodize
  rw [lintegral_tsum (f := fun (s : stabilizer G y) x ↦ f (a.repr x * s.val))
    (fun s ↦ (hf.comp (a.measurable.mul_const s.val)).aemeasurable)]
  exact tsum_congr fun s ↦ lintegral_map hf (a.measurable.mul_const s.val)

/-- The lift is invariant under right multiplication by each stabilizer element. -/
theorem map_mul_right (s : stabilizer G y) :
    a.measure.map (· * s.val) = a.measure := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (· * s.val) := measurable_id.mul_const _
  rw [lintegral_map hf hm, a.lintegral_measure (f := fun x ↦ f (x * s.val)) (hf.comp hm),
    a.lintegral_measure hf]
  apply lintegral_congr
  intro x
  unfold periodize
  rw [← (Equiv.mulRight s).tsum_eq (fun k : stabilizer G y ↦ f (a.repr x * k.val))]
  simp [mul_assoc]

/-- A symmetry of the orbit measure lifts to a left translation symmetry. -/
theorem map_mul_left {g : G} (hg : MeasurePreserving (fun x ↦ g • x) μ μ) :
    a.measure.map (g * ·) = a.measure := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (g * ·) := measurable_id.const_mul _
  rw [lintegral_map hf hm, a.lintegral_measure (f := fun x ↦ f (g * x)) (hf.comp hm),
    a.lintegral_measure hf,
    ← hg.lintegral_comp (a.measurable_periodize hf)]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ orbit G y from a.full]
  rintro _ ⟨h, rfl⟩
  rw [a.periodize_smul, ← mul_smul, a.periodize_smul]
  simp only [mul_assoc]

/-- On injective charts the lift gives the original measure of the image.
It suffices to identify the image on the orbit itself. -/
theorem measure_eq_of_injOn {V : Set G} {W : Set X} (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hi : InjOn (fun g : G ↦ g • y) V)
    (he : ∀ x ∈ orbit G y, x ∈ W ↔ x ∈ (fun g : G ↦ g • y) '' V) :
    a.measure V = μ W := by
  rw [← lintegral_indicator_one hV, a.lintegral_measure (measurable_one.indicator hV),
    ← lintegral_indicator_one hW]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ orbit G y from a.full] with x hx
  by_cases hw : x ∈ W
  · obtain ⟨g, hg, rfl⟩ := (he x hx).mp hw
    rw [a.periodize_smul, indicator_of_mem hw,
      tsum_eq_single (1 : stabilizer G y)]
    · simpa using indicator_of_mem hg (f := (1 : G → ℝ≥0∞))
    intro s hs
    apply indicator_of_notMem
    intro h
    have heq : g * s.val = g := hi h hg (by
      change (g * s.val) • y = g • y
      rw [mul_smul, show s.val • y = y from s.property])
    exact hs (Subtype.ext (mul_left_cancel (heq.trans (mul_one g).symm)))
  rw [indicator_of_notMem hw, periodize]
  apply tsum_eq_zero_iff.mpr
  intro s
  apply indicator_of_notMem
  intro h
  apply hw
  exact (he x hx).mpr ⟨_, h, by
    change (a.repr x * s.val) • y = x
    rw [mul_smul, show s.val • y = y from s.property, a.repr_smul x hx]⟩

variable [MeasurableEq G] [MeasurableSMul G X]

/-- The measurable set of the chosen representatives. -/
def transversal : Set G := {g | a.repr (g • y) = g}

omit [Countable (stabilizer G y)] [MeasurableMul G] in
theorem measurableSet_transversal : MeasurableSet a.transversal :=
  measurableSet_eq_fun (a.measurable.comp (measurable_smul_const y)) measurable_id

/-- A translated transversal computes the measure of a translated set. -/
theorem measure_preimage_transversal (g : G) {W : Set X} (hW : MeasurableSet W) :
    a.measure ((g * ·) ⁻¹' (a.transversal ∩ (fun k : G ↦ k • y) ⁻¹' W)) =
      μ ((g • ·) ⁻¹' W) := by
  have hm : Measurable (g * ·) := measurable_id.const_mul _
  apply a.measure_eq_of_injOn (hm (a.measurableSet_transversal.inter
    (measurable_smul_const y hW))) (measurable_const_smul g hW)
  · intro k hk l hl hkl
    have hk' : a.repr ((g * k) • y) = g * k := hk.1
    have hl' : a.repr ((g * l) • y) = g * l := hl.1
    change k • y = l • y at hkl
    rw [mul_smul, hkl, ← mul_smul, hl'] at hk'
    exact (mul_left_cancel hk').symm
  intro x hx
  constructor
  · intro hx'
    have hgx : g • x ∈ orbit G y := by
      obtain ⟨k, rfl⟩ := hx
      exact ⟨_, mul_smul g k y⟩
    have he := a.repr_smul _ hgx
    refine ⟨g⁻¹ * a.repr (g • x), ?_, ?_⟩
    · change g * (g⁻¹ * a.repr (g • x)) ∈ a.transversal ∩
        (fun k : G ↦ k • y) ⁻¹' W
      rw [mul_inv_cancel_left]
      refine ⟨congrArg a.repr he, ?_⟩
      change a.repr (g • x) • y ∈ W
      rw [he]
      exact hx'
    · change (g⁻¹ * a.repr (g • x)) • y = x
      rw [mul_smul, he, inv_smul_smul]
  · rintro ⟨k, hk, rfl⟩
    change g • k • y ∈ W
    rw [← mul_smul]
    exact hk.2

theorem measure_transversal : a.measure a.transversal = μ univ := by
  simpa using a.measure_preimage_transversal 1 MeasurableSet.univ

theorem neZero [NeZero μ] : NeZero a.measure := by
  constructor
  intro h
  exact (NeZero.ne μ) (Measure.measure_univ_eq_zero.mp
    (a.measure_transversal.symm.trans (by rw [h]; rfl)))

/-- If a left translation scales the lift, it scales the orbit measure by
the same factor. -/
theorem map_smul_of_map_mul_left {g : G} {c : ℝ≥0∞}
    (hg : a.measure.map (g * ·) = c • a.measure) :
    μ.map (g • ·) = c • μ := by
  ext W hW
  have hV := a.measurableSet_transversal.inter (measurable_smul_const y hW)
  have hm : Measurable (g * ·) := measurable_id.const_mul _
  rw [Measure.map_apply (measurable_const_smul g) hW, ← a.measure_preimage_transversal g hW,
    ← Measure.map_apply hm hV, hg, smul_apply, smul_apply]
  congr 1
  simpa using a.measure_preimage_transversal 1 hW

/-- For a probability the scale factor must be one. -/
theorem measurePreserving_of_map_mul_left [IsProbabilityMeasure μ] {g : G} {c : ℝ≥0∞}
    (hg : a.measure.map (g * ·) = c • a.measure) :
    MeasurePreserving (g • ·) μ μ := by
  have he := a.map_smul_of_map_mul_left hg
  have h := congrArg (fun ν : Measure X ↦ ν univ) he
  have hc : 1 = c := by
    simpa [Measure.map_apply (measurable_const_smul g) MeasurableSet.univ] using h
  exact ⟨measurable_const_smul g, by simpa [← hc] using he⟩

end OrbitLift

end MulAction
