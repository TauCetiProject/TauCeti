/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.OrbitChart
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compactness of the thick part

An orbit chart of fixed size takes a fixed positive volume wherever it is
injective. Every such chart must meet a common compact set. This confines
the starting points to another compact set.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

section Support

variable {X : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] (μ : Measure X) [NeZero μ]

/-- A nonzero invariant measure on a transitive space gives positive mass
to every nonempty open set. -/
theorem isOpenPosMeasure_of_isPretransitive (G : Type*) [Group G] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsPretransitive G X] [SMulInvariantMeasure G X μ] :
    μ.IsOpenPosMeasure := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (NeZero.ne μ)
  constructor
  rintro U ho ⟨y, hy⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [← measure_preimage_smul μ g U]
  exact ((Measure.mem_support_iff_forall _).mp hx _
    ((continuous_const_smul g).continuousAt (ho.mem_nhds hy))).ne'

end Support

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [SigmaCompactSpace G] [T2Space X]
  [MulAction.IsPretransitive G X]

/-- Points with a nonidentity stabilizer element in a prescribed set. -/
@[expose] def thinPart (X : Type*) [MulAction G X] (U : Set G) : Set X :=
  {x | ∃ g ∈ U, g ≠ 1 ∧ g • x = x}

/-- Stabilizers at nearby points contain the corresponding small conjugates. -/
theorem isOpen_thinPart [BaireSpace X] {U : Set G} (hU : IsOpen U) : IsOpen (thinPart X U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨g, hg, hne, hx⟩
  have h : ∀ᶠ a : G in 𝓝 1, a * g * a⁻¹ ∈ U :=
    (show Continuous (fun a : G ↦ a * g * a⁻¹) by fun_prop).continuousAt
      (hU.mem_nhds (by simpa))
  have ho : IsOpenMap (fun a : G ↦ a • x) := isOpenMap_smul_of_sigmaCompact x
  have him := ho.image_mem_nhds h
  rw [one_smul] at him
  refine mem_of_superset him ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨_, ha, ?_, by simp [mul_smul, hx]⟩
  intro he
  apply hne
  have he' := congrArg (fun k ↦ a⁻¹ * k * a) he
  simpa [mul_assoc] using he'

variable [LocallyCompactSpace G] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
  [SMulInvariantMeasure G X μ]

variable [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
  [m.IsInvInvariant]

include μ m in
/-- In a transitive space of finite volume, points whose stabilizers avoid
an open neighborhood of the identity apart from the identity form a compact set. -/
theorem isCompact_compl_thinPart {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    IsCompact (thinPart X U)ᶜ := by
  have : m.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self m]
    infer_instance
  rcases (thinPart X U)ᶜ.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact he.symm ▸ isCompact_empty
  obtain ⟨V, hV, _, hv, hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset (ho.mem_nhds h1)
  obtain ⟨K, hK, hK1, hKV⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  have hinj (y : X) (hy : y ∈ (thinPart X U)ᶜ) :
      InjOn (fun g : G ↦ g • y) (interior K) := by
    intro g hg h hh heq
    change g • y = h • y at heq
    have hm (a : G) (ha : a ∈ interior K) : a ∈ V := interior_subset (hKV (interior_subset ha))
    have hi : h⁻¹ ∈ V := by rw [← hv]; exact inv_mem_inv.mpr (hm _ hh)
    have hgh : h⁻¹ * g = 1 := by
      by_contra hn
      exact hy ⟨_, hsub (mul_mem_mul hi (hm _ hg)), hn, by rw [mul_smul, heq, inv_smul_smul]⟩
    exact (inv_mul_eq_one.mp hgh).symm
  have hr : m (interior K) ≠ 0 := (isOpen_interior.measure_pos m ⟨1, hK1⟩).ne'
  have hf : m (interior K) ≠ ∞ := (measure_mono interior_subset |>.trans_lt hK.measure_lt_top).ne
  let A := (fun g : G ↦ g • x) '' interior K
  have hA : A ∈ 𝓝 x := by
    simpa only [one_smul] using (isOpenMap_smul_of_sigmaCompact x (G := G)).image_mem_nhds
      (isOpen_interior.mem_nhds hK1)
  have := isOpenPosMeasure_of_isPretransitive μ G
  have hpos := Measure.measure_pos_of_mem_nhds μ hA
  obtain ⟨C, _, hC, hC'⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top μ univ) hpos.ne'
  apply (hK.inv.smul_set hC).of_isClosed_subset (isOpen_thinPart ho).isClosed_compl
  intro y hy
  have he : μ A = μ ((fun g : G ↦ g • y) '' interior K) :=
    measure_chart_eq_of_injOn m μ (isOpenMap_smul_of_sigmaCompact x)
      (by rw [MulAction.orbit_eq_univ]; exact mem_univ y) isOpen_interior hr hf
      (hinj x hx) (hinj y hy)
  have hn : ¬ (fun g : G ↦ g • y) '' interior K ⊆ univ \ C :=
    fun h ↦ (not_le_of_gt hC') (he.trans_le (measure_mono h))
  obtain ⟨_, ⟨g, hg, rfl⟩, hgy⟩ := not_subset.mp hn
  exact mem_smul.mpr ⟨g⁻¹, inv_mem_inv.mpr (interior_subset hg), g • y, by simpa using hgy,
    inv_smul_smul g y⟩

end MeasureTheory
