/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.FullStable
public import TauCeti.Dynamics.Ergodic.Action.Leaf.ReturnObservation

/-!
# Total entropy from coordinates on one return box

A bump selects a recurrent box. Local coordinates give the precision
needed between returns, and stable translations preserve the itinerary
near almost every point. This gives one increasing subordinate partition
of full entropy. No finite generator is assumed.
-/

public section

open MeasureTheory Set Filter MulAction
open scoped ENNReal Topology

namespace TauCeti

/-- The itinerary and the countable code for the normalized leaf law. -/
abbrev StableLabel := (ℕ → ℕ) × (ℕ → ℝ≥0∞)

variable {X H G ι : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group H] [TopologicalSpace H] [MulAction H X] {V : Subgroup H}
  [IsTopologicalGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : ExpandingAction μ V} (F : FullStableAction A G)
  [Finite ι] {L : LocalBox G X} {a : ℝ} {q : ℕ} {f : ι → X → ℝ} {u : X → ℝ}

/-- The return-box criterion for an increasing subordinate partition
of full entropy. The last condition controls the displacement of points
whose local coordinates differ by less than the mesh at depth `k`. -/
theorem FullStableAction.exists_subordinate_of_coordinates (hT : Ergodic A.T.symm μ)
    (hq : 1 < q) (ha : 0 < a) (ha1 : a < 1)
    (hconv : ∀ g : G, (∀ n : ℕ, F.D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ F.D^[n] g) atTop (𝓝 c))
    (hum : Measurable u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (hureg : StableCoordinateOn A a univ u) (hpos : μ {x | u x = 1} ≠ 0)
    (hsub : {x | 0 < u x} ⊆ L.domain)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ i, StableCoordinateOn A a L.domain (f i))
    (hmesh : ∀ x ∈ L.domain, ∀ y ∈ L.domain, ∀ k : ℕ,
      (∀ i, |f i y - f i x| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, F.D^[j] (L.lift y / L.lift x) ∈ L.U) :
    ∃ η : SubordinatePartition H μ V StableLabel, η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  obtain ⟨B, hB, hp, hBsub, hstay⟩ := exists_stable_return_box A ha ha1 hum hu hureg hpos
  have hBL := hBsub.trans hsub
  have hregB (i : ι) : StableCoordinateOn A a B (f i) := by
    rw [stableCoordinateOn_iff]
    intro ε hε
    filter_upwards [(stableCoordinateOn_iff _ _ _ _).mp (hreg i) ε hε] with v hv
    exact fun j x hx hy ↦ hv j x (hBL hx) (hBL hy)
  obtain ⟨p, hpm, hfin, hclose, hleaf⟩ := exists_return_observation A hq ha ha1
    hB hstay hm hf hregB
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (MeshLabel q ι)
  have hem := (measurable_of_countable e).comp hpm
  have hef : TauCeti.countablePartitionEntropy μ (e ∘ p) ≠ ∞ := by
    rw [TauCeti.countablePartitionEntropy_comp_of_injective p he]
    exact hfin
  apply F.exists_subordinate_of_tracking hT hB.nullMeasurableSet hp hBL hconv hem hef
  · intro x y h hx
    obtain ⟨hxy, hnear⟩ := hclose x y (he h)
    exact ⟨hxy.mpr hx, hmesh x (hBL hx) y (hBL (hxy.mpr hx)) _ (hnear hx)⟩
  · filter_upwards [hleaf] with x hx
    apply Filter.mem_of_superset hx
    intro v hv
    -- Membership means that translation preserves all future labels.
    rw [mem_leafSet] at hv ⊢
    funext j
    simpa only [futureLabel_apply, Function.comp_apply] using congrArg e (congrFun hv j)

end TauCeti
