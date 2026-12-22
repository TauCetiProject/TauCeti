/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.LeafVariation
public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Bump

/-!
# A bump with geometric variation along contracting leaves

A clipped radial function equals one on an inner neighborhood and
vanishes outside the local box. The gap between the inner and outer
boundaries controls small translations, including crossings of the
outer boundary. The resulting variation decreases geometrically.
-/

public section

open TauCeti MeasureTheory Set Filter MulAction
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι X : Type*} [Group G] [TopologicalSpace G]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] [MulAction G X]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι) (L : LocalBox G X) {r : ℝ}

variable [IsTopologicalGroup G]

variable {V : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V] [MulAction V X]
  {μ : Measure X} {A : ExpandingAction μ V} {F : FullStableAction A G} {a : ℝ}

/-- Choose the radial function with stable variation on the entire space. -/
theorem exists_stable_bump (C : SplitCoordinates F.D E ι) (ha : 0 < a) (ha1 : a < 1)
    (h : C.HasRate a) (hk : L.K ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ StableCoordinateOn A a univ (C.bump L r) := by
  obtain ⟨r, hr, U, hu, hstay⟩ := C.exists_bump_radius L hk
  refine ⟨r, hr, (stableCoordinateOn_iff _ _ _ _).mpr fun ε hε ↦ ?_⟩
  filter_upwards [C.eventually_variation L ha ha1 h hu (mul_pos hr hε)] with v hv
  intro j x _ _
  let w := A.D.symm^[j] v
  by_cases hpos : 0 < C.bump L r x ∨ 0 < C.bump L r (w • x)
  · have hxy : x ∈ L.domain ∧ w • x ∈ L.domain := by
      rcases hpos with hx | hy
      · refine ⟨C.bump_pos_subset L _ hx, ?_⟩
        simpa only [F.action, w] using (hstay _ (hv j).1 _ hx).1
      · refine ⟨?_, C.bump_pos_subset L _ hy⟩
        have he := (hstay _ (hv j).1 _ hy).2
        rwa [← F.action w x, inv_smul_smul] at he
    refine (C.bump_sub_le L hr hxy.1 hxy.2).trans_lt ?_
    rw [div_lt_iff₀ hr, mul_comm _ r, ← mul_assoc]
    exact (hv j).2 x hxy.1 hxy.2
  · have hx := le_antisymm (le_of_not_gt (not_or.mp hpos).1) (C.bump_mem_Icc L r x).1
    have hy := le_antisymm (le_of_not_gt (not_or.mp hpos).2) (C.bump_mem_Icc L r (w • x)).1
    -- Write the coordinate difference as an absolute value.
    change |C.bump L r (w • x) - C.bump L r x| < _
    rw [hx, hy, sub_zero, abs_zero]
    positivity

end TauCeti.SplitCoordinates
