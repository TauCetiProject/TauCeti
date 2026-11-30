/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Zero entropy on flow orbit segments

A compact flow has uniformly small displacement for short time shifts. A finite cover
of the interval of phases therefore covers the entire orbit segment at every dynamical
horizon of any time map.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331,
  Example 1.6.
-/

public section

open Dynamics ExpGrowth Filter Set
open scoped ENNReal Uniformity

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (g : Flow ℝ X)

/-- At each entourage, one finite set of orbit points covers a compact interval of phases
at every horizon of any time map. -/
theorem exists_coverMincard_orbitInterval_le (x : X) (t a b : ℝ)
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ C : ℕ, ∀ n, coverMincard (g t) ((fun s ↦ g s x) '' Icc a b) U n ≤ C := by
  classical
  obtain ⟨ε, hε, hdist⟩ := Metric.mem_uniformity_dist.1 hU
  have hcont : Continuous (fun p : Icc (-1 : ℝ) 1 × X ↦ g p.1 p.2) := by fun_prop
  obtain ⟨η, hη, hηdist⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hcont) ε hε
  let d := min 1 η
  obtain ⟨s, _, hs, hcover⟩ := isCompact_Icc.finite_cover_balls
    (s := Icc a b) (lt_min zero_lt_one hη)
  refine ⟨(hs.toFinset.image (g · x)).card, fun n ↦ IsDynCoverOf.coverMincard_le_card ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.1 (hcover hu)
  refine ⟨g v x, Finset.mem_image_of_mem _ (hs.mem_toFinset.2 hv), mem_dynEntourage.2 ?_⟩
  intro k _
  have hab : |u - v| < d := by simpa only [Metric.mem_ball, Real.dist_eq] using huv
  have htime : u - v ∈ Icc (-1 : ℝ) 1 := abs_le.1
    (hab.le.trans (min_le_left _ _))
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  let z := g v ((g t)^[k] x)
  have hm := hηdist (a := (⟨u - v, htime⟩, z)) (b := (⟨0, h0⟩, z))
    (by simpa [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, hη] using
      hab.trans_le (min_le_right 1 η))
  apply hdist
  simp only [← g.map_nsmul, g.apply_comm (k • t) u, g.apply_comm (k • t) v]
  have hh : g (u - v) z = g u ((g t)^[k] x) := by
    dsimp [z]
    rw [← g.map_add, sub_add_cancel]
  simpa only [hh, g.map_zero_apply, g.map_nsmul] using hm

/-- A nonempty compact orbit interval has zero topological entropy for every time map. -/
theorem coverEntropy_orbitInterval (x : X) (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    coverEntropy (g t) ((fun s ↦ g s x) '' Icc a b) = 0 := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_)
    (coverEntropy_nonneg _ ((nonempty_Icc.2 hab).image _))
  obtain ⟨C, hC⟩ := g.exists_coverMincard_orbitInterval_le x t a b hU
  calc
    coverEntropyEntourage (g t) ((fun s ↦ g s x) '' Icc a b) U ≤
        expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) :=
      expGrowthSup_le_of_eventually_le (b := C) (ENNReal.natCast_ne_top C)
        (Eventually.of_forall fun n ↦ by simpa using ENat.toENNReal_le.2 (hC n))
    _ = 0 := expGrowthSup_const one_ne_zero ENNReal.one_ne_top

end Flow
