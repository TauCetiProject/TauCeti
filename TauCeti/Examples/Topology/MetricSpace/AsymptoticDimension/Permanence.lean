/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Union
import Mathlib.Topology.Instances.Rat

/-!
# Examples for the permanence of asymptotic dimension

* The half-lines of the real line have asymptotic dimension `1`, by the finite union theorem.
* The rational numbers have asymptotic dimension `1`, although their covering dimension is `0`.
* The finite union theorem fails for infinite unions: the integers have asymptotic dimension `1`
  and are a countable union of points, which have asymptotic dimension `0`.
* A bornologous map need not satisfy the conclusion for coarse embeddings: a constant map from the
  integers is bornologous, but its target may have asymptotic dimension `0`.
-/

public section

open Set Metric

namespace TauCeti

/-- The closed half-lines of the real line are isometric through negation and cover the line, so
each has asymptotic dimension `1`. -/
example : asdim (Iic (0 : ℝ)) = 1 ∧ asdim (Ici (0 : ℝ)) = 1 := by
  have hle : asdim (Iic (0 : ℝ)) ≤ asdim (Ici (0 : ℝ)) :=
    Isometry.asdim_le (f := fun x ↦ ⟨-x, neg_nonneg.2 x.property⟩) <|
      Isometry.of_dist_eq fun x y ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
  have hge : asdim (Ici (0 : ℝ)) ≤ asdim (Iic (0 : ℝ)) :=
    Isometry.asdim_le (f := fun x ↦ ⟨-x, neg_nonpos.2 x.property⟩) <|
      Isometry.of_dist_eq fun x y ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
  have h := asdim_union (Iic (0 : ℝ)) (Ici 0)
  rw [Iic_union_Ici, asdim_univ, asdim_real, hge.antisymm hle, max_self] at h
  exact ⟨h.symm, hge.antisymm hle ▸ h.symm⟩

/-- The rational numbers, a dense subset of the real line, have asymptotic dimension `1`. -/
example : asdim (range ((↑) : ℚ → ℝ)) = 1 :=
  Rat.denseRange_cast.asdim_eq.trans asdim_real

/-- The finite union theorem fails for infinite unions. -/
example : (⨆ n : ℤ, asdim ({n} : Set ℤ)) = 0 ∧ asdim ↥(⋃ n : ℤ, ({n} : Set ℤ)) = 1 := by
  refine ⟨by simp, ?_⟩
  rw [iUnion_of_singleton, asdim_univ, asdim_int]

/-- A constant map is bornologous, and it can lower the asymptotic dimension: a coarse embedding
must also reflect bounds on distances. -/
example : Bornologous (fun _ : ℤ ↦ ()) ∧ ¬asdim ℤ ≤ asdim Unit := by
  refine ⟨bornologous_iff.2 fun _ ↦ ⟨0, fun _ _ _ ↦ (dist_self _).le⟩, ?_⟩
  simp

end TauCeti
