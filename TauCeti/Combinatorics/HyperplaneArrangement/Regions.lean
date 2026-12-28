/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Sign

/-!
# Regions of a real hyperplane arrangement

The regions of a hyperplane arrangement in `d → ℝ` are the connected components of its complement.
Two points of the complement lie in the same region exactly when they lie on the same side of every
hyperplane, so a region is determined by the signs of the linear forms `a i ⬝ᵥ x - c i` on it.

## Main definitions

* `TauCeti.Arrangement.regions`: the set of regions of a real arrangement.

## Main results

* `TauCeti.Arrangement.mem_connectedComponentIn_complement_iff`: the region of a point `x` of the
  complement consists of the points on the same side as `x` of every hyperplane.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, §1.1.
-/

public section

namespace TauCeti.Arrangement

variable {ι d : Type*} [Fintype d] (A : Arrangement ℝ ι d)

/-- The regions of a real arrangement: the connected components of its complement. -/
noncomputable def regions : Set (Set (d → ℝ)) :=
  connectedComponentIn A.complement '' A.complement

variable {A}

@[simp]
theorem mem_regions_iff {R : Set (d → ℝ)} :
    R ∈ A.regions ↔ ∃ x ∈ A.complement, connectedComponentIn A.complement x = R :=
  Iff.rfl

/-- **Regions by signs.** The region of a point `x` of the complement of a real arrangement consists
of the points on the same side as `x` of every hyperplane. -/
theorem mem_connectedComponentIn_complement_iff {x y : d → ℝ} (hx : x ∈ A.complement) :
    y ∈ connectedComponentIn A.complement x ↔
      ∀ i, SignType.sign (A.normal i ⬝ᵥ y - A.offset i) =
        SignType.sign (A.normal i ⬝ᵥ x - A.offset i) := by
  constructor
  · intro hy i
    refine isPreconnected_connectedComponentIn.constant
      (f := fun z ↦ SignType.sign (A.normal i ⬝ᵥ z - A.offset i)) (fun z hz ↦ ?_) hy
      (mem_connectedComponentIn hx)
    have hz' : A.normal i ⬝ᵥ z - A.offset i ≠ 0 :=
      sub_ne_zero.2 (mem_complement.1 (connectedComponentIn_subset _ _ hz) i)
    exact ((continuousAt_sign_of_ne_zero hz').comp
      (f := fun z ↦ A.normal i ⬝ᵥ z - A.offset i) (by fun_prop)).continuousWithinAt
  · -- The segment from `x` to `y` stays on one side of every hyperplane.
    intro h
    refine (convex_segment x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) ?_ (right_mem_segment ℝ x y)
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine mem_complement.2 fun i hi ↦ ?_
    have hxi := sub_ne_zero.2 (mem_complement.1 hx i)
    have key : a * (A.normal i ⬝ᵥ x - A.offset i) + b * (A.normal i ⬝ᵥ y - A.offset i) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hi
      linear_combination hi - A.offset i * hab
    rcases lt_or_gt_of_ne hxi with hneg | hpos
    · have hyi := sign_eq_neg_one_iff.1 ((h i).trans (sign_neg hneg))
      exact (convex_Iio (𝕜 := ℝ) 0 hneg hyi ha hb hab).ne key
    · have hyi := sign_eq_one_iff.1 ((h i).trans (sign_pos hpos))
      exact (convex_Ioi (𝕜 := ℝ) 0 hpos hyi ha hb hab).ne' key

end TauCeti.Arrangement
