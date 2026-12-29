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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic

/-!
# Regions of a real hyperplane arrangement

The regions of a hyperplane arrangement in `d → ℝ` are the connected components of its complement.
Two points of the complement lie in the same region exactly when they lie on the same side of every
hyperplane, so a region is determined by the signs of the linear forms `a i ⬝ᵥ x - c i` on it.

## Main definitions

* `TauCeti.Arrangement.regions`: the set of regions of a real arrangement.

## Main results

* `TauCeti.Arrangement.eq_connectedComponentIn_of_mem_regions`: a region is the component of each of
  its points.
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

/-- The component of a point of the complement is a region. -/
theorem connectedComponentIn_mem_regions {x : d → ℝ} (hx : x ∈ A.complement) :
    connectedComponentIn A.complement x ∈ A.regions :=
  Set.mem_image_of_mem _ hx

/-- A region is contained in the complement. -/
theorem subset_complement_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) :
    R ⊆ A.complement := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

/-- A region is nonempty. -/
theorem nonempty_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact connectedComponentIn_nonempty_iff.2 hx

/-- A region is the component of each of its points. -/
theorem eq_connectedComponentIn_of_mem_regions {R : Set (d → ℝ)} {x : d → ℝ}
    (hR : R ∈ A.regions) (hx : x ∈ R) : R = connectedComponentIn A.complement x := by
  obtain ⟨y, -, rfl⟩ := hR
  exact connectedComponentIn_eq hx

/-- **Regions by signs.** The region of a point `x` of the complement of a real arrangement consists
of the points on the same side as `x` of every hyperplane. -/
theorem mem_connectedComponentIn_complement_iff {x y : d → ℝ} (hx : x ∈ A.complement) :
    y ∈ connectedComponentIn A.complement x ↔
      ∀ i, SignType.sign (A.normal i ⬝ᵥ y - A.offset i) =
        SignType.sign (A.normal i ⬝ᵥ x - A.offset i) := by
  constructor
  · intro hy i
    exact isPreconnected_connectedComponentIn.sign_eq_of_continuousOn
      (f := fun z ↦ A.normal i ⬝ᵥ z - A.offset i) (by fun_prop)
      (fun z hz ↦ sub_ne_zero.2 (mem_complement.1 (connectedComponentIn_subset _ _ hz) i))
      hy (mem_connectedComponentIn hx)
  · -- The points on the same side as `x` of every hyperplane form a sign cell, which is convex.
    intro h
    let g (i : ι) : (d → ℝ) →ᴬ[ℝ] ℝ :=
      (dotProductBilin ℝ ℝ (A.normal i)).toContinuousLinearMap.toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ (A.offset i)
    have hg (i : ι) (z : d → ℝ) : g i z = A.normal i ⬝ᵥ z - A.offset i := by
      simp [g]
    refine (Convex.convex_signCell g _).isPreconnected.subset_connectedComponentIn
      (Convex.mem_signCell_sign g x) (fun z hz ↦ mem_complement.2 fun i ↦ ?_)
      (Convex.mem_signCell.2 fun i ↦ by simpa only [hg] using h i)
    rw [← sub_ne_zero, ← hg, ← sign_ne_zero, Convex.mem_signCell.1 hz i, sign_ne_zero, hg]
    exact sub_ne_zero.2 (mem_complement.1 hx i)

end TauCeti.Arrangement
