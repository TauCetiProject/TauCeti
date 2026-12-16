/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.Topology.Homotopy.HomotopyGroup.HSpace
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane

/-!
# Checks of abelian spaces

A space is abelian (`TauCeti.IsAbelianSpace`) if it is path-connected and its fundamental group acts
trivially on all of its positive-dimensional homotopy groups. This file checks the definition and
the H-space criterion on four spaces.

* **A point** is abelian, since it is simply connected.
* **A path-connected topological group** is abelian, since its multiplication makes it an H-space.
* **The circle** is abelian, in two ways. Its fundamental group is `ℤ`
  (`Circle.fundamentalGroupMulEquiv`), which is commutative, and its higher homotopy groups vanish
  (`Circle.isAspherical`), so it is abelian by
  `TauCeti.isAbelianSpace_iff_isMulCommutative_and_forall_smul_eq_self`. It is also a path-connected
  topological group, hence abelian as an H-space.
* **The wedge of two circles** is not abelian: its fundamental group is the free group on the two
  loops around the circles (`TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`), and these loops do
  not commute. As the wedge is path-connected, it therefore admits no H-space structure.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1 and Section 4.A,
  Example 4A.3.
-/

public section

namespace TauCeti.Examples.AbelianSpace

open WedgeSum

/-- A point is an abelian space. -/
example : IsAbelianSpace Unit :=
  inferInstance

/-- A path-connected topological group is an abelian space. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G] :
    IsAbelianSpace G :=
  inferInstance

/-- The circle is an abelian space: its fundamental group `ℤ` is commutative and its higher
homotopy groups vanish. -/
example : IsAbelianSpace Circle := by
  refine isAbelianSpace_iff_isMulCommutative_and_forall_smul_eq_self.2
    ⟨inferInstance, fun x ↦ ?_, fun x n γ a ↦ ?_⟩
  · exact ⟨⟨fun γ δ ↦ (Circle.fundamentalGroupMulEquiv x).injective <| by
      rw [map_mul, map_mul, mul_comm]⟩⟩
  · have := (isAspherical_iff.1 (Circle.isAspherical x)).2 n
    exact Subsingleton.elim _ _

/-- The circle is an abelian space as a path-connected topological group. -/
example : IsAbelianSpace Circle :=
  inferInstance

/-- The fundamental group of the circle is `ℤ`. -/
noncomputable example : FundamentalGroup Circle 1 ≃* Multiplicative ℤ :=
  Circle.fundamentalGroupMulEquiv 1

/-- The fundamental group of the circle is commutative, as that of any abelian space. -/
example (γ δ : FundamentalGroup Circle 1) : γ * δ = δ * γ :=
  (FundamentalGroup.commute_of_isAbelianSpace γ δ).eq

/-- **The wedge of two circles is not an abelian space**: the loops around the two circles do not
commute in its fundamental group, the free group on them. -/
theorem not_isAbelianSpace_wedgeTwoCircles :
    ¬ IsAbelianSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) := by
  intro _
  have h := (FundamentalGroup.commute_of_isAbelianSpace
    ((circleFundamentalGroupMulEquiv (Fin 2)).symm (.of 0))
    ((circleFundamentalGroupMulEquiv (Fin 2)).symm (.of 1))).map
      (circleFundamentalGroupMulEquiv (Fin 2))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
  exact absurd h.eq (by decide)

/-- **The wedge of two circles admits no H-space structure**: it is path-connected but not
abelian. -/
theorem isEmpty_hSpace_wedgeTwoCircles :
    IsEmpty (HSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) :=
  ⟨fun _ ↦ not_isAbelianSpace_wedgeTwoCircles inferInstance⟩

end TauCeti.Examples.AbelianSpace
