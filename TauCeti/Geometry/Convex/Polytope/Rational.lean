/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Int
public import TauCeti.Geometry.Convex.Polytope.Lattice

/-!
# Rational polytopes

Let `L : Submodule ℤ E` be a subgroup of a module `E` over an ordered semiring `𝕜`. A point of `E`
is *rational* for `L` if a positive natural multiple of it lies in `L`, that is, if it lies in the
saturation `L.toAddSubmonoid.nsmulSaturation`. A *rational polytope* is the convex hull of finitely
many rational points. For the lattice `ℤ^ι` in `ℝ^ι`, with `ι` finite, the rational points are the
vectors with rational coordinates.

The rational points also form the saturation of `L` by the nonzero integers, so the rational
polytopes for `L` are the lattice polytopes for that saturation.

A real polytope is a rational polytope exactly when its vertices are rational points.

## Main definitions

* `Submodule.IsRationalPolytope 𝕜 L P`: the set `P` is the convex hull of a finite set of rational
  points for `L`.

## Main statements

* `Submodule.isRationalPolytope_iff_isLatticePolytope_saturation`: the rational polytopes for `L`
  are the lattice polytopes for the saturation of `L`.
* `Submodule.IsLatticePolytope.isRationalPolytope`: lattice polytopes are rational polytopes.
* `Submodule.IsRationalPolytope.finite_inter`: for `[L.IsLattice 𝕜]` over an Archimedean field, a
  rational polytope contains finitely many lattice points.
* `Submodule.isRationalPolytope_iff_extremePoints_subset`: the rational polytopes are the convex
  polytopes with rational vertices.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 4.6.2.
-/

public section

open scoped Pointwise

namespace Submodule

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P : Set E}

section Semiring

variable [Semiring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]

variable (𝕜) in
/-- A rational polytope for `L` is the convex hull of a finite set of points that have a positive
natural multiple in `L`. The empty set is a rational polytope. -/
def IsRationalPolytope (L : Submodule ℤ E) (P : Set E) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ L.toAddSubmonoid.nsmulSaturation ∧ convexHull 𝕜 (S : Set E) = P

/-- The characterization of rational polytopes as convex hulls of finite sets of rational
points. -/
theorem isRationalPolytope_iff : L.IsRationalPolytope 𝕜 P ↔
    ∃ S : Finset E, (S : Set E) ⊆ L.toAddSubmonoid.nsmulSaturation ∧
      convexHull 𝕜 (S : Set E) = P := Iff.rfl

/-- The convex hull of a finite set of rational points is a rational polytope. -/
theorem _root_.Set.Finite.isRationalPolytope_convexHull (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] {S : Set E} (hS : S.Finite) (hSL : S ⊆ L.toAddSubmonoid.nsmulSaturation) :
    L.IsRationalPolytope 𝕜 (convexHull 𝕜 S) :=
  ⟨hS.toFinset, by simpa using hSL, by simp⟩

/-- A lattice polytope is a rational polytope. -/
theorem IsLatticePolytope.isRationalPolytope (hP : L.IsLatticePolytope 𝕜 P) :
    L.IsRationalPolytope 𝕜 P := by
  obtain ⟨S, hSL, rfl⟩ := isLatticePolytope_iff.1 hP
  exact S.finite_toSet.isRationalPolytope_convexHull 𝕜
    (hSL.trans L.toAddSubmonoid.le_nsmulSaturation)

/-- A rational polytope for `L` is a lattice polytope for the saturation of `L` by the nonzero
integers. -/
theorem isRationalPolytope_iff_isLatticePolytope_saturation :
    L.IsRationalPolytope 𝕜 P ↔ (saturation (nonZeroDivisors ℤ) L).IsLatticePolytope 𝕜 P := by
  rw [isRationalPolytope_iff, isLatticePolytope_iff, ← coe_toAddSubmonoid,
    toAddSubmonoid_saturation_nonZeroDivisors_int]

/-- The empty set is a rational polytope. -/
@[simp]
theorem isRationalPolytope_empty : L.IsRationalPolytope 𝕜 (∅ : Set E) :=
  isLatticePolytope_empty.isRationalPolytope

/-- A point is a rational polytope exactly when it is a rational point. -/
@[simp]
theorem isRationalPolytope_singleton_iff {x : E} :
    L.IsRationalPolytope 𝕜 {x} ↔ x ∈ L.toAddSubmonoid.nsmulSaturation := by
  rw [isRationalPolytope_iff_isLatticePolytope_saturation, isLatticePolytope_singleton_iff,
    ← mem_toAddSubmonoid, toAddSubmonoid_saturation_nonZeroDivisors_int]

namespace IsRationalPolytope

/-- A rational polytope is convex. -/
theorem convex (hP : L.IsRationalPolytope 𝕜 P) : Convex 𝕜 P :=
  (isRationalPolytope_iff_isLatticePolytope_saturation.1 hP).convex

/-- A rational polytope is the convex hull of its rational points. -/
theorem convexHull_inter_eq (hP : L.IsRationalPolytope 𝕜 P) :
    convexHull 𝕜 (P ∩ L.toAddSubmonoid.nsmulSaturation) = P := by
  rw [← toAddSubmonoid_saturation_nonZeroDivisors_int, coe_toAddSubmonoid]
  exact (isRationalPolytope_iff_isLatticePolytope_saturation.1 hP).convexHull_inter_eq

/-- The dilates of a rational polytope by natural numbers are rational polytopes. -/
theorem natCast_smul (hP : L.IsRationalPolytope 𝕜 P) (c : ℕ) :
    L.IsRationalPolytope 𝕜 ((c : 𝕜) • P) :=
  isRationalPolytope_iff_isLatticePolytope_saturation.2
    ((isRationalPolytope_iff_isLatticePolytope_saturation.1 hP).natCast_smul c)

end IsRationalPolytope

end Semiring

namespace IsRationalPolytope

/-- An affine map that sends the rational points for `L` to rational points for `M` sends rational
polytopes for `L` to rational polytopes for `M`. -/
theorem image {F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {M : Submodule ℤ F} (hP : L.IsRationalPolytope 𝕜 P) (f : E →ᵃ[𝕜] F)
    (hf : Set.MapsTo f L.toAddSubmonoid.nsmulSaturation M.toAddSubmonoid.nsmulSaturation) :
    M.IsRationalPolytope 𝕜 (f '' P) := by
  simp only [← toAddSubmonoid_saturation_nonZeroDivisors_int, coe_toAddSubmonoid] at hf
  exact isRationalPolytope_iff_isLatticePolytope_saturation.2
    ((isRationalPolytope_iff_isLatticePolytope_saturation.1 hP).image f hf)

/-- For a lattice `L` over an Archimedean field, a rational polytope contains finitely many lattice
points. -/
theorem finite_inter [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Archimedean 𝕜]
    [Module 𝕜 E] [L.IsLattice 𝕜] (hP : L.IsRationalPolytope 𝕜 P) : (P ∩ L).Finite := by
  obtain ⟨S, -, rfl⟩ := hP
  exact S.finite_toSet.finite_convexHull_inter 𝕜 L

end IsRationalPolytope

section Real

variable [Module ℝ E]

/-- A rational polytope is a convex polytope. -/
theorem IsRationalPolytope.isConvexPolytope (hP : L.IsRationalPolytope ℝ P) :
    P.IsConvexPolytope :=
  (isRationalPolytope_iff_isLatticePolytope_saturation.1 hP).isConvexPolytope

/-- A set is a rational polytope exactly when it is a convex polytope whose vertices are rational
points. -/
theorem isRationalPolytope_iff_extremePoints_subset :
    L.IsRationalPolytope ℝ P ↔
      P.IsConvexPolytope ∧ P.extremePoints ℝ ⊆ L.toAddSubmonoid.nsmulSaturation := by
  rw [isRationalPolytope_iff_isLatticePolytope_saturation,
    isLatticePolytope_iff_extremePoints_subset, ← coe_toAddSubmonoid,
    toAddSubmonoid_saturation_nonZeroDivisors_int]

end Real

end Submodule
