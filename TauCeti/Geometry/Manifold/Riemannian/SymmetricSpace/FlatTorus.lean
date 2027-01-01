/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic
import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Covering
import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Euclidean

/-!
# Flat tori as Riemannian symmetric spaces

Let `L` be a discrete subgroup of a Euclidean space `E`, and give `E / L` the flat metric descended
from `E`. The point reflection `x ↦ 2 p - x` maps cosets of `L` to cosets of `L`, so it descends to
a symmetry of `E / L` at the class of `p`. Hence `E / L` is a Riemannian symmetric space. If `L` is
a lattice, `E / L` is a flat torus.

## Main results

* `Submodule.exists_isSymmetryAt_flatQuotient_mk`: the symmetry of `E / L` at the class of `p` is
  the descended point reflection.
* `Submodule.isRiemannianSymmetricSpace_flatQuotient`: the flat quotient `E / L` is a Riemannian
  symmetric space.
* `TauCeti.FlatTorus.isRiemannianSymmetricSpace`: the flat torus `ℝⁿ / ℤⁿ` is a Riemannian symmetric
  space.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*.
-/

public section

open TauCeti
open scoped Manifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- **The point reflection `x ↦ 2 p - x` descends to a symmetry of the flat quotient `E / L`** at
the class of `p`. -/
theorem exists_isSymmetryAt_flatQuotient_mk (p : E) :
    ∃ Ψ : Isom 𝓘(ℝ, E) (FlatQuotient L), Ψ.IsSymmetryAt (EuclideanAddOrbitSpace.mk L E p) ∧
      ∀ x, Ψ (EuclideanAddOrbitSpace.mk L E x) =
        EuclideanAddOrbitSpace.mk L E ((2 : ℝ) • p - x) := by
  have hrefl (x : E) :
      (AffineIsometryEquiv.pointReflection ℝ p).toRiemannianIsometry x = (2 : ℝ) • p - x := by
    simp only [AffineIsometryEquiv.coe_toRiemannianIsometry,
      AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    module
  obtain ⟨Ψ, hΨ, h⟩ := (isSymmetryAt_pointReflection p).exists_descend
    (EuclideanAddOrbitSpace.mk_surjective L)
    (EuclideanAddOrbitSpace.isLocalRiemannianIsometry_mk L) fun x y hxy ↦ by
      rw [EuclideanAddOrbitSpace.mk_eq_mk_iff, mem_orbit_iff_sub_mem] at hxy ⊢
      rw [hrefl, hrefl, sub_sub_sub_cancel_left, ← neg_sub]
      exact L.neg_mem hxy
  exact ⟨Ψ, hΨ, fun x ↦ (congrFun h x).trans (congrArg _ (hrefl x))⟩

/-- **The quotient of a Euclidean space by a discrete subgroup is a Riemannian symmetric space** for
the flat metric. If the subgroup is a lattice, the quotient is a flat torus. -/
instance isRiemannianSymmetricSpace_flatQuotient :
    IsRiemannianSymmetricSpace 𝓘(ℝ, E) (FlatQuotient L) where
  exists_isSymmetryAt := (EuclideanAddOrbitSpace.mk_surjective L).forall.2 fun p ↦
    let ⟨Ψ, hΨ, _⟩ := L.exists_isSymmetryAt_flatQuotient_mk p
    ⟨Ψ, hΨ⟩

end Submodule

/-- **The flat torus `ℝⁿ / ℤⁿ` is a Riemannian symmetric space.** -/
instance TauCeti.FlatTorus.isRiemannianSymmetricSpace (n : ℕ) :
    IsRiemannianSymmetricSpace (𝓡 n) (FlatTorus n) :=
  .of_riemannianIsometry (FlatTorus.riemannianIsometryFlatQuotient n).symm
