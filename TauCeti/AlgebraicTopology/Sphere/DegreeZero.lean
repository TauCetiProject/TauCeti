/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
import TauCeti.AlgebraicTopology.Sphere.PointedMap
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Self-maps of a sphere of degree zero

A self-map `u` of the sphere `Sⁿ⁺²`, of dimension at least two, has degree zero exactly when it is
null-homotopic (`TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic`). This is Hopf's
theorem in degree zero. By the Hurewicz theorem `u` is null-homotopic exactly when it induces zero
on `Hₙ₊₂(Sⁿ⁺²; ℤ)` (`ContinuousMap.nullhomotopic_iff_singularHomologyMap_eq_zero`), and `u` acts on
this infinite cyclic group by multiplication by its degree.

## Main results

* `TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic`: a self-map of `Sⁿ⁺²` has degree
  zero exactly when it is null-homotopic.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §7 (Hopf's theorem that maps to a sphere are classified by degree).
* H. Hopf, *Abbildungsklassen `n`-dimensionaler Mannigfaltigkeiten*, Math. Ann. 96 (1927),
  209–224.
-/

public section

open Metric Module

namespace TauCeti

namespace HomologicalOrientation

variable {n : ℕ}

/-- **Hopf's theorem in degree zero.** A self-map of the sphere `Sⁿ⁺²` has degree zero exactly when
it is null-homotopic. -/
theorem degree_eq_zero_iff_nullhomotopic
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (n + 2))) (n + 2))
    (u : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)) :
    o.degree o finrank_euclideanSpace_fin u = 0 ↔ u.Nullhomotopic := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  -- By the Hurewicz theorem `u` is null-homotopic exactly when it is zero on homology.
  have hnull : u.Nullhomotopic ↔ ContinuousMap.singularHomologyMap ℤ (n + 2) u = 0 :=
    ContinuousMap.nullhomotopic_iff_singularHomologyMap_eq_zero fun k hk ↦
      subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _
  rw [hnull, ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map]
  -- `u` acts on the homology of the sphere with coefficients `ULift ℤ` by multiplication by its
  -- degree. The singular homology functor is by definition the homology of the singular
  -- simplicial set, so its map on `u` is the homology map of `TopCat.toSSet.map (TopCat.ofHom u)`.
  have hu (γ) : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom u))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 2)).hom γ =
        o.degree o finrank_euclideanSpace_fin u • γ :=
    o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin u γ
  constructor
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := (uliftIntHomologyIso (TopCat.of _) (n + 2)).toLinearEquiv.surjective x
    refine (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2) y).1 ?_
    rw [hu, h, zero_smul]
  · intro h
    have h₀ := (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2)
      (o.fundamentalClass finrank_euclideanSpace_fin)).2 (LinearMap.congr_fun h _)
    refine (o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective ?_
    rw [fundamentalClassEquiv_apply, map_zero, ← hu, h₀]

end HomologicalOrientation

end TauCeti
