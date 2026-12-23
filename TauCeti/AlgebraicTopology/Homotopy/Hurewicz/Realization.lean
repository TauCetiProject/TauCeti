/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Sphere maps inducing integral homology isomorphisms

For an `(n + 1)`-connected space `X`, a based map `Sⁿ⁺² → X` induces an isomorphism on
`Hₙ₊₂` exactly when it takes the tautological sphere class to a free generator of `πₙ₊₂(X)`.
If the homology of `X` vanishes above that dimension, the same test detects an isomorphism
in every degree. This gives the homological input to Whitehead's theorem for recognizing
homotopy spheres.

The sphere is `TopCat.sphere` and its tautological loop is `TauCeti.diskBoundaryGenLoop`.
Every based homotopy class is the image of this loop's class under a based sphere map.
Using its Hurewicz image as the generator avoids a choice of sign for the sphere orientation.

## References

* A. Hatcher, *Algebraic Topology*, Theorem 4.32 and Corollary 4.33.
-/

public section

open AlgebraicTopology CategoryTheory Limits TauCeti

universe u

variable {X : TopCat.{u}} {x : X} {n : ℕ}

open Topology.Homotopy in
/-- Every class in `πₙ(X, x)` is the image of the tautological sphere class under a based
map `Sⁿ → X`, including in degree zero where the class specifies a path component. -/
theorem HomotopyGroup.exists_sphere_map_mk_diskBoundaryGenLoop_eq
    (a : HomotopyGroup (Fin n) X x) :
    ∃ (f : TopCat.sphere n ⟶ X) (hf : f (diskBoundaryNorthPole n) = x),
      HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop n⟧ = a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  -- The factorization of a generalized loop uses the disk boundary defining `TopCat.sphere`.
  unfold TopCat.sphere
  rcases eq_or_ne n 0 with rfl | hn
  · -- The zero-cube hits the negative pole, leaving the positive pole for the basepoint.
    have hN : diskBoundaryNorthPole.{u} 0 = spherePlus := by
      apply diskBoundary_one_ext
      simp [coe_sphereNorthPole]
    refine ⟨arcAttachingMap (Y := X) (p 0) x, by rw [hN, arcAttachingMap_spherePlus], ?_⟩
    rw [HomotopyGroup.map_mk]
    congr 1
    apply GenLoop.ext
    intro y
    have hS : diskBoundaryGenLoop.{u} 0 y = sphereMinus := by
      refine (eq_sphereMinus_or_eq_spherePlus _).resolve_right fun h ↦ ?_
      rw [← hN] at h
      simpa [sphereGenLoop_apply, cubeToSphere_eq_sphereNorthPole_iff, Cube.boundary_eq_empty]
        using congrArg ULift.down h
    rw [GenLoop.map_apply, hS, Subsingleton.elim y 0]
    exact arcAttachingMap_sphereMinus (Y := X) _ _
  · have : NeZero n := ⟨hn⟩
    refine ⟨GenLoop.diskBoundaryMap p, GenLoop.diskBoundaryMap_diskBoundaryNorthPole p, ?_⟩
    rw [HomotopyGroup.map_mk, GenLoop.map_diskBoundaryMap_diskBoundaryGenLoop]

namespace TopCat.Hom

/-- A based sphere map into an `(n + 1)`-connected space is an integral homology isomorphism
in degree `n + 2` exactly when the image of the tautological loop freely generates `πₙ₊₂`. -/
theorem isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom
    (f : TopCat.sphere (n + 2) ⟶ X) (hf : f (diskBoundaryNorthPole (n + 2)) = x)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map f) ↔
      Function.Bijective (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x))
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop (n + 2)⟧))) := by
  -- The tautological loop is typed on the disk boundary, the definition of `TopCat.sphere`.
  unfold TopCat.sphere at f hf ⊢
  rw [HomotopyGroup.map_mk, ← HomotopyGroup.isIso_hurewicz_ulift_iff_bijective_zmultiplesHom hX]
  rw [GenLoop.hurewicz_map, TopCat.ofHom_hom, isIso_comp_left_iff]

/-- If `X` is `(n + 1)`-connected with no integral homology above degree `n + 2`, a sphere
map into `X` is an integral homology isomorphism in all degrees exactly when its based class
freely generates `πₙ₊₂(X, x)`. -/
theorem forall_isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom
    (f : TopCat.sphere (n + 2) ⟶ X) (hf : f (diskBoundaryNorthPole (n + 2)) = x)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hgt : ∀ k > n + 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X)) :
    (∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map f)) ↔
      Function.Bijective (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x))
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop (n + 2)⟧))) := by
  rw [← f.isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom hf hX]
  refine ⟨fun h ↦ h _, fun h k ↦ ?_⟩
  cases k with
  | zero =>
    have : PathConnectedSpace X :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hX 0 (by omega))
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε _ f)
  | succ k =>
    by_cases hk : k + 1 = n + 2
    · rwa [hk]
    refine (isZero_singularHomologyFunctor_topCatSphere_of_ne _ hk).isIso ?_ _
    rcases lt_or_gt_of_ne hk with hlt | hgt'
    · exact isZero_singularHomologyFunctor_ulift_of_subsingleton_homotopyGroup hX ℤ
        k.succ_ne_zero hlt
    · exact hgt _ hgt'

end TopCat.Hom
