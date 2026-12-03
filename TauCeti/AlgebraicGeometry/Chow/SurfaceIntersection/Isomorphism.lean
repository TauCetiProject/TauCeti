/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# The surface intersection pairing and the boundary lattice under isomorphisms

The surface intersection number is defined by Euler characteristics of line bundles, so it is
preserved by pullback along an isomorphism of schemes over the ground field `k`. Consequently an
isomorphism `e : X ≅ X'` of integral projective schemes of dimension at most two over `k` with
factorial local rings, such as smooth projective surfaces, induces an isometry
`Pic(X') ≃ Pic(X)` of their intersection forms.

This file shows that the isometry transports the lattices attached to a Weil divisor `Y'` on `X'`
(`TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary`) to those of its pullback
`Y = e^* Y'`, so that they are invariants of the pair `(X', Y')` up to isomorphism of pairs:

* the boundary lattice `R_∂` spanned by the classes of the components of `Y'`;
* its orthogonal complement `R_∂^⊥`;
* the class `δ = [Y']`, and with it the condition `δ ∈ R_∂^⊥` that `Y'` meets each of its
  components trivially;
* the intersection matrix `(Dᵢ · Dⱼ)` of a family of prime divisors.

Restriction of the boundary lattice to `R_∂` of the restricted divisor holds more generally along
any open immersion `j : U ⟶ X`, where the components of `Y` that miss `U` contribute nothing.

## Main declarations

* `Chow.classIntersectionNumber_pullback_of_isIso`: pullback along an isomorphism over `k`
  preserves the surface intersection number.
* `Chow.pullbackIsometryEquiv`: the isometry of intersection forms induced by an isomorphism.
* `Chow.boundaryLattice_pullback`: restricting a Weil divisor along an open immersion restricts
  its boundary lattice.
* `Chow.map_boundaryLattice_pullbackIsometryEquiv`,
  `Chow.map_orthogonal_boundaryLattice_pullbackIsometryEquiv` and
  `Chow.pullbackIsometryEquiv_weilToLineBundleClassHom`: the isometry carries `R_∂`, `R_∂^⊥` and
  `δ` of `Y'` to those of `e^* Y'`.
* `Chow.primeIntersectionMatrix_mapOfIsOpenImmersion`: the intersection matrix of a family of
  prime divisors is invariant under isomorphism.

## References

* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), Definition 1.1 and Proposition 1.2.
* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §2.
* The invariance of the intersection pairing and of the boundary orthogonal under isomorphism is
  adapted from
  [QPainleve's surface isomorphism results](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Isomorphism.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

section Pairing

variable (k : Type u) [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))]

/-- Pullback along an isomorphism of schemes over `k` preserves the surface intersection number
of two line-bundle classes. -/
@[simp]
theorem classIntersectionNumber_pullback_of_isIso (f : X ⟶ X') [IsIso f]
    [f.IsOver (Spec (.of k))] (a b : LineBundleClass X') :
    classIntersectionNumber k X (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) =
      classIntersectionNumber k X' a b := by
  rw [classIntersectionNumber_eq, classIntersectionNumber_eq,
    ← LineBundleClass.pullback_one f, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul]
  simp only [LineBundleClass.eulerCharBelow_pullback_of_isIso]

/-- Pullback along an isomorphism of schemes over `k` preserves the surface intersection number
of two invertible sheaves. -/
theorem intersectionNumber_pullback_of_isIso (f : X ⟶ X') [IsIso f] [f.IsOver (Spec (.of k))]
    (L M : InvertibleSheaf X') :
    intersectionNumber k X ((InvertibleSheaf.pullback f).obj L)
        ((InvertibleSheaf.pullback f).obj M) = intersectionNumber k X' L M := by
  simpa only [LineBundleClass.pullback_mk, classIntersectionNumber_mk_mk] using
    classIntersectionNumber_pullback_of_isIso k f (LineBundleClass.mk L) (LineBundleClass.mk M)

end Pairing

section Isometry

variable (k : Type u) [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [X'.IsProjectiveOver k]
  [IsIntegral X'] [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
  (e : X ≅ X') [e.hom.IsOver (Spec (.of k))] (hX : topologicalKrullDim X ≤ 2)
  (hX' : topologicalKrullDim X' ≤ 2)

/-- An isomorphism `e : X ≅ X'` over `k` of integral projective schemes of dimension at most two
with factorial local rings induces, by pullback along `e.hom`, an isometry from the intersection
form on `Pic(X')` to the intersection form on `Pic(X)`. -/
def pullbackIsometryEquiv :
    (classIntersectionForm k hX').IsometryEquiv (classIntersectionForm k hX) where
  toLinearEquiv := (LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv
  map_app' a b := by
    simp only [LinearEquiv.toFun_eq_coe, AddEquiv.coe_toIntLinearEquiv,
      MulEquiv.toAdditive_apply_apply, LineBundleClass.pullbackEquiv_apply,
      classIntersectionForm_apply, toMul_ofMul, classIntersectionNumber_pullback_of_isIso]

/-- The isometry induced by `e` sends a line-bundle class to its pullback along `e.hom`. -/
@[simp]
theorem pullbackIsometryEquiv_apply (a : Additive (LineBundleClass X')) :
    pullbackIsometryEquiv k e hX hX' a =
      Additive.ofMul (LineBundleClass.pullback e.hom a.toMul) :=
  congrArg Additive.ofMul (LineBundleClass.pullbackEquiv_apply e a.toMul)

end Isometry

section Boundary

variable {U X : Scheme.{u}} [IsLocallyNoetherian U] [∀ x : U, IsDomain (U.presheaf.stalk x)]
  [∀ x : U, UniqueFactorizationMonoid (U.presheaf.stalk x)] [IsLocallyNoetherian X]
  [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion `j : U ⟶ X` maps the boundary lattice of a Weil divisor
`Y` on `X` onto the boundary lattice of the restriction of `Y` to `U`: the classes of the
components of `Y` meeting `U` restrict to the classes of the components of the restriction, and
those of the other components restrict to zero. -/
theorem boundaryLattice_pullback (Y : SchemeWeilDivisor X) :
    boundaryLattice
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) Y) =
      (boundaryLattice Y).map (LineBundleClass.pullbackHom j).toAdditive.toIntLinearMap := by
  refine le_antisymm (boundaryLattice_le_iff.mpr fun y hy ↦ ?_)
    (Submodule.map_le_iff_le_comap.mpr (boundaryLattice_le_iff.mpr fun η hη ↦ ?_))
  · rw [WeilDivisor.mem_support_pullback] at hy
    refine ⟨_, ofMul_primeDivisorClass_mem_boundaryLattice hy, ?_⟩
    simp
  · rw [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      toMul_ofMul, LineBundleClass.pullbackHom_apply]
    by_cases hη' : η ∈ Set.range (CodimensionOnePoint.mapOfIsOpenImmersion j)
    · obtain ⟨y, rfl⟩ := hη'
      rw [LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion]
      exact ofMul_primeDivisorClass_mem_boundaryLattice
        ((WeilDivisor.mem_support_pullback _).mpr hη)
    · rw [LineBundleClass.pullback_primeDivisorClass_eq_one_of_notMem_range j
        (mt (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion j).mpr hη'), ofMul_one]
      exact zero_mem _

end Boundary

section BoundaryIsometry

variable (k : Type u) [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [X'.IsProjectiveOver k]
  [IsIntegral X'] [IsNoetherian X'] [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
  (e : X ≅ X') [e.hom.IsOver (Spec (.of k))] (hX : topologicalKrullDim X ≤ 2)
  (hX' : topologicalKrullDim X' ≤ 2)

/-- The isometry induced by `e : X ≅ X'` maps the boundary lattice of a Weil divisor `Y'` on `X'`
onto the boundary lattice of its pullback `e^* Y'`. -/
theorem map_boundaryLattice_pullbackIsometryEquiv (Y' : SchemeWeilDivisor X') :
    (boundaryLattice Y').map (pullbackIsometryEquiv k e hX hX' : _ →ₗ[ℤ] _) =
      boundaryLattice
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y') := by
  rw [boundaryLattice_pullback e.hom]
  refine SetLike.coe_injective ?_
  simp only [Submodule.map_coe]
  exact congrArg (· '' _) (funext fun a ↦ by simp)

/-- The isometry induced by `e : X ≅ X'` sends the class `δ = [Y']` of a Weil divisor `Y'` on `X'`
to the class of its pullback `e^* Y'`. -/
theorem pullbackIsometryEquiv_weilToLineBundleClassHom (Y' : SchemeWeilDivisor X') :
    pullbackIsometryEquiv k e hX hX' (Scheme.CartierDivisor.weilToLineBundleClassHom X' Y') =
      Scheme.CartierDivisor.weilToLineBundleClassHom X
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y') := by
  rw [pullbackIsometryEquiv_apply]
  exact LineBundleClass.pullback_weilToLineBundleClassHom e.hom Y'

/-- A class lies in the orthogonal complement `R_∂^⊥` of the boundary lattice of a Weil divisor
`Y'` on `X'` exactly when its image under the isometry induced by `e : X ≅ X'` lies in the
orthogonal complement of the boundary lattice of `e^* Y'`. -/
theorem pullbackIsometryEquiv_mem_orthogonal_boundaryLattice_iff (Y' : SchemeWeilDivisor X')
    (a : Additive (LineBundleClass X')) :
    pullbackIsometryEquiv k e hX hX' a ∈ (classIntersectionForm k hX).orthogonal (boundaryLattice
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y')) ↔
      a ∈ (classIntersectionForm k hX').orthogonal (boundaryLattice Y') := by
  have hsurj : Function.Surjective (CodimensionOnePoint.mapOfIsOpenImmersion e.hom) := fun η ↦
    (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion e.hom).mpr (e.hom.surjective η)
  rw [mem_orthogonal_boundaryLattice_iff, mem_orthogonal_boundaryLattice_iff, hsurj.forall]
  simp only [WeilDivisor.mem_support_pullback, pullbackIsometryEquiv_apply, toMul_ofMul,
    ← classIntersectionNumber_pullback_of_isIso k e.hom,
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion]

/-- The isometry induced by `e : X ≅ X'` maps the orthogonal complement `R_∂^⊥` of the boundary
lattice of a Weil divisor `Y'` on `X'` onto that of its pullback `e^* Y'`. -/
theorem map_orthogonal_boundaryLattice_pullbackIsometryEquiv (Y' : SchemeWeilDivisor X') :
    ((classIntersectionForm k hX').orthogonal (boundaryLattice Y')).map
        (pullbackIsometryEquiv k e hX hX' : _ →ₗ[ℤ] _) =
      (classIntersectionForm k hX).orthogonal (boundaryLattice
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y')) := by
  ext x
  rw [Submodule.mem_map_equiv]
  obtain ⟨a, rfl⟩ := (pullbackIsometryEquiv k e hX hX').toLinearEquiv.surjective x
  rw [LinearEquiv.symm_apply_apply, LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv]
  exact (pullbackIsometryEquiv_mem_orthogonal_boundaryLattice_iff k e hX hX' Y' a).symm

/-- A Weil divisor `Y'` on `X'` meets each of its components trivially, that is its class lies in
`R_∂^⊥`, exactly when its pullback along an isomorphism `e : X ≅ X'` over `k` does. -/
theorem weilToLineBundleClassHom_pullback_mem_orthogonal_boundaryLattice_iff
    (Y' : SchemeWeilDivisor X') :
    Scheme.CartierDivisor.weilToLineBundleClassHom X
        (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y') ∈
        (classIntersectionForm k hX).orthogonal (boundaryLattice
          (WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective e.hom) Y')) ↔
      Scheme.CartierDivisor.weilToLineBundleClassHom X' Y' ∈
        (classIntersectionForm k hX').orthogonal (boundaryLattice Y') := by
  rw [← pullbackIsometryEquiv_weilToLineBundleClassHom k e hX hX',
    pullbackIsometryEquiv_mem_orthogonal_boundaryLattice_iff]

end BoundaryIsometry

section Matrix

variable (k : Type u) [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))] [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [IsLocallyNoetherian X']
  [∀ x : X', IsDomain (X'.presheaf.stalk x)]
  [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]

/-- The intersection matrix `(Dᵢ · Dⱼ)` of a family of prime divisors is unchanged when the
family is transported along an isomorphism of schemes over `k`. -/
@[simp]
theorem primeIntersectionMatrix_mapOfIsOpenImmersion (f : X ⟶ X') [IsIso f]
    [f.IsOver (Spec (.of k))] {ι : Type*} (p : ι → CodimensionOnePoint X) :
    primeIntersectionMatrix k (fun i ↦ CodimensionOnePoint.mapOfIsOpenImmersion f (p i)) =
      primeIntersectionMatrix k p := by
  ext i j
  rw [primeIntersectionMatrix_apply, primeIntersectionMatrix_apply,
    ← classIntersectionNumber_pullback_of_isIso k f,
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion,
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion]

end Matrix

end TauCeti.AlgebraicGeometry.Chow
