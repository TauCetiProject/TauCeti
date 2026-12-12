/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Algebra-valued points of group schemes

Restricting group-valued Yoneda along relative spectrum gives a group-valued functor on
commutative algebras. The group law is supplied by the native group object, rather than a
chosen coordinate presentation. The value-algebra map is relative-spectrum precomposition.

This is `CategoryTheory.yonedaGrp` restricted along relative spectrum. It is defined
for arbitrary group schemes, without affineness, smoothness or finite type.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti

universe u

namespace GroupScheme

/-- The group-valued functor of algebra-valued points of a group scheme over `Spec R`.
A value-algebra morphism acts by precomposition with its relative spectrum map. -/
noncomputable abbrev algebraPointsFunctor (R : Type u) [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) : CommAlgCat.{u} R ⥤ GrpCat.{u} :=
  (opOp (CommAlgCat.{u} R) ⋙ (algSpec (CommRingCat.of R)).op) ⋙ yonedaGrp.obj G

/-- The value of the algebra-points functor is the group of relative scheme morphisms. -/
theorem algebraPointsFunctor_obj (R : Type u) [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) (A : CommAlgCat.{u} R) :
    (algebraPointsFunctor R G).obj A =
      GrpCat.of ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.X) :=
  (rfl)

/-- The map on algebra-valued points is precomposition with relative spectrum. -/
theorem algebraPointsFunctor_map_apply (R : Type u) [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.X) :
    (algebraPointsFunctor R G).map f p =
      (Spec.map (CommRingCat.ofHom f.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p :=
  (rfl)

/-- An automorphism of the value algebra acts on the group of points. This is the
Galois action when the value algebra is a separable closure of the ground field. -/
noncomputable def algebraPointsMulAut (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (G : Grp (Over (Spec (.of R)))) :
    (B ≃ₐ[R] B) →* MulAut ((algebraPointsFunctor R G).obj (CommAlgCat.of R B)) where
  toFun σ := ((algebraPointsFunctor R G).mapIso (CommAlgCat.isoMk σ)).groupIsoToMulEquiv
  map_one' := by
    let F := algebraPointsFunctor R G
    have hid : (CommAlgCat.isoMk (1 : B ≃ₐ[R] B)).hom = 𝟙 (CommAlgCat.of R B) := by
      -- The identity algebra automorphism acts as the identity on elements.
      ext a
      rfl
    apply MulEquiv.ext
    intro x
    -- The action is the forward map of the image of the algebra isomorphism.
    change F.map (CommAlgCat.isoMk (1 : B ≃ₐ[R] B)).hom x = x
    rw [hid, F.map_id, GrpCat.id_apply]
  map_mul' σ τ := by
    let F := algebraPointsFunctor R G
    have hcomp : (CommAlgCat.isoMk (σ * τ)).hom =
        (CommAlgCat.isoMk τ).hom ≫ (CommAlgCat.isoMk σ).hom := by
      -- Multiplication applies the right-hand automorphism first.
      ext a
      rfl
    apply MulEquiv.ext
    intro x
    -- Unfold the forward maps so that functoriality applies to the algebra maps.
    change F.map (CommAlgCat.isoMk (σ * τ)).hom x =
      F.map (CommAlgCat.isoMk σ).hom (F.map (CommAlgCat.isoMk τ).hom x)
    rw [hcomp, F.map_comp, GrpCat.comp_apply]

/-- An algebra automorphism acts by precomposition with its relative spectrum map. -/
@[simp↓]
theorem algebraPointsMulAut_apply (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (G : Grp (Over (Spec (.of R)))) (σ : B ≃ₐ[R] B)
    (p : (Spec (.of B)).asOver (Spec (.of R)) ⟶ G.X) :
    algebraPointsMulAut R B G σ p =
      (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)).asOver (Spec (.of R)) ≫ p :=
  algebraPointsFunctor_map_apply R G (CommAlgCat.isoMk σ).hom p

end GroupScheme

end TauCeti
