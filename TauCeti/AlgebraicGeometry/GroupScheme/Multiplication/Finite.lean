/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Finite multiplication on group schemes

On a proper commutative group scheme, multiplication by an integer invertible on the
base is finite since it is proper and formally unramified.

Finiteness of multiplication by an integer can be tested on either side of a finite surjective
homomorphism, for instance of an isogeny, if multiplication on the target is locally of finite type.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Multiplication by an invertible integer on a proper commutative group scheme
is finite. -/
theorem isFinite_zpow_id_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [IsProper G.hom] {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (𝟙 G ^ n).left := by
  have := formallyUnramified_zpow_id_left_of_isUnit G hn
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- **Finiteness of multiplication along a finite surjective homomorphism.** Let `f : G ⟶ H` be a
finite and surjective homomorphism of group schemes over `S`, for instance an isogeny, such that the
`n`-th power map of `H` is locally of finite type. Then the `n`-th power map of `H` is finite if and
only if that of `G` is. -/
theorem isFinite_zpow_id_left_iff_of_isFinite_of_surjective {S : Scheme.{u}} {G H : Over S}
    [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] [IsFinite f.left] [Surjective f.left] (n : ℤ)
    [LocallyOfFiniteType (𝟙 H ^ n).left] : IsFinite (𝟙 H ^ n).left ↔ IsFinite (𝟙 G ^ n).left := by
  have h : f ≫ (𝟙 H ^ n) = (𝟙 G ^ n) ≫ f := by
    rw [GrpObj.comp_zpow, GrpObj.zpow_comp, Category.comp_id, Category.id_comp]
  exact IsFinite.iff_of_commSq (congrArg Over.Hom.left h)

end TauCeti.GroupScheme
