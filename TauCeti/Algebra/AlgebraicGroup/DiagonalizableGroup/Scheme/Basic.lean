/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType

/-!
# Diagonalizable group schemes

For a commutative ring `R` and a finitely generated commutative group `G`, the group algebra
`R[G]` is a finite-type commutative Hopf algebra. Applying relative spectrum gives the affine
group scheme

`D(G) = Spec R[G]`

over `Spec R`. A homomorphism `G ⟶ H` induces the coordinate morphism `R[G] ⟶ R[H]`,
so relative spectrum reverses its direction and gives `D(H) ⟶ D(G)`. This file packages
that assignment as a functor from the opposite of `FGCommGrpCat` to group objects in schemes
over `Spec R`.

Every resulting group scheme is affine and locally of finite type over the base. The functor
is faithful over a nontrivial base and full when the prime spectrum of the base is connected;
these facts are transported from the corresponding coordinate-ring results through the full
subcategory inclusion and Mathlib's fully faithful `hopfSpec` functor. In particular, it is
fully faithful over a base with connected prime spectrum.

The pinned `hopfSpec` construction requires its base ring and Hopf-algebra carrier to lie in
the same universe, so the scheme-level construction here uses `FGCommGrpCat.{u}` over a base
ring in `Type u`.

## Main declarations

* `TauCeti.DiagonalizableGroup.groupScheme`: the affine group scheme `D(G) = Spec R[G]`.
* `TauCeti.DiagonalizableGroup.groupSchemeMap`: the contravariant group-scheme morphism
  induced by a homomorphism of finitely generated commutative groups.
* `TauCeti.DiagonalizableGroup.schemeFunctor`: the functor `FGCommGrpCatᵒᵖ ⟶
  Grp (Over (Spec R))`.
* `TauCeti.DiagonalizableGroup.schemeFunctorIsoHopfSpec`: its factorization through the
  coordinate-ring functor and relative spectrum.
* `TauCeti.DiagonalizableGroup.isAffine_groupScheme`: `D(G)` is affine.
* `TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme`: `D(G) ⟶ Spec R` is
  locally of finite type.
* `TauCeti.DiagonalizableGroup.flat_groupScheme`: `D(G) ⟶ Spec R` is flat.
* `TauCeti.DiagonalizableGroup.isFinite_groupScheme`: `D(G) ⟶ Spec R` is finite when `G` is.
* `TauCeti.DiagonalizableGroup.isCommMonObj_groupScheme`: `D(G)` is a commutative group scheme, as
  are the objects of `schemeFunctor` and the finite-type bundle `finiteTypeGroupScheme`.
* `TauCeti.DiagonalizableGroup.finiteTypeGroupScheme`: `D(G)` bundled as a finite-type affine
  group scheme.
* `TauCeti.DiagonalizableGroup.finiteTypeGroupSchemeIso`: its comparison with the object produced
  by the finite-type Hopf/group-scheme anti-equivalence.
* `TauCeti.DiagonalizableGroup.schemeFunctor_faithful` and
  `TauCeti.DiagonalizableGroup.schemeFunctor_full`: faithfulness over a nontrivial base and
  fullness over a base with connected prime spectrum.
* `TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor`: the resulting fully faithful
  embedding over a base with connected prime spectrum.

## References

Milne, *Algebraic Groups*, Definition 12.7 and Theorems 12.8--12.9, describes diagonalizable
groups and their character groups. The affine group-scheme construction and its full
faithfulness use Mathlib's `AlgebraicGeometry.hopfSpec`; finite generation and the
coordinate-ring fullness and faithfulness are supplied by
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace DiagonalizableGroup

open AlgebraicGeometry MonObj MonoidalCategory

variable (R : Type u) [CommRing R]

/-- The affine group scheme `D(G) = Spec R[G]` represented by the group algebra of a finitely
generated commutative group `G`.

The same-universe restriction is imposed by Mathlib's current `hopfSpec` construction. -/
noncomputable def groupScheme (G : FGCommGrpCat.{u}) :
    Grp (Over (Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
    (Opposite.op (coordinateRing R G).obj)

/-- The diagonalizable group scheme is obtained by applying relative spectrum to its
coordinate Hopf algebra. -/
theorem groupScheme_def (G : FGCommGrpCat.{u}) :
    groupScheme R G =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (coordinateRing R G).obj) := by
  rfl

/-- The scheme underlying `D(G)` is the spectrum of the group algebra `R[G]`. -/
@[simp]
lemma groupScheme_X_left (G : FGCommGrpCat.{u}) :
    (groupScheme R G).X.left = Spec (CommRingCat.of (MonoidAlgebra R G)) := by
  simpa only [groupScheme] using
    hopfSpec_obj_X_left R (coordinateRing R G).obj

/-- A homomorphism `G ⟶ H` induces the contravariant group-scheme morphism
`D(H) ⟶ D(G)`. -/
noncomputable def groupSchemeMap {G H : FGCommGrpCat.{u}} (f : G ⟶ H) :
    groupScheme R H ⟶ groupScheme R G :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (coordinateMap R f).hom.op

/-- The morphism of diagonalizable group schemes is obtained by applying relative spectrum to
the coordinate Hopf-algebra morphism. -/
theorem groupSchemeMap_def {G H : FGCommGrpCat.{u}} (f : G ⟶ H) :
    groupSchemeMap R f =
      eqToHom (groupScheme_def R H) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (coordinateMap R f).hom.op ≫
        eqToHom (groupScheme_def R G).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (groupScheme_def R H) (groupScheme_def R G)).2
  unfold groupSchemeMap
  rfl

/-- The diagonalizable group-scheme functor. It is contravariant in finitely generated
commutative groups and covariant on their opposite category. -/
noncomputable def schemeFunctor :
    (FGCommGrpCat.{u})ᵒᵖ ⥤ Grp (Over (Spec (CommRingCat.of R))) :=
  (coordinateRingFunctor R).op ⋙
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R)
      (_root_.CommHopfAlgCat.{u} R)).op ⋙
    AlgebraicGeometry.hopfSpec (CommRingCat.of R)

/-- The diagonalizable group-scheme functor is the composite of the opposite coordinate-ring
functor, the inclusion from finite-type to unrestricted commutative Hopf algebras, and relative
spectrum. This is the categorical interface for factoring `schemeFunctor` without unfolding its
implementation. -/
noncomputable def schemeFunctorIsoHopfSpec :
    schemeFunctor R ≅
      (coordinateRingFunctor R).op ⋙
        (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R)
          (_root_.CommHopfAlgCat.{u} R)).op ⋙
        AlgebraicGeometry.hopfSpec (CommRingCat.of R) :=
  Iso.refl _

/-- On objects, the diagonalizable group-scheme functor is `G ↦ Spec R[G]`. -/
@[simp]
theorem schemeFunctor_obj (G : (FGCommGrpCat.{u})ᵒᵖ) :
    (schemeFunctor R).obj G = groupScheme R G.unop := by
  -- Keep the defining reduction local, so both public definitions stay opaque to importers.
  unfold schemeFunctor groupScheme
  rfl

/-- On morphisms, the diagonalizable group-scheme functor applies relative spectrum to the
coordinate map, reversing its direction. The object equalities transport the map between the
public descriptions of its source and target. -/
@[simp]
theorem schemeFunctor_map {G H : (FGCommGrpCat.{u})ᵒᵖ} (f : G ⟶ H) :
    (schemeFunctor R).map f =
      eqToHom (schemeFunctor_obj R G) ≫ groupSchemeMap R f.unop ≫
        eqToHom (schemeFunctor_obj R H).symm := by
  apply (conj_eqToHom_iff_heq _ _ (schemeFunctor_obj R G) (schemeFunctor_obj R H)).2
  unfold schemeFunctor groupSchemeMap
  simp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
    coordinateRingFunctor_obj, coordinateRingFunctor_map]
  rw [Quiver.Hom.unop_op, FiniteTypeCommHopfAlgCat.forget₂_commHopfAlgCat_map]
  rfl

/-- The group-scheme morphism induced by the identity homomorphism is the identity. -/
@[simp]
theorem groupSchemeMap_id (G : FGCommGrpCat.{u}) :
    groupSchemeMap R (𝟙 G) = 𝟙 (groupScheme R G) := by
  have h := (schemeFunctor R).map_id (Opposite.op G)
  rw [schemeFunctor_map, unop_id_op, eqToHom_comp_iff, comp_eqToHom_iff] at h
  simpa using h

/-- Composition of group homomorphisms becomes composition in the reverse order on their
diagonalizable group schemes. -/
@[simp]
theorem groupSchemeMap_comp {G H K : FGCommGrpCat.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    groupSchemeMap R (f ≫ g) = groupSchemeMap R g ≫ groupSchemeMap R f := by
  have h := (schemeFunctor R).map_comp g.op f.op
  rw [schemeFunctor_map, schemeFunctor_map, schemeFunctor_map, unop_comp, Quiver.Hom.unop_op,
    Quiver.Hom.unop_op, eqToHom_comp_iff, comp_eqToHom_iff] at h
  simpa using h

/-- Every diagonalizable group scheme `D(G)` constructed here is affine. -/
instance isAffine_groupScheme (G : FGCommGrpCat.{u}) :
    IsAffine (groupScheme R G).X.left := by
  rw [groupScheme_X_left]
  exact AlgebraicGeometry.isAffine_Spec _

/-- The structural morphism `D(G) ⟶ Spec R` is locally of finite type. -/
instance locallyOfFiniteType_groupScheme (G : FGCommGrpCat.{u}) :
    LocallyOfFiniteType (groupScheme R G).X.hom :=
  (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec R (coordinateRing R G).obj).mp
    (coordinateRing R G).property

/-- The structural morphism `D(G) ⟶ Spec R` is flat, since `R[G]` is a free `R`-module. -/
instance flat_groupScheme (G : FGCommGrpCat.{u}) : Flat (groupScheme R G).X.hom := by
  rw [groupScheme_def, ← moduleFlat_iff_flat_hopfSpec]
  infer_instance

/-- The structural morphism `D(G) ⟶ Spec R` is finite when `G` is finite, since `R[G]` then has a
finite basis over `R`. -/
instance isFinite_groupScheme (G : FGCommGrpCat.{u}) [Finite G] :
    IsFinite (groupScheme R G).X.hom := by
  rw [groupScheme_def, ← moduleFinite_iff_isFinite_hopfSpec]
  infer_instance

/-- Every diagonalizable group scheme `D(G)` is commutative, since the group algebra `R[G]` of a
commutative group is cocommutative. -/
instance isCommMonObj_groupScheme (G : FGCommGrpCat.{u}) :
    IsCommMonObj (groupScheme R G).X := by
  unfold groupScheme
  infer_instance

/-- The diagonalizable group scheme `D(G)` bundled as a finite-type affine group scheme. -/
noncomputable def finiteTypeGroupScheme (G : FGCommGrpCat.{u}) :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨⟨groupScheme R G, (affineGroupSchemeProperty_iff _).2 inferInstance⟩,
    (finiteTypeAffineGroupSchemeProperty_iff _ _).2
      (locallyOfFiniteType_groupScheme R G)⟩

/-- The underlying group scheme of the bundled finite-type `D(G)` is `groupScheme R G`. -/
@[simp]
theorem finiteTypeGroupScheme_obj_obj (G : FGCommGrpCat.{u}) :
    (finiteTypeGroupScheme R G).obj.obj = groupScheme R G := by
  rfl

/-- The finite-type Hopf/group-scheme anti-equivalence sends the coordinate ring `R[G]` to the
bundled diagonalizable group scheme `D(G)`. -/
noncomputable def finiteTypeGroupSchemeIso (G : FGCommGrpCat.{u}) :
    (finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat R).functor.obj
        (Opposite.op (coordinateRing R G)) ≅
      finiteTypeGroupScheme R G :=
  finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso R
      (Opposite.op (coordinateRing R G)) ≪≫
    (finiteTypeAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso (groupScheme_def R G).symm))

/-- Every object produced by the diagonalizable group-scheme functor is affine. -/
instance isAffine_schemeFunctor_obj (G : (FGCommGrpCat.{u})ᵒᵖ) :
    IsAffine ((schemeFunctor R).obj G).X.left := by
  rw [schemeFunctor_obj]
  infer_instance

/-- Every structural morphism produced by the diagonalizable group-scheme functor is locally
of finite type. -/
instance locallyOfFiniteType_schemeFunctor_obj (G : (FGCommGrpCat.{u})ᵒᵖ) :
    LocallyOfFiniteType ((schemeFunctor R).obj G).X.hom := by
  rw [schemeFunctor_obj]
  infer_instance

/-- Every group scheme produced by the diagonalizable group-scheme functor is commutative. -/
instance isCommMonObj_schemeFunctor_obj (G : (FGCommGrpCat.{u})ᵒᵖ) :
    IsCommMonObj ((schemeFunctor R).obj G).X := by
  rw [schemeFunctor_obj]
  infer_instance

/-- The finite-type bundle of `D(G)` is a commutative group scheme. -/
instance isCommMonObj_finiteTypeGroupScheme (G : FGCommGrpCat.{u}) :
    IsCommMonObj (finiteTypeGroupScheme R G).obj.obj.X := by
  rw [finiteTypeGroupScheme_obj_obj]
  infer_instance

/-- The diagonalizable group-scheme functor is faithful over a nontrivial base ring. -/
instance schemeFunctor_faithful [Nontrivial R] :
    (schemeFunctor R).Faithful := by
  let : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).Faithful :=
    (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  unfold schemeFunctor
  infer_instance

/-- Over a nontrivial base ring, distinct homomorphisms of character groups induce distinct
morphisms of diagonalizable group schemes. -/
@[grind inj]
theorem groupSchemeMap_injective [Nontrivial R] {G H : FGCommGrpCat.{u}} :
    Function.Injective (groupSchemeMap R (G := G) (H := H)) := by
  intro f g h
  apply Quiver.Hom.op_inj
  apply (schemeFunctor R).map_injective
  rw [schemeFunctor_map, schemeFunctor_map, Quiver.Hom.unop_op, Quiver.Hom.unop_op, h]

/-- Over a nontrivial base ring, `groupSchemeMap` is injective, stated as an `iff`. -/
@[simp]
theorem groupSchemeMap_inj [Nontrivial R] {G H : FGCommGrpCat.{u}} {f g : G ⟶ H} :
    groupSchemeMap R f = groupSchemeMap R g ↔ f = g :=
  (groupSchemeMap_injective R).eq_iff

/-- The diagonalizable group-scheme functor is full when the prime spectrum of the base is
connected. -/
instance schemeFunctor_full [ConnectedSpace (PrimeSpectrum R)] :
    (schemeFunctor R).Full := by
  let : (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R)
      (_root_.CommHopfAlgCat.{u} R)).op.Full :=
    (finiteTypeCommHopfAlgProperty (R := R)).fullyFaithfulι.op.full
  let : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).Full :=
    (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).full
  unfold schemeFunctor
  infer_instance

/-- Over a base with connected prime spectrum, the diagonalizable group-scheme functor is
fully faithful. Connectedness includes nonemptiness, hence supplies the nontriviality needed
for faithfulness. -/
noncomputable def fullyFaithfulSchemeFunctor [ConnectedSpace (PrimeSpectrum R)] :
    (schemeFunctor R).FullyFaithful := by
  letI : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  exact Functor.FullyFaithful.ofFullyFaithful _

end DiagonalizableGroup

end TauCeti
