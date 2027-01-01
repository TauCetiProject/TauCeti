/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Finite-type diagonalizable groups

The diagonalizable group attached to a commutative group `G` has coordinate Hopf algebra
`R[G]`. It is of finite type over `R` precisely when `G` is finitely generated (over a
nontrivial base). This file packages the forward direction categorically: finitely generated
commutative groups form `FGCommGrpCat`, and the group-algebra construction gives a functor
from this category to finite-type commutative Hopf algebras.

On affine schemes the variance reverses once more under `Spec`, so this covariant coordinate
ring functor is the algebraic side of the contravariant assignment `G ↦ D(G)`. Its morphism
part is `MonoidAlgebra.mapDomainBialgHom`; the `DiagonalizableGroup.Functoriality` module
separately shows that the resulting map of represented groups acts by precomposition on
characters. When the base ring has connected prime spectrum, every coordinate Hopf-algebra
morphism arises uniquely from a character-group homomorphism, so the coordinate-ring functor
is fully faithful.

This file supplies the finite-type source and the coordinate-algebra functor, which is full and
faithful over a base with connected prime spectrum. It does not prove essential surjectivity,
construct the scheme-side functor, or depend on the general Hopf-algebra/affine-group-scheme
anti-equivalence.

## Main declarations

* `TauCeti.FGCommGrpCat`: the category of finitely generated commutative groups.
* `TauCeti.DiagonalizableGroup.coordinateRing`: `R[G]` as a finite-type commutative Hopf
  algebra.
* `TauCeti.DiagonalizableGroup.coordinateMap`: the coordinate morphism induced by a group
  homomorphism.
* `TauCeti.DiagonalizableGroup.mapPointsFunctor_coordinateMap_app`: the induced map on points is
  precomposition of characters.
* `TauCeti.DiagonalizableGroup.coordinateMap_surjective_of_surjective`: a surjective
  character-group homomorphism induces a surjective coordinate morphism.
* `TauCeti.DiagonalizableGroup.coordinateRingFunctor`: the group-algebra functor from
  finitely generated commutative groups to finite-type commutative Hopf algebras.
* `TauCeti.DiagonalizableGroup.coordinateRingIso`: the isomorphism of coordinate Hopf algebras
  induced by an isomorphism of character groups. Over a nontrivial base it determines that
  isomorphism (`TauCeti.DiagonalizableGroup.coordinateRingIso_injective`), and over a base with
  connected prime spectrum every isomorphism arises in this way
  (`TauCeti.DiagonalizableGroup.coordinateRingIso_surjective`).
* `TauCeti.DiagonalizableGroup.coordinateMap_injective`: coordinate maps remember their
  underlying group homomorphisms over a nontrivial base.
* `TauCeti.DiagonalizableGroup.coordinateMapPreimage`: recover the character-group homomorphism
  inducing a coordinate Hopf-algebra morphism over a base with connected prime spectrum.
* `TauCeti.DiagonalizableGroup.coordinateMapPreimage_apply_eq_iff`: characterize the recovered
  homomorphism without exposing its choice-based construction.
* `TauCeti.DiagonalizableGroup.coordinateMap_surjective`: every coordinate Hopf-algebra
  morphism over a base with connected prime spectrum comes from a character-group homomorphism.
* `TauCeti.DiagonalizableGroup.coordinateRingFunctor_faithful`: the coordinate-ring
  functor is faithful over a nontrivial base.
* `TauCeti.DiagonalizableGroup.coordinateRingFunctor_full`: the coordinate-ring functor is
  full over a base with connected prime spectrum.

## References

The mathematical construction is the diagonalizable-group correspondence in Waterhouse,
*Introduction to Affine Group Schemes*, Chapter 2. The finite-type input is Mathlib's
`MonoidAlgebra.finiteType_of_fg`, and the Hopf morphism is Mathlib's
`MonoidAlgebra.mapDomainBialgHom`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable (R : Type u) [CommRing R]

/-- The coordinate Hopf algebra `R[G]` of the diagonalizable group `D(G)`, bundled as a
finite-type commutative Hopf algebra when `G` is finitely generated. -/
noncomputable abbrev coordinateRing (G : FGCommGrpCat.{v}) :
    FiniteTypeCommHopfAlgCat.{u, max u v} R :=
  FiniteTypeCommHopfAlgCat.of R (MonoidAlgebra R G)

/-- A homomorphism `G → G'` induces the coordinate Hopf-algebra morphism
`R[G] → R[G']` between the corresponding finite-type diagonalizable groups. -/
noncomputable abbrev coordinateMap {G H : FGCommGrpCat.{v}} (φ : G ⟶ H) :
    coordinateRing R G ⟶ coordinateRing R H :=
  FiniteTypeCommHopfAlgCat.ofHom
    (MonoidAlgebra.mapDomainBialgHom R φ.hom.hom)

/-- The bialgebra morphism underlying `coordinateMap φ` is the group-algebra map induced
by the underlying group homomorphism. -/
@[simp]
theorem toBialgHom_coordinateMap {G H : FGCommGrpCat.{v}} (φ : G ⟶ H) :
    FiniteTypeCommHopfAlgCat.toBialgHom (coordinateMap R φ) =
      MonoidAlgebra.mapDomainBialgHom R φ.hom.hom :=
  rfl

/-- The map on algebra-valued points induced by a diagonalizable-group coordinate morphism is
the contravariant point map given by precomposition of characters. -/
-- Not `@[simp]`: simplification unfolds `coordinateMap` on the left before this lemma can apply.
theorem mapPointsFunctor_coordinateMap_app {G H : FGCommGrpCat.{v}} (φ : G ⟶ H)
    (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := MonoidAlgebra R H) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R φ).hom).app A p =
      pointsMap φ.hom.hom p := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, pointsMap_apply]
  exact congrArg (fun f => WithConv.toConv (p.ofConv.comp f))
    (congrArg BialgHom.toAlgHom (toBialgHom_coordinateMap R φ))

/-- The coordinate map sends a group-algebra basis element to the basis element indexed
by its image under the underlying group homomorphism.

This is deliberately not a `simp` lemma: `FiniteTypeCommHopfAlgCat.toBialgHom_ofHom`
already rewrites the left-hand side to `MonoidAlgebra.mapDomainBialgHom`, so `simp` would
never see this form. -/
theorem coordinateMap_single {G H : FGCommGrpCat.{v}} (φ : G ⟶ H) (g : G) (r : R) :
    FiniteTypeCommHopfAlgCat.toBialgHom (coordinateMap R φ) (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (φ.hom.hom g) r := by
  rw [toBialgHom_coordinateMap]
  exact MonoidAlgebra.mapDomain_single

/-- A surjective homomorphism of character groups induces a surjective morphism of their
coordinate Hopf algebras. -/
theorem coordinateMap_surjective_of_surjective {G H : FGCommGrpCat.{v}} (φ : G ⟶ H)
    (hφ : Function.Surjective φ.hom.hom) :
    Function.Surjective
      (FiniteTypeCommHopfAlgCat.toBialgHom (coordinateMap R φ)) := by
  rw [toBialgHom_coordinateMap]
  exact MonoidAlgebra.mapDomain_surjective hφ

/-- Recover the character-group homomorphism that induces a morphism between coordinate
Hopf algebras of finite-type diagonalizable groups over a base with connected prime
spectrum. -/
noncomputable def coordinateMapPreimage [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}}
    (F : coordinateRing R G ⟶ coordinateRing R H) : G ⟶ H :=
  FGCommGrpCat.ofHom <|
    TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage R
      (FiniteTypeCommHopfAlgCat.toBialgHom F)

/-- The recovered character-group homomorphism takes `g` to `h` exactly when the
coordinate Hopf-algebra morphism takes the corresponding standard basis element to
the standard basis element indexed by `h`. -/
theorem coordinateMapPreimage_apply_eq_iff [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}} (F : coordinateRing R G ⟶ coordinateRing R H)
    (g : G) (h : H) :
    (coordinateMapPreimage R F).hom.hom g = h ↔
      FiniteTypeCommHopfAlgCat.toBialgHom F (MonoidAlgebra.single g 1) =
        MonoidAlgebra.single h 1 := by
  simpa only [coordinateMapPreimage, FGCommGrpCat.hom_hom_ofHom] using
    TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage_apply_eq_iff R
      (FiniteTypeCommHopfAlgCat.toBialgHom F) g h

/-- Each standard basis element indexed by the recovered character-group homomorphism agrees
with the image of the original basis element under the coordinate Hopf-algebra morphism. -/
@[simp]
theorem single_coordinateMapPreimage [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}}
    (F : coordinateRing R G ⟶ coordinateRing R H) (g : G) (r : R) :
    MonoidAlgebra.single ((coordinateMapPreimage R F).hom.hom g) r =
      FiniteTypeCommHopfAlgCat.toBialgHom F (MonoidAlgebra.single g r) := by
  simpa only [coordinateMapPreimage, FGCommGrpCat.hom_hom_ofHom] using
    TauCeti.MonoidAlgebra.single_mapDomainBialgHomPreimage R
      (FiniteTypeCommHopfAlgCat.toBialgHom F) g r

/-- Applying the coordinate-map construction to the recovered character-group
homomorphism gives the original coordinate Hopf-algebra morphism. -/
@[simp]
theorem coordinateMap_coordinateMapPreimage [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}}
    (F : coordinateRing R G ⟶ coordinateRing R H) :
    coordinateMap R (coordinateMapPreimage R F) = F := by
  apply FiniteTypeCommHopfAlgCat.hom_ext
  rw [toBialgHom_coordinateMap]
  simpa only [coordinateMapPreimage, FGCommGrpCat.hom_hom_ofHom] using
    TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage R
      (FiniteTypeCommHopfAlgCat.toBialgHom F)

/-- Every morphism between coordinate Hopf algebras of finite-type diagonalizable
groups over a base with connected prime spectrum is induced by a character-group
homomorphism. -/
theorem coordinateMap_surjective [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}} :
    Function.Surjective (coordinateMap R :
      (G ⟶ H) → (coordinateRing R G ⟶ coordinateRing R H)) := by
  intro F
  exact ⟨coordinateMapPreimage R F, coordinateMap_coordinateMapPreimage R F⟩

/-- Over a nontrivial base ring, the coordinate morphism remembers the group homomorphism
that induced it. -/
theorem coordinateMap_injective [Nontrivial R] {G H : FGCommGrpCat.{v}} :
    Function.Injective (coordinateMap R :
      (G ⟶ H) → (coordinateRing R G ⟶ coordinateRing R H)) := by
  intro φ ψ h
  apply FGCommGrpCat.hom_ext
  apply TauCeti.MonoidAlgebra.mapDomainBialgHom_injective R
  simpa only [← toBialgHom_coordinateMap] using
    congrArg FiniteTypeCommHopfAlgCat.toBialgHom h

/-- Recovering a character-group homomorphism from its coordinate map returns the
original homomorphism. -/
@[simp]
theorem coordinateMapPreimage_coordinateMap [ConnectedSpace (PrimeSpectrum R)]
    {G H : FGCommGrpCat.{v}} (φ : G ⟶ H) :
    coordinateMapPreimage R (coordinateMap R φ) = φ := by
  apply FGCommGrpCat.hom_ext
  simpa only [coordinateMapPreimage, FGCommGrpCat.hom_hom_ofHom,
    toBialgHom_coordinateMap] using
    TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage_mapDomainBialgHom R
      φ.hom.hom

/-- The coordinate-ring construction for finite-type diagonalizable groups.

It is covariant on coordinate Hopf algebras. After applying the contravariant spectrum
functor, it becomes the usual contravariant assignment `G ↦ D(G)`. -/
@[expose] noncomputable def coordinateRingFunctor :
    FGCommGrpCat.{v} ⥤ FiniteTypeCommHopfAlgCat.{u, max u v} R where
  obj := coordinateRing R
  map := coordinateMap R
  map_id G := by
    apply FiniteTypeCommHopfAlgCat.hom_ext
    rw [toBialgHom_coordinateMap, FGCommGrpCat.hom_hom_id]
    exact MonoidAlgebra.mapDomainBialgHom_id (R := R) (M := G)
  map_comp φ ψ := by
    apply FiniteTypeCommHopfAlgCat.hom_ext
    rw [toBialgHom_coordinateMap, FGCommGrpCat.hom_hom_comp,
      FiniteTypeCommHopfAlgCat.toBialgHom_comp, toBialgHom_coordinateMap,
      toBialgHom_coordinateMap]
    exact MonoidAlgebra.mapDomainBialgHom_comp (R := R)
      ψ.hom.hom φ.hom.hom

/-- The coordinate-ring functor sends a finitely generated commutative group to its
coordinate Hopf algebra. -/
@[simp]
theorem coordinateRingFunctor_obj (G : FGCommGrpCat.{v}) :
    (coordinateRingFunctor R).obj G = coordinateRing R G :=
  rfl

/-- The coordinate-ring functor sends a group homomorphism to the induced coordinate
Hopf-algebra morphism. -/
@[simp]
theorem coordinateRingFunctor_map {G H : FGCommGrpCat.{v}} (φ : G ⟶ H) :
    (coordinateRingFunctor R).map φ = coordinateMap R φ :=
  rfl

section CoordinateRingIso

variable {G G' G'' : FGCommGrpCat.{v}}

/-- The isomorphism of coordinate Hopf algebras `R[G] ≅ R[G']` induced by an isomorphism `e` of
finitely generated commutative groups. It is the value of `coordinateRingFunctor` at `e`, read in
the category of commutative Hopf algebras. -/
noncomputable def coordinateRingIso (e : G ≃* G') :
    (coordinateRing R G).obj ≅ (coordinateRing R G').obj :=
  (ObjectProperty.ι _).mapIso
    ((coordinateRingFunctor R).mapIso (ObjectProperty.isoMk _ (MulEquiv.toCommGrpIso e)))

/-- The coordinate isomorphism of `e` is the coordinate map of the homomorphism underlying `e`. -/
-- Not a `simp` lemma: it would rewrite the left side of `coordinateRingIso_hom_single`.
theorem coordinateRingIso_hom (e : G ≃* G') :
    (coordinateRingIso R e).hom =
      (coordinateMap R (ObjectProperty.homMk (CommGrpCat.ofHom (e : G →* G')) : G ⟶ G')).hom :=
  (rfl)

/-- The bialgebra morphism underlying the coordinate isomorphism of `e` is the group-algebra map
of `e`. -/
-- Not a `simp` lemma, for the same reason as `coordinateRingIso_hom`.
theorem hom_coordinateRingIso_hom (e : G ≃* G') :
    (coordinateRingIso R e).hom.hom = MonoidAlgebra.mapDomainBialgHom R (e : G →* G') := by
  rw [coordinateRingIso_hom]
  -- `FiniteTypeCommHopfAlgCat.toBialgHom f` is `f.hom.hom` by definition.
  exact toBialgHom_coordinateMap R _

/-- The coordinate isomorphism of `e` sends the monomial of `g` to the monomial of `e g`. -/
@[simp]
theorem coordinateRingIso_hom_single (e : G ≃* G') (g : G) (r : R) :
    (coordinateRingIso R e).hom.hom (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (e g) r := by
  rw [hom_coordinateRingIso_hom, MonoidAlgebra.mapDomainBialgHom_single,
    MonoidHom.coe_ofClass]

/-- The identity of the character group gives the identity of the coordinate Hopf algebra. -/
@[simp]
theorem coordinateRingIso_refl : coordinateRingIso R (MulEquiv.refl G) = Iso.refl _ := by
  refine Iso.ext (CommHopfAlgCat.hom_ext ?_)
  rw [hom_coordinateRingIso_hom, Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    MulEquiv.toMonoidHom_refl, MonoidAlgebra.mapDomainBialgHom_id]

/-- Composition of isomorphisms of character groups becomes composition of coordinate
isomorphisms. -/
theorem coordinateRingIso_trans (e : G ≃* G') (f : G' ≃* G'') :
    coordinateRingIso R (e.trans f) = coordinateRingIso R e ≪≫ coordinateRingIso R f := by
  refine Iso.ext (CommHopfAlgCat.hom_ext ?_)
  rw [Iso.trans_hom, CommHopfAlgCat.hom_comp, hom_coordinateRingIso_hom,
    hom_coordinateRingIso_hom, hom_coordinateRingIso_hom, MulEquiv.toMonoidHom_trans,
    MonoidAlgebra.mapDomainBialgHom_comp]

/-- The inverse of the coordinate isomorphism of `e` is the coordinate isomorphism of the inverse
of `e`. -/
@[simp]
theorem coordinateRingIso_symm (e : G ≃* G') :
    (coordinateRingIso R e).symm = coordinateRingIso R e.symm := by
  refine Iso.ext (Iso.inv_ext ?_)
  rw [← Iso.trans_hom, ← coordinateRingIso_trans, MulEquiv.self_trans_symm,
    coordinateRingIso_refl, Iso.refl_hom]

/-- The inverse of the coordinate isomorphism of `e` sends the monomial of `g` to the monomial of
`e.symm g`. -/
@[simp]
theorem coordinateRingIso_inv_single (e : G ≃* G') (g : G') (r : R) :
    (coordinateRingIso R e).inv.hom (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (e.symm g) r := by
  rw [← Iso.symm_hom, coordinateRingIso_symm, coordinateRingIso_hom_single]

/-- Over a nontrivial ring, an isomorphism of finitely generated commutative groups is determined
by its coordinate isomorphism. -/
theorem coordinateRingIso_injective [Nontrivial R] :
    Function.Injective (coordinateRingIso R (G := G) (G' := G')) := by
  intro e f h
  have hef : (e : G →* G') = f := MonoidAlgebra.mapDomainBialgHom_injective R <| by
    rw [← hom_coordinateRingIso_hom, ← hom_coordinateRingIso_hom, h]
  ext g
  simpa only [MonoidHom.coe_ofClass] using DFunLike.congr_fun hef g

/-- Over a nontrivial ring, two coordinate isomorphisms are equal exactly when the isomorphisms of
character groups are. -/
@[simp]
theorem coordinateRingIso_inj [Nontrivial R] {e f : G ≃* G'} :
    coordinateRingIso R e = coordinateRingIso R f ↔ e = f :=
  (coordinateRingIso_injective R).eq_iff

end CoordinateRingIso

/-- The coordinate-ring functor of finite-type diagonalizable groups is faithful over a
nontrivial base ring. -/
noncomputable instance coordinateRingFunctor_faithful [Nontrivial R] :
    (coordinateRingFunctor R).Faithful where
  map_injective h := coordinateMap_injective R h

/-- The coordinate-ring functor of finite-type diagonalizable groups is full over a
base with connected prime spectrum. -/
noncomputable instance coordinateRingFunctor_full [ConnectedSpace (PrimeSpectrum R)] :
    (coordinateRingFunctor R).Full where
  map_surjective := coordinateMap_surjective R

/-- Over a base with connected prime spectrum, every isomorphism of coordinate Hopf algebras of
finite-type diagonalizable groups is induced by an isomorphism of character groups. -/
theorem coordinateRingIso_surjective [ConnectedSpace (PrimeSpectrum R)] {G G' : FGCommGrpCat.{v}} :
    Function.Surjective (coordinateRingIso R (G := G) (G' := G')) := fun e ↦ by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let e' : coordinateRing R G ≅ coordinateRing R G' := ObjectProperty.isoMk _ e
  let f : G ≅ G' := (coordinateRingFunctor R).preimageIso e'
  let φ : G ≃* G' := ((ObjectProperty.ι _).mapIso f).commGroupIsoToMulEquiv
  have hφ : ObjectProperty.homMk (CommGrpCat.ofHom (φ : G →* G')) = f.hom := by
    ext g
    simp [φ, Iso.commGroupIsoToMulEquiv]
  refine ⟨φ, Iso.ext ?_⟩
  have hf : coordinateMap R f.hom = e'.hom := by
    rw [← coordinateRingFunctor_map]
    exact (congrArg (coordinateRingFunctor R).map (Functor.preimageIso_hom ..)).trans
      (Functor.map_preimage ..)
  rw [coordinateRingIso_hom, hφ, hf, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]

end DiagonalizableGroup

end TauCeti
