/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ
public import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.RingTheory.Noetherian.ULift

/-!
# Diagonalizable group schemes over a base

For a finitely generated abelian group `M` and a scheme `S`, the diagonalizable group scheme
`D_S(M)` is the spectrum of the group algebra `O_S[M]` over `S`, with `M` written multiplicatively
in the group algebra. It is defined here as the base change along `S ⟶ Spec ℤ` of the diagonalizable
group scheme `Spec ℤ[M]` of `TauCeti.DiagonalizableGroup.groupScheme`; for instance `D_S(ℤ)` is
the spectrum of `O_S[t, t⁻¹]` and `D_S(ℤ/n)` that of `O_S[t]/(tⁿ - 1)`. A homomorphism
`φ : N →+ M` induces `D(φ) : D_S(M) ⟶ D_S(N)`, contravariantly.

The structure morphism of `D_S(M)` is affine, flat and locally of finite presentation, and `D_S(M)`
is commutative: each property is stable under base change and holds over `Spec ℤ`, where `ℤ[M]` is
a free `ℤ`-module and a finitely generated algebra over a Noetherian ring. Like every group scheme,
`D_S(M)` is also surjective over `S`, by `TauCeti.GroupScheme.surjective_hom_of_monObj`. The
formation of `D_S(M)` commutes with base change, over an affine base `Spec R` it is `Spec R[M]`, and
so its fibre at a point `s` is `Spec κ(s)[M]`; these identifications are natural in `M`.

When `M` is finite the group algebra has a finite basis, so `D_S(M)` is finite over `S`.

## Main declarations

* `TauCeti.GroupScheme.diagonalizable`: the group scheme `D_S(M)` over `S`.
* `TauCeti.GroupScheme.diagonalizableMap`: the homomorphism `D_S(M) ⟶ D_S(N)` induced by
  `N →+ M`, with `diagonalizableMap_id` and `diagonalizableMap_comp`.
* `TauCeti.GroupScheme.isAffineHom_diagonalizable`, `flat_diagonalizable` and
  `locallyOfFinitePresentation_diagonalizable`: `D_S(M)` is affine, flat and of finite
  presentation over `S`; it is commutative by `TauCeti.GroupScheme.isCommMonObj_ofSpecZ`. With
  `TauCeti.GroupScheme.surjective_hom_of_monObj`, it is faithfully flat over `S`.
* `TauCeti.GroupScheme.isFinite_diagonalizable`: finiteness for finite `M`.
* `TauCeti.GroupScheme.diagonalizableFst`: the projection `D_S(M) ⟶ D_ℤ(M)`, with the
  extensionality lemma `diagonalizable_hom_ext`.
* `TauCeti.GroupScheme.diagonalizableBaseChangeIso`: the base change of `D_S(M)` along
  `S' ⟶ S` is `D_{S'}(M)`.
* `TauCeti.GroupScheme.diagonalizableToPullback M f`: the isomorphism of `D_{S'}(M)` with
  `D_S(M) ×_S S'`, with `diagonalizableToPullback_fst` and `diagonalizableToPullback_snd`.
* `TauCeti.GroupScheme.diagonalizableBaseChangeMap M f`: the morphism `D_{S'}(M) ⟶ D_S(M)` over
  `f : S' ⟶ S`, with `isPullback_diagonalizableBaseChangeMap`, its compatibility with the group
  laws (`mul_left_diagonalizableBaseChangeMap`, `one_left_diagonalizableBaseChangeMap`), with the
  projections to `D_ℤ(M)` (`diagonalizableBaseChangeMap_diagonalizableFst`) and with the
  homomorphisms `D(φ)` (`diagonalizableMap_left_diagonalizableBaseChangeMap`), and its
  functoriality (`diagonalizableBaseChangeMap_id`, `diagonalizableBaseChangeMap_comp`).
* `TauCeti.GroupScheme.diagonalizableSpecIso`: `D_{Spec R}(M)` is
  `TauCeti.DiagonalizableGroup.groupScheme R M`, the spectrum of `R[M]`, and
  `diagonalizableSpecIso_inv_left_fst`: its projection to `D_ℤ(M)` is given by `ℤ[M] → R[M]`.
* `TauCeti.GroupScheme.diagonalizableFiberIso`: the fibre of `D_S(M)` at `s` is the spectrum of
  `κ(s)[M]`.

## Implementation notes

The base change `(Over.pullback f).mapGrp.obj (diagonalizable S M)` agrees with
`pullback (diagonalizable S M).X.hom f` only at default transparency, since `Functor.mapGrp` is not
reducible, and likewise `(diagonalizable S M).X.left` agrees with the fibre product
`D_ℤ(M) ×_{Spec ℤ} S` only at default transparency. So `rw` and `simp` cannot rewrite composites
that pass between the two forms. `diagonalizableToPullback` and `diagonalizableFst` are therefore
stated with their sources and targets written out, and the facts about
`diagonalizableBaseChangeIso` are restated through `diagonalizableToPullback` once, with `change`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.1 and 2.1:
  the definition of `D_S(M)`, its base change and its affineness, flatness and finite
  presentation.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (M N P : Type u) [AddCommGroup M] [AddGroup.FG M]
  [AddCommGroup N] [AddGroup.FG N] [AddCommGroup P] [AddGroup.FG P]

/-- The diagonalizable group scheme `D_S(M)` of a finitely generated abelian group `M`: the base
change along `S ⟶ Spec ℤ` of `Spec ℤ[M]`, where `M` is written multiplicatively in the group
algebra. It is a reducible abbreviation so that the base-change API of `Over.pullback` applies to
it directly. -/
noncomputable abbrev diagonalizable : Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (DiagonalizableGroup.groupScheme (ULift.{u} ℤ) (FGCommGrpCat.of (Multiplicative M)))

variable {M N P} in
/-- The homomorphism `D(φ) : D_S(M) ⟶ D_S(N)` induced by `φ : N →+ M`: the base change of the
homomorphism of `Spec ℤ[M] ⟶ Spec ℤ[N]` induced by `φ` on group algebras. -/
noncomputable def diagonalizableMap (φ : N →+ M) : diagonalizable S M ⟶ diagonalizable S N :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
    (DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ)
      (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ)))

variable {M N P} in
/-- `diagonalizableMap` is the base change of the corresponding morphism over `Spec ℤ`. -/
theorem diagonalizableMap_def (φ : N →+ M) :
    diagonalizableMap S φ =
      (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
        (DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ)
          (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ))) :=
  (rfl)

/-- The identity of `M` induces the identity of `D_S(M)`. -/
@[simp]
theorem diagonalizableMap_id : diagonalizableMap S (AddMonoidHom.id M) = 𝟙 _ := by
  have : FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.id M)) = 𝟙 _ :=
    FGCommGrpCat.hom_ext AddMonoidHom.toMultiplicative_id
  rw [diagonalizableMap_def, this, DiagonalizableGroup.groupSchemeMap_id,
    CategoryTheory.Functor.map_id]

variable {M N P} in
/-- `D(φ ∘ ψ) = D(φ) ≫ D(ψ)`: the assignment `φ ↦ D(φ)` is contravariant. -/
@[simp]
theorem diagonalizableMap_comp (φ : N →+ M) (ψ : P →+ N) :
    diagonalizableMap S (φ.comp ψ) = diagonalizableMap S φ ≫ diagonalizableMap S ψ := by
  have : FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.comp ψ)) =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative ψ) ≫
        FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ) :=
    FGCommGrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)
  rw [diagonalizableMap_def, diagonalizableMap_def, diagonalizableMap_def, this,
    DiagonalizableGroup.groupSchemeMap_comp, CategoryTheory.Functor.map_comp]

/-- `D_S(M)` is affine over `S`. -/
instance isAffineHom_diagonalizable : IsAffineHom (diagonalizable S M).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange (P := @IsAffineHom) S <| by
    rw [DiagonalizableGroup.groupScheme_def,
      morphismProperty_hopfSpec_obj_X_hom_iff (P := @IsAffineHom) (ULift.{u} ℤ)]
    infer_instance

/-- A diagonalizable group scheme with finite character group is finite over its base. -/
instance isFinite_diagonalizable (A : Type u) [AddCommGroup A] [Finite A] :
    IsFinite (diagonalizable S A).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange (P := @IsFinite) S inferInstance

/-- `D_S(M)` is flat over `S`, since `ℤ[M]` is a free `ℤ`-module. -/
instance flat_diagonalizable : Flat (diagonalizable S M).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange (P := @Flat) S inferInstance

/-- `D_S(M)` is locally of finite presentation over `S`, since `ℤ[M]` is a finitely generated
algebra over the Noetherian ring `ℤ`. -/
instance locallyOfFinitePresentation_diagonalizable :
    LocallyOfFinitePresentation (diagonalizable S M).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange (P := @LocallyOfFinitePresentation) S <| by
    infer_instance

/-- The projection `D_S(M) ⟶ D_ℤ(M)` of `D_S(M) = D_ℤ(M) ×_{Spec ℤ} S` to the diagonalizable group
scheme over `Spec ℤ`. -/
noncomputable def diagonalizableFst :
    (diagonalizable S M).X.left ⟶
      (DiagonalizableGroup.groupScheme (ULift.{u} ℤ) (FGCommGrpCat.of (Multiplicative M))).X.left :=
  pullback.fst _ _

variable {S M} in
/-- Morphisms into `D_S(M) = D_ℤ(M) ×_{Spec ℤ} S` are determined by their components in `D_ℤ(M)`
and in `S`. -/
theorem diagonalizable_hom_ext {T : Scheme.{u}} {k l : T ⟶ (diagonalizable S M).X.left}
    (h₁ : k ≫ diagonalizableFst S M = l ≫ diagonalizableFst S M)
    (h₂ : k ≫ (diagonalizable S M).X.hom = l ≫ (diagonalizable S M).X.hom) : k = l :=
  pullback.hom_ext h₁ h₂

section BaseChange

variable {S} {S' S'' : Scheme.{u}} (f : S' ⟶ S)

/-- The formation of `D_S(M)` commutes with base change: pulling `D_S(M)` back along
`f : S' ⟶ S` gives `D_{S'}(M)`. It is a reducible abbreviation of a component of
`ofSpecZBaseChangeIso`, whose simp lemmas describe it. -/
noncomputable abbrev diagonalizableBaseChangeIso :
    (Over.pullback f).mapGrp.obj (diagonalizable S M) ≅ diagonalizable S' M :=
  (ofSpecZBaseChangeIso f).app _

variable {M N} in
/-- The base-change isomorphism `diagonalizableBaseChangeIso` is natural in the character
group. -/
@[reassoc]
theorem diagonalizableBaseChangeIso_hom_naturality (φ : N →+ M) :
    (Over.pullback f).mapGrp.map (diagonalizableMap S φ) ≫
        (diagonalizableBaseChangeIso N f).hom =
      (diagonalizableBaseChangeIso M f).hom ≫ diagonalizableMap S' φ :=
  (ofSpecZBaseChangeIso f).hom.naturality _

/-- The identification of `D_{S'}(M)` with the base change `D_S(M) ×_S S'` of `D_S(M)` along
`f : S' ⟶ S`: the inverse of `diagonalizableBaseChangeIso` on underlying schemes. -/
noncomputable def diagonalizableToPullback :
    (diagonalizable S' M).X.left ⟶ pullback (diagonalizable S M).X.hom f :=
  (diagonalizableBaseChangeIso M f).inv.hom.hom.left

/-- `diagonalizableToPullback` is an isomorphism: it underlies the inverse of
`diagonalizableBaseChangeIso`. -/
instance isIso_diagonalizableToPullback : IsIso (diagonalizableToPullback M f) :=
  inferInstanceAs <|
    IsIso ((Grp.forget _ ⋙ Over.forget _).map (diagonalizableBaseChangeIso M f).inv)

/-- The morphism `D_{S'}(M) ⟶ D_S(M)` induced by `f : S' ⟶ S`: the identification
`diagonalizableToPullback` of `D_{S'}(M)` with the base change of `D_S(M)` along `f`, followed by
the projection to `D_S(M)`. -/
noncomputable def diagonalizableBaseChangeMap :
    (diagonalizable S' M).X.left ⟶ (diagonalizable S M).X.left :=
  diagonalizableToPullback M f ≫ pullback.fst _ _

/-- `diagonalizableToPullback` followed by the projection to `D_S(M)` is
`diagonalizableBaseChangeMap`. -/
@[reassoc (attr := simp)]
theorem diagonalizableToPullback_fst :
    diagonalizableToPullback M f ≫ pullback.fst _ _ = diagonalizableBaseChangeMap M f :=
  (rfl)

/-- `diagonalizableToPullback` lies over `S'`. -/
@[reassoc (attr := simp)]
theorem diagonalizableToPullback_snd :
    diagonalizableToPullback M f ≫ pullback.snd _ _ = (diagonalizable S' M).X.hom :=
  Over.w (diagonalizableBaseChangeIso M f).inv.hom.hom

/-- The morphism `D_{S'}(M) ⟶ D_S(M)` lies over `f`. -/
@[reassoc (attr := simp)]
theorem diagonalizableBaseChangeMap_hom :
    diagonalizableBaseChangeMap M f ≫ (diagonalizable S M).X.hom =
      (diagonalizable S' M).X.hom ≫ f := by
  rw [← diagonalizableToPullback_fst, Category.assoc, pullback.condition,
    diagonalizableToPullback_snd_assoc]

/-- **`D_{S'}(M)` is the base change of `D_S(M)` along `f : S' ⟶ S`.** -/
theorem isPullback_diagonalizableBaseChangeMap :
    IsPullback (diagonalizableBaseChangeMap M f) (diagonalizable S' M).X.hom
      (diagonalizable S M).X.hom f :=
  .of_iso_pullback ⟨diagonalizableBaseChangeMap_hom M f⟩ (asIso (diagonalizableToPullback M f))
    (diagonalizableToPullback_fst M f) (diagonalizableToPullback_snd M f)

/-- The morphism `D_{S'}(M) ⟶ D_S(M)` is the identity on the factor `D_ℤ(M)` of
`D_{S'}(M) = D_ℤ(M) ×_{Spec ℤ} S'` and `D_S(M) = D_ℤ(M) ×_{Spec ℤ} S`. -/
@[reassoc (attr := simp)]
theorem diagonalizableBaseChangeMap_diagonalizableFst :
    diagonalizableBaseChangeMap M f ≫ diagonalizableFst S M = diagonalizableFst S' M := by
  -- `diagonalizableToPullback` is a component of `Over.pullbackCompIsoOfEq`
  have h : (diagonalizableBaseChangeIso M f).inv.hom.hom =
      (Over.pullbackCompIsoOfEq (specULiftZIsTerminal.hom_ext (f ≫ specULiftZIsTerminal.from S)
        (specULiftZIsTerminal.from S'))).inv.app _ :=
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app _ _ _
  have h' : diagonalizableToPullback M f = _ := congrArg (fun φ ↦ φ.left) h
  rw [← diagonalizableToPullback_fst, Category.assoc, h']
  exact Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ _

/-- The morphism `D_{S'}(M) ⟶ D_S(M)` carries the multiplication of `D_{S'}(M)` to that of
`D_S(M)`. -/
@[reassoc]
theorem mul_left_diagonalizableBaseChangeMap :
    μ[(diagonalizable S' M).X].left ≫ diagonalizableBaseChangeMap M f =
      pullback.map _ _ _ _ (diagonalizableBaseChangeMap M f) (diagonalizableBaseChangeMap M f) f
          (diagonalizableBaseChangeMap_hom M f).symm (diagonalizableBaseChangeMap_hom M f).symm ≫
        μ[(diagonalizable S M).X].left := by
  -- `μ` is the product of the two projections, and the base-change isomorphism is multiplicative
  have h := pullback_mapGrp_mul_left_fst f (diagonalizable S M) _
    (CartesianMonoidalCategory.fst (diagonalizable S' M).X (diagonalizable S' M).X ≫
      (diagonalizableBaseChangeIso M f).inv.hom.hom)
    (CartesianMonoidalCategory.snd (diagonalizable S' M).X (diagonalizable S' M).X ≫
      (diagonalizableBaseChangeIso M f).inv.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_eq_mul] at h
  change (μ[(diagonalizable S' M).X].left ≫ diagonalizableToPullback M f) ≫ pullback.fst _ _ =
    pullback.lift ((pullback.fst (diagonalizable S' M).X.hom (diagonalizable S' M).X.hom ≫
        diagonalizableToPullback M f) ≫ pullback.fst _ _)
      ((pullback.snd (diagonalizable S' M).X.hom (diagonalizable S' M).X.hom ≫
        diagonalizableToPullback M f) ≫ pullback.fst _ _) _ ≫
      μ[(diagonalizable S M).X].left at h
  simpa using h

open MonoidalCategory in
/-- The morphism `D_{S'}(M) ⟶ D_S(M)` carries the identity of `D_{S'}(M)` to that of `D_S(M)`. -/
@[reassoc]
theorem one_left_diagonalizableBaseChangeMap :
    η[(diagonalizable S' M).X].left ≫ diagonalizableBaseChangeMap M f =
      f ≫ η[(diagonalizable S M).X].left := by
  have h := pullback_mapGrp_one_left_fst f (diagonalizable S M) (𝟙_ (Over S'))
  rw [← MonObj.one_comp (diagonalizableBaseChangeIso M f).inv.hom.hom, ← MonObj.one_eq_one,
    Over.tensorUnit_hom] at h
  change (η[(diagonalizable S' M).X].left ≫ diagonalizableToPullback M f) ≫ pullback.fst _ _ =
    𝟙 S' ≫ f ≫ η[(diagonalizable S M).X].left at h
  simpa using h

/-- The morphism induced by the identity of `S` is the identity. -/
@[simp]
theorem diagonalizableBaseChangeMap_id : diagonalizableBaseChangeMap M (𝟙 S) = 𝟙 _ :=
  diagonalizable_hom_ext (by simp) (by simp)

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem diagonalizableBaseChangeMap_comp (f' : S'' ⟶ S') :
    diagonalizableBaseChangeMap M (f' ≫ f) =
      diagonalizableBaseChangeMap M f' ≫ diagonalizableBaseChangeMap M f :=
  diagonalizable_hom_ext (by simp) (by simp)

variable {M N} in
/-- The morphisms `D_{S'}(M) ⟶ D_S(M)` commute with the homomorphisms `D(φ)` induced by
`φ : N →+ M`. -/
@[reassoc]
theorem diagonalizableMap_left_diagonalizableBaseChangeMap (φ : N →+ M) :
    (diagonalizableMap S' φ).hom.hom.left ≫ diagonalizableBaseChangeMap N f =
      diagonalizableBaseChangeMap M f ≫ (diagonalizableMap S φ).hom.hom.left := by
  -- the naturality of `diagonalizableBaseChangeIso`, conjugated by the isomorphism
  have h := diagonalizableBaseChangeIso_hom_naturality f φ
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  have h' : diagonalizableToPullback M f ≫
      pullback.lift (pullback.fst _ _ ≫ (diagonalizableMap S φ).hom.hom.left)
        (pullback.snd _ _) (by simp [pullback.condition]) =
      (diagonalizableMap S' φ).hom.hom.left ≫ diagonalizableToPullback N f :=
    congrArg (fun ψ ↦ ψ.hom.hom.left) h
  rw [← diagonalizableToPullback_fst N f, ← reassoc_of% h', pullback.lift_fst,
    diagonalizableToPullback_fst_assoc]

end BaseChange

section Spec

variable (R : Type u) [CommRing R]

/-- Base change from the integers identifies the diagonalizable group of a finitely generated
commutative group `L` with its diagonalizable group over `R`. -/
noncomputable def diagonalizableGroupSpecIso (L : FGCommGrpCat.{u}) :
    (Over.pullback (specULiftZIsTerminal.from (Spec (.of R)))).mapGrp.obj
        (DiagonalizableGroup.groupScheme (ULift.{u} ℤ) L) ≅ DiagonalizableGroup.groupScheme R L :=
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  eqToIso (by rw [DiagonalizableGroup.groupScheme_def]) ≪≫
    ofSpecZSpecIso R (DiagonalizableGroup.coordinateRing (ULift.{u} ℤ) L).obj
      (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso (ULift.{u} ℤ) R L) ≪≫
    eqToIso (DiagonalizableGroup.groupScheme_def R L).symm

/-- Over an affine base `Spec R`, `D_{Spec R}(M)` is the diagonalizable group scheme
`Spec R[M]` of `TauCeti.DiagonalizableGroup.groupScheme`. -/
noncomputable def diagonalizableSpecIso :
    diagonalizable (Spec (CommRingCat.of R)) M ≅
      DiagonalizableGroup.groupScheme R (FGCommGrpCat.of (Multiplicative M)) :=
  diagonalizableGroupSpecIso R (FGCommGrpCat.of (Multiplicative M))

variable {M N} in
/-- The comparison `diagonalizableSpecIso` with `Spec R[M]` is natural in the character group. -/
@[reassoc]
theorem diagonalizableSpecIso_hom_naturality (φ : N →+ M) :
    diagonalizableMap (Spec (CommRingCat.of R)) φ ≫ (diagonalizableSpecIso N R).hom =
      (diagonalizableSpecIso M R).hom ≫ DiagonalizableGroup.groupSchemeMap R
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ)) := by
  let : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  rw [diagonalizableSpecIso, diagonalizableSpecIso, diagonalizableGroupSpecIso,
    diagonalizableGroupSpecIso, diagonalizableMap_def]
  simp only [Iso.trans_hom, eqToIso.hom, DiagonalizableGroup.groupSchemeMap_def, Functor.map_comp,
    Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact ofSpecZSpecIso_hom_naturality_assoc _ _ _ _ _
    (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality (ULift.{u} ℤ) R _) _

/-- `ofSpecZSpecIso_inv_left_fst` for group schemes which are only equal to Hopf spectra, as the
diagonalizable group schemes are by `DiagonalizableGroup.groupScheme_def`. -/
private theorem eqToIso_ofSpecZSpecIso_inv_left_fst [Algebra (ULift.{u} ℤ) R]
    {H : CommHopfAlgCat.{u} (ULift.{u} ℤ)} {A : CommHopfAlgCat.{u} R}
    (e : CommHopfAlgCat.baseChange (K := R) H ≅ A) {G : Grp (Over (Spec (.of (ULift.{u} ℤ))))}
    {G' : Grp (Over (Spec (.of R)))} (hG : G = (hopfSpec (.of (ULift.{u} ℤ))).obj (.op H))
    (hG' : G' = (hopfSpec (.of R)).obj (.op A)) (hH : G.X.left = Spec (.of H))
    (hA : G'.X.left = Spec (.of A)) {φ : H →+* A}
    (hφ : ∀ x : H, e.hom.hom (Algebra.TensorProduct.includeRight (R := ULift.{u} ℤ) (A := R)
      (B := H) x) = φ x) :
    (eqToIso (congrArg (Over.pullback (specULiftZIsTerminal.from (Spec (.of R)))).mapGrp.obj hG) ≪≫
        ofSpecZSpecIso R H e ≪≫ eqToIso hG'.symm).inv.hom.hom.left ≫
      pullback.fst G.X.hom (specULiftZIsTerminal.from _) =
    eqToHom hA ≫ Spec.map (CommRingCat.ofHom φ) ≫ eqToHom hH.symm := by
  subst hG hG'
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  -- `hA` and `hH` are now equalities between terms which agree by definition
  exact (ofSpecZSpecIso_inv_left_fst R H e hφ).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The projection of `Spec R[M]` to `D_ℤ(M)`.** Under the comparison `diagonalizableSpecIso` of
`D_{Spec R}(M)` with `Spec R[M]`, the projection to `D_ℤ(M) = Spec ℤ[M]` is `Spec` of the change of
coefficients `ℤ[M] → R[M]`. -/
theorem diagonalizableSpecIso_inv_left_fst :
    (diagonalizableSpecIso M R).inv.hom.hom.left ≫ diagonalizableFst (Spec (.of R)) M =
      eqToHom (DiagonalizableGroup.groupScheme_X_left R _) ≫
        Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom (Multiplicative M)
          ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom : ULift.{u} ℤ →+* R))) ≫
        eqToHom (DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (FGCommGrpCat.of (Multiplicative M))).symm := by
  let : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  rw [diagonalizableSpecIso, diagonalizableFst]
  refine eqToIso_ofSpecZSpecIso_inv_left_fst R _ (DiagonalizableGroup.groupScheme_def _ _)
    (DiagonalizableGroup.groupScheme_def _ _) (DiagonalizableGroup.groupScheme_X_left _ _)
    (DiagonalizableGroup.groupScheme_X_left _ _) fun x ↦ ?_
  rw [Algebra.TensorProduct.includeRight_apply,
    DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
    MonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul]
  -- the algebra structure of `R` is defined by the homomorphism `ULift ℤ → R` of the statement
  rfl

end Spec

variable {S}

/-- The fibre of `D_S(M)` at a point `s : S` is the diagonalizable group scheme `Spec κ(s)[M]`
over the residue field. -/
noncomputable def diagonalizableFiberIso (s : S) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (diagonalizable S M) ≅
      DiagonalizableGroup.groupScheme (S.residueField s) (FGCommGrpCat.of (Multiplicative M)) :=
  diagonalizableBaseChangeIso M (S.fromSpecResidueField s) ≪≫
    diagonalizableSpecIso M (S.residueField s)

variable {M N} in
/-- The fibre comparison `diagonalizableFiberIso` is natural in the character group. -/
@[reassoc]
theorem diagonalizableFiberIso_hom_naturality (s : S) (φ : N →+ M) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.map (diagonalizableMap S φ) ≫
        (diagonalizableFiberIso N s).hom =
      (diagonalizableFiberIso M s).hom ≫ DiagonalizableGroup.groupSchemeMap (S.residueField s)
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ)) := by
  rw [diagonalizableFiberIso, diagonalizableFiberIso, Iso.trans_hom, Iso.trans_hom,
    diagonalizableBaseChangeIso_hom_naturality_assoc, diagonalizableSpecIso_hom_naturality,
    Category.assoc]

end TauCeti.GroupScheme
