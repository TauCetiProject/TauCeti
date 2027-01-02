/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.PELData.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SeparatesPoints
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Structure
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
public import TauCeti.LinearAlgebra.Matrix.SignatureCondition
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Theta families

Let `D` be PEL data over a CM field `E`. A *theta family* for `D` over a scheme `S` over
`Spec 𝓞_E` is a commutative abelian scheme `A` over `S` with an action of `𝓞_E`, a line
bundle `L` on `A` with coordinates indexed by `D.dualTorsion`, and `𝓞_E`-linear level points
indexed by `D.levelTorsion`, such that
* the coordinates separate the points of `A` over `S`;
* over every local ring, the coordinates form a theta structure for the Lagrangian of `D`;
* the class of `L` has the class laws of `D`;
* `A` has relative dimension `|n| · |Φ|` and satisfies the signature condition on Lie charts;
* points of `S` are determined by the homogeneous coordinates of their level points.

An *object* of a theta family over a scheme `T` is a `T`-point `x` of `S`; its theta data is the
pull-back of the data of the family along `x`. The coordinates of an object separate points, its
class has the class laws of `D`, and over a local ring its coordinates form a theta structure.

## Main definitions

* `TauCeti.PELData.ThetaDatum`: the data of a theta family, without its laws.
* `TauCeti.PELData.ThetaDatum.baseChange`: base change of theta data.
* `TauCeti.PELData.ThetaDatum.IsThetaFamily`: the laws of a theta family.
* `TauCeti.PELData.ThetaFamily`: theta families.
* `TauCeti.PELData.ThetaFamily.Object`, `TauCeti.PELData.ThetaFamily.Object.datum`: objects of a
  theta family and their theta data.
* `TauCeti.PELData.ThetaFamily.Object.baseHom`: the structure map `𝓞_E → R` of an object over
  `Spec R`.
* `TauCeti.PELData.ThetaFamily.Object.pullSection`: pull-back of sections of the abelian scheme of
  an object `x` along `b : T' ⟶ T`, to sections of that of `b ≫ x`.

## Main results

* `TauCeti.PELData.ThetaFamily.Object.hasClassLaws`,
  `TauCeti.PELData.ThetaFamily.Object.separatesPointsOver`,
  `TauCeti.PELData.ThetaFamily.Object.exists_isThetaStructure`: the laws of a family pass to its
  objects.
* `TauCeti.PELData.ThetaFamily.Object.specMap_ofHom_baseHom`: the structure map of an object `x`
  over `Spec R` induces the morphism `x ≫ τ` to `Spec 𝓞_E`.
* `TauCeti.PELData.ThetaFamily.Object.exists_isSectionLift_pullback`: the projection between an
  object and its pullback lifts to sections and sends the coordinates to the pulled-back ones.

## Implementation notes

The level points are an additive map to the sections with a separate law for the action of
`𝓞_E`, rather than a semilinear map, so that the structure does not depend on a module structure
on the sections. The universe of the index type `n` is that of the schemes, as the coordinates
define a projective map.

## References

* Adapted from `New.ThetaFamily`, `New.ThetaObject` and `New.ThetaObject.baseHom` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.PELData

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type u} [Fintype n] (D : PELData E Φ φ₀ n)

/-- **Theta data.** The data of a theta family for the PEL data `D` over a scheme `S`, without its
laws: a commutative abelian scheme `A` over `S` with an action of `𝓞_E`, a line bundle on `A`
with coordinates indexed by `D.dualTorsion`, and an `𝓞_E`-linear map from the classes killed by
the level to the sections of `A` (the *level points*). -/
structure ThetaDatum (S : Scheme.{u}) where
  /-- The abelian scheme. -/
  toAbelianScheme : AbelianScheme S
  /-- The abelian scheme is commutative. -/
  [isCommMonObj : IsCommMonObj toAbelianScheme.toOver]
  /-- The action of `𝓞_E`. -/
  action : 𝓞 E →+* End (CommGrp.mk toAbelianScheme.toOver)
  /-- The line bundle. -/
  lineBundle : InvertibleSheaf toAbelianScheme.toOver.left
  /-- The coordinates, indexed by `D.dualTorsion`. -/
  coordinate : D.dualTorsion → Γ(lineBundle.obj, ⊤)
  /-- The level points. -/
  levelPoint : D.levelTorsion →+ Additive (𝟙_ (Over S) ⟶ toAbelianScheme.toOver)
  /-- The level points are `𝓞_E`-linear through `action`. -/
  levelPoint_smul (a : 𝓞 E) (l : D.levelTorsion) :
    (levelPoint (a • l)).toMul = (levelPoint l).toMul ≫ (action a).asHom.hom.hom.hom

attribute [instance] ThetaDatum.isCommMonObj

namespace ThetaDatum

variable {D} {S T : Scheme.{u}}

/-- The group scheme of theta data, as an object over the base. -/
abbrev toOver (X : D.ThetaDatum S) : Over S := X.toAbelianScheme.toOver

/-- **Base change of theta data** along `t : T ⟶ S`: the abelian scheme, its action, the
pull-back of the line bundle with the pulled-back coordinates, and the pulled-back level
points. -/
@[expose] noncomputable def baseChange (X : D.ThetaDatum S) (t : T ⟶ S) : D.ThetaDatum T where
  toAbelianScheme := X.toAbelianScheme.baseChange t
  isCommMonObj := inferInstance
  action := (GroupScheme.endBaseChange t X.toOver).comp X.action
  lineBundle := (InvertibleSheaf.pullback (Limits.pullback.fst X.toOver.hom t)).obj X.lineBundle
  coordinate s := (Limits.pullback.fst X.toOver.hom t).pullbackSectionsLE
    X.lineBundle.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (X.coordinate s)
  levelPoint := (AddMonoidHom.toMultiplicativeLeft.symm
    ((Over.sectionsPullbackAlong t X.toOver).comp
      (AddMonoidHom.toMultiplicativeLeft X.levelPoint)))
  levelPoint_smul a l :=
    -- the sections of `(Over.pullback t).obj X.toOver`, the target of `sectionsPullbackAlong`, are
    -- those of the base change only after unfolding, so this is assembled by unification, not `rw`
    ((congrArg (Over.sectionsPullbackAlong t X.toOver) (X.levelPoint_smul a l)).trans
      (Over.sectionsPullbackAlong_comp t _ _)).trans
      (congrArg (_ ≫ ·) (GroupScheme.endBaseChange_apply_asHom_hom_hom_hom t (X.action a)).symm)

/-- The abelian scheme of the base change of theta data is the base change of the abelian
scheme. -/
@[simp]
theorem baseChange_toAbelianScheme (X : D.ThetaDatum S) (t : T ⟶ S) :
    (X.baseChange t).toAbelianScheme = X.toAbelianScheme.baseChange t :=
  (rfl)

/-- The action on the base change of theta data is the base change of the action. -/
theorem baseChange_action (X : D.ThetaDatum S) (t : T ⟶ S) :
    (X.baseChange t).action = (GroupScheme.endBaseChange t X.toOver).comp X.action :=
  (rfl)

/-- The line bundle of the base change of theta data is the pull-back of the line bundle. -/
theorem baseChange_lineBundle (X : D.ThetaDatum S) (t : T ⟶ S) :
    (X.baseChange t).lineBundle =
      (InvertibleSheaf.pullback (Limits.pullback.fst X.toOver.hom t)).obj X.lineBundle :=
  (rfl)

/-- The coordinates of the base change of theta data are the pulled-back coordinates. -/
theorem baseChange_coordinate (X : D.ThetaDatum S) (t : T ⟶ S) (s : D.dualTorsion) :
    (X.baseChange t).coordinate s = (Limits.pullback.fst X.toOver.hom t).pullbackSectionsLE
      X.lineBundle.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (X.coordinate s) :=
  (rfl)

/-- The level points of the base change of theta data are the base changes of the level
points. -/
theorem baseChange_levelPoint (X : D.ThetaDatum S) (t : T ⟶ S) (l : D.levelTorsion) :
    ((X.baseChange t).levelPoint l).toMul =
      Over.sectionsPullbackAlong t X.toOver (X.levelPoint l).toMul :=
  (rfl)

/-- The level points of theta data, restricted to `D.dualTorsion`, as a homomorphism from the
multiplicative group of `D.dualTorsion` to the sections. -/
noncomputable def dualLevelPoint (X : D.ThetaDatum S) :
    Multiplicative D.dualTorsion →* (𝟙_ (Over S) ⟶ X.toOver) :=
  AddMonoidHom.toMultiplicativeLeft
    (X.levelPoint.comp (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))

theorem dualLevelPoint_apply (X : D.ThetaDatum S) (s : Multiplicative D.dualTorsion) :
    X.dualLevelPoint s =
      (X.levelPoint.comp (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion) s.toAdd).toMul :=
  (rfl)

/-- A family `v` of functions on `Spec B` is *a vector of coordinates of the level point* at
`l ∈ D.levelTorsion` along `t : Spec B ⟶ S` when it is a vector of homogeneous coordinates, for the
coordinates of `X`, of the level point at `l` pulled back along `t`, that is of the point
`t ≫ (X.levelPoint l).toMul.left` of `A`. -/
abbrev IsLevelCoordinates (X : D.ThetaDatum S) {B : CommRingCat.{u}} (t : Spec B ⟶ S)
    (l : D.levelTorsion) (v : D.dualTorsion → Γ(Spec B, ⊤)) : Prop :=
  (t ≫ (X.levelPoint l).toMul.left).IsHomogeneousCoordinates X.lineBundle.obj X.coordinate v

/-- **The laws of a theta family**, for theta data `X` over a scheme `S` over
`Spec 𝓞_E`:
* the coordinates separate the points of `A` over `S`;
* after base change to any local ring, the coordinates form a theta structure for the Lagrangian
  of `D` and the level points at `D.dualTorsion`;
* the class of the line bundle has the class laws of `D`;
* `A` is smooth of relative dimension `|n| · |Φ|`, and over every local ring, for every integer
  `b`, there is a Lie chart whose matrices satisfy the signature condition at `1 - β - b`, `β - b`;
* two points of `S` with values in a ring, over the same point of `Spec 𝓞_E`, at which the level
  points have common homogeneous coordinates, are equal. -/
structure IsThetaFamily (X : D.ThetaDatum S) (τ : S ⟶ Spec (.of (𝓞 E))) : Prop where
  /-- The coordinates separate the points of the abelian scheme over the base. -/
  separatesPointsOver : X.lineBundle.SeparatesPointsOver X.coordinate X.toOver.hom
  /-- The theta law over local rings. -/
  exists_isThetaStructure {B : Type u} [CommRing B] [IsLocalRing B] (t : Spec (.of B) ⟶ S) :
    ∃ c : D.dualTorsion → AddChar D.dualTorsion B,
      IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion) (X.baseChange t).dualLevelPoint
        (X.baseChange t).lineBundle (X.baseChange t).coordinate c
  /-- The class of the line bundle has the class laws of `D`. -/
  hasClassLaws : D.HasClassLaws X.action (LineBundleClass.mk X.lineBundle)
  /-- The abelian scheme has relative dimension `|n| · |Φ|`. -/
  smoothOfRelativeDimension : SmoothOfRelativeDimension (Nat.card n * Nat.card Φ) X.toOver.hom
  /-- The signature condition on Lie charts over local rings. -/
  exists_isLieChart_hasSignature (b : ℤ) {B : CommRingCat.{u}} [IsLocalRing B]
      (t : Spec B ⟶ S) :
    ∃ (U : X.toOver.left.Opens)
      (z : ULift.{u} (Fin (Nat.card n * Nat.card Φ)) → Γ(X.toOver.left, U))
      (m : 𝓞 E → Matrix (ULift.{u} (Fin (Nat.card n * Nat.card Φ)))
        (ULift.{u} (Fin (Nat.card n * Nat.card Φ))) B),
      GroupScheme.IsLieChart X.toOver X.action t U z m ∧
        HasSignature (Spec.preimage (t ≫ τ)).hom m (1 - D.beta - b)
          (D.beta - b)
  /-- Points of the base are determined by the coordinates of their level points. -/
  eq_of_isLevelCoordinates {B : CommRingCat.{u}} (t t' : Spec B ⟶ S) (hτ : t ≫ τ = t' ≫ τ)
      (h : ∀ l, ∃ v, X.IsLevelCoordinates t l v ∧ X.IsLevelCoordinates t' l v) : t = t'

end ThetaDatum

/-- **Theta families**. A theta family for the PEL data `D` over a scheme `S` over
`Spec 𝓞_E` is theta data over `S` with the laws `PELData.ThetaDatum.IsThetaFamily`. -/
structure ThetaFamily (S : Scheme.{u}) (τ : S ⟶ Spec (.of (𝓞 E))) where
  /-- The data of the family. -/
  toThetaDatum : D.ThetaDatum S
  /-- The laws of a theta family. -/
  isThetaFamily : toThetaDatum.IsThetaFamily τ

namespace ThetaFamily

variable {D} {S T : Scheme.{u}} {τ : S ⟶ Spec (.of (𝓞 E))}

/-- An *object* of a theta family over a scheme `T` is a `T`-point of its base. -/
abbrev Object (_ : D.ThetaFamily S τ) (T : Scheme.{u}) : Type u := T ⟶ S

/-- The theta data of an object: the pull-back of the theta data of the family. -/
noncomputable abbrev Object.datum {X : D.ThetaFamily S τ} (x : X.Object T) : D.ThetaDatum T :=
  X.toThetaDatum.baseChange x

namespace Object

variable {X : D.ThetaFamily S τ}

/-- The class of the line bundle of an object has the class laws of `D`. -/
theorem hasClassLaws (x : X.Object T) :
    D.HasClassLaws x.datum.action (LineBundleClass.mk x.datum.lineBundle) := by
  have h := X.isThetaFamily.hasClassLaws.baseChange x (ρ' := x.datum.action) fun a ↦
    GroupScheme.endBaseChange_apply_asHom_hom_hom_hom _ _
  rwa [LineBundleClass.pullback_mk, ← ThetaDatum.baseChange_lineBundle] at h

/-- The coordinates of an object separate the points of its abelian scheme over `T`. -/
theorem separatesPointsOver (x : X.Object T) :
    x.datum.lineBundle.SeparatesPointsOver x.datum.coordinate x.datum.toOver.hom :=
  X.isThetaFamily.separatesPointsOver.of_isPullback
    (IsPullback.of_hasPullback X.toThetaDatum.toOver.hom x)
    -- the line bundle of `x.datum` is the pull-back (`ThetaDatum.baseChange_lineBundle`)
    (Scheme.Hom.isSectionLift_of_iso _ (Iso.refl _))

/-- Over a local ring the coordinates of an object form a theta structure. -/
theorem exists_isThetaStructure {B : Type u} [CommRing B] [IsLocalRing B]
    (x : X.Object (Spec (.of B))) :
    ∃ c : D.dualTorsion → AddChar D.dualTorsion B,
      IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion) x.datum.dualLevelPoint
        x.datum.lineBundle x.datum.coordinate c :=
  X.isThetaFamily.exists_isThetaStructure x

/-- The level point of an object, as a point of the abelian scheme of the family, is the object
followed by the level point of the family. -/
@[simp, reassoc]
theorem levelPoint_left_fst (x : X.Object T) (l : D.levelTorsion) :
    (x.datum.levelPoint l).toMul.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      x ≫ (X.toThetaDatum.levelPoint l).toMul.left := by
  rw [ThetaDatum.baseChange_levelPoint]
  exact Over.sectionsPullbackAlong_left_fst x _

/-- Pull-back along the projection of an object to the family is a lift from the line bundle of
the family to that of the object, sending the coordinates to the coordinates. -/
theorem isSectionLift_fst (x : X.Object T) :
    (Limits.pullback.fst X.toThetaDatum.toOver.hom x).IsSectionLift X.toThetaDatum.lineBundle.obj
      x.datum.lineBundle.obj fun s ↦
        (Limits.pullback.fst X.toThetaDatum.toOver.hom x).pullbackSectionsLE
          X.toThetaDatum.lineBundle.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge s :=
  -- the line bundle of `x.datum` is the pull-back (`ThetaDatum.baseChange_lineBundle`)
  Scheme.Hom.isSectionLift_of_iso _ (Iso.refl _)

/-- The projection from the abelian scheme of the object `b ≫ x` to that of `x` has a lift to
sections that carries the coordinates of `x` to the coordinates of `b ≫ x`. -/
theorem exists_isSectionLift_pullback {T' : Scheme.{u}} (x : X.Object T) (b : T' ⟶ T) :
    ∃ P : Γ(x.datum.lineBundle.obj, ⊤) → Γ((Object.datum (X := X) (b ≫ x)).lineBundle.obj, ⊤),
      ((Limits.pullbackLeftPullbackSndIso X.toThetaDatum.toOver.hom x b).inv ≫
        Limits.pullback.fst (Limits.pullback.snd X.toThetaDatum.toOver.hom x) b).IsSectionLift
        x.datum.lineBundle.obj (Object.datum (X := X) (b ≫ x)).lineBundle.obj P ∧
      ∀ i, P (x.datum.coordinate i) = (Object.datum (X := X) (b ≫ x)).coordinate i := by
  obtain ⟨P, hP, hcoord⟩ := (x.isSectionLift_fst (X := X)).exists_isSectionLift_comp_eq
    ((isSectionLift_fst (X := X) (b ≫ x)).of_eq
      ((Category.assoc _ _ _).trans (Limits.pullbackLeftPullbackSndIso_inv_fst _ _ _)).symm)
  -- the coordinates of `b ≫ x` and of `x` are pulled back (`ThetaDatum.baseChange_coordinate`)
  exact ⟨P, hP, fun i ↦ hcoord (X.toThetaDatum.coordinate i)⟩

/-- Homogeneous coordinates of a level point of an object, for its own coordinates, are
homogeneous coordinates of the corresponding point of the family. -/
theorem isLevelCoordinates_of_isHomogeneousCoordinates {B : CommRingCat.{u}}
    (x : X.Object (Spec B)) (l : D.levelTorsion) {v : D.dualTorsion → Γ(Spec B, ⊤)}
    (hv : (x.datum.levelPoint l).toMul.left.IsHomogeneousCoordinates x.datum.lineBundle.obj
      x.datum.coordinate v) :
    X.toThetaDatum.IsLevelCoordinates x l v := by
  rw [ThetaDatum.IsLevelCoordinates, ← levelPoint_left_fst]
  exact Scheme.Hom.IsHomogeneousCoordinates.of_isSectionLift x.isSectionLift_fst hv

variable {T' : Scheme.{u}}

/-- The *structure map* `𝓞_E → R` of an object over `Spec R`: the ring map of `x ≫ τ`. -/
noncomputable def baseHom {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) : 𝓞 E →+* R :=
  (Spec.preimage (x ≫ τ)).hom

/-- The structure map of an object over `Spec R` is the ring map of `x ≫ τ`. -/
theorem baseHom_apply {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) (c : 𝓞 E) :
    x.baseHom c = (Spec.preimage (x ≫ τ)).hom c :=
  (rfl)

/-- The structure map of an object `x` over `Spec R` induces the morphism `x ≫ τ`. -/
@[simp]
theorem specMap_ofHom_baseHom {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) :
    Spec.map (CommRingCat.ofHom x.baseHom) = x ≫ τ :=
  Spec.map_preimage (x ≫ τ)

/-- Two objects over `Spec R` have the same structure map exactly when they lie over the same point
of `Spec 𝓞_E`. -/
theorem baseHom_eq_baseHom_iff {R : Type u} [CommRing R] {x₁ x₂ : X.Object (Spec (.of R))} :
    x₁.baseHom = x₂.baseHom ↔ x₁ ≫ τ = x₂ ≫ τ := by
  rw [← specMap_ofHom_baseHom, ← specMap_ofHom_baseHom, Spec.map_inj]
  exact ⟨congrArg CommRingCat.ofHom, congrArg CommRingCat.Hom.hom⟩

/-- The structure map of the pull-back of an object along `φ : R →+* R'` is that of the object
followed by `φ`. -/
@[simp]
theorem baseHom_specMap_comp {R R' : Type u} [CommRing R] [CommRing R']
    (x : X.Object (Spec (.of R))) (φ : R →+* R') :
    baseHom (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x) = φ.comp x.baseHom := by
  have h : Spec.map (CommRingCat.ofHom (baseHom (X := X) (Spec.map (CommRingCat.ofHom φ) ≫ x))) =
      Spec.map (CommRingCat.ofHom (φ.comp x.baseHom)) := by
    rw [specMap_ofHom_baseHom, CommRingCat.ofHom_comp, Spec.map_comp, specMap_ofHom_baseHom,
      Category.assoc]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- **Pull-back of sections of objects.** A section of the abelian scheme of an object `x` over
`T` pulls back along `b : T' ⟶ T` to a section of the abelian scheme of the object `b ≫ x`. -/
noncomputable def pullSection (x : X.Object T) (b : T' ⟶ T) :
    (𝟙_ (Over T) ⟶ x.datum.toOver) →* (𝟙_ (Over T') ⟶ (Object.datum (X := X) (b ≫ x)).toOver) :=
  let G := X.toThetaDatum.toOver
  let e := Over.sectionsMulEquivPullback x G
  let e' := Over.sectionsMulEquivPullback (b ≫ x) G
  -- `x.datum` is the base change of `X.toThetaDatum` along `x`, so `x.datum.toOver` is
  -- `(Over.pullback x).obj G` by definition, see `AbelianScheme.baseChange_toOver`. Likewise for
  -- `b ≫ x`. The group laws agree by `AbelianScheme.grpMk_baseChange_toOver`.
  e'.symm.toMonoidHom.comp
    (((yonedaMonObj G).map (Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x).op).hom.comp
      e.toMonoidHom)

/-- To pull a section `p` of `x` back along `b`, precompose the corresponding point of the family
with `b` and take the corresponding section over `b ≫ x`. -/
theorem pullSection_apply (x : X.Object T) (b : T' ⟶ T) (p : 𝟙_ (Over T) ⟶ x.datum.toOver) :
    let G := X.toThetaDatum.toOver
    x.pullSection b p =
      (Over.sectionsMulEquivPullback (b ≫ x) G).symm
        ((Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x) ≫ Over.sectionsMulEquivPullback x G p) := by
  let G := X.toThetaDatum.toOver
  -- By definition `pullSection` is the composite of `sectionsMulEquivPullback x G`, the map of
  -- `yonedaMonObj G` along `b` and the inverse of `sectionsMulEquivPullback (b ≫ x) G`. As `p` is a
  -- section of `x.datum.toOver`, which is the pullback of `G` by definition
  -- (`AbelianScheme.baseChange_toOver`), but not syntactically, `rw` does not find
  -- `MonoidHom.comp_apply` or `yonedaMonObj_map_hom_apply` in the goal.
  exact congrArg (Over.sectionsMulEquivPullback (b ≫ x) G).symm
    (yonedaMonObj_map_hom_apply G (Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x).op
      (Over.sectionsMulEquivPullback x G p))

/-- The pull-back of a section of `x` along `b`, followed by the projection to the abelian scheme of
the family, is `b` followed by the section and the projection. -/
@[simp, reassoc]
theorem pullSection_left_fst (x : X.Object T) (b : T' ⟶ T) (p : 𝟙_ (Over T) ⟶ x.datum.toOver) :
    (x.pullSection b p).left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom (b ≫ x) =
      b ≫ p.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x := by
  let G := X.toThetaDatum.toOver
  let q : Over.mk (b ≫ x) ⟶ G :=
    (Over.homMk b : Over.mk (b ≫ x) ⟶ Over.mk x) ≫ Over.sectionsMulEquivPullback x G p
  rw [pullSection_apply]
  -- `x.datum.toOver` is the pullback of `G` along `x` by definition
  -- (`AbelianScheme.baseChange_toOver`), and likewise for `b ≫ x`. As `p` and `x.pullSection b p`
  -- are stated with the data, `rw` does not find the evaluations of `sectionsMulEquivOfIsPullback`.
  -- The squares are about the source and the structure morphism of the pullback
  -- (`Over.pullback_obj_left`, `Over.pullback_obj_hom`).
  have hq := Over.sectionsMulEquivOfIsPullback_symm_apply_left_comp
    (.of_hasPullback G.hom (b ≫ x)) (Over.mul_left_pullback_fst (b ≫ x) G) q
  exact hq.trans (congrArg (b ≫ ·) (Over.sectionsMulEquivOfIsPullback_apply_left
    (.of_hasPullback G.hom x) (Over.mul_left_pullback_fst x G) p))

/-- Morphisms to the abelian scheme of an object are determined by their projections to the
abelian scheme of the family. -/
theorem hom_ext_fst (x : X.Object T) {W : Over T} {f g : W ⟶ x.datum.toOver}
    (h : f.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      g.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x) : f = g :=
  Over.OverMorphism.ext (Limits.pullback.hom_ext h ((Over.w f).trans (Over.w g).symm))

/-- The action on an object, followed by the projection to the family, is the projection followed
by the action on the family. -/
@[reassoc]
theorem action_left_fst (x : X.Object T) (a : 𝓞 E) :
    (x.datum.action a).asHom.hom.hom.hom.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x =
      Limits.pullback.fst X.toThetaDatum.toOver.hom x ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left := by
  rw [show x.datum.action a = GroupScheme.endBaseChange x X.toThetaDatum.toOver
      (X.toThetaDatum.action a) from RingHom.congr_fun (ThetaDatum.baseChange_action _ x) a,
    GroupScheme.endBaseChange_apply_asHom_hom_hom_hom]
  simp only [Over.pullback_map_left]
  exact Limits.pullback.lift_fst _ _ _

/-- Pull-back of sections commutes with the action. -/
theorem pullSection_comp_action (x : X.Object T) (b : T' ⟶ T) (p : 𝟙_ (Over T) ⟶ x.datum.toOver)
    (a : 𝓞 E) :
    x.pullSection b (p ≫ (x.datum.action a).asHom.hom.hom.hom) =
      x.pullSection b p ≫ ((Object.datum (X := X) (b ≫ x)).action a).asHom.hom.hom.hom := by
  refine hom_ext_fst (X := X) (b ≫ x) ?_
  -- `x.datum.toOver.left` is the pullback of `X.toThetaDatum.toOver.left` along `x` only up to
  -- unfolding, so `rw` cannot rewrite these composites; `Category.assoc` is applied directly to
  -- `(p ≫ action).left ≫ fst`, which is `p.left ≫ action.left ≫ fst` by `Over.comp_left`, a
  -- definitional equality
  calc _ = b ≫ (p ≫ (x.datum.action a).asHom.hom.hom.hom).left ≫
        Limits.pullback.fst X.toThetaDatum.toOver.hom x := pullSection_left_fst x b _
    _ = b ≫ p.left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom x ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left :=
      congrArg (b ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (p.left ≫ ·) (action_left_fst x a)))
    _ = (x.pullSection b p).left ≫ Limits.pullback.fst X.toThetaDatum.toOver.hom (b ≫ x) ≫
        (X.toThetaDatum.action a).asHom.hom.hom.hom.left :=
      (pullSection_left_fst_assoc x b p _).symm
    _ = _ := (congrArg ((x.pullSection b p).left ≫ ·)
        (action_left_fst (X := X) (b ≫ x) a).symm).trans (Category.assoc _ _ _).symm

/-- Pull-back of sections carries the level points to the level points. -/
@[simp]
theorem pullSection_levelPoint (x : X.Object T) (b : T' ⟶ T) (l : D.levelTorsion) :
    x.pullSection b (x.datum.levelPoint l).toMul =
      ((Object.datum (X := X) (b ≫ x)).levelPoint l).toMul := by
  refine hom_ext_fst (X := X) (b ≫ x) ?_
  rw [pullSection_left_fst, levelPoint_left_fst, levelPoint_left_fst (X := X) (b ≫ x),
    Category.assoc]

end Object

end ThetaFamily

end TauCeti.PELData
