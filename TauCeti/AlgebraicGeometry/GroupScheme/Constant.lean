/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Constant finite group schemes over a base

For a finite group `G` and a scheme `S`, the constant group scheme `G_S` is, classically, the
disjoint union of copies of `S` indexed by `G`, the relative spectrum of `∏_{g ∈ G} 𝒪_S`. It is
defined here as the base change along `S ⟶ Spec ℤ` of the constant group scheme `Spec (G → ℤ)` of
`TauCeti.ConstantGroup.groupScheme`, exactly as the diagonalizable group schemes `D_S(M)` of
`TauCeti.GroupScheme.diagonalizable` are. A group
homomorphism `φ : G →* H` induces `φ_S : G_S ⟶ H_S`, covariantly.

The structure morphism of `G_S` is finite and étale, hence flat and locally of finite presentation:
each property is stable under base change and holds over `Spec ℤ`, where `G → ℤ` is a finite
product of copies of `ℤ`. When `G` is commutative, so is `G_S`, and `G_S` is a finite locally free
commutative group scheme (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`); for
instance `(ℤ/Nℤ)_S` is the constant group scheme of `Multiplicative (ZMod N)`.

The formation of `G_S` commutes with base change, and for commutative `G` over an affine base
`Spec R` it is `Spec (G → R)`, so that its fibre at a point `s` is `Spec (G → κ(s))`; these
identifications are natural in `G`. Over `Spec R`, the comparison identifies the bundled
`FiniteFlatCommGroupScheme.constant` with the finite locally free affine group scheme
`TauCeti.ConstantGroup.finiteLocallyFreeGroupScheme R G` on which Tau Ceti's affine Cartier
duality acts.

## Main declarations

* `TauCeti.GroupScheme.constant`: the constant group scheme `G_S` over `S`.
* `TauCeti.GroupScheme.constantMap`: the homomorphism `G_S ⟶ H_S` induced by `G →* H`, with
  `constantMap_id` and `constantMap_comp`.
* `TauCeti.GroupScheme.isFinite_constant`, `etale_constant`: `G_S` is finite and étale over `S`;
  `isCommMonObj_constant`: it is commutative when `G` is.
* `TauCeti.GroupScheme.constantBaseChangeIso`: the base change of `G_S` along `S' ⟶ S` is `G_{S'}`.
* `TauCeti.GroupScheme.constantSpecIso`: for commutative `G`, `G_{Spec R}` is
  `TauCeti.ConstantGroup.groupScheme R G`, the spectrum of `G → R`.
* `TauCeti.GroupScheme.constantFiberIso`: for commutative `G`, the fibre of `G_S` at `s` is the
  spectrum of `G → κ(s)`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`: `G_S` as a finite locally free
  commutative group scheme, with its base change `constantBaseChangeIso` and its comparison
  `constantSpecIso` with the affine `ConstantGroup.finiteLocallyFreeGroupScheme`.

## Implementation notes

The comparison over `Spec R` passes through the coordinate base change
`R ⊗[ℤ] (G → ℤ) ≅ (G → R)` of `TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso`, which
is stated for commutative `G` because the base change of group bialgebras it is built from is.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12: the constant groups
  `(ℤ/Nℤ)_S` and their Cartier duals `μ_N`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (G H K : Type u) [Group G] [Finite G] [Group H] [Finite H]
  [Group K] [Finite K]

/-- The constant group scheme `G_S` of a finite group `G`: the base change along `S ⟶ Spec ℤ` of
the constant group scheme `Spec (G → ℤ)`. It is a reducible abbreviation so that the base-change
API of `Over.pullback` applies to it directly. -/
noncomputable abbrev constant : Grp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
    (ConstantGroup.groupScheme (ULift.{u} ℤ) G)

variable {G H K} in
/-- The homomorphism `φ_S : G_S ⟶ H_S` induced by `φ : G →* H`: the base change of the
homomorphism of constant group schemes over `Spec ℤ` induced by `φ`. -/
noncomputable def constantMap (φ : G →* H) : constant S G ⟶ constant S H :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
    (ConstantGroup.groupSchemeMap (ULift.{u} ℤ) φ)

variable {G H K} in
/-- `constantMap` is the base change of the corresponding morphism over `Spec ℤ`. -/
theorem constantMap_def (φ : G →* H) :
    constantMap S φ =
      (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.map
        (ConstantGroup.groupSchemeMap (ULift.{u} ℤ) φ) :=
  (rfl)

/-- The identity of `G` induces the identity of `G_S`. -/
@[simp]
theorem constantMap_id : constantMap S (MonoidHom.id G) = 𝟙 _ := by
  rw [constantMap_def, ConstantGroup.groupSchemeMap_id, CategoryTheory.Functor.map_id]

variable {G H K} in
/-- `(ψ ∘ φ)_S = φ_S ≫ ψ_S`: the assignment `φ ↦ φ_S` is covariant. -/
@[simp]
theorem constantMap_comp (φ : G →* H) (ψ : H →* K) :
    constantMap S (ψ.comp φ) = constantMap S φ ≫ constantMap S ψ := by
  rw [constantMap_def, constantMap_def, constantMap_def, ConstantGroup.groupSchemeMap_comp,
    CategoryTheory.Functor.map_comp]

/-- The constant group scheme of a finite commutative group is commutative. -/
instance isCommMonObj_constant (G : Type u) [CommGroup G] [Finite G] :
    IsCommMonObj (constant S G).X :=
  -- `mapGrp` equips `F.obj X` with the group structure `Functor.obj.instGrpObj`, whose monoid
  -- structure is the one `Functor.isCommMonObj_obj` shows commutative for a braided `F`.
  Functor.isCommMonObj_obj (F := Over.pullback (specULiftZIsTerminal.from S))
    (M := (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X)

/-- A property of morphisms stable under base change holds for `G_S ⟶ S` as soon as it holds for
`Spec (G → ℤ) ⟶ Spec ℤ`. -/
private theorem constant_X_hom_of_isStableUnderBaseChange {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    (h : P (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X.hom) :
    P (constant S G).X.hom :=
  P.pullback_snd _ _ h

/-- `G_S` is finite over `S`. -/
instance isFinite_constant : IsFinite (constant S G).X.hom :=
  constant_X_hom_of_isStableUnderBaseChange S G inferInstance

/-- `G_S` is étale over `S`; in particular it is flat and locally of finite presentation. -/
instance etale_constant : Etale (constant S G).X.hom :=
  constant_X_hom_of_isStableUnderBaseChange S G inferInstance

section BaseChange

variable {S} {S' : Scheme.{u}} (f : S' ⟶ S)

/-- The formation of `G_S` commutes with base change: pulling `G_S` back along `f : S' ⟶ S`
gives `G_{S'}`. -/
noncomputable def constantBaseChangeIso :
    (Over.pullback f).mapGrp.obj (constant S G) ≅ constant S' G :=
  (Over.mapGrpPullbackCompOfEq f (specULiftZIsTerminal.hom_ext _ _)).app _

/-- The morphism in `Over S'` underlying `constantBaseChangeIso` is the comparison
`Over.pullbackComp` of the pullbacks along `f ≫ (S ⟶ Spec ℤ)` and `S' ⟶ Spec ℤ`. -/
@[simp]
theorem constantBaseChangeIso_hom_hom_hom :
    (constantBaseChangeIso G f).hom.hom.hom =
      (Over.pullbackComp f (specULiftZIsTerminal.from S)).inv.app _ ≫
        eqToHom (congrArg (fun g ↦ (Over.pullback g).obj
          (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X)
          (specULiftZIsTerminal.hom_ext _ _)) :=
  Over.mapGrpPullbackCompOfEq_hom_app_hom_hom f _ _

/-- The morphism in `Over S'` underlying the inverse of `constantBaseChangeIso` is the comparison
`Over.pullbackComp` of the pullbacks along `S' ⟶ Spec ℤ` and `f ≫ (S ⟶ Spec ℤ)`. -/
@[simp]
theorem constantBaseChangeIso_inv_hom_hom :
    (constantBaseChangeIso G f).inv.hom.hom =
      eqToHom (congrArg (fun g ↦ (Over.pullback g).obj
          (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X)
          (specULiftZIsTerminal.hom_ext _ _)) ≫
        (Over.pullbackComp f (specULiftZIsTerminal.from S)).hom.app _ :=
  Over.mapGrpPullbackCompOfEq_inv_app_hom_hom f _ _

variable {G H} in
/-- The base-change isomorphism `constantBaseChangeIso` is natural in the group. -/
@[reassoc]
theorem constantBaseChangeIso_hom_naturality (φ : G →* H) :
    (Over.pullback f).mapGrp.map (constantMap S φ) ≫ (constantBaseChangeIso H f).hom =
      (constantBaseChangeIso G f).hom ≫ constantMap S' φ :=
  (Over.mapGrpPullbackCompOfEq f (specULiftZIsTerminal.hom_ext _ _)).hom.naturality _

end BaseChange

section Spec

variable (R : Type u) [CommRing R] (G H : Type u) [CommGroup G] [Finite G] [CommGroup H] [Finite H]

/-- The comparison of `G_{Spec R}` with `Spec (G → R)`, for a chosen ring map `ℤ → R`. -/
private noncomputable def constantSpecIsoOfAlgebra [Algebra (ULift.{u} ℤ) R] :
    constant (Spec (CommRingCat.of R)) G ≅ ConstantGroup.groupScheme R G :=
  -- Over `Spec R`, base change from `Spec ℤ` is base change along `Spec` of the ring map `ℤ → R`,
  -- by terminality of `Spec ℤ`; then compare Hopf spectra through `R ⊗[ℤ] (G → ℤ) ≅ (G → R)`.
  (Functor.mapGrpNatIso (eqToIso (congrArg (fun g ↦ Over.pullback g)
      (specULiftZIsTerminal.hom_ext _ (Spec.map (CommRingCat.ofHom (algebraMap _ R))))))).app _ ≪≫
    eqToIso (by rw [ConstantGroup.groupScheme_def]) ≪≫
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso
      (CommHopfAlgCat.of (ULift.{u} ℤ) (ConstantGroup.coordinateRing (ULift.{u} ℤ) G)) ≪≫
    (hopfSpec (CommRingCat.of R)).mapIso
      (ConstantGroup.baseChangeCoordinateHopfAlgebraIso (ULift.{u} ℤ) R G).symm.op ≪≫
    eqToIso (ConstantGroup.groupScheme_def R G).symm

variable {G H} in
private theorem constantSpecIsoOfAlgebra_hom_naturality [alg : Algebra (ULift.{u} ℤ) R]
    (φ : G →* H) :
    constantMap (Spec (CommRingCat.of R)) φ ≫ (constantSpecIsoOfAlgebra R H).hom =
      (constantSpecIsoOfAlgebra R G).hom ≫ ConstantGroup.groupSchemeMap R φ := by
  rw [constantSpecIsoOfAlgebra, constantSpecIsoOfAlgebra, constantMap_def]
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [NatTrans.naturality_assoc]
  congr 1
  simp only [eqToIso.hom, ConstantGroup.groupSchemeMap_def, Functor.map_comp, Category.assoc,
    eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  -- The remaining square is the coordinate naturality of `R ⊗[ℤ] (G → ℤ) ≅ (G → R)`.
  have h := AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (ConstantGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality (ULift.{u} ℤ) R φ)
  simp only [Iso.trans_hom, Category.assoc] at h
  exact (reassoc_of% h) _

/-- Over an affine base `Spec R`, the constant group scheme of a finite commutative group `G` is
the constant group scheme `Spec (G → R)` of `TauCeti.ConstantGroup.groupScheme`. -/
noncomputable def constantSpecIso :
    constant (Spec (CommRingCat.of R)) G ≅ ConstantGroup.groupScheme R G :=
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  constantSpecIsoOfAlgebra R G

variable {G H} in
/-- The comparison `constantSpecIso` with `Spec (G → R)` is natural in the group. -/
@[reassoc]
theorem constantSpecIso_hom_naturality (φ : G →* H) :
    constantMap (Spec (CommRingCat.of R)) φ ≫ (constantSpecIso R H).hom =
      (constantSpecIso R G).hom ≫ ConstantGroup.groupSchemeMap R φ := by
  rw [constantSpecIso, constantSpecIso]
  exact constantSpecIsoOfAlgebra_hom_naturality (alg := _) R φ

end Spec

section Fiber

variable {S} (G H : Type u) [CommGroup G] [Finite G] [CommGroup H] [Finite H]

/-- The fibre of the constant group scheme `G_S` at a point `s : S` is the constant group scheme
`Spec (G → κ(s))` over the residue field. -/
noncomputable def constantFiberIso (s : S) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj (constant S G) ≅
      ConstantGroup.groupScheme (S.residueField s) G :=
  constantBaseChangeIso G (S.fromSpecResidueField s) ≪≫ constantSpecIso (S.residueField s) G

variable {G H} in
/-- The fibre comparison `constantFiberIso` is natural in the group. -/
@[reassoc]
theorem constantFiberIso_hom_naturality (s : S) (φ : G →* H) :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.map (constantMap S φ) ≫
        (constantFiberIso H s).hom =
      (constantFiberIso G s).hom ≫ ConstantGroup.groupSchemeMap (S.residueField s) φ := by
  rw [constantFiberIso, constantFiberIso, Iso.trans_hom, Iso.trans_hom,
    constantBaseChangeIso_hom_naturality_assoc, constantSpecIso_hom_naturality, Category.assoc]

end Fiber

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

universe u

variable (S : Scheme.{u}) (G : Type u) [CommGroup G] [Finite G]

/-- The constant group scheme `G_S` of a finite commutative group `G`, as a finite locally free
commutative group scheme over `S`. For `G = Multiplicative (ZMod N)` with `N ≠ 0` this is
`(ℤ/Nℤ)_S`. The definition is exposed so that its group object is `GroupScheme.constant S G`
without transport (`grpMk_constant`). -/
@[expose]
noncomputable def constant : FiniteFlatCommGroupScheme S where
  carrier := (GroupScheme.constant S G).X.left
  structureMap := (GroupScheme.constant S G).X.hom
  grp := inferInstanceAs (GrpObj (GroupScheme.constant S G).X)
  comm := inferInstanceAs (IsCommMonObj (GroupScheme.constant S G).X)
  finite := inferInstance
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance

/-- The group object underlying `FiniteFlatCommGroupScheme.constant S G` is `G_S`. -/
@[simp]
theorem grpMk_constant : Grp.mk (constant S G).toOver = GroupScheme.constant S G :=
  (rfl)

variable {S} in
/-- The base change of `G_S` along `f : S' ⟶ S` is `G_{S'}`, as finite locally free
commutative group schemes. -/
noncomputable def constantBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (constant S G).baseChange f ≅ constant S' G :=
  isoMk (eqToIso ((constant S G).grpMk_baseChange f) ≪≫ GroupScheme.constantBaseChangeIso G f)

variable {S} in
/-- The group-object morphism underlying `constantBaseChangeIso` is
`GroupScheme.constantBaseChangeIso`. -/
@[simp]
theorem constantBaseChangeIso_hom_hom {S' : Scheme.{u}} (f : S' ⟶ S) :
    (constantBaseChangeIso G f).hom.hom =
      eqToHom ((constant S G).grpMk_baseChange f) ≫
        (GroupScheme.constantBaseChangeIso G f).hom := by
  rw [constantBaseChangeIso, isoMk_hom, homMk_hom]
  -- The forward map of a composite isomorphism is the composite of the forward maps.
  rfl

variable (R : Type u) [CommRing R]

/-- Over an affine base `Spec R`, the finite locally free constant group scheme of `G` is the
finite locally free commutative affine group scheme `ConstantGroup.finiteLocallyFreeGroupScheme`,
the one on which Cartier duality over `R` acts. -/
noncomputable def constantSpecIso :
    constant (Spec (CommRingCat.of R)) G ≅
      (fromAffine (CommRingCat.of R)).obj (ConstantGroup.finiteLocallyFreeGroupScheme R G) :=
  isoMk (GroupScheme.constantSpecIso R G ≪≫ eqToIso (by
    rw [grpMk_fromAffine_obj, ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj]))

/-- The group-object morphism underlying `constantSpecIso` is `GroupScheme.constantSpecIso`. -/
@[simp]
theorem constantSpecIso_hom_hom :
    (constantSpecIso G R).hom.hom =
      (GroupScheme.constantSpecIso R G).hom ≫ eqToHom (by
        rw [grpMk_fromAffine_obj, ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj]) := by
  rw [constantSpecIso, isoMk_hom, homMk_hom]
  -- The forward map of a composite isomorphism is the composite of the forward maps.
  rfl

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
