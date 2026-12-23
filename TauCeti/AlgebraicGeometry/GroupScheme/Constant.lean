/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
public import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ

/-!
# Constant finite group schemes over a base

For a finite group `G` and a scheme `S`, the constant group scheme `G_S` is, classically, the
disjoint union of copies of `S` indexed by `G`, the relative spectrum of `∏_{g ∈ G} 𝒪_S`. It is
defined here as the base change along `S ⟶ Spec ℤ` of the constant group scheme `Spec (G → ℤ)` of
`TauCeti.ConstantGroup.groupScheme`, exactly as the diagonalizable group schemes `D_S(M)` of
`TauCeti.GroupScheme.diagonalizable` are, and it inherits the comparisons of
`TauCeti.GroupScheme.ofSpecZBaseChangeIso` and `TauCeti.GroupScheme.ofSpecZSpecIso`. A group
homomorphism `φ : G →* H` induces `φ_S : G_S ⟶ H_S`, covariantly.

The structure morphism of `G_S` is finite and étale, hence flat and locally of finite presentation:
each property is stable under base change and holds over `Spec ℤ`, where `G → ℤ` is a finite
product of copies of `ℤ`. When `G` is commutative, so is `G_S`, and `G_S` is a finite locally free
commutative group scheme (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`); for
instance `(ℤ/Nℤ)_S` is the constant group scheme of `Multiplicative (ZMod N)`.

The formation of `G_S` commutes with base change, and over an affine base `Spec R` it is
`Spec (G → R)`, so that its fibre at a point `s` is `Spec (G → κ(s))`; these identifications are
natural in `G`. Over `Spec R`, the comparison identifies the bundled
`FiniteFlatCommGroupScheme.constant` with the finite locally free affine group scheme
`TauCeti.ConstantGroup.finiteLocallyFreeGroupScheme R G` on which Tau Ceti's affine Cartier
duality acts.

## Main declarations

* `TauCeti.GroupScheme.constant`: the constant group scheme `G_S` over `S`.
* `TauCeti.GroupScheme.constantMap`: the homomorphism `G_S ⟶ H_S` induced by `G →* H`, with
  `constantMap_id` and `constantMap_comp`, and `TauCeti.GroupScheme.constantIso`, the isomorphism
  `G_S ≅ H_S` induced by `G ≃* H`.
* `TauCeti.GroupScheme.constantSection`: the section `g_S` of `G_S` given by `g : G`,
  characterized by `baseChangeSectionMulEquiv_constantSection`, natural in `G` by
  `constantSection_comp_constantMap` and compatible with base change by
  `constantSection_baseChange`.
* `TauCeti.GroupScheme.isFinite_constant`, `etale_constant`: `G_S` is finite and étale over `S`.
  It is commutative when `G` is, by `TauCeti.GroupScheme.isCommMonObj_ofSpecZ` and
  `TauCeti.ConstantGroup.isCommMonObj_groupScheme`.
* `TauCeti.GroupScheme.constantBaseChangeIso`: the base change of `G_S` along `S' ⟶ S` is `G_{S'}`,
  coherently for composable base changes
  (`constantBaseChangeIso_inv_hom_hom_comp_pullbackCompIsoOfEq_inv_app`).
* `TauCeti.GroupScheme.constantSpecIso`: `G_{Spec R}` is `TauCeti.ConstantGroup.groupScheme R G`,
  the spectrum of `G → R`.
* `TauCeti.GroupScheme.constantFiberIso`: the fibre of `G_S` at `s` is the spectrum of
  `G → κ(s)`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant`: `G_S` as a finite locally free
  commutative group scheme, with its base change `constantBaseChangeIso` and its comparison
  `constantSpecIso` with the affine `ConstantGroup.finiteLocallyFreeGroupScheme`.

## Implementation notes

The comparison over `Spec R` is `TauCeti.GroupScheme.ofSpecZSpecIso` applied to the coordinate
base change `R ⊗[ℤ] (G → ℤ) ≅ (G → R)` of
`TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso`.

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

section Iso

variable {G H K}

/-- The isomorphism `G_S ≅ H_S` induced by a group isomorphism `e : G ≃* H`, whose two directions
are `constantMap` of `e` and of `e.symm`. -/
noncomputable def constantIso (e : G ≃* H) : constant S G ≅ constant S H where
  hom := constantMap S e.toMonoidHom
  inv := constantMap S e.symm.toMonoidHom
  hom_inv_id := by
    rw [← constantMap_comp, ← constantMap_id]
    congr 1
    ext x
    simp
  inv_hom_id := by
    rw [← constantMap_comp, ← constantMap_id]
    congr 1
    ext x
    simp

/-- The forward map of `constantIso` is `constantMap`. -/
@[simp]
theorem constantIso_hom (e : G ≃* H) : (constantIso S e).hom = constantMap S e.toMonoidHom :=
  (rfl)

/-- The backward map of `constantIso` is `constantMap` of the inverse. -/
@[simp]
theorem constantIso_inv (e : G ≃* H) : (constantIso S e).inv = constantMap S e.symm.toMonoidHom :=
  (rfl)

/-- The identity of `G` induces the identity isomorphism of `G_S`. -/
@[simp]
theorem constantIso_refl : constantIso S (MulEquiv.refl G) = Iso.refl _ := by
  ext1
  exact constantMap_id S G

/-- `constantIso` is covariant: a composite of group isomorphisms induces the composite. -/
theorem constantIso_trans (e : G ≃* H) (e' : H ≃* K) :
    constantIso S (e.trans e') = constantIso S e ≪≫ constantIso S e' := by
  ext1
  exact constantMap_comp S e.toMonoidHom e'.toMonoidHom

end Iso

/-- `G_S` is finite over `S`. -/
instance isFinite_constant : IsFinite (constant S G).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange S inferInstance

/-- `G_S` is étale over `S`; in particular it is flat and locally of finite presentation. -/
instance etale_constant : Etale (constant S G).X.hom :=
  ofSpecZ_X_hom_of_isStableUnderBaseChange S inferInstance

section BaseChange

variable {S} {S' : Scheme.{u}} (f : S' ⟶ S)

/-- The formation of `G_S` commutes with base change: pulling `G_S` back along `f : S' ⟶ S`
gives `G_{S'}`. It is a reducible abbreviation of a component of `ofSpecZBaseChangeIso`, whose
simp lemmas describe it. -/
noncomputable abbrev constantBaseChangeIso :
    (Over.pullback f).mapGrp.obj (constant S G) ≅ constant S' G :=
  (ofSpecZBaseChangeIso f).app _

variable {G H} in
/-- The base-change isomorphism `constantBaseChangeIso` is natural in the group. -/
@[reassoc]
theorem constantBaseChangeIso_hom_naturality (φ : G →* H) :
    (Over.pullback f).mapGrp.map (constantMap S φ) ≫ (constantBaseChangeIso H f).hom =
      (constantBaseChangeIso G f).hom ≫ constantMap S' φ :=
  (ofSpecZBaseChangeIso f).hom.naturality _

variable {G H} in
/-- The base-change comparison `constantBaseChangeIso` intertwines the isomorphisms `e_S` and
`e_{S'}` induced by a group isomorphism `e`. -/
theorem constantBaseChangeIso_symm_trans_mapIso_constantIso (e : G ≃* H) :
    (constantBaseChangeIso G f).symm ≪≫ (Over.pullback f).mapGrp.mapIso (constantIso S e) =
      constantIso S' e ≪≫ (constantBaseChangeIso H f).symm := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, constantIso_hom, Iso.inv_comp_eq]
  rw [← constantBaseChangeIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identifications `constantBaseChangeIso` are coherent for composable base changes: for
`f' : S'' ⟶ S'` and `f' ≫ f = h`, identifying `G_{S''}` with the base change of `G_S` along `h`
agrees with identifying it first with the base change of `G_{S'}` along `f'`, and then `G_{S'}`
with the base change of `G_S` along `f`. -/
theorem constantBaseChangeIso_inv_hom_hom_comp_pullbackCompIsoOfEq_inv_app {S'' : Scheme.{u}}
    (f' : S'' ⟶ S') {h : S'' ⟶ S} (w : f' ≫ f = h) :
    (constantBaseChangeIso G h).inv.hom.hom ≫ (Over.pullbackCompIsoOfEq w).inv.app (constant S G).X =
      (constantBaseChangeIso G f').inv.hom.hom ≫
        (Over.pullback f').map (constantBaseChangeIso G f).inv.hom.hom := by
  have hab : f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S' :=
    specULiftZIsTerminal.hom_ext _ _
  have hyb : h ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S'' :=
    specULiftZIsTerminal.hom_ext _ _
  have hxv : f' ≫ specULiftZIsTerminal.from S' = specULiftZIsTerminal.from S'' :=
    specULiftZIsTerminal.hom_ext _ _
  let X := (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X
  -- Invert the coherence of `Over.pullbackCompIsoOfEq` for `f' ≫ f ≫ (S ⟶ Spec ℤ)`.
  have key : (Over.pullbackCompIsoOfEq hyb).inv.app X ≫
      (Over.pullbackCompIsoOfEq w).inv.app ((Over.pullback (specULiftZIsTerminal.from S)).obj X) =
      (Over.pullbackCompIsoOfEq hxv).inv.app X ≫
        (Over.pullback f').map ((Over.pullbackCompIsoOfEq hab).inv.app X) := by
    rw [← cancel_epi ((Over.pullbackCompIsoOfEq hxv).hom.app X), Iso.hom_inv_id_app_assoc,
      Over.pullbackCompIsoOfEq_hom_app_eq w hab hyb hxv X]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  -- The comparisons `constantBaseChangeIso` are components of `Over.pullbackCompIsoOfEq`.
  simp only [Iso.app_inv, Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  exact key

end BaseChange

section Spec

variable (R : Type u) [CommRing R] (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]

/-- Over an affine base `Spec R`, the constant group scheme of a finite group `G` is the constant
group scheme `Spec (G → R)` of `TauCeti.ConstantGroup.groupScheme`. -/
noncomputable def constantSpecIso :
    constant (Spec (CommRingCat.of R)) G ≅ ConstantGroup.groupScheme R G :=
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  eqToIso (by rw [constant, ConstantGroup.groupScheme_def]) ≪≫
    ofSpecZSpecIso R
      (CommHopfAlgCat.of (ULift.{u} ℤ) (ConstantGroup.coordinateRing (ULift.{u} ℤ) G))
      (ConstantGroup.baseChangeCoordinateHopfAlgebraIso (ULift.{u} ℤ) R G) ≪≫
    eqToIso (ConstantGroup.groupScheme_def R G).symm

variable {G H} in
/-- The comparison `constantSpecIso` with `Spec (G → R)` is natural in the group. -/
@[reassoc]
theorem constantSpecIso_hom_naturality (φ : G →* H) :
    constantMap (Spec (CommRingCat.of R)) φ ≫ (constantSpecIso R H).hom =
      (constantSpecIso R G).hom ≫ ConstantGroup.groupSchemeMap R φ := by
  let : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  rw [constantSpecIso, constantSpecIso, constantMap_def]
  simp only [Iso.trans_hom, eqToIso.hom, ConstantGroup.groupSchemeMap_def, Functor.map_comp,
    Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact ofSpecZSpecIso_hom_naturality_assoc _ _ _ _ _
    (ConstantGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality (ULift.{u} ℤ) R φ) _

end Spec

section Fiber

variable {S} (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]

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

section Sections

open MonoidalCategory CartesianMonoidalCategory

variable {G H}

variable (G) in
/-- The section `g_S : S ⟶ G_S` given by `g : G`, the copy of `S` indexed by `g`. It is the base
change along `S ⟶ Spec ℤ` of the `ℤ`-point of `Spec (G → ℤ)` given by evaluation at `g`, so that
`g ↦ g_S` is a group homomorphism into the group of sections of `G_S`. -/
noncomputable def constantSection : G →* (𝟙_ (Over S) ⟶ (constant S G).X) :=
  (baseChangeSectionMulEquiv (specULiftZIsTerminal.from S)
      (ConstantGroup.groupScheme (ULift.{u} ℤ) G)).symm.toMonoidHom.comp
    (((yonedaGrpObj (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X).map
        (Over.homMk (specULiftZIsTerminal.from S) (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (specULiftZIsTerminal.from S) ⟶ (Spec (CommRingCat.of (ULift.{u} ℤ))).asOver
            (Spec (CommRingCat.of (ULift.{u} ℤ)))).op).hom.comp
      ((ConstantGroup.groupSchemePointMulEquiv (ULift.{u} ℤ) G (ULift.{u} ℤ)).toMonoidHom.comp
        (ConstantGroup.toPoints (ULift.{u} ℤ) G)))

/-- The section `g_S` corresponds, under the identification `baseChangeSectionMulEquiv` of sections
of `G_S` with points of `Spec (G → ℤ)` over `S`, to the evaluation point at `g` over `Spec ℤ`
restricted to `S`. This characterizes `g_S`. -/
theorem baseChangeSectionMulEquiv_constantSection (g : G) :
    baseChangeSectionMulEquiv (specULiftZIsTerminal.from S)
        (ConstantGroup.groupScheme (ULift.{u} ℤ) G) (constantSection S G g) =
      (Over.homMk (specULiftZIsTerminal.from S) (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (specULiftZIsTerminal.from S) ⟶ (Spec (CommRingCat.of (ULift.{u} ℤ))).asOver
            (Spec (CommRingCat.of (ULift.{u} ℤ)))) ≫
        ConstantGroup.groupSchemePointMulEquiv (ULift.{u} ℤ) G (ULift.{u} ℤ)
          (ConstantGroup.toPoints (ULift.{u} ℤ) G g) :=
  -- The Yoneda group functor acts by precomposition.
  MulEquiv.apply_symm_apply _ _

/-- The section `g_S` followed by the projection `G_S ⟶ Spec (G → ℤ)` is the evaluation point at
`g` over `Spec ℤ`, the underlying form of `baseChangeSectionMulEquiv_constantSection`. -/
@[simp]
theorem constantSection_left_fst (g : G) :
    (constantSection S G g).left ≫ pullback.fst (ConstantGroup.groupScheme (ULift.{u} ℤ) G).X.hom
        (specULiftZIsTerminal.from S) =
      specULiftZIsTerminal.from S ≫ (ConstantGroup.groupSchemePointMulEquiv (ULift.{u} ℤ) G
        (ULift.{u} ℤ) (ConstantGroup.toPoints (ULift.{u} ℤ) G g)).left := by
  rw [← baseChangeSectionMulEquiv_apply_left]
  exact congrArg Over.Hom.left (baseChangeSectionMulEquiv_constantSection S g)

/-- The sections `g_S` are natural in `G`: `φ_S` sends the section of `g` to the section of
`φ g`. -/
@[reassoc (attr := simp)]
theorem constantSection_comp_constantMap (φ : G →* H) (g : G) :
    constantSection S G g ≫ (constantMap S φ).hom.hom = constantSection S H (φ g) := by
  apply (baseChangeSectionMulEquiv (specULiftZIsTerminal.from S)
      (ConstantGroup.groupScheme (ULift.{u} ℤ) H)).injective
  -- `φ_S` is the base change of `φ` over `Spec ℤ` (`constantMap_def`).
  refine (baseChangeSectionMulEquiv_comp_map _
    (ConstantGroup.groupSchemeMap (ULift.{u} ℤ) φ).hom.hom _).trans ?_
  rw [baseChangeSectionMulEquiv_constantSection, baseChangeSectionMulEquiv_constantSection,
    Category.assoc, ConstantGroup.groupSchemePointMulEquiv_toPoints_comp_groupSchemeMap]

variable {S} {S' : Scheme.{u}} (f : S' ⟶ S) in
/-- The sections `g_S` are compatible with base change: under the identification
`constantBaseChangeIso` of `G_{S'}` with the base change of `G_S` along `f : S' ⟶ S`, the section
`g_{S'}` corresponds, through `baseChangeSectionMulEquiv`, to `g_S` restricted along `f`. -/
theorem constantSection_baseChange (g : G) :
    baseChangeSectionMulEquiv f (constant S G)
        (constantSection S' G g ≫ (constantBaseChangeIso G f).inv.hom.hom) =
      toUnit (Over.mk f) ≫ constantSection S G g := by
  have hd : f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S' :=
    specULiftZIsTerminal.hom_ext _ _
  have hu : (toUnit (Over.mk f)).left = f := by simp
  ext1
  apply pullback.hom_ext
  · -- Both sides project to the evaluation point at `g` over `Spec ℤ`, restricted to `S'`.
    rw [baseChangeSectionMulEquiv_apply_left, Over.comp_left, Over.comp_left, hu]
    -- The carriers are pullbacks only up to unfolding, so `rw` cannot reassociate the
    -- composites; chain the projection laws by unification instead.
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((((constantSection S' G g).left ≫= ofSpecZBaseChangeIso_inv_app_left_fst_fst f _).trans
        (constantSection_left_fst S' g)).trans ?_)
    exact ((hd =≫ _).symm.trans (Category.assoc _ _ _)).trans
      ((f ≫= (constantSection_left_fst S g).symm).trans (Category.assoc _ _ _).symm)
  · -- Both are morphisms over `S` from `Over.mk f`.
    exact (Over.w _).trans (Over.w _).symm

end Sections

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

universe u

variable (S : Scheme.{u}) (G : Type u) [CommGroup G] [Finite G]

/-- The constant group scheme `G_S` of a finite commutative group `G`, as a finite locally free
commutative group scheme over `S`. For `G = Multiplicative (ZMod N)` with `N ≠ 0` this is
`(ℤ/Nℤ)_S`. The definition is exposed so that its group object is `GroupScheme.constant S G`
without transport (`grpMk_constant`). -/
@[expose]
noncomputable def constant : FiniteFlatCommGroupScheme S :=
  ofGrp (GroupScheme.constant S G)

/-- The scheme underlying `FiniteFlatCommGroupScheme.constant S G` is that of `G_S`. -/
@[simp]
theorem constant_carrier : (constant S G).carrier = (GroupScheme.constant S G).X.left :=
  (rfl)

/-- The structure morphism of `FiniteFlatCommGroupScheme.constant S G` is that of `G_S`. -/
@[simp]
theorem constant_structureMap : (constant S G).structureMap = (GroupScheme.constant S G).X.hom :=
  (rfl)

/-- The object of `Over S` underlying `FiniteFlatCommGroupScheme.constant S G` is that of `G_S`. -/
@[simp↓]
theorem constant_toOver : (constant S G).toOver = (GroupScheme.constant S G).X :=
  (rfl)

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
  exact Iso.trans_hom _ _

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
  exact Iso.trans_hom _ _

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
