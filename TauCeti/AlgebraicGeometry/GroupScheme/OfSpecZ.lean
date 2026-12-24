/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Group schemes base changed from `Spec ℤ`

Several group schemes over an arbitrary base scheme `S` are defined as the base change, along the
unique morphism `S ⟶ Spec ℤ`, of a group scheme over `Spec ℤ`: for instance the diagonalizable
group schemes `D_S(M)` of `TauCeti.GroupScheme.diagonalizable` and the constant group schemes
`G_S` of `TauCeti.GroupScheme.constant`. This file records the structure that every such
construction inherits, so that each of them only supplies its group scheme over `Spec ℤ` and its
coordinate base change.

## Main declarations

* `TauCeti.GroupScheme.ofSpecZ_X_hom_of_isStableUnderBaseChange`: a property of morphisms stable
  under base change passes from a group scheme over `Spec ℤ` to its base change.
* `TauCeti.GroupScheme.isCommMonObj_ofSpecZ`: the base change of a commutative group scheme over
  `Spec ℤ` is commutative.
* `TauCeti.GroupScheme.ofSpecZBaseChangeIso`: base change from `Spec ℤ` to `S` followed by base
  change along `S' ⟶ S` is base change from `Spec ℤ` to `S'`, naturally in the group scheme; its
  inverse commutes with the projections to the group scheme over `Spec ℤ`
  (`ofSpecZBaseChangeIso_inv_app_left_fst_fst`), and it is coherent for composable base changes
  (`ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackCompIsoOfEq_inv_app`) and for base change
  along the identity (`ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackId_hom_app`).
* `TauCeti.GroupScheme.ofSpecZSpecIso`: over an affine base `Spec R`, the base change of `Spec H`
  is `Spec A` for any identification `R ⊗[ℤ] H ≅ A` of Hopf algebras, and
  `ofSpecZSpecIso_hom_naturality` makes it natural in the pair `(H, A)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

/-- A property of morphisms stable under base change holds for the structure morphism of the base
change from `Spec ℤ` of a group scheme as soon as it holds over `Spec ℤ`. -/
theorem ofSpecZ_X_hom_of_isStableUnderBaseChange {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (S : Scheme.{u})
    {X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))} (h : P X.X.hom) :
    P ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj X).X.hom :=
  P.pullback_snd _ _ h

/-- The base change from `Spec ℤ` of a commutative group scheme is commutative. -/
instance isCommMonObj_ofSpecZ (S : Scheme.{u})
    (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) [IsCommMonObj X.X] :
    IsCommMonObj ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj X).X :=
  -- `mapGrp` equips `F.obj X` with the group structure `Functor.obj.instGrpObj`, whose monoid
  -- structure is the one `Functor.isCommMonObj_obj` shows commutative for a braided `F`.
  Functor.isCommMonObj_obj (F := Over.pullback (specULiftZIsTerminal.from S)) (M := X.X)

/-- Base change of group schemes from `Spec ℤ` to `S`, followed by base change along
`f : S' ⟶ S`, is base change from `Spec ℤ` to `S'`, naturally in the group scheme over `Spec ℤ`.
It is a reducible abbreviation of `Over.mapGrpPullbackCompOfEq`, so that the simp lemmas
`Over.mapGrpPullbackCompOfEq_hom_app_hom_hom` and `Over.mapGrpPullbackCompOfEq_inv_app_hom_hom`
describe its components. -/
noncomputable abbrev ofSpecZBaseChangeIso {S S' : Scheme.{u}} (f : S' ⟶ S) :
    (Over.pullback (specULiftZIsTerminal.from S)).mapGrp ⋙ (Over.pullback f).mapGrp ≅
      (Over.pullback (specULiftZIsTerminal.from S')).mapGrp :=
  Over.mapGrpPullbackCompOfEq f (specULiftZIsTerminal.hom_ext _ _)

/-- The inverse of the comparison `ofSpecZBaseChangeIso`, followed by the first projections of the
two pullbacks, is the first projection of the base change from `Spec ℤ` to `S'`: the comparison is
the identity on the factor `X` of `X ×_{Spec ℤ} S'` and `(X ×_{Spec ℤ} S) ×_S S'`. -/
@[reassoc]
theorem ofSpecZBaseChangeIso_inv_app_left_fst_fst {S S' : Scheme.{u}} (f : S' ⟶ S)
    (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) :
    ((ofSpecZBaseChangeIso f).inv.app X).hom.hom.left ≫
        pullback.fst (pullback.snd X.X.hom (specULiftZIsTerminal.from S)) f ≫
          pullback.fst X.X.hom (specULiftZIsTerminal.from S) =
      pullback.fst X.X.hom (specULiftZIsTerminal.from S') := by
  -- The underlying morphism over `S'` is a component of `Over.pullbackCompIsoOfEq`.
  have h : ((ofSpecZBaseChangeIso f).inv.app X).hom.hom =
      (Over.pullbackCompIsoOfEq (specULiftZIsTerminal.hom_ext (f ≫ specULiftZIsTerminal.from S)
        (specULiftZIsTerminal.from S'))).inv.app X.X :=
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app _ _ _
  exact (congrArg (fun φ ↦ φ.left ≫ _) h).trans
    (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ _)

/-- The comparisons `ofSpecZBaseChangeIso` are coherent for composable base changes: for
`f' : S'' ⟶ S'` and `f' ≫ f = h`, identifying the base change of `X` from `Spec ℤ` to `S''` with
the base change along `h` of its base change to `S` agrees with identifying it first with the base
change along `f'` of its base change to `S'`, and then the latter with the base change along `f`
of its base change to `S`. -/
theorem ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackCompIsoOfEq_inv_app
    {S S' S'' : Scheme.{u}} (f : S' ⟶ S) (f' : S'' ⟶ S') {h : S'' ⟶ S} (w : f' ≫ f = h)
    (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) :
    ((ofSpecZBaseChangeIso h).inv.app X).hom.hom ≫
        (Over.pullbackCompIsoOfEq w).inv.app
          ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj X).X =
      ((ofSpecZBaseChangeIso f').inv.app X).hom.hom ≫
        (Over.pullback f').map ((ofSpecZBaseChangeIso f).inv.app X).hom.hom := by
  have hab : f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S' :=
    specULiftZIsTerminal.hom_ext _ _
  have hyb : h ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S'' :=
    specULiftZIsTerminal.hom_ext _ _
  have hxv : f' ≫ specULiftZIsTerminal.from S' = specULiftZIsTerminal.from S'' :=
    specULiftZIsTerminal.hom_ext _ _
  -- Invert the coherence of `Over.pullbackCompIsoOfEq` for `f' ≫ f ≫ (S ⟶ Spec ℤ)`.
  have key : (Over.pullbackCompIsoOfEq hyb).inv.app X.X ≫
      (Over.pullbackCompIsoOfEq w).inv.app ((Over.pullback (specULiftZIsTerminal.from S)).obj X.X) =
      (Over.pullbackCompIsoOfEq hxv).inv.app X.X ≫
        (Over.pullback f').map ((Over.pullbackCompIsoOfEq hab).inv.app X.X) := by
    rw [← cancel_epi ((Over.pullbackCompIsoOfEq hxv).hom.app X.X), Iso.hom_inv_id_app_assoc,
      Over.pullbackCompIsoOfEq_hom_app_eq w hab hyb hxv X.X]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  -- The comparisons `ofSpecZBaseChangeIso` are components of `Over.pullbackCompIsoOfEq`.
  simp only [Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  exact key

/-- For base change along the identity `𝟙 S`, the inverse of the comparison `ofSpecZBaseChangeIso`
is inverse to the identification `Over.pullbackId` of pullback along the identity. -/
theorem ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackId_hom_app {S : Scheme.{u}}
    (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) :
    ((ofSpecZBaseChangeIso (𝟙 S)).inv.app X).hom.hom ≫
        Over.pullbackId.hom.app ((Over.pullback (specULiftZIsTerminal.from S)).obj X.X) =
      𝟙 _ := by
  -- The comparison is a component of `Over.pullbackCompIsoOfEq` for `𝟙 S ≫ (S ⟶ Spec ℤ)`.
  have key : (Over.pullbackCompIsoOfEq (Category.id_comp (specULiftZIsTerminal.from S))).inv.app
      X.X ≫ Over.pullbackId.hom.app ((Over.pullback (specULiftZIsTerminal.from S)).obj X.X) =
      𝟙 _ := by
    rw [Over.pullbackCompIsoOfEq_inv_app, Category.assoc,
      Over.pullbackComp_id_left_hom_app_comp_pullbackId, eqToHom_trans, eqToHom_refl]
  exact (congrArg (· ≫ _)
    (Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app _ _ X)).trans key

section Spec

variable (R : Type u) [CommRing R] [Algebra (ULift.{u} ℤ) R]

/-- Over an affine base `Spec R`, the base change from `Spec ℤ` of the Hopf spectrum `Spec H` is
`Spec A`, for an identification `e : R ⊗[ℤ] H ≅ A` of commutative Hopf algebras over `R`. Over
`Spec R`, base change from `Spec ℤ` is base change along `Spec` of the ring map `ℤ → R`, by
terminality of `Spec ℤ`; the Hopf spectra are then compared through `e`. -/
noncomputable def ofSpecZSpecIso (H : CommHopfAlgCat.{u} (ULift.{u} ℤ))
    {A : CommHopfAlgCat.{u} R} (e : CommHopfAlgCat.baseChange (K := R) H ≅ A) :
    (Over.pullback (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))).mapGrp.obj
        ((hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj (op H)) ≅
      (hopfSpec (CommRingCat.of R)).obj (op A) :=
  (Functor.mapGrpNatIso (eqToIso (congrArg (fun g ↦ Over.pullback g)
      (specULiftZIsTerminal.hom_ext _ (Spec.map (CommRingCat.ofHom (algebraMap _ R))))))).app _ ≪≫
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso H ≪≫
    (hopfSpec (CommRingCat.of R)).mapIso e.symm.op

/-- **A coordinate square gives a square of base changes from `Spec ℤ`.** If the identifications
`b : R ⊗[ℤ] H ≅ A` and `b' : R ⊗[ℤ] H' ≅ A'` intertwine `R ⊗ f` with `g`, then
`ofSpecZSpecIso` intertwines the base change of `Spec f` with `Spec g`. -/
@[reassoc]
theorem ofSpecZSpecIso_hom_naturality {H H' : CommHopfAlgCat.{u} (ULift.{u} ℤ)}
    {A A' : CommHopfAlgCat.{u} R} (f : H' ⟶ H) (g : A' ⟶ A)
    (b : CommHopfAlgCat.baseChange (K := R) H ≅ A)
    (b' : CommHopfAlgCat.baseChange (K := R) H' ≅ A')
    (h : CommHopfAlgCat.baseChangeMap (K := R) f ≫ b.hom = b'.hom ≫ g) :
    (Over.pullback (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))).mapGrp.map
          ((hopfSpec (CommRingCat.of (ULift.{u} ℤ))).map f.op) ≫
        (ofSpecZSpecIso R H' b').hom =
      (ofSpecZSpecIso R H b).hom ≫ (hopfSpec (CommRingCat.of R)).map g.op := by
  rw [ofSpecZSpecIso, ofSpecZSpecIso]
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  -- First the change of the structure morphism `Spec R ⟶ Spec ℤ`, then the coordinate square.
  rw [NatTrans.naturality_assoc]
  congr 1
  have h' := AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _ h
  simp only [Iso.trans_hom, Category.assoc] at h'
  exact h'

end Spec

end TauCeti.GroupScheme
