/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.EqToHom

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
  change along `S' ⟶ S` is base change from `Spec ℤ` to `S'`, naturally in the group scheme.
* `TauCeti.GroupScheme.ofSpecZSpecIso`: over an affine base `Spec R`, the base change of `Spec H`
  is `Spec A` for any identification `R ⊗[ℤ] H ≅ A` of Hopf algebras, and
  `ofSpecZSpecIso_hom_naturality` makes it natural in the pair `(H, A)`. Its composite with the
  projection to `Spec H` is computed by `ofSpecZSpecIso_inv_left_fst`.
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

/-- **The projection to `Spec H`.** The inverse of `ofSpecZSpecIso`, followed by the projection from
the fibre product with `Spec H` over `Spec ℤ`, is `Spec` of the composite of `H → R ⊗[ℤ] H`,
`x ↦ 1 ⊗ x`, with the identification `e : R ⊗[ℤ] H ≅ A`. -/
theorem ofSpecZSpecIso_inv_left_fst (H : CommHopfAlgCat.{u} (ULift.{u} ℤ))
    {A : CommHopfAlgCat.{u} R} (e : CommHopfAlgCat.baseChange (K := R) H ≅ A) {φ : H →+* A}
    (hφ : ∀ x : H, e.hom.hom (Algebra.TensorProduct.includeRight (R := ULift.{u} ℤ) (A := R)
      (B := H) x) = φ x) :
    (ofSpecZSpecIso R H e).inv.hom.hom.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom φ) := by
  -- the underlying schemes of the Hopf spectra are spectra by definition, which `rw` does not see
  have hg := specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from (Spec (.of R)))
    (Spec.map (CommRingCat.ofHom (algebraMap _ R)))
  have h₀ (X : Grp (Over (Spec (.of (ULift.{u} ℤ))))) :
      ((Functor.mapGrpNatIso (eqToIso (congrArg (fun g ↦ Over.pullback g) hg))).app
        X).inv.hom.hom.left ≫ pullback.fst X.X.hom _ = pullback.fst X.X.hom _ := by
    rw [Iso.app_inv, Functor.mapGrpNatIso_inv_app_hom_hom, eqToIso.inv, eqToHom_app,
      Over.eqToHom_left]
    exact eqToHom_comp_pullback_fst X.X.hom hg.symm _
  have h : (ofSpecZSpecIso R H e).inv.hom.hom.left ≫ pullback.fst _ _ =
      ((hopfSpec (CommRingCat.of R)).map e.hom.op).hom.hom.left ≫
        (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := R) H).inv.hom.hom.left ≫
          pullback.fst _ _ := by
    rw [ofSpecZSpecIso]
    simp only [Iso.trans_inv, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (h₀ _))))
  rw [h, AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left_fst,
    hopfSpec_map_hom_hom_left]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext x
  exact hφ x

end Spec

end TauCeti.GroupScheme
