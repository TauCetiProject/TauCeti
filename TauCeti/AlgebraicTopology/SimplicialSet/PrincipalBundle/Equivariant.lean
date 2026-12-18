/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.AlgebraicTopology.SimplicialSet.PrincipalBundle.FreeCells
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Subfunctor.Pullback
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Equivariant free cells for simplicial principal bundles

For a simplicial monoid `G` and a simplicial `G`-set `X`, suppose the action and projection
identify `G × X` with the kernel pair of a degreewise surjection `p : X ⟶ Y`.

The relative skeletal filtration pulled back along `p` lifts to a relative cell complex
in `Mod SSet G` with basic cells the free `G`-objects on the boundary inclusions. Thus
each inclusion from the preimage of a subcomplex of `Y` into `X` lifts equivariantly
against any morphism whose underlying simplicial map is a trivial fibration.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open HomotopicalAlgebra SSet.relativeCellComplexOfMono
open TauCeti

open scoped Simplicial

universe u

namespace SSet.PrincipalBundle

variable {G Y : SSet.{u}} [MonObj G] (X : Mod SSet G) (p : X.X ⟶ Y)
  (h : IsKernelPair p (snd G X.X) γ[G,X.X])
  (w : γ[G,X.X] ≫ p = snd G X.X ≫ p) (S : Y.Subcomplex)

/-- The preimage of `S` as a simplicial `G`-set with the restricted action. -/
abbrev restriction : Mod SSet G where
  X := S.preimage p
  mod := TauCeti.CategoryTheory.ModObj.ofMono (S.preimage p).ι
    ((Subfunctor.isPullback_fromPreimage S p).lift (G ◁ (S.preimage p).ι ≫ γ[G,X.X])
      (snd _ _ ≫ S.fromPreimage p) (by
        rw [Category.assoc, w, whiskerLeft_snd_assoc, Category.assoc,
          Subcomplex.fromPreimage_ι]))
    (IsPullback.lift_fst _ _ _ _)

/-- The inclusion from the restriction to the total simplicial `G`-set. -/
def restrictionι : restriction X p w S ⟶ X :=
  { hom := (S.preimage p).ι
    isModHom := TauCeti.CategoryTheory.ModObj.isModHom_ofMono _ _ _ }

/-- The underlying simplicial map is the subcomplex inclusion. -/
@[simp]
lemma restrictionι_hom : (restrictionι X p w S).hom = (S.preimage p).ι := (rfl)

/-- The subcomplex inclusion intertwines the restricted action with the original action. -/
@[reassoc]
lemma restriction_smul_ι :
    (restriction X p w S).mod.smul ≫ (S.preimage p).ι = G ◁ (S.preimage p).ι ≫ γ[G,X.X] :=
  IsModHom.smul_hom (A := G) (f := (restrictionι X p w S).hom)

/-- A simplicial map into a restriction is equivariant if its composite with the
inclusion agrees with an equivariant map. -/
def liftToRestriction {W : Mod SSet G} (f : W.X ⟶ (S.preimage p : SSet))
    (g : W ⟶ X) (fac : f ≫ (S.preimage p).ι = g.hom) :
    W ⟶ restriction X p w S :=
  { hom := f
    isModHom := by
      let : ModObj G (S.preimage p : SSet) := (restriction X p w S).mod
      constructor
      -- Use the action on the restriction instead of the local module instance.
      change γ[G,W.X] ≫ f = G ◁ f ≫ (restriction X p w S).mod.smul
      apply (cancel_mono (S.preimage p).ι).mp
      simpa only [Category.assoc, restriction_smul_ι, ← whiskerLeft_comp_assoc, fac,
        selfLeftAction_actionHomRight] using
        (IsModHom.smul_hom (A := G) (f := g.hom)) }

/-- The simplicial map underlying the lift to the restriction. -/
@[simp]
lemma liftToRestriction_hom {W : Mod SSet G} (f : W.X ⟶ (S.preimage p : SSet))
    (g : W ⟶ X) (fac : f ≫ (S.preimage p).ι = g.hom) :
    (liftToRestriction X p w S f g fac).hom = f := (rfl)

/-- A lift followed by the inclusion recovers the original equivariant map. -/
@[reassoc (attr := simp)]
lemma liftToRestriction_restrictionι {W : Mod SSet G} (f : W.X ⟶ (S.preimage p : SSet))
    (g : W ⟶ X) (fac : f ≫ (S.preimage p).ι = g.hom) :
    liftToRestriction X p w S f g fac ≫ restrictionι X p w S = g :=
  Mod.hom_ext _ _ fac

/-- The pullbacks of the relative skeleta form a sequence of simplicial `G`-sets. -/
-- The stage-zero transport uses the carrier of this stage in its type.
@[expose]
def equivariantFiltration : ℕ ⥤ Mod SSet G where
  obj n := restriction X p w (skeletonOfMono S.ι n)
  map {n m} f := liftToRestriction X p w (skeletonOfMono S.ι m)
    (Subcomplex.homOfLE ((filtration p S.ι).monotone (leOfHom f)))
    (restrictionι X p w (skeletonOfMono S.ι n))
    (by rw [restrictionι_hom]; exact Subcomplex.homOfLE_ι _)
  map_id _ := by
    apply Mod.hom_ext
    rw [liftToRestriction_hom, Mod.id_hom']
    exact Subcomplex.homOfLE_refl _
  map_comp _ _ := by
    apply Mod.hom_ext
    rw [Mod.comp_hom', liftToRestriction_hom, liftToRestriction_hom, liftToRestriction_hom]
    exact (Subcomplex.homOfLE_comp _ _).symm

/-- At each stage the action is the restriction to the relative skeleton. -/
@[simp]
lemma equivariantFiltration_obj (n : ℕ) :
    (equivariantFiltration X p w S).obj n = restriction X p w (skeletonOfMono S.ι n) := (rfl)

lemma equivariantFiltration_obj_X (n : ℕ) :
    ((equivariantFiltration X p w S).obj n).X = (filtration p S.ι n : SSet) := (rfl)

/-- The transition maps are the underlying subcomplex inclusions. -/
@[simp]
lemma equivariantFiltration_map_hom {n m : ℕ} (f : n ⟶ m) :
    ((equivariantFiltration X p w S).map f).hom =
      eqToHom (equivariantFiltration_obj_X X p w S n) ≫
        Subcomplex.homOfLE ((filtration p S.ι).monotone (leOfHom f)) ≫
        eqToHom (equivariantFiltration_obj_X X p w S m).symm := (rfl)

/-- Stage zero of the equivariant filtration is isomorphic to the restriction over `S`. -/
def equivariantIsoBot : (equivariantFiltration X p w S).obj ⊥ ≅ restriction X p w S :=
  eqToIso (congrArg (restriction X p w) (skeletonOfMono_ι_zero S))

/-- Forgetting the stage-zero isomorphism transports the underlying subcomplex along the
identification of the zeroth relative skeleton with `S`. -/
@[simp]
lemma equivariantIsoBot_hom_hom :
    (equivariantIsoBot X p w S).hom.hom =
      eqToHom (congrArg (fun U ↦ (restriction X p w U).X) (skeletonOfMono_ι_zero S)) := by
  exact Mod.eqToHom_hom (congrArg (restriction X p w) (skeletonOfMono_ι_zero S))

variable (d : ℕ) [Epi p]

/-- Equivariant characteristic maps from the coproduct of free simplices. -/
def equivariantCharacteristic :
    (freeMod G).obj (sigmaStdSimplex S.ι d) ⟶
      (equivariantFiltration X p h.w.symm S).obj (d + 1) :=
  liftToRestriction X p h.w.symm _ (characteristic p γ[G,X.X] S.ι d h)
    (freeModDesc G X (lifts p S.ι d)) (by rw [freeModDesc_hom]; exact characteristic_ι _ _ _ _ _)

/-- The equivariant characteristic map forgets to the simplicial characteristic map. -/
@[simp]
lemma equivariantCharacteristic_hom :
    (equivariantCharacteristic X p h S d).hom =
      characteristic p γ[G,X.X] S.ι d h ≫
        eqToHom (equivariantFiltration_obj_X X p h.w.symm S (d + 1)).symm := (rfl)

/-- The attaching maps are equivariant on the boundaries of the free simplices. -/
def equivariantAttaching :
    (freeMod G).obj (sigmaBoundary S.ι d) ⟶ (equivariantFiltration X p h.w.symm S).obj d :=
  liftToRestriction X p h.w.symm _ (attaching p γ[G,X.X] S.ι d h)
    ((freeMod G).map (l S.ι d) ≫ freeModDesc G X (lifts p S.ι d)) (by
      -- The codomain of the attaching map uses the filtration as a dependent index.
      change attaching p γ[G,X.X] S.ι d h ≫ (filtration p S.ι d).ι = _
      rw [← Subcomplex.homOfLE_ι ((filtration p S.ι).monotone (Nat.le_succ d)), ← Category.assoc]
      rw [attaching_inclusion, Category.assoc, characteristic_ι, Mod.comp_hom',
        freeModDesc_hom]
      simp only [Mod.Hom.mk'_hom])

/-- The equivariant boundary map forgets to the simplicial attaching map. -/
@[simp]
lemma equivariantAttaching_hom :
    (equivariantAttaching X p h S d).hom =
      attaching p γ[G,X.X] S.ι d h ≫
        eqToHom (equivariantFiltration_obj_X X p h.w.symm S d).symm := (rfl)

/-- The free-cell attachment square is a pushout of simplicial `G`-sets. -/
lemma isPushout_equivariantAttachment :
    IsPushout (equivariantAttaching X p h S d) ((freeMod G).map (l S.ι d))
      ((equivariantFiltration X p h.w.symm S).map (homOfLE (Nat.le_succ d)))
      (equivariantCharacteristic X p h S d) := by
  have : PreservesColimitsOfShape WalkingSpan (MonoidalLeftAction.actionLeft SSet G) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingSpan (tensorLeft G))
  -- Forgetting the lifts gives the attaching and characteristic maps by construction.
  -- The free map has underlying arrow G ◁ l, and the stage map is the preimage inclusion.
  exact IsPushout.of_map (Mod.forget G)
    (Mod.hom_ext _ _ (attaching_inclusion p γ[G,X.X] S.ι d h))
    (isPushout_attachment p γ[G,X.X] S.ι d h)

/-- In degree `d` attach the free simplicial `G`-sets on the relative cells of the base. -/
@[expose]
def equivariantAttachCells :
    AttachCells.{u} (fun (_ : Unit) ↦ (freeMod G).map ∂Δ[d].ι)
      ((equivariantFiltration X p h.w.symm S).map (homOfLE (Nat.le_succ d))) where
  ι := Cell S.ι d
  π _ := .unit
  cofan₁ := Cofan.mk ((freeMod G).obj (sigmaBoundary S.ι d))
    (fun c ↦ (freeMod G).map c.ιSigmaBoundary)
  cofan₂ := Cofan.mk ((freeMod G).obj (sigmaStdSimplex S.ι d))
    (fun c ↦ (freeMod G).map c.ιSigmaStdSimplex)
  isColimit₁ := by
    have := (freeModAdjunction G).isLeftAdjoint
    exact isColimitCofanMkObjOfIsColimit (freeMod G)
      (fun (_ : Cell S.ι d) ↦ (∂Δ[d] : SSet)) _ (coproductIsCoproduct _)
  isColimit₂ := by
    have := (freeModAdjunction G).isLeftAdjoint
    exact isColimitCofanMkObjOfIsColimit (freeMod G)
      (fun (_ : Cell S.ι d) ↦ Δ[d]) _ (coproductIsCoproduct _)
  m := (freeMod G).map (l S.ι d)
  hm c := Cell.map_ι_l S.ι d (freeMod G) c
  g₁ := equivariantAttaching X p h S d
  g₂ := equivariantCharacteristic X p h S d
  isPushout := isPushout_equivariantAttachment X p h S d

/-- The characteristic map of a free summand in the equivariant attachment. -/
lemma equivariantAttachCells_cell (c : Cell S.ι d) :
    (equivariantAttachCells X p h S d).cell c =
      (freeMod G).map c.ιSigmaStdSimplex ≫ equivariantCharacteristic X p h S d := (rfl)

omit [Epi p] in
/-- Transport along an equality of base subcomplexes commutes with the inclusion. -/
lemma restrictionι_eqToHom {S T : Y.Subcomplex} (e : S = T) :
    eqToHom (congrArg (restriction X p w) e) ≫ restrictionι X p w T = restrictionι X p w S := by
  subst T
  simp

/-- The inclusions of the equivariant skeleta into the total space. -/
def equivariantFiltrationι : equivariantFiltration X p w S ⟶ (Functor.const ℕ).obj X where
  app n := restrictionι X p w (skeletonOfMono S.ι n)
  naturality n m f := by
    simp [equivariantFiltration]

omit [Epi p] in
/-- The inclusion at a stage is the restriction inclusion for its base skeleton. -/
@[simp]
lemma equivariantFiltrationι_app (n : ℕ) :
    (equivariantFiltrationι X p w S).app n =
      eqToHom (equivariantFiltration_obj X p w S n) ≫
        restrictionι X p w (skeletonOfMono S.ι n) := (rfl)

/-- The total simplicial action is the colimit of the equivariant filtration. -/
def isColimitEquivariantFiltration :
    IsColimit (Cocone.mk X (equivariantFiltrationι X p h.w.symm S)) := by
  have : PreservesColimitsOfShape ℕ (MonoidalLeftAction.actionLeft SSet G) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ (tensorLeft G))
  -- After forgetting the action the stages are the preimages of the relative
  -- skeleta, with the same homOfLE maps and subcomplex inclusions as relativeCellComplex.
  exact Mod.isColimitOfForget _ _
    (relativeCellComplex p γ[G,X.X] h S).isColimit

/-- The pullback of the relative skeletal filtration gives a relative cell complex
in simplicial `G`-sets, with one free cell per relative simplex of the base. -/
@[expose]
def equivariantRelativeCellComplex :
    RelativeCellComplex.{u} (fun (n : ℕ) (_ : Unit) ↦ (freeMod G).map ∂Δ[n].ι)
      (restrictionι X p h.w.symm S) where
  F := equivariantFiltration X p h.w.symm S
  isoBot := equivariantIsoBot X p h.w.symm S
  incl := equivariantFiltrationι X p h.w.symm S
  isColimit := isColimitEquivariantFiltration X p h S
  -- The filtration at zero is the restriction to skeletonOfMono S.ι 0.
  -- Unfolding the component avoids a transport across equivariantFiltration_obj
  -- whose two sides coincide by the definition of the filtration.
  fac := by
    have e := skeletonOfMono_ι_zero S
    suffices (eqToIso (congrArg (restriction X p h.w.symm) e)).inv ≫
        restrictionι X p h.w.symm (skeletonOfMono S.ι 0) = restrictionι X p h.w.symm S from this
    rw [eqToIso.inv]
    exact restrictionι_eqToHom X p h.w.symm e.symm
  attachCells d _ := equivariantAttachCells X p h S d

/-- The equivariant presentation has exactly the cells of the underlying free-cell
presentation, in the same dimensions. -/
-- The characteristic map is indexed by the dimension of the corresponding cell.
@[expose]
def equivariantCellsEquiv :
    (equivariantRelativeCellComplex X p h S).Cells ≃
      (relativeCellComplex p γ[G,X.X] h S).Cells where
  toFun c := ⟨c.j, c.hj, c.k⟩
  invFun c := ⟨c.j, c.hj, c.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forgetting equivariance preserves the stage and index of a cell. -/
@[simp]
lemma equivariantCellsEquiv_apply (c : (equivariantRelativeCellComplex X p h S).Cells) :
    equivariantCellsEquiv X p h S c = ⟨c.j, c.hj, c.k⟩ := (rfl)

/-- Equipping a free cell with the action preserves its stage and index. -/
@[simp]
lemma equivariantCellsEquiv_symm_apply (c : (relativeCellComplex p γ[G,X.X] h S).Cells) :
    (equivariantCellsEquiv X p h S).symm c = ⟨c.j, c.hj, c.k⟩ := (rfl)

/-- The underlying characteristic map is that of the corresponding free cell. -/
lemma equivariantCell_ι_hom (c : (equivariantRelativeCellComplex X p h S).Cells) :
    c.ι.hom = (equivariantCellsEquiv X p h S c).ι := by
  rw [relativeCellComplex_cell_ι]
  -- The equivariant cell inclusion is the attached summand followed by the stage inclusion.
  exact attachCells_cell_ι p γ[G,X.X] S.ι c.j h c.k

/-- Each equivariant cell inclusion exhibits a trivialization over its base simplex. -/
lemma isPullback_equivariantCell (c : (equivariantRelativeCellComplex X p h S).Cells) :
    IsPullback c.ι.hom (snd G Δ[c.j]) p
      ((cellsEquiv p γ[G,X.X] h S (equivariantCellsEquiv X p h S c)).ι) := by
  rw [equivariantCell_ι_hom]
  exact isPullback_cell p γ[G,X.X] h S (equivariantCellsEquiv X p h S c)

open MorphismProperty in
/-- The inclusion from a restriction lifts equivariantly against any map whose
underlying simplicial map is a trivial fibration. -/
theorem hasLiftingProperty_restrictionι {E B : Mod SSet G} (q : E ⟶ B)
    (hq : (monomorphisms SSet).rlp q.hom) :
    HasLiftingProperty (restrictionι X p h.w.symm S) q := by
  let I : MorphismProperty (Mod SSet G) := .ofHoms (fun n ↦ (freeMod G).map ∂Δ[n].ι)
  refine transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} I ℕ _
    ⟨(equivariantRelativeCellComplex X p h S).transfiniteCompositionOfShape' (fun _ ↦ ⟨_⟩)⟩
    q ?_
  rintro _ _ _ ⟨n⟩
  exact ((freeModAdjunction G).hasLiftingProperty_iff ∂Δ[n].ι q).mpr
    (hq ∂Δ[n].ι inferInstance)

omit [Epi p] in
/-- The restriction over the empty subcomplex is initial as a simplicial `G`-set. -/
def isInitialRestrictionBot : IsInitial (restriction X p w ⊥) := by
  let init : IsInitial (restriction X p w ⊥).X :=
    (Subcomplex.isInitialBot (X := X.X)).ofIso
      (eqToIso (congrArg Subcomplex.toSSet (Subcomplex.preimage_bot p).symm))
  let init' := IsInitial.isInitialObj (tensorLeft G) _ init
  exact IsInitial.ofUniqueHom (fun W ↦ Mod.Hom.mk' (init.to W.X) (init'.hom_ext _ _))
    (fun _ _ ↦ Mod.hom_ext _ _ (init.hom_ext _ _))

include h

open MorphismProperty in
/-- Projective cofibrancy in lifting form. Every equivariant map from the total space
lifts equivariantly along a trivial fibration of underlying simplicial sets. -/
theorem exists_equivariantLift {E B : Mod SSet G} (q : E ⟶ B)
    (hq : (monomorphisms SSet).rlp q.hom) (f : X ⟶ B) :
    ∃ g : X ⟶ E, g ≫ q = f := by
  have := hasLiftingProperty_restrictionι X p h ⊥ q hq
  let init := isInitialRestrictionBot X p h.w.symm
  have sq : CommSq (init.to E) (restrictionι X p h.w.symm ⊥) q f := ⟨init.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

open MorphismProperty in
/-- Every underlying trivial fibration onto a principal simplicial `G`-set
admits an equivariant section. -/
theorem isSplitEpi_of_rlp_monomorphisms {E : Mod SSet G} (q : E ⟶ X)
    (hq : (monomorphisms SSet).rlp q.hom) : IsSplitEpi q := by
  obtain ⟨g, hg⟩ := exists_equivariantLift X p h q hq (𝟙 X)
  exact ⟨⟨g, hg⟩⟩

end SSet.PrincipalBundle
