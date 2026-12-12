/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Types.Epimorphisms
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Free cells for simplicial principal bundles

Let `p : X ⟶ Y` be a degreewise surjection. Assume that an action `G ⊗ X ⟶ X` and
the second projection form its kernel pair. Each simplex of `Y` admits a lift to `X`,
and translating that lift identifies the pullback with the product of `G` and the simplex.

Pull the relative skeletal filtration of `Y` back along `p`. The chosen lifts give a
relative cell complex in simplicial sets with basic cells `G × ∂Δ[d] ⟶ G × Δ[d]`,
one per nondegenerate simplex outside the starting subcomplex.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.relativeCellComplexOfMono

open scoped Simplicial

universe u

namespace SSet.PrincipalBundle

variable {G X Y A Z : SSet.{u}} (p : X ⟶ Y) (a : G ⊗ X ⟶ X) (i : A ⟶ Y) (d : ℕ)

private lemma isPullback_whiskerLeft (G : SSet.{u}) (z : Z ⟶ X) :
    IsPullback (G ◁ z) (snd G Z) (snd G X) z := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro x y he
    have hf := congrArg Prod.fst he.1
    exact Prod.ext hf he.2
  · rintro ⟨g, x⟩ y hy
    exact ⟨(g, y), Prod.ext rfl hy.symm, rfl⟩

/-- Translating a map `z` into the total space trivializes the pullback along `z ≫ p`. -/
lemma isPullback_translate (h : IsKernelPair p (snd G X) a) (z : Z ⟶ X) :
    IsPullback (G ◁ z ≫ a) (snd G Z) p (z ≫ p) :=
  (isPullback_whiskerLeft G z).paste_horiz h.flip

/-- The filtration on `X` pulled back from the relative skeleta of `Y`. -/
@[expose]
def filtration : ℕ →o X.Subcomplex where
  toFun n := (skeletonOfMono i n).preimage p
  monotone' _ _ h := Subcomplex.preimage_monotone p ((skeletonOfMono i).monotone h)

/-- The initial stage is the preimage of the range of `i`. -/
@[simp]
lemma filtration_zero : filtration p i 0 = (Subcomplex.range i).preimage p := by
  change (skeletonOfMono i 0).preimage p = _
  rw [skeletonOfMono_zero]

/-- Every simplex of the total space belongs to some stage. -/
lemma iSup_filtration : ⨆ n, filtration p i n = ⊤ := by
  change (⨆ n, (skeletonOfMono i n).preimage p) = _
  rw [← Subcomplex.preimage_iSup, iSup_skeletonOfMono, Subcomplex.preimage_eq_top_iff]
  exact le_top

/-- The inclusion from one stage to the next. -/
abbrev inclusion : (filtration p i d : SSet) ⟶ filtration p i (d + 1) :=
  Subcomplex.homOfLE ((filtration p i).monotone (Nat.le_succ d))

/-- The projection from a stage to the corresponding relative skeleton. -/
abbrev projection : (filtration p i d : SSet) ⟶ skeletonOfMono i d :=
  (skeletonOfMono i d).fromPreimage p

/-- Each stage is the pullback of the corresponding relative skeleton. -/
lemma isPullback_stage :
    IsPullback (filtration p i d).ι (projection p i d) p (skeletonOfMono i d).ι :=
  Subfunctor.isPullback_fromPreimage (skeletonOfMono i d) p

/-- The two successive inclusions and projections form a pullback. -/
lemma isPullback_inclusion :
    IsPullback (inclusion p i d) (projection p i d) (projection p i (d + 1)) (r i d) :=
  IsPullback.of_right (isPullback_stage p i d) rfl (isPullback_stage p i (d + 1))

variable [Epi p]

/-- Choose a lift of each relative cell from the base to the total space. -/
def cellLift {d : ℕ} (c : Cell i d) : Δ[d] ⟶ X :=
  yonedaEquiv.symm (Function.surjInv ((epi_iff_surjective (p.app _)).mp inferInstance)
    c.simplex)

/-- The chosen lift projects to the classifying map of the simplex. -/
@[reassoc (attr := simp)]
lemma cellLift_proj {d : ℕ} (c : Cell i d) : cellLift p i c ≫ p = c.map := by
  rw [cellLift, yonedaEquiv_symm_comp]
  exact congrArg yonedaEquiv.symm (Function.surjInv_eq _ _)

/-- The chosen lifts assembled into a map on the coproduct of all relative cells. -/
def lifts : sigmaStdSimplex i d ⟶ X :=
  Sigma.desc (fun c ↦ cellLift p i c)

/-- Projecting the chosen lifts recovers the characteristic maps of the base cells. -/
@[reassoc]
lemma lifts_proj : lifts p i d ≫ p = b i d ≫ (skeletonOfMono i (d + 1)).ι := by
  ext c : 1
  rw [lifts, Sigma.ι_comp_desc_assoc, cellLift_proj]
  exact c.ι_b_ι.symm

variable (h : IsKernelPair p (snd G X) a)

/-- Translate the lifted simplices to obtain the characteristic maps of the free cells. -/
def characteristic : G ⊗ sigmaStdSimplex i d ⟶ filtration p i (d + 1) :=
  (isPullback_stage p i (d + 1)).lift (G ◁ lifts p i d ≫ a) (snd _ _ ≫ b i d) (by
    rw [Category.assoc, ← h.w, whiskerLeft_snd_assoc, lifts_proj, Category.assoc])

/-- The characteristic map in the total space is given by the chosen translates. -/
@[reassoc]
lemma characteristic_ι :
    characteristic p a i d h ≫ (filtration p i (d + 1)).ι = G ◁ lifts p i d ≫ a :=
  IsPullback.lift_fst _ _ _ _

/-- Each characteristic map projects to the corresponding map of base cells. -/
@[reassoc]
lemma characteristic_projection :
    characteristic p a i d h ≫ projection p i (d + 1) = snd _ _ ≫ b i d :=
  IsPullback.lift_snd _ _ _ _

/-- The free cells are the pullback of the base cells along the projection. -/
lemma isPullback_characteristic :
    IsPullback (characteristic p a i d h) (snd _ _) (projection p i (d + 1)) (b i d) := by
  refine IsPullback.of_right ?_ (characteristic_projection p a i d h)
    (isPullback_stage p i (d + 1))
  rw [characteristic_ι, ← lifts_proj p i d]
  exact isPullback_translate p a h _

/-- The attaching maps are the restrictions of the characteristic maps to the boundaries. -/
def attaching : G ⊗ sigmaBoundary i d ⟶ filtration p i d :=
  (isPullback_inclusion p i d).lift (G ◁ l i d ≫ characteristic p a i d h)
    (snd _ _ ≫ t i d) (by
      rw [Category.assoc, characteristic_projection, whiskerLeft_snd_assoc, Category.assoc, w])

/-- The boundary of each translated simplex lies in the preceding stage. -/
@[reassoc]
lemma attaching_inclusion :
    attaching p a i d h ≫ inclusion p i d = G ◁ l i d ≫ characteristic p a i d h :=
  IsPullback.lift_fst _ _ _ _

/-- The boundary maps project to those of the relative skeletal filtration. -/
@[reassoc]
lemma attaching_projection :
    attaching p a i d h ≫ projection p i d = snd _ _ ≫ t i d :=
  IsPullback.lift_snd _ _ _ _

/-- Pulling the base boundary maps back along the stage projection gives the attaching maps. -/
lemma isPullback_attaching :
    IsPullback (attaching p a i d h) (snd _ _) (projection p i d) (t i d) := by
  refine IsPullback.of_right ?_ (attaching_projection p a i d h) (isPullback_inclusion p i d)
  rw [attaching_inclusion, w]
  exact (isPullback_whiskerLeft G (l i d)).paste_horiz (isPullback_characteristic p a i d h)

/-- The free-cell attachment is a pushout, by stability of the skeletal pushout
along a monomorphism under pullback in the presheaf category. -/
lemma isPushout_attachment :
    IsPushout (attaching p a i d h) (G ◁ l i d)
      (inclusion p i d) (characteristic p a i d h) := by
  have : Mono (l i d) := (isPullback i d).mono_snd_of_mono
  have incl := isPullback_inclusion p i d
  have cells := isPullback_characteristic p a i d h
  exact (Adhesive.van_kampen' (isPushout i d) _ _ _ _ _ _ _ _
    (isPullback_attaching p a i d h) (isPullback_whiskerLeft G (l i d))
    incl.toCommSq cells.toCommSq ⟨attaching_inclusion p a i d h⟩).mpr ⟨incl, cells⟩

/-- The passage from one stage to the next attaches a copy of the free `d`-cell
for every nondegenerate `d`-simplex of the base outside the range of `i`. -/
@[expose]
def attachCells :
    AttachCells.{u} (fun (_ : Unit) ↦ G ◁ ∂Δ[d].ι) (inclusion p i d) where
  ι := Cell i d
  π _ := .unit
  cofan₁ := Cofan.mk (G ⊗ sigmaBoundary i d) (fun c ↦ G ◁ c.ιSigmaBoundary)
  cofan₂ := Cofan.mk (G ⊗ sigmaStdSimplex i d) (fun c ↦ G ◁ c.ιSigmaStdSimplex)
  isColimit₁ := isColimitCofanMkObjOfIsColimit (tensorLeft G)
    (fun (_ : Cell i d) ↦ (∂Δ[d] : SSet)) _ (coproductIsCoproduct _)
  isColimit₂ := isColimitCofanMkObjOfIsColimit (tensorLeft G)
    (fun (_ : Cell i d) ↦ Δ[d]) _ (coproductIsCoproduct _)
  m := G ◁ l i d
  hm c := by
    change G ◁ c.ιSigmaBoundary ≫ G ◁ l i d = G ◁ ∂Δ[d].ι ≫ G ◁ c.ιSigmaStdSimplex
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, c.ι_l]
  g₁ := attaching p a i d h
  g₂ := characteristic p a i d h
  isPushout := isPushout_attachment p a i d h

/-- Each cell of the filtration maps to `X` by translating its chosen lift. -/
@[reassoc]
lemma attachCells_cell_ι (c : Cell i d) :
    (attachCells p a i d h).cell c ≫ (filtration p i (d + 1)).ι = G ◁ cellLift p i c ≫ a := by
  change (G ◁ c.ιSigmaStdSimplex ≫ characteristic p a i d h) ≫ _ = _
  rw [Category.assoc, characteristic_ι, ← Category.assoc, ← whiskerLeft_comp]
  unfold Cell.ιSigmaStdSimplex lifts
  rw [Sigma.ι_comp_desc]

/-- Pulling the relative skeletal filtration back to the total space yields a
relative cell complex with free cells. -/
@[expose]
def relativeCellComplex (S : Y.Subcomplex) :
    RelativeCellComplex.{u} (fun (n : ℕ) (_ : Unit) ↦ G ◁ ∂Δ[n].ι)
      (S.preimage p).ι where
  F := (filtration p S.ι).monotone.functor ⋙ Subcomplex.toSSetFunctor
  isoBot := Subcomplex.eqToIso (by simp)
  incl.app _ := Subcomplex.ι _
  isColimit := IsColimit.ofIsoColimit
    (isColimitOfPreserves Subcomplex.toSSetFunctor
      (CompleteLattice.colimitCocone (filtration p S.ι).monotone.functor).isColimit)
    (Cocone.ext (Subcomplex.eqToIso (iSup_filtration p S.ι) ≪≫ Subcomplex.topIso X))
  attachCells d _ := attachCells p a S.ι d h

/-- The free cells are indexed by exactly the cells of the relative base skeleton. -/
@[expose]
def cellsEquiv (S : Y.Subcomplex) :
    (relativeCellComplex p a h S).Cells ≃ (relativeCellComplexOfMono S.ι).Cells where
  toFun c := ⟨c.j, c.hj, c.k⟩
  invFun c := ⟨c.j, c.hj, c.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each cell inclusion exhibits a trivialization over the corresponding base simplex. -/
lemma isPullback_cell (S : Y.Subcomplex) (c : (relativeCellComplex p a h S).Cells) :
    IsPullback c.ι (snd G Δ[c.j]) p ((cellsEquiv p a h S c).ι) := by
  let k : Cell S.ι c.j := c.k
  change IsPullback ((attachCells p a S.ι c.j h).cell k ≫
    (filtration p S.ι (c.j + 1)).ι) _ _ ((k.ιSigmaStdSimplex ≫ b S.ι c.j) ≫
      (skeletonOfMono S.ι (c.j + 1)).ι)
  rw [attachCells_cell_ι, Category.assoc, k.ι_b_ι, ← cellLift_proj p S.ι k]
  exact isPullback_translate p a h _

/-- With empty initial subcomplex this gives a free-cell presentation of the total space. -/
abbrev cellComplex :
    RelativeCellComplex.{u} (fun (n : ℕ) (_ : Unit) ↦ G ◁ ∂Δ[n].ι)
      (Subcomplex.ι (⊥ : X.Subcomplex)) :=
  relativeCellComplex p a h ⊥

/-- The free cells in the absolute presentation correspond bijectively to the
nondegenerate simplices of the base. -/
def cellComplexCellsEquiv : (cellComplex p a h).Cells ≃ Y.N :=
  (cellsEquiv p a h ⊥).trans relativeCellComplexCellsEquiv

end SSet.PrincipalBundle
