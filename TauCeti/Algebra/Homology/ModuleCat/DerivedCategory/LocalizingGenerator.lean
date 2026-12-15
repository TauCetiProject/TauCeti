/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.Telescope
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
import TauCeti.Algebra.Homology.Single.Coproduct

/-!
# The regular module generates the derived category under coproducts

The localizing closure of the regular module in degree zero is the whole unbounded derived
category of modules, for any ring and any choice of the small-Hom derived category. The proof
uses the free cellular resolution `CochainComplex.kFlatResolution`. Its stages are built by
attaching graded free complexes, and their colimit is obtained in the derived category from
the telescope sequence `CategoryTheory.Functor.telescopeShortComplex`, which is short exact
because it is so in each degree (`CategoryTheory.Functor.shortExact_map_telescopeShortComplex`).

This is the localizing generation statement for the affine derived category, associated with
the affine case of Stacks, Theorem 36.15.3 (Tag 09IS).
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory HomologicalComplex CochainComplex

universe u

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

local notation "C" => ModuleCat R
local notation "P" => ObjectProperty.localizingClosure
  (ObjectProperty.singleton (Functor.obj (DerivedCategory.singleFunctor C 0) (ModuleCat.of R R)))

private lemma singleFunctor_ring_mem_localizingClosure (n : ℤ) :
    P ((DerivedCategory.singleFunctor C n).obj (ModuleCat.of R R)) := by
  let e := ((DerivedCategory.singleFunctors C).shiftIso (-n) n 0 (neg_add_cancel n)).app
    (ModuleCat.of R R)
  have h : P ((DerivedCategory.singleFunctor C 0).obj (ModuleCat.of R R)) :=
    ObjectProperty.le_localizingClosure _ _ (ObjectProperty.singleton_iff _ _ |>.2 rfl)
  exact (P).prop_of_iso e ((P).le_shift (-n) _ h)

private lemma single_free_mem_localizingClosure (n : ℤ) (I : Type u) :
    P (Q.obj ((HomologicalComplex.single C (.up ℤ) n).obj ((ModuleCat.free R).obj I))) := by
  let F := HomologicalComplex.single C (.up ℤ) n ⋙ Q
  let f : I → C := fun _ ↦ ModuleCat.of R R
  have h := (P).prop_of_isColimit (isColimitOfPreserves F (coproductIsCoproduct f))
    (fun _ ↦ singleFunctor_ring_mem_localizingClosure R n)
  exact (P).prop_of_iso (F.mapIso
    (ModuleCat.coprodLinearEquivFinsupp (ModuleCat.of R R) I).toModuleIso) h

private lemma graded_free_mem_localizingClosure (I : ℤ → Type u) :
    P (Q.obj (graded (.up ℤ) fun n ↦ (ModuleCat.free R).obj (I n))) := by
  let K := graded (.up ℤ) fun n ↦ (ModuleCat.free R).obj (I n)
  let hc := isColimitCofanSingleOfDEqZero K (by simp [K])
  let hl := Cofan.isColimitEquivOfEquiv (Equiv.ulift : ULift.{u} ℤ ≃ ℤ) _ hc
  exact (P).prop_of_isColimit (isColimitOfPreserves Q hl)
    (fun n ↦ single_free_mem_localizingClosure R n.as.down (I n.as.down))

private lemma resolution_stage_mem_localizingClosure (K : CochainComplex C ℤ) (k : ℕ) :
    P (Q.obj ((kFlatResolution.sequence (forget C ⋙ ModuleCat.free R).obj
      (ModuleCat.adj R).counit.app K).obj k)) := by
  induction k with
  | zero =>
    rw [kFlatResolution.sequence_obj_zero]
    exact graded_free_mem_localizingClosure R _
  | succ k ih =>
    rw [kFlatResolution.sequence_obj_succ]
    exact (P).ext_of_isTriangulatedClosed₃ _ (mappingCone_triangle_distinguished _)
      (graded_free_mem_localizingClosure R _) ih

private lemma resolution_mem_localizingClosure (K : CochainComplex C ℤ) :
    P (Q.obj (kFlatResolution (forget C ⋙ ModuleCat.free R).obj
      (ModuleCat.adj R).counit.app K)) := by
  let D := kFlatResolution.sequence (forget C ⋙ ModuleCat.free R).obj
    (ModuleCat.adj R).counit.app K
  let s := colimit.cocone D
  have hs : (D.telescopeShortComplex s).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i ↦
      D.shortExact_map_telescopeShortComplex (colimit.isColimit D) (eval _ _ i)
  have h := (P).prop_of_isColimit (isColimitOfPreserves Q
      (Cofan.isColimitEquivOfEquiv (Equiv.ulift : ULift.{u} ℕ ≃ ℕ) _ (coproductIsCoproduct D.obj)))
    (fun k ↦ resolution_stage_mem_localizingClosure R K k.as.down)
  have h₃ := (P).ext_of_isTriangulatedClosed₃ (triangleOfSES hs) (triangleOfSES_distinguished hs)
    ((P).prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₁ s).symm)) h)
    ((P).prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₂ s).symm)) h)
  exact (P).prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₃ s))) h₃

/-- The localizing closure of the regular `R`-module in degree zero is the whole unbounded
derived category, for every chosen model with Hom types in the universe of `R`. -/
theorem localizingClosure_singleton_ring_eq_top : P = ⊤ := by
  apply top_unique
  intro E _
  let K := Q.objPreimage E
  let π := kFlatResolution.π (forget C ⋙ ModuleCat.free R).obj (ModuleCat.adj R).counit.app K
  have hπ : QuasiIso π := inferInstanceAs (QuasiIso (kFlatResolution.π _ _ _))
  have hQπ : IsIso (Q.map π) := (isIso_Q_map_iff_quasiIso C π).2 hπ
  exact (P).prop_of_iso (asIso (Q.map π) ≪≫ Q.objObjPreimageIso E)
    (resolution_mem_localizingClosure R K)

end TauCeti
