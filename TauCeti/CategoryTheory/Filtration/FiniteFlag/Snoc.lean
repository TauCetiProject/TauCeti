/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basic
import TauCeti.CategoryTheory.ComposableArrows.Basic

/-!
# Adjoining a single quotient to a finite flag

For a short exact sequence with filtered subobject and an allowed quotient, postcompose
the old filtration with the monomorphism and use `ComposableArrows.postcomp` to adjoin
the identity of the middle term.
The final cokernel is isomorphic to the given quotient.
-/

public section

namespace CategoryTheory.ObjectProperty.FiniteFlag

open Limits ZeroObject

variable {C : Type*} [Category* C] {P : ObjectProperty C} {n : ℕ} {X : C}

private theorem exists_of_steps [HasZeroMorphisms C] [HasCokernels C]
    (A : ComposableArrows (MonoOver X) n) (L : Fin n → Skeleton C)
    (bot : IsZero (A.obj 0).obj.left) (top : IsIso (A.obj (Fin.last n)).arrow)
    (step : ∀ i : Fin n, ∃ u : A.obj i.castSucc ⟶ A.obj i.succ,
      P (cokernel u.hom.left) ∧ toSkeleton (cokernel u.hom.left) = L i) :
    ∃ F : FiniteFlag P X n, F.factors = List.ofFn L ∧
      F.stages = List.ofFn (fun i : Fin n ↦ Subobject.mk (A.obj i.succ).arrow) := by
  let F : Filtration X (Fin (n + 1)) := ⟨A⟩
  have h (i : Fin n) : P (cokernel (F.flagStep i)) ∧
      toSkeleton (cokernel (F.flagStep i)) = L i := by
    obtain ⟨u, hu⟩ := step i
    have hmap : F.flagStep i = u.hom.left := by
      rw [Filtration.flagStep_def]
      exact congrArg (fun f : A.obj i.castSucc ⟶ A.obj i.succ ↦ f.hom.left) (Subsingleton.elim _ _)
    rw [hmap]
    exact hu
  refine ⟨⟨F, bot, top, fun i ↦ (h i).1⟩, ?_, stages_def _⟩
  rw [factors_def]
  exact congrArg List.ofFn (funext fun i ↦ (h i).2)

section

variable [Preadditive C] [HasCokernels C] [Balanced C] [P.IsClosedUnderIsomorphisms]
  {S : ShortComplex C}

private theorem exists_snoc (F : FiniteFlag P S.X₁ n) (hS : S.ShortExact) (h : P S.X₃) :
    letI := hS.mono_f
    ∃ G : FiniteFlag P S.X₂ (n + 1), G.factors = F.factors ++ [toSkeleton S.X₃] ∧
      G.stages = F.stages.map (Subobject.map S.f).obj ++ [⊤] := by
  have := hS.mono_f
  let A : ComposableArrows (MonoOver S.X₂) n := F.filtration.toMonoOver ⋙ MonoOver.map S.f
  let t : A.right ⟶ MonoOver.mk (𝟙 S.X₂) := MonoOver.homMk A.right.arrow (Category.comp_id _)
  let B := A.postcomp t
  have hB (i : Fin (n + 1)) : B.obj i.castSucc = A.obj i := A.postcomp_obj_castSucc t i
  have last : B.obj (Fin.last (n + 1)) = MonoOver.mk (𝟙 S.X₂) := A.postcomp_obj_last t
  let L : Fin (n + 1) → Skeleton C :=
    Fin.snoc (fun i ↦ toSkeleton (cokernel (F.filtration.flagStep i))) (toSkeleton S.X₃)
  have hL : List.ofFn L = F.factors ++ [toSkeleton S.X₃] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [L, Fin.snoc_castSucc, Fin.snoc_last, factors_def]
  have hs : List.ofFn (fun i : Fin (n + 1) ↦ Subobject.mk (B.obj i.succ).arrow) =
      F.stages.map (Subobject.map S.f).obj ++ [⊤] := by
    rw [List.ofFn_succ', List.concat_eq_append, stages_def, List.map_ofFn]
    rw [Fin.succ_last, last]
    have ht : Subobject.mk (MonoOver.mk (𝟙 S.X₂)).arrow = ⊤ :=
      Subobject.mk_eq_top_of_isIso (𝟙 S.X₂)
    rw [ht]
    refine congrArg (fun l ↦ l ++ [⊤]) (congrArg List.ofFn (funext fun i ↦ ?_))
    rw [Fin.succ_castSucc, hB]
    exact (Subobject.map_mk (F.filtration.ι.app i.succ) S.f).symm
  rw [← hL, ← hs]
  apply exists_of_steps B L
  · rw [← Fin.castSucc_zero (n := n + 1), hB]
    exact F.bottom
  · rw [last, MonoOver.mk_arrow]
    exact inferInstanceAs (IsIso (𝟙 S.X₂))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hB, last]
      simp only [L, Fin.snoc_last]
      have := F.top
      let f := F.filtration.ι.app (Fin.last n) ≫ S.f
      let hc := cokernel.ofIsoComp f S.f (asIso (F.filtration.ι.app (Fin.last n))) rfl
      let e : cokernel f ≅ S.X₃ := hc.coconePointUniqueUpToIso hS.gIsCokernel
      exact ⟨MonoOver.homMk f (Category.comp_id _), P.prop_of_iso e.symm h,
        congr_toSkeleton_of_iso e⟩
    | cast i =>
      rw [Fin.succ_castSucc, hB, hB]
      simp only [L, Fin.snoc_castSucc]
      have hi := F.factor i
      rw [Filtration.flagStep_def] at hi ⊢
      exact ⟨A.map (homOfLE (Fin.castSucc_le_succ i)), hi, rfl⟩

/-- Extend a flag on a subobject by a single prescribed factor. -/
noncomputable def snoc (F : FiniteFlag P S.X₁ n) (hS : S.ShortExact) (h : P S.X₃) :
    FiniteFlag P S.X₂ (n + 1) :=
  (F.exists_snoc hS h).choose

@[simp]
lemma factors_snoc (F : FiniteFlag P S.X₁ n) (hS : S.ShortExact) (h : P S.X₃) :
    (F.snoc hS h).factors = F.factors ++ [toSkeleton S.X₃] :=
  (F.exists_snoc hS h).choose_spec.1

@[simp]
lemma stages_snoc (F : FiniteFlag P S.X₁ n) (hS : S.ShortExact) (h : P S.X₃) :
    letI := hS.mono_f
    (F.snoc hS h).stages = F.stages.map (Subobject.map S.f).obj ++ [⊤] :=
  (F.exists_snoc hS h).choose_spec.2

end

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The unique factor of a one-step flag is isomorphic to the ambient object. -/
noncomputable def isoOfOne (F : FiniteFlag P X 1) :
    cokernel (F.filtration.flagStep 0) ≅ X := by
  have := F.top
  exact cokernelIsoOfEq (F.bottom.eq_of_src (F.filtration.flagStep 0) 0) ≪≫
    cokernelZeroIsoTarget ≪≫ asIso (F.filtration.ι.app (Fin.last 1))

@[reassoc (attr := simp)]
lemma π_isoOfOne_hom (F : FiniteFlag P X 1) :
    cokernel.π (F.filtration.flagStep 0) ≫ F.isoOfOne.hom = F.filtration.ι.app (Fin.last 1) := by
  simp [isoOfOne]

@[simp]
lemma factors_one (F : FiniteFlag P X 1) : F.factors = [toSkeleton X] := by
  rw [factors_def, List.ofFn_succ, List.ofFn_zero,
    congr_toSkeleton_of_iso F.isoOfOne]

@[simp]
lemma stages_one (F : FiniteFlag P X 1) : F.stages = [⊤] := by
  have := F.top
  rw [stages_def, List.ofFn_succ, List.ofFn_zero]
  exact congrArg (fun A ↦ [A]) (Subobject.mk_eq_top_of_isIso (F.filtration.ι.app (Fin.last 1)))

variable [P.IsClosedUnderIsomorphisms]

/-- An object satisfying the factor property admits a one-step flag. -/
noncomputable def single (hX : P X) : FiniteFlag P X 1 := by
  have : HasZeroObject C := (isZero_cokernel_of_epi (𝟙 X)).hasZeroObject
  let u : MonoOver.mk (0 : (0 : C) ⟶ X) ⟶ MonoOver.mk (𝟙 X) :=
    MonoOver.homMk 0 (Category.comp_id _)
  refine ⟨⟨ComposableArrows.mk₁ u⟩, isZero_zero C, inferInstanceAs (IsIso (𝟙 X)), ?_⟩
  intro i
  obtain rfl := Subsingleton.elim i 0
  rw [Filtration.flagStep_def]
  exact P.prop_of_iso (cokernelZeroIsoTarget (Y := (0 : C))).symm hX

@[simp]
lemma nonempty_one_iff : Nonempty (FiniteFlag P X 1) ↔ P X :=
  ⟨fun ⟨F⟩ ↦ P.prop_of_iso F.isoOfOne (F.factor 0), fun h ↦ ⟨single h⟩⟩

end CategoryTheory.ObjectProperty.FiniteFlag
