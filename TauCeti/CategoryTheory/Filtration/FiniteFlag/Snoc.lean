/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basic
public import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.ComposableArrows.Basic

/-!
# Adjoining a single quotient to a finite flag

For a conflation with a filtered first object and an allowed quotient, postcompose the old
filtration with the inflation and use `ComposableArrows.postcomp` to adjoin the identity
of the middle object. The final quotient is the third object of the conflation itself.
-/

public section

namespace TauCeti.ExactStructure.FiniteFlag

open CategoryTheory CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {n : ℕ} {X : C}

private theorem exists_of_steps
    (A : ComposableArrows (MonoOver X) n) (L : Fin n → C)
    (R : ∀ {Y : C}, (X ⟶ Y) → Fin n → Σ B : C, BinaryFan Y B)
    (bot : IsZero (A.obj 0).obj.left) (top : IsIso (A.obj (Fin.last n)).arrow)
    (step : ∀ i : Fin n, ∃ (u : A.obj i.castSucc ⟶ A.obj i.succ)
      (p : (A.obj i.succ).obj.left ⟶ L i) (w : u.hom.left ≫ p = 0),
      E.Conflation (ShortComplex.mk u.hom.left p w) ∧ P (L i) ∧
        ∀ {Y : C} (d : X ⟶ Y), (⟨_, BinaryFan.mk ((A.obj i.succ).arrow ≫ d) p⟩ :
          Σ B : C, BinaryFan Y B) = R d i) :
    ∃ F : FiniteFlag E P X n, F.piece = L ∧
      (∀ {Y : C} (d : X ⟶ Y) i, F.stepFan i d = R d i) ∧
      F.stages = List.ofFn (fun i : Fin n ↦ Subobject.mk (A.obj i.succ).arrow) := by
  let F : Filtration X (Fin (n + 1)) := ⟨A⟩
  have h (i : Fin n) : ∃ (p : F.obj i.succ ⟶ L i)
      (w : F.flagStep i ≫ p = 0),
      E.Conflation (ShortComplex.mk _ _ w) ∧ P (L i) ∧
      ∀ {Y : C} (d : X ⟶ Y), (⟨_, BinaryFan.mk (F.ι.app i.succ ≫ d) p⟩ :
        Σ B : C, BinaryFan Y B) = R d i := by
    obtain ⟨u, p, w, hu⟩ := step i
    have hmap : F.flagStep i = u.hom.left := by
      rw [Filtration.flagStep_mk]
      exact congrArg (fun f : A.obj i.castSucc ⟶ A.obj i.succ ↦ f.hom.left) (Subsingleton.elim _ _)
    rw [hmap]
    exact ⟨p, w, hu⟩
  choose p w hconfl hP hR using h
  exact ⟨⟨F, bot, top, L, p, w, hconfl, hP⟩, rfl, (fun d i ↦ (stepFan_def _ i d).trans (hR i d)),
    stages_def _⟩

section

variable {S : ShortComplex C}

/-- Postcomposing the old stages by a mono and adjoining the identity adds the
top subobject after the direct images. -/
private lemma stages_postcomp {Y : C} (F : FiniteFlag E P X n) (f : X ⟶ Y) [Mono f]
    (B : ComposableArrows (MonoOver Y) (n + 1))
    (hB : ∀ i : Fin (n + 1), B.obj i.castSucc =
      (F.filtration.toMonoOver ⋙ MonoOver.map f).obj i)
    (last : B.obj (Fin.last (n + 1)) = ⊤) :
    List.ofFn (fun i : Fin (n + 1) ↦ Subobject.mk (B.obj i.succ).arrow) =
      F.stages.map (Subobject.map f).obj ++ [⊤] := by
  have ht : Subobject.mk (⊤ : MonoOver Y).arrow = ⊤ := (Subobject.top_eq_id _).symm
  rw [List.ofFn_succ', List.concat_eq_append, stages_def, List.map_ofFn]
  rw [Fin.succ_last, last, ht]
  refine congrArg (fun l ↦ l ++ [⊤]) (congrArg List.ofFn (funext fun i ↦ ?_))
  rw [Fin.succ_castSucc, hB]
  exact (Subobject.map_mk (F.filtration.ι.app i.succ) f).symm

private theorem exists_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    ∃ G : FiniteFlag E P S.X₂ (n + 1), G.piece = Fin.snoc F.piece S.X₃ ∧
      (∀ {Y : C} (d : S.X₂ ⟶ Y) i, G.stepFan i d =
        Fin.snoc (α := fun _ ↦ Σ B : C, BinaryFan Y B)
          (fun j ↦ F.stepFan j (S.f ≫ d)) ⟨_, BinaryFan.mk d S.g⟩ i) ∧
      G.stages = F.stages.map (Subobject.map S.f).obj ++ [⊤] := by
  have := (E.isKernelCokernelPair S hS).mono_f
  let A : ComposableArrows (MonoOver S.X₂) n := F.filtration.toMonoOver ⋙ MonoOver.map S.f
  let t := MonoOver.leTop A.right
  let B := A.postcomp t
  have hB (i : Fin (n + 1)) : B.obj i.castSucc = A.obj i := A.postcomp_obj_castSucc t i
  have last : B.obj (Fin.last (n + 1)) = ⊤ := A.postcomp_obj_last t
  rw [← F.stages_postcomp S.f B hB last]
  apply exists_of_steps B (Fin.snoc F.piece S.X₃) (fun {Y} d ↦
    Fin.snoc (α := fun _ ↦ Σ B : C, BinaryFan Y B)
      (fun j ↦ F.stepFan j (S.f ≫ d)) ⟨_, BinaryFan.mk d S.g⟩)
  · rw [← Fin.castSucc_zero (n := n + 1), hB]
    exact F.bottom
  · rw [last, MonoOver.top_arrow]
    exact inferInstanceAs (IsIso (𝟙 S.X₂))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hB, last, Fin.snoc_last]
      have := F.top
      let e := asIso (F.filtration.ι.app (Fin.last n))
      -- The left component of `leTop` is the arrow of `A.right`, the last mapped stage.
      have ht : t.hom.left = e.hom ≫ S.f := F.filtration.ι_app_map S.f (Fin.last n)
      have w : (e.hom ≫ S.f) ≫ S.g = 0 := by simp
      rw [← ht] at w
      refine ⟨t, S.g, w, E.conflation_mk_of_eq (E.conflation_iso_hom_comp e hS) ht.symm rfl,
        h, fun d ↦ ?_⟩
      rw [Fin.snoc_last, MonoOver.top_arrow]
      exact congrArg (fun a ↦ (⟨_, BinaryFan.mk a S.g⟩ : Σ B : C, BinaryFan _ B))
        (Category.id_comp d)
    | cast i =>
      rw [Fin.succ_castSucc, hB, hB, Fin.snoc_castSucc]
      let f := homOfLE (Fin.castSucc_le_succ i)
      have hf : F.filtration.flagStep i = (A.map f).hom.left :=
        (F.filtration.flagStep_map S.f i).symm.trans (Filtration.flagStep_mk A i)
      have hw := F.zero i
      rw [hf] at hw
      refine ⟨A.map f, F.π i, hw, E.conflation_mk_of_eq (F.conflation i) hf rfl, F.factor i,
        fun d ↦ ?_⟩
      rw [Fin.snoc_castSucc, stepFan_def, ← Category.assoc,
        ← F.filtration.ι_app_map S.f i.succ]
      simp only [Filtration.ι_app, A]
      -- MonoOver.arrow is the structure map of the underlying over-object.
      rfl

/-- Extend a flag on a subobject by a single prescribed factor. -/
noncomputable def snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃) :
    FiniteFlag E P S.X₂ (n + 1) :=
  (F.exists_snoc hS h).choose

/-- Adjoining a conflation preserves the chosen objects and adds its quotient at the end. -/
@[simp]
lemma piece_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃) :
    (F.snoc hS h).piece = Fin.snoc F.piece S.X₃ :=
  (F.exists_snoc hS h).choose_spec.1

/-- The previous projections are unchanged and the new one is exactly `S.g`. -/
@[simp]
lemma stepFan_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃)
    (i : Fin (n + 1)) {Y : C} (d : S.X₂ ⟶ Y) :
    (F.snoc hS h).stepFan i d =
      Fin.snoc (α := fun _ ↦ Σ B : C, BinaryFan Y B)
        (fun j ↦ F.stepFan j (S.f ≫ d)) ⟨_, BinaryFan.mk d S.g⟩ i :=
  (F.exists_snoc hS h).choose_spec.2.1 d i

@[simp]
lemma factors_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃) :
    (F.snoc hS h).factors = F.factors ++ [toSkeleton S.X₃] := by
  rw [factors_eq_map, piece_snoc, List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.map_append, List.map_singleton, factors_eq_map]

@[simp]
lemma stages_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃) :
    letI := (E.isKernelCokernelPair S hS).mono_f
    (F.snoc hS h).stages = F.stages.map (Subobject.map S.f).obj ++ [⊤] :=
  (F.exists_snoc hS h).choose_spec.2.2

end

private theorem isIso_π_zero (F : FiniteFlag E P X 1) : IsIso (F.π 0) :=
  CokernelCofork.IsColimit.isIso_π _ (E.isKernelCokernelPair _ (F.conflation 0)).gIsCokernel
    (F.bottom.eq_of_src _ _)

/-- The unique factor of a one-step flag is isomorphic to the ambient object. -/
noncomputable def isoOfOne (F : FiniteFlag E P X 1) : F.piece 0 ≅ X := by
  letI := F.top
  letI := isIso_π_zero F
  exact (asIso (F.π 0)).symm ≪≫ asIso (F.filtration.ι.app (Fin.last 1))

@[reassoc (attr := simp)]
lemma π_isoOfOne_hom (F : FiniteFlag E P X 1) :
    F.π 0 ≫ F.isoOfOne.hom = F.filtration.ι.app (Fin.last 1) := by
  have := F.top
  have := isIso_π_zero F
  simp [isoOfOne]

@[simp]
lemma factors_one (F : FiniteFlag E P X 1) : F.factors = [toSkeleton X] := by
  rw [factors_def, List.ofFn_succ, List.ofFn_zero,
    congr_toSkeleton_of_iso F.isoOfOne]

@[simp]
lemma stages_one (F : FiniteFlag E P X 1) : F.stages = [⊤] := by
  have := F.top
  rw [stages_def, List.ofFn_succ, List.ofFn_zero]
  exact congrArg (fun A ↦ [A]) (Subobject.mk_eq_top_of_isIso (F.filtration.ι.app (Fin.last 1)))

/-- An object satisfying the factor property admits a one-step flag. -/
noncomputable def single (E : ExactStructure C) (hX : P X) : FiniteFlag E P X 1 := by
  let u := MonoOver.leTop (MonoOver.mk (0 : (0 : C) ⟶ X))
  let F : Filtration X (Fin 2) := ⟨ComposableArrows.mk₁ u⟩
  let p : ∀ i : Fin 1, F.obj i.succ ⟶ X :=
    Fin.cases (𝟙 X) (fun i ↦ Fin.elim0 i)
  -- On the unique step, `ComposableArrows.mk₁` maps `homOfLE` to `u`.
  -- The left component of `MonoOver.leTop` is the source arrow, here zero.
  have hu : F.flagStep 0 = (0 : (0 : C) ⟶ X) :=
    Filtration.flagStep_mk F.toMonoOver 0
  have w (i : Fin 1) : F.flagStep i ≫ p i = 0 := by
    obtain rfl := Subsingleton.elim i 0
    rw [hu]
    exact zero_comp
  -- At the last index `mk₁ u` returns the target of `MonoOver.leTop`, whose arrow
  -- is definitionally `𝟙 X`.
  refine ⟨F, isZero_zero C, inferInstanceAs (IsIso (𝟙 X)), fun _ ↦ X, p,
    w, ?_, fun _ ↦ hX⟩
  intro i
  obtain rfl := Subsingleton.elim i 0
  -- At index zero, `Fin.cases` selects the identity projection.
  have hp : p 0 = 𝟙 X := rfl
  exact E.conflation_mk_of_eq (E.conflation_zero_id X) hu.symm hp.symm

/-- The one-step flag consists of the zero and identity monomorphisms into `X`. -/
@[simp]
lemma filtration_single (E : ExactStructure C) (hX : P X) :
    (single E hX).filtration =
      ⟨ComposableArrows.mk₁ (MonoOver.leTop (MonoOver.mk (0 : (0 : C) ⟶ X)))⟩ := (rfl)

@[simp]
lemma piece_single (E : ExactStructure C) (hX : P X) (i : Fin 1) :
    (single E hX).piece i = X := (rfl)

-- Simplify the stage and its inclusion before `filtration_single` expands the filtration.
/-- The nonzero-index stage of the one-step flag is the ambient object. -/
@[simp↓]
lemma obj_single_one (E : ExactStructure C) (hX : P X) :
    (single E hX).filtration.obj (Fin.succ 0) = X := (rfl)

/-- The top stage inclusion in the one-step flag is the identity of the ambient object. -/
@[simp↓]
lemma ι_app_single_one (E : ExactStructure C) (hX : P X) :
    (single E hX).filtration.ι.app (Fin.succ 0) = eqToHom (obj_single_one E hX) := (rfl)

/-- The only projection of the one-step flag identifies the top stage with its quotient. -/
@[simp]
lemma π_single (E : ExactStructure C) (hX : P X) :
    (single E hX).π 0 = eqToHom ((obj_single_one E hX).trans (piece_single E hX 0).symm) := (rfl)

/-- The sole step pairs the given map with the identity quotient of `X`. -/
@[simp]
lemma stepFan_single {Y : C} (E : ExactStructure C) (hX : P X) (i : Fin 1) (d : X ⟶ Y) :
    (single E hX).stepFan i d = ⟨X, BinaryFan.mk d (𝟙 X)⟩ := by
  obtain rfl := Subsingleton.elim i 0
  rw [stepFan_eq_iff]
  exact ⟨obj_single_one E hX, piece_single E hX 0, by simp, by simp⟩

@[simp]
lemma nonempty_one_iff [P.IsClosedUnderIsomorphisms] : Nonempty (FiniteFlag E P X 1) ↔ P X :=
  ⟨fun ⟨F⟩ ↦ P.prop_of_iso F.isoOfOne (F.factor 0), fun h ↦ ⟨single E h⟩⟩

end TauCeti.ExactStructure.FiniteFlag
