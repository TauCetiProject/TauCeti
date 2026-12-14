/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Data.List.OfFn
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Finite flags with prescribed factors

A flag of length `n` in `X` is a filtration indexed by `Fin (n + 1)` from zero to `X`.
We use Mathlib’s `CategoryTheory.Filtration` for the underlying diagram.
Its successive cokernels must satisfy a given object property. Steps need not be strict:
a repeated term is permitted precisely when its zero factor satisfies that property.

The ordered list of isomorphism classes of factors records more than the length. Induction
along the flag keeps track of this list, adjoining the quotient at each short exact step.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {X Y : C} {n : ℕ}

/-- The inclusion from stage `i` to stage `i + 1` of a finite filtration. -/
def Filtration.flagStep (F : Filtration X (Fin (n + 1))) (i : Fin n) :
    F.obj i.castSucc ⟶ F.obj i.succ :=
  F.diagram.map (homOfLE (Fin.castSucc_le_succ i))

lemma Filtration.flagStep_def (F : Filtration X (Fin (n + 1))) (i : Fin n) :
    F.flagStep i = F.diagram.map (homOfLE (Fin.castSucc_le_succ i)) := (rfl)

@[reassoc (attr := simp)]
lemma Filtration.flagStep_ι (F : Filtration X (Fin (n + 1))) (i : Fin n) :
    F.flagStep i ≫ F.ι.app i.succ = F.ι.app i.castSucc :=
  MonoOver.w (F.toMonoOver.map (homOfLE (Fin.castSucc_le_succ i)))

instance (F : Filtration X (Fin (n + 1))) (i : Fin n) : Mono (F.flagStep i) :=
  mono_of_mono_fac (F.flagStep_ι i)

namespace ObjectProperty

section

variable [HasZeroMorphisms C] [HasCokernels C]

/-- A finite filtration of `X` with `n` successive factors satisfying `P`. -/
@[ext]
structure FiniteFlag (P : ObjectProperty C) (X : C) (n : ℕ) where
  /-- The underlying filtration by monomorphisms into `X`. -/
  filtration : Filtration X (Fin (n + 1))
  /-- The initial stage is zero. -/
  bottom : IsZero (filtration.obj 0)
  /-- The last stage exhausts the ambient object. -/
  top : IsIso (filtration.ι.app (Fin.last n))
  /-- Each successive quotient belongs to the prescribed class. -/
  factor (i : Fin n) : P (cokernel (filtration.flagStep i))

namespace FiniteFlag

variable {P Q : ObjectProperty C}

/-- The successive quotients up to isomorphism, listed from bottom to top. -/
noncomputable def factors (F : FiniteFlag P X n) : List (Skeleton C) :=
  List.ofFn fun i ↦ toSkeleton (cokernel (F.filtration.flagStep i))

lemma factors_def (F : FiniteFlag P X n) :
    F.factors = List.ofFn fun i ↦ toSkeleton (cokernel (F.filtration.flagStep i)) := (rfl)

@[simp]
lemma length_factors (F : FiniteFlag P X n) : F.factors.length = n :=
  List.length_ofFn

@[simp]
lemma getElem_factors (F : FiniteFlag P X n) (i : ℕ) (hi : i < F.factors.length) :
    F.factors[i] = toSkeleton (cokernel (F.filtration.flagStep ⟨i, by simpa using hi⟩)) :=
  List.getElem_ofFn _

/-- The successive subobjects in the ambient object, omitting the initial zero.
In particular the list for a nonempty flag ends at the top subobject. -/
noncomputable def stages (F : FiniteFlag P X n) : List (Subobject X) :=
  List.ofFn fun i : Fin n ↦ Subobject.mk (F.filtration.ι.app i.succ)

lemma stages_def (F : FiniteFlag P X n) :
    F.stages = List.ofFn fun i : Fin n ↦ Subobject.mk (F.filtration.ι.app i.succ) := (rfl)

@[simp]
lemma length_stages (F : FiniteFlag P X n) : F.stages.length = n :=
  List.length_ofFn

@[simp]
lemma getElem_stages (F : FiniteFlag P X n) (i : ℕ) (hi : i < F.stages.length) :
    F.stages[i] = Subobject.mk (F.filtration.ι.app (Fin.succ ⟨i, by simpa using hi⟩)) :=
  List.getElem_ofFn _

/-- The empty flag on any zero object. -/
def nil (P : ObjectProperty C) (hX : IsZero X) : FiniteFlag P X 0 where
  filtration := ⟨(Functor.const _).obj (MonoOver.mk (𝟙 X))⟩
  bottom := hX
  top := inferInstanceAs (IsIso (𝟙 X))
  factor i := Fin.elim0 i

@[simp]
lemma filtration_nil (P : ObjectProperty C) (hX : IsZero X) :
    (nil P hX).filtration = ⟨(Functor.const _).obj (MonoOver.mk (𝟙 X))⟩ := (rfl)

@[simp]
lemma factors_zero (F : FiniteFlag P X 0) : F.factors = [] :=
  List.eq_nil_of_length_eq_zero F.length_factors

@[simp]
lemma stages_zero (F : FiniteFlag P X 0) : F.stages = [] :=
  List.eq_nil_of_length_eq_zero F.length_stages

/-- A length-zero flag exhausts a zero object. -/
lemma isZero (F : FiniteFlag P X 0) : IsZero X := by
  have := F.top
  exact F.bottom.of_iso (asIso (F.filtration.ι.app (Fin.last 0))).symm

/-- Enlarge the class of allowed factors without changing the filtration. -/
def mono (F : FiniteFlag P X n) (h : P ≤ Q) : FiniteFlag Q X n where
  filtration := F.filtration
  bottom := F.bottom
  top := F.top
  factor i := h _ (F.factor i)

@[simp]
lemma filtration_mono (F : FiniteFlag P X n) (h : P ≤ Q) :
    (F.mono h).filtration = F.filtration := (rfl)

@[simp]
lemma factors_mono (F : FiniteFlag P X n) (h : P ≤ Q) :
    (F.mono h).factors = F.factors := (rfl)

@[simp]
lemma stages_mono (F : FiniteFlag P X n) (h : P ≤ Q) : (F.mono h).stages = F.stages := (rfl)

/-- Transport a flag along an isomorphism of ambient objects. The filtration stages,
and hence the chosen cokernels, are unchanged. -/
def ofIso (F : FiniteFlag P X n) (e : X ≅ Y) : FiniteFlag P Y n where
  filtration := ⟨F.filtration.toMonoOver ⋙ MonoOver.map e.hom⟩
  bottom := F.bottom
  top := by
    have := F.top
    exact inferInstanceAs (IsIso (F.filtration.ι.app (Fin.last n) ≫ e.hom))
  factor := F.factor

@[simp]
lemma filtration_ofIso (F : FiniteFlag P X n) (e : X ≅ Y) :
    (F.ofIso e).filtration = ⟨F.filtration.toMonoOver ⋙ MonoOver.map e.hom⟩ := (rfl)

@[simp]
lemma factors_ofIso (F : FiniteFlag P X n) (e : X ≅ Y) :
    (F.ofIso e).factors = F.factors := (rfl)

@[simp]
lemma stages_ofIso (F : FiniteFlag P X n) (e : X ≅ Y) :
    (F.ofIso e).stages = F.stages.map (Subobject.map e.hom).obj := by
  rw [stages, stages, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i ↦
    (Subobject.map_mk (F.filtration.ι.app i.succ) e.hom).symm)

@[simp]
lemma nonempty_zero_iff : Nonempty (FiniteFlag P X 0) ↔ IsZero X :=
  ⟨fun ⟨F⟩ ↦ F.isZero, fun h ↦ ⟨nil P h⟩⟩

end FiniteFlag

end

namespace FiniteFlag

variable [Abelian C] {P : ObjectProperty C}

/-- Induction by adjoining one factor at a time. The motive can use the ordered list of
isomorphism classes as well as the number of steps. -/
theorem induction_on_factors (F : FiniteFlag P X n)
    {motive : ℕ → C → List (Skeleton C) → Prop}
    (zero : ∀ {Y : C}, IsZero Y → motive 0 Y [])
    (step : ∀ {k : ℕ} {S : ShortComplex C} {l : List (Skeleton C)}, S.ShortExact →
      motive k S.X₁ l → P S.X₃ → motive (k + 1) S.X₂ (l ++ [toSkeleton S.X₃])) :
    motive n X F.factors := by
  have aux (i : Fin (n + 1)) (Y : C) (e : F.filtration.obj i ≅ Y) :
      motive i.val Y (F.factors.take i.val) := by
    induction i using Fin.induction generalizing Y with
    | zero => simpa using zero (F.bottom.of_iso e.symm)
    | succ i ih =>
      let f := F.filtration.flagStep i
      let S := ShortComplex.mk (f ≫ e.hom) (e.inv ≫ cokernel.π f) (by simp)
      let a : ShortComplex.cokernelSequence f ≅ S :=
        ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (Category.id_comp _)
          ((e.hom_inv_id_assoc _).trans (Category.comp_id _).symm)
      have hS : S.ShortExact :=
        ShortComplex.shortExact_of_iso a (TauCeti.cokernelSequence_shortExact f)
      rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp), getElem_factors]
      exact step hS (ih _ (Iso.refl _)) (F.factor i)
  have := F.top
  simpa only [Fin.val_last, List.take_of_length_le F.length_factors.le] using
    aux (Fin.last n) X (asIso (F.filtration.ι.app (Fin.last n)))

/-- To prove a property of filtered objects, start at any zero object and extend by one
allowed factor. The induction hypothesis concerns the subobject of the short exact sequence. -/
theorem induction_on (F : FiniteFlag P X n) {motive : ℕ → C → Prop}
    (zero : ∀ {Y : C}, IsZero Y → motive 0 Y)
    (step : ∀ {k : ℕ} {S : ShortComplex C}, S.ShortExact →
      motive k S.X₁ → P S.X₃ → motive (k + 1) S.X₂) : motive n X :=
  F.induction_on_factors (motive := fun k Y _ ↦ motive k Y) zero (fun hS ↦ step hS)

end FiniteFlag

end ObjectProperty

end CategoryTheory
