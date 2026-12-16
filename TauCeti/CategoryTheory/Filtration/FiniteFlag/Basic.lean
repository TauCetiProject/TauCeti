/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Basic
public import TauCeti.CategoryTheory.Exact.ExactStructure

/-!
# Finite flags with prescribed factors

A flag of length `n` in `X` is a filtration indexed by `Fin (n + 1)` from zero to `X`.
We use Mathlib’s `CategoryTheory.Filtration` for the underlying diagram and
`CategoryTheory.FilteredObject.stepMap` for the successive inclusions.
For a given exact structure, each inclusion comes with a conflation whose quotient
satisfies the prescribed object property. Recording the quotients allows us to use
exact categories without arbitrary cokernels and properties which distinguish
isomorphic representatives. A repeated stage has a zero object as its quotient.

The ordered list of isomorphism classes of factors records more than the length. Induction
along the flag keeps track of this list, adjoining the quotient at each conflation.
For the filtration convention see Enomoto, *Schur’s lemma for exact categories implies
abelian*, Definition 2.2.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] {X Y : C} {n : ℕ}

variable [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A finite filtration of `X` with `n` successive factors satisfying `P`. -/
@[ext]
structure FiniteFlag (E : ExactStructure C) (P : ObjectProperty C) (X : C) (n : ℕ) where
  /-- The underlying filtration by monomorphisms into `X`. -/
  filtration : Filtration X (Fin (n + 1))
  /-- The initial stage is zero. -/
  bottom : IsZero (filtration.obj 0)
  /-- The last stage exhausts the ambient object. -/
  top : IsIso (filtration.ι.app (Fin.last n))
  /-- The specified quotient at each step. -/
  piece : Fin n → C
  /-- The projection onto the successive quotient. -/
  π (i : Fin n) : filtration.obj i.succ ⟶ piece i
  /-- The projection kills the preceding stage. -/
  zero (i : Fin n) :
    (FilteredObject.mk X filtration).stepMap (homOfLE (Fin.castSucc_le_succ i)) ≫ π i = 0
  /-- The successive inclusions and projections form conflations. -/
  conflation (i : Fin n) : E.Conflation (ShortComplex.mk _ _ (zero i))
  /-- Each successive quotient belongs to the prescribed class. -/
  factor (i : Fin n) : P (piece i)

attribute [reassoc (attr := simp)] FiniteFlag.zero

namespace FiniteFlag

variable {E : ExactStructure C} {P Q : ObjectProperty C}

/-- Every step is admissible for the chosen exact structure. -/
lemma isInflation (F : FiniteFlag E P X n) (i : Fin n) :
    E.IsInflation ((FilteredObject.mk X F.filtration).stepMap
      (homOfLE (Fin.castSucc_le_succ i))) :=
  E.isInflation_f (F.conflation i)

/-- The quotient maps are deflations, hence can be pulled back along arbitrary maps. -/
lemma isDeflation (F : FiniteFlag E P X n) (i : Fin n) :
    E.IsDeflation (F.π i) := E.isDeflation_g (F.conflation i)

/-- Every stage represents an admissible subobject of the ambient object. -/
lemma isInflation_ι (F : FiniteFlag E P X n) (i : Fin (n + 1)) :
    E.IsInflation (F.filtration.ι.app i) := by
  induction i using Fin.reverseInduction with
  | last =>
    have := F.top
    exact E.inflations.of_isIso _
  | cast i ih =>
    rw [← F.filtration.stepMap_ι_app (homOfLE (Fin.castSucc_le_succ i))]
    exact E.isInflation_comp _ _ (F.isInflation i) ih

/-- The successive quotients up to isomorphism, listed from bottom to top. -/
noncomputable def factors (F : FiniteFlag E P X n) : List (Skeleton C) :=
  List.ofFn fun i ↦ toSkeleton (F.piece i)

lemma factors_def (F : FiniteFlag E P X n) :
    F.factors = List.ofFn fun i ↦ toSkeleton (F.piece i) := (rfl)

@[simp]
lemma length_factors (F : FiniteFlag E P X n) : F.factors.length = n :=
  List.length_ofFn

@[simp]
lemma getElem_factors (F : FiniteFlag E P X n) (i : ℕ) (hi : i < F.factors.length) :
    F.factors[i] = toSkeleton (F.piece ⟨i, by simpa using hi⟩) :=
  List.getElem_ofFn _

/-- The successive subobjects in the ambient object, omitting the initial zero.
In particular the list for a nonempty flag ends at the top subobject. -/
noncomputable def stages (F : FiniteFlag E P X n) : List (Subobject X) :=
  List.ofFn fun i : Fin n ↦ Subobject.mk (F.filtration.ι.app i.succ)

lemma stages_def (F : FiniteFlag E P X n) :
    F.stages = List.ofFn fun i : Fin n ↦ Subobject.mk (F.filtration.ι.app i.succ) := (rfl)

@[simp]
lemma length_stages (F : FiniteFlag E P X n) : F.stages.length = n :=
  List.length_ofFn

@[simp]
lemma getElem_stages (F : FiniteFlag E P X n) (i : ℕ) (hi : i < F.stages.length) :
    F.stages[i] = Subobject.mk (F.filtration.ι.app (Fin.succ ⟨i, by simpa using hi⟩)) :=
  List.getElem_ofFn _

/-- The empty flag on any zero object. -/
def nil (E : ExactStructure C) (P : ObjectProperty C) (hX : IsZero X) : FiniteFlag E P X 0 where
  filtration := ⟨(Functor.const _).obj (MonoOver.mk (𝟙 X))⟩
  bottom := hX
  top := inferInstanceAs (IsIso (𝟙 X))
  piece := Fin.elim0
  π i := Fin.elim0 i
  zero i := Fin.elim0 i
  conflation i := Fin.elim0 i
  factor i := Fin.elim0 i

@[simp]
lemma filtration_nil (E : ExactStructure C) (P : ObjectProperty C) (hX : IsZero X) :
    (nil E P hX).filtration = ⟨(Functor.const _).obj (MonoOver.mk (𝟙 X))⟩ := (rfl)

@[simp]
lemma factors_zero (F : FiniteFlag E P X 0) : F.factors = [] :=
  List.eq_nil_of_length_eq_zero F.length_factors

@[simp]
lemma stages_zero (F : FiniteFlag E P X 0) : F.stages = [] :=
  List.eq_nil_of_length_eq_zero F.length_stages

/-- A length-zero flag exhausts a zero object. -/
lemma isZero (F : FiniteFlag E P X 0) : IsZero X := by
  have := F.top
  exact F.bottom.of_iso (asIso (F.filtration.ι.app (Fin.last 0))).symm

/-- Enlarge the class of allowed factors without changing the filtration.
Exposed so that the source and target in `π_mono` agree definitionally. -/
@[expose, implicit_reducible]
def mono (F : FiniteFlag E P X n) (h : P ≤ Q) : FiniteFlag E Q X n where
  filtration := F.filtration
  bottom := F.bottom
  top := F.top
  piece := F.piece
  π := F.π
  zero := F.zero
  conflation := F.conflation
  factor i := h _ (F.factor i)

@[simp]
lemma filtration_mono (F : FiniteFlag E P X n) (h : P ≤ Q) :
    (F.mono h).filtration = F.filtration := (rfl)

@[simp]
lemma piece_mono (F : FiniteFlag E P X n) (h : P ≤ Q) :
    (F.mono h).piece = F.piece := (rfl)

@[simp]
lemma π_mono (F : FiniteFlag E P X n) (h : P ≤ Q) (i : Fin n) :
    (F.mono h).π i = F.π i := (rfl)

@[simp]
lemma factors_mono (F : FiniteFlag E P X n) (h : P ≤ Q) :
    (F.mono h).factors = F.factors := (rfl)

@[simp]
lemma stages_mono (F : FiniteFlag E P X n) (h : P ≤ Q) : (F.mono h).stages = F.stages := (rfl)

/-- Transport a flag along an isomorphism of ambient objects. The filtration stages,
and hence the chosen cokernels, are unchanged. Exposed so that `π_ofIso` compares
the projections in the same morphism type. -/
@[expose, implicit_reducible]
def ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) : FiniteFlag E P Y n := by
  -- Spell out the objects of the composite so that the source of each projection
  -- reduces under the transparency used by simp, without unfolding MonoOver.map.
  let G : Filtration Y (Fin (n + 1)) :=
    ⟨{ F.filtration.toMonoOver ⋙ MonoOver.map e.hom with
       obj i := ⟨Over.mk (F.filtration.ι.app i ≫ e.hom),
         inferInstanceAs (Mono (F.filtration.ι.app i ≫ e.hom))⟩ }⟩
  -- After the diagram rewrite, MonoOver.map leaves the left components of the
  -- maps unchanged by definition. The top arrow is postcomposed with e.hom.
  have h (i : Fin n) :
      (FilteredObject.mk Y G).stepMap (homOfLE (Fin.castSucc_le_succ i)) =
        (FilteredObject.mk X F.filtration).stepMap (homOfLE (Fin.castSucc_le_succ i)) := by
    rw [← FilteredObject.filtrationDiagram_map, ← FilteredObject.filtrationDiagram_map]
    rfl
  have := F.top
  exact ⟨G, F.bottom, inferInstanceAs (IsIso (F.filtration.ι.app (Fin.last n) ≫ e.hom)),
    F.piece, F.π, fun i ↦ (congrArg (fun f ↦ f ≫ F.π i) (h i)).trans (F.zero i),
    fun i ↦ E.conflation_mk_of_eq (F.conflation i) (h i).symm rfl, F.factor⟩

@[simp]
lemma filtration_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) :
    (F.ofIso e).filtration = ⟨F.filtration.toMonoOver ⋙ MonoOver.map e.hom⟩ := (rfl)

@[simp]
lemma piece_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) :
    (F.ofIso e).piece = F.piece := (rfl)

@[simp]
lemma π_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) (i : Fin n) :
    (F.ofIso e).π i = F.π i := (rfl)

@[simp]
lemma factors_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) :
    (F.ofIso e).factors = F.factors := (rfl)

@[simp]
lemma stages_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) :
    (F.ofIso e).stages = F.stages.map (Subobject.map e.hom).obj := by
  rw [stages, stages, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i ↦
    (Subobject.map_mk (F.filtration.ι.app i.succ) e.hom).symm)

@[simp]
lemma nonempty_zero_iff : Nonempty (FiniteFlag E P X 0) ↔ IsZero X :=
  ⟨fun ⟨F⟩ ↦ F.isZero, fun h ↦ ⟨nil E P h⟩⟩

/-- Induction by adjoining one factor at a time. The motive can use the ordered list of
isomorphism classes as well as the number of steps. -/
theorem induction_on_factors (F : FiniteFlag E P X n)
    {motive : ℕ → C → List (Skeleton C) → Prop}
    (zero : ∀ {Y : C}, IsZero Y → motive 0 Y [])
    (step : ∀ {k : ℕ} {S : ShortComplex C} {l : List (Skeleton C)}, E.Conflation S →
      motive k S.X₁ l → P S.X₃ → motive (k + 1) S.X₂ (l ++ [toSkeleton S.X₃])) :
    motive n X F.factors := by
  have aux (i : Fin (n + 1)) (Y : C) (e : F.filtration.obj i ≅ Y) :
      motive i.val Y (F.factors.take i.val) := by
    induction i using Fin.induction generalizing Y with
    | zero => simpa using zero (F.bottom.of_iso e.symm)
    | succ i ih =>
      let u := (FilteredObject.mk X F.filtration).stepMap (homOfLE (Fin.castSucc_le_succ i))
      let S := ShortComplex.mk (u ≫ e.hom) (e.inv ≫ F.π i) (by simp [u])
      let a : ShortComplex.mk _ _ (F.zero i) ≅ S :=
        ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (Category.id_comp _)
          ((e.hom_inv_id_assoc _).trans (Category.comp_id _).symm)
      have hS := E.conflation_of_iso a (F.conflation i)
      rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp), getElem_factors]
      exact step hS (ih _ (Iso.refl _)) (F.factor i)
  have := F.top
  simpa only [Fin.val_last, List.take_of_length_le F.length_factors.le] using
    aux (Fin.last n) X (asIso (F.filtration.ι.app (Fin.last n)))

/-- To prove a property of filtered objects, start at any zero object and extend by one
allowed factor. The induction hypothesis concerns the subobject of the conflation. -/
theorem induction_on (F : FiniteFlag E P X n) {motive : ℕ → C → Prop}
    (zero : ∀ {Y : C}, IsZero Y → motive 0 Y)
    (step : ∀ {k : ℕ} {S : ShortComplex C}, E.Conflation S →
      motive k S.X₁ → P S.X₃ → motive (k + 1) S.X₂) : motive n X :=
  F.induction_on_factors (motive := fun k Y _ ↦ motive k Y) zero (fun hS ↦ step hS)

end FiniteFlag

end TauCeti.ExactStructure
