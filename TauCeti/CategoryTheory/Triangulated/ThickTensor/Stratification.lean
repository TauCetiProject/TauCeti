/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Localizing

/-!
# Stratification by support

We isolate the formal part of the support classification of localizing tensor ideals
(Barthel, Heard and Sanders, *Stratification in tensor triangular geometry with applications
to spectral Mackey functors*, §3). The support axioms enter through one consequence:
objects supported inside any given set form a localizing tensor ideal. This suffices for
generation to preserve support. Realizing singletons then gives surjectivity, while
injectivity characterizes ideal membership by support containment. If left tensoring
preserves zero morphisms, injectivity also detects zero objects. The classification
argument applies to any closure operator with closed support bounds.
-/

public section

universe v u w

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

variable {C : Type u} {α : Type w}

section

variable [CategoryStruct.{v} C]

/-- The union of the supports of all objects satisfying `P`. -/
def supportUnion (s : C → Set α) (P : ObjectProperty C) : Set α :=
  ⋃ X, ⋃ (_ : P X), s X

/-- Taking the union of supports is left adjoint to taking all objects supported in a set. -/
theorem gc_supportUnion (s : C → Set α) :
    GaloisConnection (supportUnion s) (fun W X ↦ s X ⊆ W) := by
  intro P W
  exact Set.iUnion₂_subset_iff

variable {s : C → Set α}

@[simp]
lemma mem_supportUnion_iff {P : ObjectProperty C} {p : α} :
    p ∈ supportUnion s P ↔ ∃ X, P X ∧ p ∈ s X := by
  simp [supportUnion]

@[simp]
lemma supportUnion_bot (s : C → Set α) : supportUnion s ⊥ = ∅ := by
  ext
  simp

@[simp]
lemma supportUnion_ofObj (s : C → Set α) {ι : Type*} (g : ι → C) :
    supportUnion s (ofObj g) = ⋃ i, s (g i) := by
  simp only [supportUnion, ofObj_iff, Set.iUnion_exists, Set.iUnion_iUnion_eq']

@[simp high]
lemma supportUnion_singleton (s : C → Set α) (X : C) :
    supportUnion s (singleton X) = s X := by
  ext
  simp

variable (c : ClosureOperator (ObjectProperty C))
  (hs : ∀ W : Set α, c.IsClosed (fun X ↦ s X ⊆ W))

include hs

/-- Closing a class of objects preserves its support when support bounds are closed. -/
theorem supportUnion_closure (P : ObjectProperty C) :
    supportUnion s (c P) = supportUnion s P := by
  have gc := gc_supportUnion s
  exact le_antisymm (gc.l_le (c.closure_min (gc.le_u_l P) (hs _)))
    (gc.monotone_l (c.le_closure P))

/-- Closing a family of point objects realizes its indexing subset as support. -/
theorem supportUnion_closure_of_points (W : Set α) {g : W → C}
    (hg : ∀ p, s (g p) = {p.val}) : supportUnion s (c (ofObj g)) = W := by
  simp only [supportUnion_closure c hs, supportUnion_ofObj, hg, Set.iUnion_of_singleton_coe]

/-- Support distinguishes closed properties exactly when it determines closure membership. -/
theorem injOn_supportUnion_closed_iff :
    Set.InjOn (supportUnion s) {P | c.IsClosed P} ↔
      ∀ (P : ObjectProperty C) (X : C), c P X ↔ s X ⊆ supportUnion s P := by
  constructor
  · intro h P X
    let Q : ObjectProperty C := fun Y ↦ s Y ⊆ supportUnion s P
    have hQ : supportUnion s Q = supportUnion s P := (gc_supportUnion s).l_u_l_eq_l P
    have he : c P = Q := h (c.isClosed_closure P) (hs _)
      ((supportUnion_closure c hs P).trans hQ.symm)
    rw [he]
  · intro h P hP Q hQ he
    change c.IsClosed P at hP
    change c.IsClosed Q at hQ
    ext X
    rw [← hP.closure_eq, ← hQ.closure_eq, h, h, he]

end

variable [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {s : C → Set α}
  (hs : ∀ W : Set α, IsLocalizingTensorIdeal (C := C) (fun X ↦ s X ⊆ W))

include hs

private lemma isClosed_support_bound (W : Set α) :
    localizingTensorIdealClosureOperator.IsClosed (fun X ↦ s X ⊆ W) :=
  (isClosed_localizingTensorIdealClosureOperator_iff _).2 (hs W)

/-- Generating a localizing tensor ideal adds no new points to the support. -/
theorem supportUnion_localizingTensorIdealClosure (P : ObjectProperty C) :
    supportUnion s P.localizingTensorIdealClosure = supportUnion s P := by
  simpa using
    supportUnion_closure localizingTensorIdealClosureOperator (isClosed_support_bound hs) P

/-- Point objects indexed by a subset generate an ideal with precisely that support. -/
theorem supportUnion_localizingTensorIdealClosure_of_points (W : Set α) {g : W → C}
    (hg : ∀ p, s (g p) = {p.val}) :
    supportUnion s (ofObj g).localizingTensorIdealClosure = W := by
  simpa using
    supportUnion_closure_of_points localizingTensorIdealClosureOperator
      (isClosed_support_bound hs) W hg

/-- Support is injective on localizing tensor ideals exactly when support containment
characterizes membership in every generated ideal. -/
theorem injOn_supportUnion_iff :
    Set.InjOn (supportUnion s) {P : ObjectProperty C | P.IsLocalizingTensorIdeal} ↔
      ∀ (P : ObjectProperty C) (X : C), P.localizingTensorIdealClosure X ↔
        s X ⊆ supportUnion s P := by
  simpa using
    injOn_supportUnion_closed_iff localizingTensorIdealClosureOperator (isClosed_support_bound hs)

/-- If support distinguishes localizing tensor ideals and left tensoring preserves zero
morphisms, then an object has empty support exactly when it is zero. -/
theorem support_eq_empty_iff_isZero [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
    (h : Set.InjOn (supportUnion s) {P : ObjectProperty C | P.IsLocalizingTensorIdeal}) (X : C) :
    s X = ∅ ↔ IsZero X := by
  simpa using ((injOn_supportUnion_iff hs).mp h ⊥ X).symm

end CategoryTheory.ObjectProperty
