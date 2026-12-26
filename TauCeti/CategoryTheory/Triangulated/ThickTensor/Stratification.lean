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
injectivity alone recovers ideal membership and detects zero objects.
-/

public section

universe v u w

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory

variable {C : Type u} {α : Type w}

/-- The union of the supports of all objects satisfying `P`. -/
@[expose] def supportUnion [CategoryStruct.{v} C] (s : C → Set α) (P : ObjectProperty C) : Set α :=
  ⋃ X, ⋃ (_ : P X), s X

/-- Taking the union of supports is left adjoint to taking all objects supported in a set. -/
theorem gc_supportUnion [CategoryStruct.{v} C] (s : C → Set α) :
    GaloisConnection (supportUnion s) (fun W X ↦ s X ⊆ W) := by
  intro P W
  exact Set.iUnion₂_subset_iff

variable [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {s : C → Set α}
  (hs : ∀ W : Set α, IsLocalizingTensorIdeal (C := C) (fun X ↦ s X ⊆ W))

include hs

/-- Generating a localizing tensor ideal adds no new points to the support. -/
theorem supportUnion_localizingTensorIdealClosure (P : ObjectProperty C) :
    supportUnion s P.localizingTensorIdealClosure = supportUnion s P := by
  have := hs (supportUnion s P)
  have gc := gc_supportUnion s
  exact le_antisymm
    (gc.l_le ((localizingTensorIdealClosure_le_iff P).2 (gc.le_u_l P)))
    (gc.monotone_l P.le_localizingTensorIdealClosure)

/-- Point objects indexed by a subset generate an ideal with precisely that support. -/
theorem supportUnion_localizingTensorIdealClosure_of_points (W : Set α) {g : W → C}
    (hg : ∀ p, s (g p) = {p.val}) :
    supportUnion s (ofObj g).localizingTensorIdealClosure = W := by
  rw [supportUnion_localizingTensorIdealClosure hs]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun X hX ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨q, rfl⟩ := (ofObj_iff _ _).mp hX
    exact (hg q).le.trans (Set.singleton_subset_iff.mpr q.property)
  · exact Set.mem_iUnion₂.mpr ⟨g ⟨p, hp⟩, ofObj_apply g ⟨p, hp⟩,
      by rw [hg ⟨p, hp⟩]; exact Set.mem_singleton p⟩

/-- Support is injective on localizing tensor ideals exactly when support containment
characterizes membership in every generated ideal. -/
theorem injOn_supportUnion_iff :
    Set.InjOn (supportUnion s) {P : ObjectProperty C | P.IsLocalizingTensorIdeal} ↔
      ∀ (P : ObjectProperty C) (X : C), P.localizingTensorIdealClosure X ↔
        s X ⊆ supportUnion s P := by
  constructor
  · intro h P X
    let Q : ObjectProperty C := fun Y ↦ s Y ⊆ supportUnion s P
    have hQ : supportUnion s Q = supportUnion s P := (gc_supportUnion s).l_u_l_eq_l P
    have he : P.localizingTensorIdealClosure = Q :=
      h (show P.localizingTensorIdealClosure.IsLocalizingTensorIdeal by infer_instance)
        (hs _) ((supportUnion_localizingTensorIdealClosure hs P).trans hQ.symm)
    rw [he]
  · intro h P hP Q hQ he
    have : P.IsLocalizingTensorIdeal := hP
    have : Q.IsLocalizingTensorIdeal := hQ
    ext X
    have hPX := h P X
    rw [localizingTensorIdealClosure_eq_self, he] at hPX
    simpa only [localizingTensorIdealClosure_eq_self] using hPX.trans (h Q X).symm

/-- In a stratified category, empty support detects precisely the zero objects. -/
theorem support_eq_empty_iff_isZero [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]
    (h : Set.InjOn (supportUnion s) {P : ObjectProperty C | P.IsLocalizingTensorIdeal}) (X : C) :
    s X = ∅ ↔ IsZero X := by
  simpa [supportUnion] using ((injOn_supportUnion_iff hs).mp h ⊥ X).symm

end CategoryTheory.ObjectProperty
