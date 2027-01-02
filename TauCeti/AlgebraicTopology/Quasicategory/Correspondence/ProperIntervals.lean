/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.NerveCone
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.NerveRetraction

/-!
# Faces in the poset of proper intervals

For any bounded linear order, consider the nerve of the nonempty intervals
ordered by reverse inclusion, with the full interval removed. Specifying a
set of allowable endpoints cuts out a subcomplex. Its nerve presentation
makes it possible to compute limits over the face by one cospan.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] [BoundedOrder α]

/-- The reverse-inclusion order on intervals in a small order. -/
abbrev Poset (α : Type) [LinearOrder α] := ULift.{u} (NonemptyInterval α)ᵒᵈ

/-- A closed interval as a vertex of the interval poset. -/
def pt (a b : α) (h : a ≤ b) : Poset.{u} α :=
  ULift.up (OrderDual.toDual (NonemptyInterval.mk (a, b) h))

/-- The least element is the full interval. -/
theorem least (α : Type) [LinearOrder α] [BoundedOrder α] :
    IsBot (pt.{u} (⊥ : α) ⊤ bot_le) :=
  fun _ ↦ ⟨bot_le, le_top⟩

/-- The complement of the full interval. -/
noncomputable abbrev base (α : Type) [LinearOrder α] [BoundedOrder α] :=
  nerveCone.base (least.{u} α)

/-- Both endpoints must lie in the prescribed set. -/
def supported (S : Set α) (w : Poset.{u} α) : Prop :=
  (OrderDual.ofDual w.down).fst ∈ S ∧ (OrderDual.ofDual w.down).snd ∈ S

/-- The face on proper intervals with endpoints in the given set. -/
noncomputable def face (S : Set α) : (base.{u} α : SSet).Subcomplex where
  obj _ := {s | ∀ i, supported S (s.val.obj i)}
  map θ _ h i := h (θ.unop.toOrderHom i)

lemma mem_face (S : Set α) {n : SimplexCategoryᵒᵖ} (s : (base.{u} α : SSet).obj n) :
    s ∈ (face S).obj n ↔ ∀ i, supported S (s.val.obj i) :=
  Iff.rfl

lemma face_mono : Monotone (face.{u} (α := α)) :=
  fun _ _ h _ _ hs i ↦ ⟨h (hs i).1, h (hs i).2⟩

@[simp]
lemma face_univ : face.{u} (Set.univ : Set α) = ⊤ :=
  top_unique fun _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

lemma face_inter (S T : Set α) : face.{u} (S ∩ T) = face S ⊓ face T := by
  refine le_antisymm (le_inf (face_mono Set.inter_subset_left)
    (face_mono Set.inter_subset_right)) ?_
  exact fun _ _ h i ↦ ⟨⟨(h.1 i).1, (h.2 i).1⟩, ⟨(h.1 i).2, (h.2 i).2⟩⟩

lemma face_inf {ι : Type*} (S : Finset ι) (V : ι → Set α) :
    face.{u} (S.inf V) = S.inf fun i ↦ face (V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact face_univ
  | @insert i S _ ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih]; exact face_inter _ _

/-- The poset underlying the specified face. -/
def objects (S : Set α) : Set (Poset.{u} α) :=
  {w | w ≠ pt ⊥ ⊤ bot_le ∧ supported S w}

/-- Forget the endpoint condition. -/
def inclusion (S : Set α) : objects.{u} S ↪o Poset.{u} α :=
  OrderEmbedding.subtype _

lemma range_inclusion (S : Set α) :
    Subcomplex.range (nerveMap (inclusion.{u} S).monotone.functor) =
      Subcomplex.range ((face S).ι ≫ (base α).ι) := by
  ext ⟨⟨n⟩⟩ s
  change s ∈ Set.range ((nerveMap (inclusion S).monotone.functor).app (op ⦋n⦌)) ↔ _
  rw [nerve.mem_range_nerveMap_app_iff]
  constructor
  · intro h
    have hs (i) : s.obj i ∈ objects S := by
      obtain ⟨w, hw⟩ := h i
      exact hw ▸ w.property
    have ht : s ∈ (base α).obj _ :=
      (nerveCone.mem_base _ _).mpr fun i ↦ (hs i).1
    exact ⟨⟨⟨s, ht⟩, fun i ↦ (hs i).2⟩, rfl⟩
  · rintro ⟨w, rfl⟩ i
    exact ⟨⟨w.val.val.obj i, (nerveCone.mem_base _ _).mp w.val.property i, w.property i⟩, rfl⟩

/-- Identify the face as the nerve of its interval poset. -/
noncomputable def faceIso (S : Set α) : nerve (objects.{u} S) ≅ (face S : SSet) :=
  Subcomplex.isoOfRangeEq _ _ (range_inclusion S)

@[reassoc (attr := simp)]
lemma faceIso_hom_ι (S : Set α) :
    (faceIso.{u} S).hom ≫ (face S).ι ≫ (base α).ι =
      nerveMap (inclusion S).monotone.functor := by
  rw [faceIso, Subcomplex.isoOfRangeEq_hom_comp]

/-- The first and last interior points among the allowed endpoints. -/
structure Bounds (S : Set α) (a b : α) : Prop where
  /-- The bottom endpoint is allowed. -/
  bot_mem : ⊥ ∈ S
  /-- The top endpoint is allowed. -/
  top_mem : ⊤ ∈ S
  /-- The lower interior endpoint is allowed. -/
  fst_mem : a ∈ S
  /-- The upper interior endpoint is allowed. -/
  snd_mem : b ∈ S
  /-- The lower interior endpoint is not the bottom. -/
  fst_ne : a ≠ ⊥
  /-- The upper interior endpoint is not the top. -/
  snd_ne : b ≠ ⊤
  /-- The two interior endpoints may coincide. -/
  le : a ≤ b
  /-- The first point is minimal away from the bottom. -/
  min (i : α) : i ∈ S → i ≠ ⊥ → a ≤ i
  /-- The last point is maximal away from the top. -/
  max (i : α) : i ∈ S → i ≠ ⊤ → i ≤ b

namespace Bounds

variable {S : Set α} {a b : α}

/-- The largest interval starting strictly after the bottom. -/
def right (h : Bounds S a b) : objects.{u} S :=
  ⟨pt a ⊤ le_top, fun e ↦ h.fst_ne
    (congrArg (fun w ↦ (OrderDual.ofDual w.down).fst) e), h.fst_mem, h.top_mem⟩

/-- The largest interval ending strictly before the top. -/
def left (h : Bounds S a b) : objects.{u} S :=
  ⟨pt ⊥ b bot_le, fun e ↦ h.snd_ne
    (congrArg (fun w ↦ (OrderDual.ofDual w.down).snd) e), h.bot_mem, h.snd_mem⟩

/-- The largest interval containing neither outside endpoint. -/
def middle (h : Bounds S a b) : objects.{u} S :=
  ⟨pt a b h.le, fun e ↦ h.fst_ne
    (congrArg (fun w ↦ (OrderDual.ofDual w.down).fst) e), h.fst_mem, h.snd_mem⟩

/-- The two extremal proper intervals and their intersection form an initial cospan. -/
theorem initial (h : Bounds S a b) : InitialCospan h.right.{u} h.left h.middle where
  left e := h.snd_ne (le_antisymm le_top e.2)
  right e := h.fst_ne (le_antisymm e.1 bot_le)
  cover w := by
    by_cases hx : (OrderDual.ofDual w.val.down).fst = ⊥
    · have hy : (OrderDual.ofDual w.val.down).snd ≠ ⊤ := by
        intro hy
        apply w.property.1
        exact ULift.ext (OrderDual.ofDual.injective
          (NonemptyInterval.toProd_injective (Prod.ext hx hy)))
      exact Or.inr ⟨bot_le, h.max _ w.property.2.2 hy⟩
    · exact Or.inl ⟨h.min _ w.property.2.1 hx, le_top⟩
  overlap _ := ⟨fun e ↦ ⟨⟨e.1, le_top⟩, ⟨bot_le, e.2⟩⟩, fun e ↦ ⟨e.1.1, e.2.2⟩⟩

/-- In a finite order any face keeping the two outside endpoints and an
interior point has this initial cospan. -/
theorem exists_of_mem [Finite α] (h₀ : ⊥ ∈ S) (h₁ : ⊤ ∈ S) {k : α}
    (hk : k ∈ S) (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤) :
    ∃ a b, Bounds S a b := by
  classical
  let := Fintype.ofFinite α
  let L := {i : α | i ∈ S ∧ i ≠ ⊥}.toFinset
  let R := {i : α | i ∈ S ∧ i ≠ ⊤}.toFinset
  have hl : k ∈ L := Set.mem_toFinset.mpr ⟨hk, hk₀⟩
  have hr : k ∈ R := Set.mem_toFinset.mpr ⟨hk, hk₁⟩
  have ha := Set.mem_toFinset.mp (L.min'_mem ⟨k, hl⟩)
  have hb := Set.mem_toFinset.mp (R.max'_mem ⟨k, hr⟩)
  exact ⟨_, _, h₀, h₁, ha.1, hb.1, ha.2, hb.2,
    (L.min'_le k hl).trans (R.le_max' k hr),
    fun i hi h ↦ L.min'_le i (Set.mem_toFinset.mpr ⟨hi, h⟩),
    fun i hi h ↦ R.le_max' i (Set.mem_toFinset.mpr ⟨hi, h⟩)⟩

end Bounds

end SSet.properIntervals
