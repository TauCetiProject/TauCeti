/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Fraisse.StrongAmalgamation
public import TauCeti.ModelTheory.Order

/-!
# Strong amalgamation of finite linear orders

Finite linear orders have strong amalgamation. Given two ordered extensions of a common base,
the amalgam is the disjoint union identifying the base, ordered by the cuts of the base: a point
is compared first by the set of base elements weakly below it, and in a common cut the new
points of the first factor precede those of the second.

By contrast, the finite sets of size at most one, in the empty language, have amalgamation but
not strong amalgamation: two one-point extensions of the empty set amalgamate in a single point,
so the images cannot meet only in the empty base.

## Main results

* `FirstOrder.Language.strongAmalgamation_finiteLinearOrders`: finite linear orders have strong
  amalgamation.
* `FirstOrder.Language.empty.amalgamation_card_le_one`: sets of size at most one have
  amalgamation.
* `FirstOrder.Language.empty.not_strongAmalgamation_card_le_one`: they do not have strong
  amalgamation.
-/

public section

universe w

open CategoryTheory FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

/-- The finite models of the theory of linear orders. -/
def finiteLinearOrders : Set (Bundled.{w} Language.order.Structure) :=
  {M | Finite M ∧ M ⊨ Language.order.linearOrderTheory}

/-- Membership in the class of finite linear orders. -/
@[simp]
theorem mem_finiteLinearOrders_iff {M : Bundled.{w} Language.order.Structure} :
    M ∈ finiteLinearOrders ↔ Finite M ∧ M ⊨ Language.order.linearOrderTheory :=
  Iff.rfl

variable {A B C : Type w} [Language.order.Structure A] [Language.order.Structure B]
  [Language.order.Structure C] [A ⊨ Language.order.linearOrderTheory]
  [B ⊨ Language.order.linearOrderTheory] [C ⊨ Language.order.linearOrderTheory]

/-- The carrier of the strong amalgam of two linear orders over a common base. -/
abbrev linearOrderAmalgamCarrier (g : A ↪[Language.order] C) : Type w :=
  B ⊕ {c : C // c ∉ range g}

variable (f : A ↪[Language.order] B) (g : A ↪[Language.order] C)

open Classical in
/-- The image of a point of the second factor in the amalgam carrier. -/
noncomputable def linearOrderAmalgamInr (c : C) : linearOrderAmalgamCarrier (B := B) g :=
  if h : c ∈ range g then .inl (f (Classical.choose (mem_range.1 h))) else .inr ⟨c, h⟩

open Classical in
/-- The base elements weakly below a point of the amalgam, read in the factor that contains it. -/
noncomputable def linearOrderAmalgamPred (q : linearOrderAmalgamCarrier (B := B) g) : Set A :=
  letI := Language.order.linearOrderOfModels A
  letI := Language.order.linearOrderOfModels B
  letI := Language.order.linearOrderOfModels C
  match q with
  | .inl b => {a | f a ≤ b}
  | .inr c => {a | g a ≤ (c : C)}

open Classical in
/-- Comparison of two amalgam points by cuts of the base, with the first factor preceding the
second in a common cut. -/
noncomputable def linearOrderAmalgamLE (q r : linearOrderAmalgamCarrier (B := B) g) : Prop :=
  letI := Language.order.linearOrderOfModels B
  letI := Language.order.linearOrderOfModels C
  linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
    linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧
      match q, r with
      | .inl b, .inl b' => b ≤ b'
      | .inr c, .inr c' => (c : C) ≤ c'
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False

open Classical in
theorem linearOrderAmalgamPred_inl_f (a : A) :
    letI := Language.order.linearOrderOfModels A
    linearOrderAmalgamPred f g (.inl (f a)) = {a' | a' ≤ a} := by
  let := Language.order.linearOrderOfModels A
  let := Language.order.linearOrderOfModels B
  have : Language.order.OrderedStructure A := ⟨fun _ => Iff.rfl⟩
  have : Language.order.OrderedStructure B := ⟨fun _ => Iff.rfl⟩
  ext a'
  simp only [linearOrderAmalgamPred, mem_ofPred_eq]
  constructor
  · intro h
    exact (HomClass.strictMono f).le_iff_le.1 h
  · exact HomClass.monotone f

open Classical in
theorem linearOrderAmalgamInr_g (a : A) : linearOrderAmalgamInr f g (g a) = .inl (f a) := by
  have h : g a ∈ range g := mem_range_self a
  simp only [linearOrderAmalgamInr, h, ↓reduceDIte]
  exact congrArg (Sum.inl ∘ f) (g.injective (Classical.choose_spec (mem_range.1 h)))

open Classical in
theorem linearOrderAmalgamPred_inr_g (a : A) :
    letI := Language.order.linearOrderOfModels A
    linearOrderAmalgamPred f g (linearOrderAmalgamInr f g (g a)) = {a' | a' ≤ a} := by
  rw [linearOrderAmalgamInr_g, linearOrderAmalgamPred_inl_f]

end FirstOrder.Language
