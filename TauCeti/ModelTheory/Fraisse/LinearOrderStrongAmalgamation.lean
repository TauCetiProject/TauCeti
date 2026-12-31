/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import Mathlib.Order.Sum.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.UpperLower.CompleteLattice
public import TauCeti.Data.Set.Glue
public import TauCeti.ModelTheory.Fraisse.StrongAmalgamation
public import TauCeti.ModelTheory.Order

/-!
# Strong amalgamation of linear orders

Linear orders have strong amalgamation. Given two linear orders that extend a common linear order,
the amalgam is their disjoint union with the common base identified. A point is compared first by
the set of base elements weakly below it. In a common cut, new points of the first factor precede
new points of the second; this choice is construction data. The amalgam of finite linear orders is
finite.

## Main definitions

* `FirstOrder.Language.linearOrderAmalgamLE`: the order on the amalgam of two linear orders.
* `FirstOrder.Language.linearOrderAmalgamInr`: the map of the second factor into the amalgam.

## Main results

* `FirstOrder.Language.linearOrderAmalgamLE_inl_inl` and
  `FirstOrder.Language.linearOrderAmalgamLE_inr_inr`: the amalgam restricts to the given orders.
* `FirstOrder.Language.strongAmalgamation_finiteLinearOrders`: finite linear orders have strong
  amalgamation.
-/

public section

universe w

open CategoryTheory Set

namespace FirstOrder.Language

variable {A B C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [Language.order.Structure A] [Language.order.Structure B] [Language.order.Structure C]
  [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C]

/-- The carrier of the strong amalgam of two linear orders over a common base: the first factor
together with the points of the second factor outside the base. -/
abbrev linearOrderAmalgamCarrier (g : A ↪[Language.order] C) : Type w :=
  B ⊕ {c : C // c ∉ range g}

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.Structure B] in
/-- The carrier of the strong amalgam is the sum of the first factor and the new points of the
second. -/
theorem linearOrderAmalgamCarrier_def (g : A ↪[Language.order] C) :
    linearOrderAmalgamCarrier (B := B) g = (B ⊕ {c : C // c ∉ range g}) :=
  (rfl)

variable (f : A ↪[Language.order] B) (g : A ↪[Language.order] C)

/-- The image of a point of the second factor in the amalgam carrier: base points are sent to the
corresponding points of the first factor, and all other points are kept. -/
noncomputable def linearOrderAmalgamInr (c : C) : linearOrderAmalgamCarrier (B := B) g :=
  (range g).glue (fun x => f ((Equiv.ofInjective g g.injective).symm x)) id c

/-- The base elements weakly below a point of the amalgam, read in the factor that contains it. -/
def linearOrderAmalgamPred (q : linearOrderAmalgamCarrier (B := B) g) : Set A :=
  match q with
  | .inl b => {a | f a ≤ b}
  | .inr c => {a | g a ≤ (c : C)}

/-- Comparison of two amalgam points by cuts of the base. Within one factor the original order is
used when the cuts agree; between different factors the first factor precedes the second. -/
def linearOrderAmalgamLE (q r : linearOrderAmalgamCarrier (B := B) g) : Prop :=
  linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
    linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧ toLex q ≤ toLex r

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
    [Language.order.OrderedStructure C] in
/-- The amalgam comparison: strictly nested cuts, or equal cuts compared within the factor. -/
theorem linearOrderAmalgamLE_def (q r : linearOrderAmalgamCarrier (B := B) g) :
    linearOrderAmalgamLE f g q r ↔
      linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
        linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧ toLex q ≤ toLex r :=
  Iff.rfl

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamPred_inl (b : B) :
    linearOrderAmalgamPred f g (.inl b) = {a | f a ≤ b} := by
  rw [linearOrderAmalgamPred]

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamPred_inr (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamPred f g (.inr c) = {a | g a ≤ (c : C)} := by
  rw [linearOrderAmalgamPred]

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamInr_apply_self (a : A) :
    linearOrderAmalgamInr f g (g a) = .inl (f a) := by
  rw [linearOrderAmalgamInr, Set.glue_of_mem _ _ _ (mem_range_self a)]
  exact congrArg Sum.inl (congrArg f (Equiv.ofInjective_symm_apply g.injective a))

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamInr_of_notMem {c : C} (hc : c ∉ range g) :
    linearOrderAmalgamInr f g c = .inr ⟨c, hc⟩ :=
  (range g).glue_of_notMem _ _ hc

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
theorem linearOrderAmalgamInr_injective :
    Function.Injective (linearOrderAmalgamInr f g) :=
  (range g).glue_injective _ _
    (f.injective.comp (Equiv.ofInjective g g.injective).symm.injective) Function.injective_id

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
/-- The first factor and the image of the second factor meet exactly in the image of the base. -/
theorem range_inl_inter_range_linearOrderAmalgamInr :
    range (Sum.inl : B → linearOrderAmalgamCarrier (B := B) g) ∩
        range (linearOrderAmalgamInr f g) =
      range (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier (B := B) g)) := by
  refine ((range g).range_inl_inter_range_glue _ _).trans ?_
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨g a, mem_range_self a⟩, ?_⟩
    exact congrArg Sum.inl (congrArg f (Equiv.ofInjective_symm_apply g.injective a))

/-- The cut of the image of a point of the second factor is its cut in that factor. -/
@[simp]
theorem linearOrderAmalgamPred_linearOrderAmalgamInr (c : C) :
    linearOrderAmalgamPred f g (linearOrderAmalgamInr f g c) = {a | g a ≤ c} := by
  by_cases hc : c ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamPred_inl]
    ext a'
    exact (HomClass.strictMono f).le_iff_le.trans (HomClass.strictMono g).le_iff_le.symm
  · rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamPred_inr]

omit [LinearOrder A] [Language.order.Structure A] [Language.order.OrderedStructure A] in
/-- Comparing monotone cuts is equivalent to the original comparison. -/
private theorem cut_iff {X : Type*} [LinearOrder X] (p : X → Set A) (hp : Monotone p)
    (x y : X) :
    (p x ⊂ p y ∨ p x = p y ∧ x ≤ y) ↔ x ≤ y := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · by_contra hxy
      exact h.2 (hp (le_of_not_ge hxy))
    · exact h
  · intro h
    rcases (hp h).eq_or_ssubset with he | hl
    · exact .inr ⟨he, h⟩
    · exact .inl hl

omit [LinearOrder A] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
/-- The order of the amalgam restricts to the order of the first factor. -/
@[simp]
theorem linearOrderAmalgamLE_inl_inl (b b' : B) :
    linearOrderAmalgamLE f g (.inl b) (.inl b') ↔ b ≤ b' := by
  rw [linearOrderAmalgamLE_def, Sum.Lex.inl_le_inl_iff]
  refine cut_iff (fun b : B => linearOrderAmalgamPred f g (.inl b)) ?_ b b'
  intro x y h a ha
  simp only [linearOrderAmalgamPred_inl, mem_ofPred_eq] at ha ⊢
  exact le_trans ha h

/-- The order of the amalgam restricts to the order of the second factor. -/
@[simp]
theorem linearOrderAmalgamLE_inr_inr (c c' : C) :
    linearOrderAmalgamLE f g (linearOrderAmalgamInr f g c) (linearOrderAmalgamInr f g c') ↔
      c ≤ c' := by
  let p : C → Set A := fun c => {a | g a ≤ c}
  have hmono : Monotone p := fun _ _ h _ ha => le_trans ha h
  have hp := linearOrderAmalgamPred_linearOrderAmalgamInr f g
  rw [linearOrderAmalgamLE_def, hp, hp]
  by_cases hc : c ∈ range g <;> by_cases hc' : c' ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    have h : linearOrderAmalgamLE f g (.inl (f a)) (.inl (f a')) ↔ f a ≤ f a' :=
      linearOrderAmalgamLE_inl_inl f g (f a) (f a')
    rw [← linearOrderAmalgamInr_apply_self f g a,
      ← linearOrderAmalgamInr_apply_self f g a', linearOrderAmalgamLE_def, hp, hp] at h
    exact h.trans ((HomClass.strictMono f).le_iff_le.trans
      (HomClass.strictMono g).le_iff_le.symm)
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_of_notMem f g hc']
    constructor
    · rintro (h | ⟨h, _⟩) <;> by_contra hle
      · exact h.2 (hmono (lt_of_not_ge hle).le)
      · have ha : a ∈ ({z | g z ≤ c'} : Set A) := by
          rw [← h]
          exact le_refl (g a)
        exact hle ha
    · intro h
      rcases (hmono h).eq_or_ssubset with he | hl
      · exact .inr ⟨he, Sum.Lex.inl_le_inr _ _⟩
      · exact .inl hl
  · obtain ⟨a', rfl⟩ := hc'
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_of_notMem f g hc]
    constructor
    · rintro (h | ⟨_, h⟩)
      · by_contra hle
        exact h.2 (hmono (lt_of_not_ge hle).le)
      · exact (Sum.Lex.not_inr_le_inl h).elim
    · intro h
      left
      refine ⟨hmono h, fun hs => ?_⟩
      have ha : a' ∈ p c := hs (le_refl (g a'))
      exact hc ⟨a', le_antisymm ha h⟩
  · rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamInr_of_notMem f g hc',
      Sum.Lex.inr_le_inr_iff]
    change p c ⊂ p c' ∨ p c = p c' ∧ c ≤ c' ↔ c ≤ c'
    exact cut_iff p hmono c c'

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
/-- When two points from different factors outside the base determine the same cut, the point of
the first factor precedes the point of the second. -/
theorem linearOrderAmalgamLE_inl_inr_of_pred_eq {b : B} {c : {c : C // c ∉ range g}}
    (h : linearOrderAmalgamPred f g (.inl b) = linearOrderAmalgamPred f g (.inr c)) :
    linearOrderAmalgamLE f g (.inl b) (.inr c) ∧
      ¬ linearOrderAmalgamLE f g (.inr c) (.inl b) := by
  rw [linearOrderAmalgamLE_def, linearOrderAmalgamLE_def, h]
  exact ⟨.inr ⟨rfl, Sum.Lex.inl_le_inr _ _⟩, fun h => h.elim (lt_irrefl _)
    (fun h' => Sum.Lex.not_inr_le_inl h'.2)⟩

private def cut (q : linearOrderAmalgamCarrier (B := B) g) : LowerSet A where
  carrier := linearOrderAmalgamPred f g q
  lower' := by
    intro a b hab hb
    rcases q with q | q
    · exact le_trans (HomClass.monotone f hab) hb
    · exact le_trans (HomClass.monotone g hab) hb

/-- The linear order on the amalgam of the linear orders `B` and `C` along embeddings of the
linear order `A` into both. The relation is `linearOrderAmalgamLE`. -/
@[instance_reducible]
noncomputable def linearOrderAmalgam :
    LinearOrder (linearOrderAmalgamCarrier (B := B) g) :=
  LinearOrder.lift'
    (fun q : linearOrderAmalgamCarrier (B := B) g => toLex (cut f g q, toLex q))
    (fun q r h => by
      have h' := toLex.injective h
      exact toLex.injective (congrArg Prod.snd h'))

@[simp]
theorem linearOrderAmalgam_le (q r : linearOrderAmalgamCarrier (B := B) g) :
    @LE.le _ (linearOrderAmalgam f g).toLE q r ↔ linearOrderAmalgamLE f g q r := by
  change toLex (cut f g q, toLex q) ≤ toLex (cut f g r, toLex r) ↔ _
  rw [Prod.Lex.toLex_le_toLex, linearOrderAmalgamLE_def]
  exact or_congr Iff.rfl (and_congr_left' ⟨fun h => congrArg (fun t : LowerSet A => (t : Set A)) h,
    fun h => LowerSet.ext h⟩)

/-- The first-order structure on the amalgam given by its linear order. This order differs from
the canonical ordering of a sum, which puts every left summand before every right summand. -/
@[instance_reducible]
noncomputable def linearOrderAmalgamStructure :
    Language.order.Structure (linearOrderAmalgamCarrier (B := B) g) :=
  @orderStructure _ (linearOrderAmalgam f g).toLE

/-- The structure on the amalgam is the order structure of `linearOrderAmalgam`. -/
theorem linearOrderAmalgamStructure_def :
    linearOrderAmalgamStructure f g = @orderStructure _ (linearOrderAmalgam f g).toLE :=
  (rfl)

/-- The embedding of the first factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInl :
    letI := linearOrderAmalgamStructure f g
    B ↪[Language.order] linearOrderAmalgamCarrier (B := B) g := by
  letI : LinearOrder (linearOrderAmalgamCarrier (B := B) g) := linearOrderAmalgam f g
  letI : LE (linearOrderAmalgamCarrier (B := B) g) := (linearOrderAmalgam f g).toLE
  letI := linearOrderAmalgamStructure f g
  exact StrongHomClass.toEmbedding
    (⟨⟨Sum.inl, Sum.inl_injective⟩, fun {x y} =>
      (linearOrderAmalgam_le f g _ _).trans (linearOrderAmalgamLE_inl_inl f g x y)⟩ :
      B ↪o linearOrderAmalgamCarrier (B := B) g)

/-- The embedding of the second factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInr :
    letI := linearOrderAmalgamStructure f g
    C ↪[Language.order] linearOrderAmalgamCarrier (B := B) g := by
  letI : LinearOrder (linearOrderAmalgamCarrier (B := B) g) := linearOrderAmalgam f g
  letI : LE (linearOrderAmalgamCarrier (B := B) g) := (linearOrderAmalgam f g).toLE
  letI := linearOrderAmalgamStructure f g
  exact StrongHomClass.toEmbedding
    (⟨⟨linearOrderAmalgamInr f g, linearOrderAmalgamInr_injective f g⟩, fun {x y} =>
      (linearOrderAmalgam_le f g _ _).trans (linearOrderAmalgamLE_inr_inr f g x y)⟩ :
      C ↪o linearOrderAmalgamCarrier (B := B) g)

@[simp]
theorem linearOrderAmalgamEmbeddingInl_apply (b : B) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInl f g b = .inl b := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInl]
  rfl

@[simp]
theorem linearOrderAmalgamEmbeddingInr_apply (c : C) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInr f g c = linearOrderAmalgamInr f g c := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInr]
  rfl


/-- The two embeddings into the linear order amalgam agree on the base. -/
theorem linearOrderAmalgamEmbedding_comp :
    letI := linearOrderAmalgamStructure f g
    (linearOrderAmalgamEmbeddingInl f g).comp f =
      (linearOrderAmalgamEmbeddingInr f g).comp g := by
  let := linearOrderAmalgamStructure f g
  apply Embedding.ext
  intro a
  simp

/-- The images of the two embeddings into the linear order amalgam meet exactly in the image of
the base. -/
theorem range_linearOrderAmalgam_inter :
    letI := linearOrderAmalgamStructure f g
    range (linearOrderAmalgamEmbeddingInl f g) ∩ range (linearOrderAmalgamEmbeddingInr f g) =
      range ((linearOrderAmalgamEmbeddingInl f g).comp f) := by
  let := linearOrderAmalgamStructure f g
  have h1 : ⇑(linearOrderAmalgamEmbeddingInl f g) =
      (Sum.inl : B → linearOrderAmalgamCarrier (B := B) g) :=
    funext (linearOrderAmalgamEmbeddingInl_apply f g)
  have h2 : ⇑(linearOrderAmalgamEmbeddingInr f g) = linearOrderAmalgamInr f g :=
    funext (linearOrderAmalgamEmbeddingInr_apply f g)
  have h3 : ⇑((linearOrderAmalgamEmbeddingInl f g).comp f) =
      (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier (B := B) g)) :=
    funext fun a => (Embedding.comp_apply _ _ a).trans
      (linearOrderAmalgamEmbeddingInl_apply f g (f a))
  rw [h1, h2, h3]
  exact range_inl_inter_range_linearOrderAmalgamInr f g

end FirstOrder.Language

namespace FirstOrder.Language

open CategoryTheory Set

/-- A generic type with an explicitly given linear order models the theory of linear orders
under the corresponding order structure. -/
private theorem orderStructure_model_of_linearOrder {X : Type w} (lo : LinearOrder X) :
    @Theory.Model _ X (@orderStructure X lo.toLE) Language.order.linearOrderTheory := by
  let := lo
  let := orderStructure X
  infer_instance

/-- **Finite linear orders have strong amalgamation.** Any two embeddings of a finite linear order
into finite linear orders extend to a finite linear order in which the images meet exactly in the
image of the base. -/
theorem strongAmalgamation_finiteLinearOrders :
    StrongAmalgamation {M : Bundled.{w} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.linearOrderTheory} := by
  classical
  rw [strongAmalgamation_iff]
  intro M N P f g hM hN hP
  rw [mem_ofPred_eq] at hM hN hP
  obtain ⟨_, hMs⟩ := hM
  obtain ⟨hNf, hNs⟩ := hN
  obtain ⟨hPf, hPs⟩ := hP
  let := Language.order.linearOrderOfModels M
  let := Language.order.linearOrderOfModels N
  let := Language.order.linearOrderOfModels P
  let := linearOrderAmalgamStructure f g
  refine ⟨@Bundled.of _ (linearOrderAmalgamCarrier (B := N) g)
    (linearOrderAmalgamStructure f g),
    linearOrderAmalgamEmbeddingInl f g, linearOrderAmalgamEmbeddingInr f g,
    ?_, linearOrderAmalgamEmbedding_comp f g, range_linearOrderAmalgam_inter f g⟩
  rw [mem_ofPred_eq]
  have hm := orderStructure_model_of_linearOrder (linearOrderAmalgam f g)
  -- The amalgam structure is the order structure of the amalgam linear order.
  exact ⟨inferInstanceAs (Finite (linearOrderAmalgamCarrier (B := N) g)), hm⟩

end FirstOrder.Language
