/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Fraisse.StrongAmalgamation
public import TauCeti.ModelTheory.Order
public import TauCeti.Order.Amalgam

/-!
# Strong amalgamation of linear orders

Linear orders have strong amalgamation. The amalgam of two linear orders over a common base is the
order-theoretic amalgam `TauCeti.linearOrderAmalgam`, viewed as a structure in the language of
orders. The amalgam of finite linear orders is finite.

## Main definitions

* `FirstOrder.Language.linearOrderAmalgamStructure`: the first-order structure of the amalgam.
* `FirstOrder.Language.linearOrderAmalgamEmbeddingInl` and
  `FirstOrder.Language.linearOrderAmalgamEmbeddingInr`: the embeddings of the two factors.

## Main results

* `FirstOrder.Language.strongAmalgamation_finiteLinearOrders`: finite linear orders have strong
  amalgamation.
-/

public section

universe w

open CategoryTheory Set TauCeti

namespace FirstOrder.Language

variable {A B C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C]

section

variable (f : A ↪o B) (g : A ↪o C)

/-- The first-order structure on the amalgam given by its linear order. This order differs from
Mathlib's disjoint-sum order on `B ⊕ {c : C // c ∉ range g}`, in which left and right elements are
incomparable, and from the lexicographic order on `B ⊕ₗ {c : C // c ∉ range g}`. -/
@[instance_reducible]
noncomputable def linearOrderAmalgamStructure :
    Language.order.Structure (linearOrderAmalgamCarrier f g) :=
  @orderStructure _ (linearOrderAmalgam f g).toLE

/-- The structure on the amalgam is the order structure of `linearOrderAmalgam`. -/
theorem linearOrderAmalgamStructure_def :
    linearOrderAmalgamStructure f g = @orderStructure _ (linearOrderAmalgam f g).toLE :=
  (rfl)

variable [Language.order.Structure B] [Language.order.Structure C]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C]

/-- The embedding of the first factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInl :
    letI := linearOrderAmalgamStructure f g
    B ↪[Language.order] linearOrderAmalgamCarrier f g := by
  letI : LinearOrder (linearOrderAmalgamCarrier f g) := linearOrderAmalgam f g
  letI : LE (linearOrderAmalgamCarrier f g) := (linearOrderAmalgam f g).toLE
  letI := linearOrderAmalgamStructure f g
  exact StrongHomClass.toEmbedding
    (⟨⟨Sum.inl, Sum.inl_injective⟩, fun {x y} =>
      (linearOrderAmalgam_le f g _ _).trans (linearOrderAmalgamLE_inl_inl f g x y)⟩ :
      B ↪o linearOrderAmalgamCarrier f g)

/-- The embedding of the second factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInr :
    letI := linearOrderAmalgamStructure f g
    C ↪[Language.order] linearOrderAmalgamCarrier f g := by
  letI : LinearOrder (linearOrderAmalgamCarrier f g) := linearOrderAmalgam f g
  letI : LE (linearOrderAmalgamCarrier f g) := (linearOrderAmalgam f g).toLE
  letI := linearOrderAmalgamStructure f g
  exact StrongHomClass.toEmbedding
    (⟨⟨linearOrderAmalgamGlue f g, linearOrderAmalgamGlue_injective f g⟩, fun {x y} =>
      (linearOrderAmalgam_le f g _ _).trans (linearOrderAmalgamLE_glue_glue f g x y)⟩ :
      C ↪o linearOrderAmalgamCarrier f g)

omit [Language.order.Structure C] [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamEmbeddingInl_apply (b : B) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInl f g b = .inl b := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInl]
  simp [StrongHomClass.toEmbedding_toFun, RelEmbedding.coe_mk]

omit [Language.order.Structure B] [Language.order.OrderedStructure B] in
@[simp]
theorem linearOrderAmalgamEmbeddingInr_apply (c : C) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInr f g c = linearOrderAmalgamGlue f g c := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInr]
  simp [StrongHomClass.toEmbedding_toFun, RelEmbedding.coe_mk]


end

section

variable [Language.order.Structure A] [Language.order.Structure B] [Language.order.Structure C]
  [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C]

/-- The two embeddings into the linear order amalgam agree on the base. -/
theorem linearOrderAmalgamEmbeddingInl_comp_eq_linearOrderAmalgamEmbeddingInr_comp
    (f : A ↪[Language.order] B) (g : A ↪[Language.order] C) :
    let fo := OrderEmbedding.ofStrictMono f (HomClass.strictMono f)
    let go := OrderEmbedding.ofStrictMono g (HomClass.strictMono g)
    letI := linearOrderAmalgamStructure fo go
    (linearOrderAmalgamEmbeddingInl fo go).comp f =
      (linearOrderAmalgamEmbeddingInr fo go).comp g := by
  intro fo go
  let := linearOrderAmalgamStructure fo go
  apply Embedding.ext
  intro a
  simp only [Embedding.comp_apply, linearOrderAmalgamEmbeddingInl_apply,
    linearOrderAmalgamEmbeddingInr_apply]
  simpa only [fo, go, OrderEmbedding.coe_ofStrictMono] using
    (linearOrderAmalgamGlue_apply_self fo go a).symm

/-- The images of the two embeddings into the linear order amalgam meet exactly in the image of
the base. -/
theorem range_linearOrderAmalgamEmbeddingInl_inter_range_linearOrderAmalgamEmbeddingInr
    (f : A ↪[Language.order] B) (g : A ↪[Language.order] C) :
    let fo := OrderEmbedding.ofStrictMono f (HomClass.strictMono f)
    let go := OrderEmbedding.ofStrictMono g (HomClass.strictMono g)
    letI := linearOrderAmalgamStructure fo go
    range (linearOrderAmalgamEmbeddingInl fo go) ∩ range (linearOrderAmalgamEmbeddingInr fo go) =
      range ((linearOrderAmalgamEmbeddingInl fo go).comp f) := by
  intro fo go
  let := linearOrderAmalgamStructure fo go
  have h1 : ⇑(linearOrderAmalgamEmbeddingInl fo go) =
      (Sum.inl : B → linearOrderAmalgamCarrier fo go) :=
    funext (linearOrderAmalgamEmbeddingInl_apply fo go)
  have h2 : ⇑(linearOrderAmalgamEmbeddingInr fo go) = linearOrderAmalgamGlue fo go :=
    funext (linearOrderAmalgamEmbeddingInr_apply fo go)
  have h3 : ⇑((linearOrderAmalgamEmbeddingInl fo go).comp f) =
      (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier fo go)) :=
    funext fun a => (Embedding.comp_apply _ _ a).trans
      (linearOrderAmalgamEmbeddingInl_apply fo go (f a))
  rw [h1, h2, h3]
  exact range_inl_inter_range_linearOrderAmalgamGlue fo go

end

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
  let fo := OrderEmbedding.ofStrictMono f (HomClass.strictMono f)
  let go := OrderEmbedding.ofStrictMono g (HomClass.strictMono g)
  let := linearOrderAmalgamStructure fo go
  refine ⟨@Bundled.of _ (linearOrderAmalgamCarrier fo go)
    (linearOrderAmalgamStructure fo go),
    linearOrderAmalgamEmbeddingInl fo go, linearOrderAmalgamEmbeddingInr fo go,
    ?_,
    linearOrderAmalgamEmbeddingInl_comp_eq_linearOrderAmalgamEmbeddingInr_comp f g,
    range_linearOrderAmalgamEmbeddingInl_inter_range_linearOrderAmalgamEmbeddingInr f g⟩
  rw [mem_ofPred_eq]
  have hm := orderStructure_model_of_linearOrder (linearOrderAmalgam fo go)
  -- The amalgam structure is the order structure of the amalgam linear order.
  exact ⟨inferInstanceAs (Finite (linearOrderAmalgamCarrier fo go)), hm⟩

end FirstOrder.Language
