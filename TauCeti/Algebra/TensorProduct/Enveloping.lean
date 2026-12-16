/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Spans over the enveloping algebra of a tensor product

For a bimodule over a tensor product, the subbimodule spanned by a set is generated
additively by its left and right translates by pure tensors.
-/

public section

open MulOpposite
open scoped TensorProduct

/-- To prove an additive predicate throughout the span over the enveloping algebra of
`A ⊗[k] B`, it suffices to treat generators multiplied on both sides by pure tensors. -/
@[elab_as_elim]
theorem Submodule.span_induction_tensorProduct_enveloping
    {k A B X : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid X] [Module ((A ⊗[k] B) ⊗[k] (A ⊗[k] B)ᵐᵒᵖ) X]
    {s : Set X} {x : X} {motive : X → Prop}
    (hx : x ∈ Submodule.span ((A ⊗[k] B) ⊗[k] (A ⊗[k] B)ᵐᵒᵖ) s)
    (tmul : ∀ y ∈ s, ∀ (a : A) (b : B) (c : A) (d : B),
      motive (((a ⊗ₜ[k] b) ⊗ₜ[k] op (c ⊗ₜ[k] d)) • y))
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v)) :
    motive x := by
  induction hx using Submodule.closure_induction with
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul_mem r y hy =>
    induction r using TensorProduct.inductionOn with
    | add r t hr ht => rw [add_smul]; exact add _ _ hr ht
    | tmul r t =>
      obtain ⟨t, rfl⟩ := op_surjective t
      induction r using TensorProduct.inductionOn with
      | add r r' hr hr' => rw [TensorProduct.add_tmul, add_smul]; exact add _ _ hr hr'
      | tmul a b =>
        induction t using TensorProduct.inductionOn with
        | add t t' ht ht' => rw [op_add, TensorProduct.tmul_add, add_smul]; exact add _ _ ht ht'
        | tmul c d => exact tmul y hy a b c d
