/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Adjoin

/-!
# The coordinate ring of an integral model in the generic fibre

Let `A` be a bialgebra over a commutative semiring `O`, let `K` be a commutative `O`-algebra, and
let `e : K ⊗[O] A ≃ H` be an isomorphism of bialgebras over `K`. So `𝒢 = Spec A` is a model over `O`
of `G = Spec H`. This file describes the bialgebra structure of `H` on the image `e (1 ⊗ a)` of the
coordinate ring `A` of the model. In particular, a multiplicative matrix over `A` which defines a
closed embedding of `𝒢` in a general linear group gives such a matrix for `G`.

## Main results

* `TauCeti.IntegralModel.counit_apply_one_tmul`, `TauCeti.IntegralModel.comul_apply_one_tmul`: the
  counit and the comultiplication of `H` on the image of `A`.
* `TauCeti.IntegralModel.adjoin_range_apply_one_tmul_union_antipode_eq_top`: if a family and its
  antipodes generate `A`, then the image of the family and its antipodes generate `H`.
-/

public section

open scoped TensorProduct

namespace TauCeti.IntegralModel

variable {O K A H : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [Semiring H]

section Bialgebra

variable [_root_.Bialgebra O A] [_root_.Bialgebra K H] (e : K ⊗[O] A ≃ₐc[K] H)

/-- The counit of the generic fibre takes the image of `a` in the coordinate ring of the model to
the image of the counit of `a`. -/
theorem counit_apply_one_tmul (a : A) :
    Coalgebra.counit (R := K) (e (1 ⊗ₜ[O] a)) = algebraMap O K (Coalgebra.counit a) := by
  rw [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

/-- The comultiplication of the generic fibre on the image of the coordinate ring of the model: if
`Δ a = ∑ₖ xₖ ⊗ yₖ`, then the same formula holds for the images in the generic fibre. -/
theorem comul_apply_one_tmul {κ : Type*} {s : Finset κ} {a : A} {x y : κ → A}
    (h : Coalgebra.comul (R := O) a = ∑ k ∈ s, x k ⊗ₜ[O] y k) :
    Coalgebra.comul (R := K) (e (1 ⊗ₜ[O] a)) =
      ∑ k ∈ s, e (1 ⊗ₜ[O] x k) ⊗ₜ[K] e (1 ⊗ₜ[O] y k) := by
  rw [← CoalgHomClass.map_comp_comul_apply, TensorProduct.comul_tmul, h]
  simp [TensorProduct.tmul_sum]

end Bialgebra

/-- If a family in the coordinate ring of the model and the antipodes of its members generate the
coordinate ring, then the image of the family and its antipodes generate the generic fibre. -/
theorem adjoin_range_apply_one_tmul_union_antipode_eq_top [_root_.HopfAlgebra O A]
    [_root_.HopfAlgebra K H] (e : K ⊗[O] A ≃ₐc[K] H) {ι : Type*} {y : ι → A}
    (hy : Algebra.adjoin O
      (Set.range y ∪ Set.range fun i ↦ HopfAlgebra.antipode O (y i)) = ⊤) :
    Algebra.adjoin K (Set.range (fun i ↦ e (1 ⊗ₜ[O] y i)) ∪
      Set.range fun i ↦ HopfAlgebra.antipode K (e (1 ⊗ₜ[O] y i))) = ⊤ := by
  refine BialgHomClass.adjoin_range_union_antipode_eq_top (φ := e) (y := fun i ↦ 1 ⊗ₜ[O] y i)
    e.surjective ?_
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hy
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp] at h
  -- The antipode of the scalar extension `K ⊗[O] A` is `1 ⊗ S`.
  simpa [Function.comp_def] using h

end TauCeti.IntegralModel
