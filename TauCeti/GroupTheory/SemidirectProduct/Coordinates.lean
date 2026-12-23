/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Conjugates and words in the coordinates of a semidirect product

This file gives the coordinates of two operations in a semidirect product `N ⋊[φ] Q`: the
conjugation by an element of `N`, and, for the trivial action, the evaluation of a word at a tuple.

## Main results

* `SemidirectProduct.conj_inl_mk`: the conjugate of `(n, s)` by `g` in `N`.
* `SemidirectProduct.freeGroupLift_mk`: for the trivial action, words are evaluated in each
  coordinate.
-/

public section

namespace SemidirectProduct

variable {N Q : Type*} [Group N] [Group Q]

/-- Conjugation by an element of `N` does not change the coordinate in `Q`. This is
`TauCeti.inl_mul_inl_mul_inr_mul_inv` in coordinates, for `MulAut.conj`. -/
theorem conj_inl_mk {φ : Q →* MulAut N} (g n : N) (s : Q) :
    MulAut.conj (inl g) (⟨n, s⟩ : N ⋊[φ] Q) = ⟨g * n * φ s g⁻¹, s⟩ := by
  ext <;> simp

/-- For the trivial action, a word is evaluated in each coordinate. -/
theorem freeGroupLift_mk {ι : Type*} (x : ι → N) (s : ι → Q) (w : FreeGroup ι) :
    FreeGroup.lift (fun i ↦ (⟨x i, s i⟩ : N ⋊[(1 : Q →* MulAut N)] Q)) w =
      ⟨FreeGroup.lift x w, FreeGroup.lift s w⟩ := by
  let e : N ⋊[(1 : Q →* MulAut N)] Q ≃* N × Q := mulEquivProd
  exact SemidirectProduct.ext
    (FreeGroup.hom_map_lift ((MonoidHom.fst N Q).comp e.toMonoidHom) _ w)
    (FreeGroup.hom_map_lift ((MonoidHom.snd N Q).comp e.toMonoidHom) _ w)

end SemidirectProduct
