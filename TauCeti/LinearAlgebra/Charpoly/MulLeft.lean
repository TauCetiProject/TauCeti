/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.LinearAlgebra.Charpoly.Pi

/-!
# The characteristic polynomial of composition with an endomorphism

Let `M` be a free module of finite rank `d` and `f` an endomorphism of `M`. Evaluation on a basis
identifies `End M` with `M ^ d`, and carries left multiplication `g ↦ f ∘ g` to `f` acting on each
of the `d` coordinates. Hence the characteristic polynomial of left multiplication by `f` on
`End M` is the `d`-th power of that of `f`.

## Main results

* `LinearMap.charpoly_mulLeft`: `g ↦ f * g` has characteristic polynomial
  `f.charpoly ^ finrank R M`.
-/

public section

open Module

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- Left multiplication by `f` on the endomorphisms of a free module of rank `d` has as
characteristic polynomial the `d`-th power of that of `f`. -/
@[simp]
theorem charpoly_mulLeft (f : End R M) :
    (mulLeft R f).charpoly = f.charpoly ^ finrank R M := by
  nontriviality R
  let b := Free.chooseBasis R M
  let e : End R M ≃ₗ[R] (Free.ChooseBasisIndex R M → M) := (b.constr R).symm
  -- Evaluation on the basis `b` turns left multiplication by `f` into `f` on each coordinate.
  have h : e.conj (mulLeft R f) =
      piMap fun _ : Free.ChooseBasisIndex R M ↦ f := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [e, LinearEquiv.conj_apply, Basis.constr_symm_apply]
  rw [← LinearEquiv.charpoly_conj e, h, charpoly_piMap, Finset.prod_const,
    Finset.card_univ, finrank_eq_card_chooseBasisIndex]

end LinearMap
