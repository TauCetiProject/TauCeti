/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The fibres of a surjective linear map between finite vector spaces

Let `f : V → U` be a surjective linear map of finite-dimensional vector spaces over a division
ring `K`. Every fibre of `f` is a translate of its kernel, which has dimension
`finrank K V - finrank K U` by rank-nullity, so every fibre has
`#K ^ (finrank K V - finrank K U)` elements (`LinearMap.natCard_fiber_of_surjective`). No
finiteness of `K` is assumed: for infinite `K` both sides use the convention `Nat.card K = 0`.

This is the counting step for solution sets of independent affine linear conditions over a finite
field: `d` independent conditions on a vector of an `n`-dimensional space over `𝔽_q` have
`q ^ (n - d)` common solutions.
-/

public section

open Module

namespace LinearMap

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup U]
  [Module K U] [Module.Finite K V]

/-- **The fibres of a surjective linear map** `f : V → U` over a division ring `K` all have
`#K ^ (finrank K V - finrank K U)` elements: each is a translate of the kernel. -/
theorem natCard_fiber_of_surjective (f : V →ₗ[K] U) (hf : Function.Surjective f) (u : U) :
    Nat.card {x // f x = u} = Nat.card K ^ (finrank K V - finrank K U) := by
  obtain ⟨x₀, rfl⟩ := hf u
  have e : {x // f x = f x₀} ≃ LinearMap.ker f :=
    { toFun x := ⟨x.val - x₀, by simp [x.property]⟩
      invFun y := ⟨y.val + x₀, by simp [LinearMap.mem_ker.mp y.property]⟩
      left_inv x := by simp
      right_inv y := by simp }
  have hrange : finrank K (LinearMap.range f) = finrank K U := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top]
  have hker := f.finrank_range_add_finrank_ker
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  omega

end LinearMap
