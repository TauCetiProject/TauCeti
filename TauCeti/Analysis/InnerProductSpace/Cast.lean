/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transporting inner-product data along equalities

For a family `E : X → Type*` of inner product spaces, an equality `x = y` of base points identifies
the fibres `E x` and `E y`. Transporting vectors along this equality preserves inner products, and
transporting an orthonormal basis commutes with applying it to a basis vector.

## Main results

* `TauCeti.inner_cast`: transport of two vectors along an equality preserves their inner product.
* `TauCeti.cast_orthonormalBasis_apply`: transport of an orthonormal basis along an equality
  commutes with evaluation on a basis vector.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]

/-- Transporting two vectors along an equality of base points preserves their inner product. -/
@[simp]
theorem inner_cast {x y : X} (h : x = y) (u v : E x) :
    inner 𝕜 (h ▸ u : E y) (h ▸ v : E y) = inner 𝕜 u v := by
  cases h
  rfl

/-- Transporting an orthonormal basis along an equality of base points commutes with applying it
to a basis vector. -/
@[simp]
theorem cast_orthonormalBasis_apply {ι : Type*} [Fintype ι] {x y : X} (h : x = y)
    (b : OrthonormalBasis ι 𝕜 (E x)) (i : ι) :
    (h ▸ b : OrthonormalBasis ι 𝕜 (E y)) i = (h ▸ b i : E y) := by
  cases h
  rfl

end TauCeti
