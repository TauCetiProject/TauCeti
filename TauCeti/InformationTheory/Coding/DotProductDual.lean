/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear forms on a linear code given by dot products

Let `C` be a linear code in `ι → R`. Every word `w` of the ambient space gives a linear form
`c ↦ w ⬝ᵥ c` on `C`. This file studies the resulting linear map
`Submodule.dotProductDual C : (ι → R) →ₗ[R] Module.Dual R C`.

Its kernel is the Euclidean dual of `C`, and over a field it is surjective. So the dual space of
`C` is the quotient of the ambient space by the Euclidean dual of `C`, through Mathlib's
`LinearMap.quotKerEquivOfSurjective`. For a self-dual code `C` this quotient is the *cocode*
`(ι → K) ⧸ C`: the linear forms on `C` are the classes of words modulo `C`, a word acting by its
dot product.

## Main definitions

* `Submodule.dotProductDual`: the linear map sending a word `w` to the linear form
  `c ↦ w ⬝ᵥ c` on the code.

## Main results

* `Submodule.ker_dotProductDual`: the kernel of `C.dotProductDual` is the Euclidean dual of `C`.
* `Submodule.dotProductDual_surjective`: over a field, every linear form on a code is the dot
  product with a word.
-/

public section

namespace Submodule

open Matrix Module

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The linear map sending a word `w` to the linear form `c ↦ w ⬝ᵥ c` on a linear code `C`: the
restriction to `C` of the dot product with `w`. -/
def dotProductDual (C : Submodule R (ι → R)) : (ι → R) →ₗ[R] Dual R C :=
  C.dualRestrict ∘ₗ dotProductBilin R R

/-- The linear form of a word on a code is the dot product with that word. -/
@[simp]
theorem dotProductDual_apply (C : Submodule R (ι → R)) (w : ι → R) (c : C) :
    C.dotProductDual w c = w ⬝ᵥ (c : ι → R) :=
  (rfl)

/-- **The words acting trivially on a code form its Euclidean dual**: the kernel of the map
sending a word to its dot-product linear form on `C` is the Euclidean dual of `C`. -/
theorem ker_dotProductDual (C : Submodule R (ι → R)) :
    LinearMap.ker C.dotProductDual = euclideanDual C := by
  ext w
  rw [mem_euclideanDual']
  simp [LinearMap.ext_iff]

/-- **Every linear form on a linear code over a field is a dot product**: the map sending a word
to its dot-product linear form on the code is surjective. -/
theorem dotProductDual_surjective {K : Type*} [Field K] (C : Submodule K (ι → K)) :
    Function.Surjective C.dotProductDual :=
  (Subspace.dualRestrict_surjective (W := C)).comp
    (TauCeti.dotProductBilin_isPerfPair K ι).bijective_left.surjective

end Submodule
