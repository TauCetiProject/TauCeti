/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Integer multiples in pure tensors

For modules `M` and `N` over a commutative semiring `R` whose additive groups are abelian groups,
an integer multiple `c • m`, for the action of `ℤ` on an abelian group by repeated addition
(`zsmul`), passes through the tensor product: `(c • m) ⊗ₜ n = c • (m ⊗ₜ n) = m ⊗ₜ (c • n)`.

When the action of `ℤ` on the factors is the canonical one, these are instances of
`TensorProduct.smul_tmul'` and `TensorProduct.tmul_smul`. Those lemmas act through a `ℤ`-module
structure of the factors compatible with the tensor product, and do not apply when that structure
is not definitionally the canonical one, as for the bundled module structure of an object of
`ModuleCat ℤ`. The statements here use only additivity of the pure tensor in each factor, so they
apply to integer multiples of classes in such objects, for instance in integral local homology
groups.

## Main results

* `TensorProduct.zsmul_tmul`: an integer multiple in the left factor of a pure tensor.
* `TensorProduct.tmul_zsmul`: an integer multiple in the right factor of a pure tensor.
-/

public section

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- An integer multiple in the left factor of a pure tensor is the integer multiple of the pure
tensor. -/
theorem zsmul_tmul (c : ℤ) (m : M) (n : N) : (c • m) ⊗ₜ[R] n = c • (m ⊗ₜ[R] n) :=
  map_zsmul ((mk R M N).flip n) c m

/-- An integer multiple in the right factor of a pure tensor is the integer multiple of the pure
tensor. -/
theorem tmul_zsmul (c : ℤ) (m : M) (n : N) : m ⊗ₜ[R] (c • n) = c • (m ⊗ₜ[R] n) :=
  map_zsmul (mk R M N m) c n

end TensorProduct
