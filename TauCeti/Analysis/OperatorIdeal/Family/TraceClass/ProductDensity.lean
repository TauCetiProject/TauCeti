/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Finsupp
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.LinearAlgebra.Finsupp.ProductDensity
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Diagonal

/-!
# The product density of summable weights on `ℓ²`

For absolutely summable weights `p ∈ ℓ¹(ι, 𝕜)` on an alphabet `ι`, `𝕜 = ℝ` or `ℂ`, the product
density `D^(⊗ n)` multiplies the coefficient of a word `w : Fin n → ι` by `∏ i, p (w i)`. This
file studies it as a bounded operator on `ℓ²(Fin n → ι, 𝕜)`: it extends the algebraic product
density `TauCeti.productDensity p` on finitely supported vectors, and it is trace class.

## Main definitions

* `TauCeti.l2ProductDensity`: the product density as a bounded operator on `ℓ²`.

## Main results

* `TauCeti.l2ProductDensity_toLp`: the product density on `ℓ²` extends the algebraic one.
* `TauCeti.l2ProductDensity_mem_traceClass`: the product density is trace class.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the product density of the atomic models.
-/

public section

open Finsupp TauCeti.OperatorIdealFamily
open scoped lp ENNReal

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {n : ℕ}

namespace TauCeti

/-- The product density `D^(⊗ n)` of summable weights `p`, as a bounded operator on
`ℓ²(Fin n → ι, 𝕜)`: it multiplies the coefficient of a word `w` by `∏ i, p (w i)`. -/
noncomputable def l2ProductDensity (n : ℕ) (p : ℓ^1(ι, 𝕜)) :
    ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜) :=
  lp.diagonalCLM ⟨fun w ↦ ∏ i, p (w i),
    (memℓp_gen (p := 1) (by
      simpa using summable_norm_prod_of_summable_norm (ι := Fin n)
        fun _ ↦ (lp.memℓp p).summable_of_one.norm)).of_exponent_ge le_top⟩

/-- The product density multiplies the coefficient of a word by the weights of its letters. -/
@[simp]
theorem l2ProductDensity_apply (p : ℓ^1(ι, 𝕜)) (v : ℓ²(Fin n → ι, 𝕜)) (w : Fin n → ι) :
    l2ProductDensity n p v w = (∏ i, p (w i)) * v w := by
  simp [l2ProductDensity]

/-- The product density on `ℓ²` extends the one on finitely supported vectors. -/
@[simp]
theorem l2ProductDensity_toLp (p : ℓ^1(ι, 𝕜)) (f : (Fin n → ι) →₀ 𝕜) :
    l2ProductDensity n p (toLp 2 f) = toLp 2 (productDensity p f) := by
  ext w
  simp

/-- The product density of summable weights is trace class. -/
theorem l2ProductDensity_mem_traceClass (p : ℓ^1(ι, 𝕜)) :
    l2ProductDensity n p ∈ ((traceClass 𝕜).operatorGauge
      ℓ²(Fin n → ι, 𝕜) ℓ²(Fin n → ι, 𝕜)).finiteSubmodule :=
  (lp.diagonalCLM_mem_traceClass_iff _).2 <|
    summable_norm_prod_of_summable_norm fun _ ↦ (lp.memℓp p).summable_of_one.norm

end TauCeti
