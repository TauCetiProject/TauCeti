/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.FieldTheory.RatFunc.Map

/-!
# The order at `X = 0` under coefficient maps

A field embedding `f : K →+* L` induces the coefficient map `K(X) → L(X)`, Mathlib's
`RatFunc.mapRingHom` of `Polynomial.mapRingHom f`. It does not change the order of a rational
function at the place `X = 0`: a polynomial has the same multiplicity of the root `0` before and
after applying `f` to its coefficients.

Together with `RatFunc.leadingCoeffAtZero_mapRingHom`, this says that the order and the leading
coefficient of the expansion at `X = 0` are natural in the field of constants, which is what
makes constructions that read only these two invariants, such as specialization at `X = 0`,
commute with field embeddings.

## Main results

* `TauCeti.Place.ord_adicOfIrreducible_X_mapRingHom`: the order at `X = 0` of the image of a
  rational function under a coefficient map is its order at `X = 0`.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.Place

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding `f : K →+* L` applied to the coefficients does not change the order of a
rational function at the place `X = 0`. -/
@[simp]
theorem ord_adicOfIrreducible_X_mapRingHom (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (x : RatFunc K) :
    (adicOfIrreducible (irreducible_X (R := L))).ord
        (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf x) =
      (adicOfIrreducible (irreducible_X (R := K))).ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- both sides are the multiplicity of `X` in the numerator of `x` minus that in its denominator,
  -- and the coefficient map preserves both multiplicities
  have hnum : x.num.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr (x.num_ne_zero hx)
  have hden : x.denom.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr x.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [ord_adicOfIrreducible (f := x), map_div₀, TauCeti.RatFunc.mapRingHom_algebraMap,
    TauCeti.RatFunc.mapRingHom_algebraMap, coe_mapRingHom,
    ord_div _ (RatFunc.algebraMap_ne_zero hnum) (RatFunc.algebraMap_ne_zero hden)]
  simp [ord_adicOfIrreducible_algebraMap, multiplicity_X_map f.injective]

end TauCeti.Place
