/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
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
  classical
  -- the multiplicity of `X` in a nonzero polynomial is the multiplicity of the root `0`, which a
  -- field embedding preserves
  have hmult (p : K[X]) (hp : p ≠ 0) :
      multiplicity (X : L[X]) (p.map f) = multiplicity (X : K[X]) p := by
    have h₁ := rootMultiplicity_eq_multiplicity p 0
    have h₂ := rootMultiplicity_eq_multiplicity (p.map f) 0
    rw [eq_rootMultiplicity_map f.injective 0, map_zero] at h₁
    simp_all [Polynomial.map_eq_zero_iff f.injective]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnum : x.num.map f ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff f.injective] using RatFunc.num_ne_zero hx
  have hden : x.denom.map f ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff f.injective] using x.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀, TauCeti.RatFunc.mapRingHom_algebraMap, TauCeti.RatFunc.mapRingHom_algebraMap,
    coe_mapRingHom, ord_div _ (RatFunc.algebraMap_ne_zero hnum) (RatFunc.algebraMap_ne_zero hden),
    ord_adicOfIrreducible_algebraMap, ord_adicOfIrreducible_algebraMap, ord_adicOfIrreducible,
    hmult _ (RatFunc.num_ne_zero hx), hmult _ x.denom_ne_zero]

end TauCeti.Place
