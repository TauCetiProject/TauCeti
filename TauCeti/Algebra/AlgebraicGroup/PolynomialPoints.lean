/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import Mathlib.Algebra.Polynomial.Roots

/-!
# Points with values in a polynomial ring

Let `H` be a bialgebra over a domain `k`. A point of `H` with values in `k[X]` is determined by its
values at infinitely many scalars.

## Main results

* `Set.Infinite.eq_of_mapValue_aeval_eq`: extensionality for points over `k[X]`.
-/

public section

open Polynomial WithConv

variable {k H : Type*} [CommRing k] [IsDomain k] [Semiring H] [Bialgebra k H]

/-- Two points over `k[X]` are equal if their values at infinitely many scalars are equal. -/
theorem Set.Infinite.eq_of_mapValue_aeval_eq {S : Set k} (hS : S.Infinite)
    {x y : WithConv (H →ₐ[k] k[X])}
    (h : ∀ a ∈ S, AlgHom.mapValue (aeval a) x = AlgHom.mapValue (aeval a) y) : x = y := by
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun z ↦ eq_of_infinite_eval_eq _ _ (hS.mono fun a ha ↦ ?_)
  have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv (h a ha)) z
  simpa [aeval_def] using h1
