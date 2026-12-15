/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
public import TauCeti.RingTheory.LaurentSeries.Valuation.Rescale

/-!
# Threshold slope factorization over formal Laurent series

Over `k⸨X⸩` endowed with `LaurentSeries.realAddVal k` and the cyclic rescaling action
`TauCeti.LaurentSeries.zpowersRescaleAction q`, formal threshold slope factorization holds at every
singleton Newton face `{d}` in both the right-monic (`P = Q * R`) and left (`P = R * Q`) orders.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §§2.2.2–2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci. Toulouse
  Math. (6) **16** (2007), §§1.3–1.4, Proposition 1.3 and Corollary 1.5.
-/

public noncomputable section

open Multiplicative LaurentSeries
open scoped LaurentSeries

namespace SkewMonoidAlgebra

/-- Existence and uniqueness of the right-monic threshold factorization at `{d}` over `k⸨X⸩` with
respect to `LaurentSeries.realAddVal k` and `TauCeti.LaurentSeries.zpowersRescaleAction q`. -/
theorem existsUnique_mul_of_newtonFace_eq_singleton_laurentSeries {k : Type*} [Field k]
    (q : kˣ) (P : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace (realAddVal k) γ = {d}) :
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    ∃! p : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) × SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, i < 0 → p.1.coeff (ofAdd i) = 0) ∧
      p.1.newtonFace (realAddVal k) γ = {0} ∧
      (∀ i : ℤ, d < i → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff (ofAdd d) = 1 ∧
      p.2.newtonFace (realAddVal k) γ = {d} := by
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  exact existsUnique_mul_of_newtonFace_eq_singleton (isSeqComplete_realAddVal k)
    (realAddVal_zpowersRescaleAction_smul q) P γ d hface

/-- Existence and uniqueness of the left threshold factorization at `{d}` over `k⸨X⸩` with
respect to `LaurentSeries.realAddVal k` and `TauCeti.LaurentSeries.zpowersRescaleAction q`. -/
theorem existsUnique_left_mul_of_newtonFace_eq_singleton_laurentSeries {k : Type*} [Field k]
    (q : kˣ) (P : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace (realAddVal k) γ = {d}) :
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    ∃! p : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) × SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ∧
      p.1.newtonFace (realAddVal k) γ = {d} ∧
      (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff 1 = 1 ∧
      p.2.newtonFace (realAddVal k) γ = {0} := by
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  exact existsUnique_left_mul_of_newtonFace_eq_singleton (isSeqComplete_realAddVal k)
    (realAddVal_zpowersRescaleAction_smul q) P γ d hface

end SkewMonoidAlgebra
