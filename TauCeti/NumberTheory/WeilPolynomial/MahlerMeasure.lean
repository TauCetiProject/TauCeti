/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import TauCeti.NumberTheory.WeilPolynomial.Basic

/-!
# The Mahler measure of a Weil polynomial

All complex roots of a Weil `q`-polynomial have modulus `√q`, so its Mahler measure is
`max 1 (√q) ^ n`, where `n` is its degree (`TauCeti.IsWeilPolynomial.mahlerMeasure_map`).
-/

public section

namespace TauCeti

open Polynomial

/-- The Mahler measure of a Weil `q`-polynomial of degree `n` is `max 1 (√q) ^ n`. -/
theorem IsWeilPolynomial.mahlerMeasure_map {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure = max 1 (Real.sqrt q) ^ P.natDegree := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hP.monic.map _).leadingCoeff,
    ← Function.comp_def (max 1) (‖·‖), ← Multiset.map_map, hP.map_norm_roots_map]
  simp

end TauCeti
