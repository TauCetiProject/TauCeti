/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Euler
import TauCeti.Data.Finsupp.Multiset

/-!
# Leading term of a prolonged quasilinear monomial

When the coefficient and remainder use jets of order at most `r`, the
prolongation of a term linear in an order-`r + 1` jet has just one possible
contribution at the new top order. All terms differentiating the coefficient
are at least one order lower, irrespective of polynomial degree.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

variable {R ι α : Type*} [CommRing R] [Fintype ι]

/-- The leading coefficient survives all prolongations. The bound on the
difference counts derivative indices, allowing coefficients with explicit
coordinate dependence. -/
theorem iteratedTotalDeriv_mul_X_field_sub_mem_stage (I : ι →₀ ℕ)
    {r : ℕ} {p : PolynomialJet R ι α} (hp : p ∈ stage R ι α r)
    (a : α) {J : ι →₀ ℕ} (hJ : J.degree ≤ r + 1) :
    iteratedTotalDeriv I (p * X (Sum.inr (a, J))) - p * X (Sum.inr (a, J + I)) ∈
      stage R ι α (r + I.degree) := by
  induction I using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one i I ih =>
    have hd := totalDeriv_mem_stage i ih
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_X_field,
      sub_add_eq_sub_sub] at hd
    have hx := X_field_mem_stage (R := R) (r + I.degree + 1) a (J + I)
      (by rw [map_add]; omega)
    have hc := stage_mono (show r + 1 ≤ r + I.degree + 1 by omega) (totalDeriv_mem_stage i hp)
    rw [iteratedTotalDeriv_add_single_one, map_add, Finsupp.degree_single, ← add_assoc,
      ← add_assoc]
    simpa only [sub_add_cancel] using add_mem hd (mul_mem hx hc)

end TauCeti.PolynomialJet
