/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Order

import TauCeti.Analysis.Meromorphic.Multiset

/-!
# Pole orders of products of shifted archimedean Gamma factors

Deligne's archimedean Gamma factor of a Hodge structure is a finite product of powers of
`Γ_ℝ(s + a)` and `Γ_ℂ(s + a)` with integral shifts `a`. This file records such a factor as a
list of shifted factors with natural exponents, and computes its meromorphic order at every
integer: it is minus the number of factors, counted with exponents, that have a pole there.

## Main definitions

* `TauCeti.ShiftedGamma`: a real or complex archimedean Gamma factor with an integral shift.
* `TauCeti.ShiftedGamma.eval`: the function `s ↦ Γ_ℝ(s + a)` or `s ↦ Γ_ℂ(s + a)`.
* `TauCeti.ShiftedGamma.poleOrder`: the pole count `1` or `0` of a shifted factor at an integer.
* `TauCeti.hodgeGammaFactor`: the product of the factors of a list, with their exponents.
* `TauCeti.gammaPoleOrder`: the sum of the pole counts of a list, with their exponents.

## Main results

* `TauCeti.ShiftedGamma.meromorphicOrderAt_eval`: a shifted factor has order `-poleOrder` at an
  integer.
* `TauCeti.hodgeGammaFactor_eq_of_perm`, `TauCeti.gammaPoleOrder_eq_of_perm`: the product and
  the pole count do not change under a permutation of the list.
* `TauCeti.meromorphicOrderAt_hodgeGammaFactor`: the product has order `-gammaPoleOrder` at an
  integer.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33,
  part 2 (1979), §5.3.
-/

public section

namespace TauCeti

open Complex

/-- A real or complex archimedean Gamma factor with an integral shift. -/
inductive ShiftedGamma where
  /-- The real factor `s ↦ Γ_ℝ(s + shift)`. -/
  | real (shift : ℤ)
  /-- The complex factor `s ↦ Γ_ℂ(s + shift)`. -/
  | complex (shift : ℤ)

namespace ShiftedGamma

/-- The function `s ↦ Γ_ℝ(s + a)` of `real a`, and `s ↦ Γ_ℂ(s + a)` of `complex a`. -/
noncomputable def eval : ShiftedGamma → ℂ → ℂ
  | real a, s => Gammaℝ (s + a)
  | complex a, s => Gammaℂ (s + a)

/-- The value of `real a` at `s` is `Γ_ℝ(s + a)`. -/
@[simp]
theorem eval_real (a : ℤ) (s : ℂ) : (real a).eval s = Gammaℝ (s + a) := (rfl)

/-- The value of `complex a` at `s` is `Γ_ℂ(s + a)`. -/
@[simp]
theorem eval_complex (a : ℤ) (s : ℂ) : (complex a).eval s = Gammaℂ (s + a) := (rfl)

/-- The real factor `real a` is `Γ_ℝ` after the translation by `a`. -/
theorem eval_real_eq_comp (a : ℤ) : (real a).eval = Gammaℝ ∘ (· + (a : ℂ)) := (rfl)

/-- The complex factor `complex a` is `Γ_ℂ` after the translation by `a`. -/
theorem eval_complex_eq_comp (a : ℤ) : (complex a).eval = Gammaℂ ∘ (· + (a : ℂ)) := (rfl)

/-- The pole count at an integer `m`: `real a` counts `1` when `m + a` is a nonpositive even
integer, `complex a` counts `1` when `m + a ≤ 0`, and both count `0` otherwise. -/
def poleOrder : ShiftedGamma → ℤ → ℕ
  | real a, m => if m + a ≤ 0 ∧ (m + a) % 2 = 0 then 1 else 0
  | complex a, m => if m + a ≤ 0 then 1 else 0

/-- The pole count of `real a` at `m` is `1` when `m + a` is a nonpositive even integer, and
`0` otherwise. -/
@[simp]
theorem poleOrder_real (a m : ℤ) :
    (real a).poleOrder m = if m + a ≤ 0 ∧ (m + a) % 2 = 0 then 1 else 0 := (rfl)

/-- The pole count of `complex a` at `m` is `1` when `m + a ≤ 0`, and `0` otherwise. -/
@[simp]
theorem poleOrder_complex (a m : ℤ) : (complex a).poleOrder m = if m + a ≤ 0 then 1 else 0 :=
  (rfl)

/-- A shifted factor is meromorphic on `ℂ`. -/
theorem meromorphic_eval (g : ShiftedGamma) : Meromorphic g.eval := by
  cases g with
  | real a =>
    rw [eval_real_eq_comp]
    exact fun s ↦ (meromorphic_Gammaℝ _).comp_analyticAt (by fun_prop)
  | complex a =>
    rw [eval_complex_eq_comp]
    exact fun s ↦ (meromorphic_Gammaℂ _).comp_analyticAt (by fun_prop)

/-- At an integer `m`, a shifted factor has meromorphic order minus its pole count. -/
theorem meromorphicOrderAt_eval (g : ShiftedGamma) (m : ℤ) :
    meromorphicOrderAt g.eval (m : ℂ) = (-(g.poleOrder m : ℤ) : WithTop ℤ) := by
  cases g with
  | real a =>
    rw [eval_real_eq_comp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
      ← Int.cast_add, meromorphicOrderAt_Gammaℝ_intCast, poleOrder_real]
    split_ifs <;> simp
  | complex a =>
    rw [eval_complex_eq_comp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
      ← Int.cast_add, meromorphicOrderAt_Gammaℂ_intCast, poleOrder_complex]
    split_ifs <;> simp

end ShiftedGamma

/-- The product of the shifted factors of a list, each raised to its exponent. -/
noncomputable def hodgeGammaFactor (factors : List (ShiftedGamma × ℕ)) (s : ℂ) : ℂ :=
  (factors.map fun f ↦ f.1.eval s ^ f.2).prod

/-- The sum of the pole counts at `m` of the shifted factors of a list, each times its
exponent. -/
def gammaPoleOrder (factors : List (ShiftedGamma × ℕ)) (m : ℤ) : ℕ :=
  (factors.map fun f ↦ f.1.poleOrder m * f.2).sum

/-- The product of a list at `s` is the product of its factors at `s` to their exponents. -/
theorem hodgeGammaFactor_def (factors : List (ShiftedGamma × ℕ)) (s : ℂ) :
    hodgeGammaFactor factors s = (factors.map fun f ↦ f.1.eval s ^ f.2).prod :=
  (rfl)

/-- The pole count of a list at `m` is the sum of the pole counts of its factors times their
exponents. -/
theorem gammaPoleOrder_def (factors : List (ShiftedGamma × ℕ)) (m : ℤ) :
    gammaPoleOrder factors m = (factors.map fun f ↦ f.1.poleOrder m * f.2).sum :=
  (rfl)

/-- The product does not change under a permutation of the list. -/
theorem hodgeGammaFactor_eq_of_perm {l₁ l₂ : List (ShiftedGamma × ℕ)} (h : l₁.Perm l₂) :
    hodgeGammaFactor l₁ = hodgeGammaFactor l₂ := by
  funext s
  rw [hodgeGammaFactor_def, hodgeGammaFactor_def]
  exact (h.map _).prod_eq

/-- The pole count does not change under a permutation of the list. -/
theorem gammaPoleOrder_eq_of_perm {l₁ l₂ : List (ShiftedGamma × ℕ)} (h : l₁.Perm l₂) (m : ℤ) :
    gammaPoleOrder l₁ m = gammaPoleOrder l₂ m := by
  rw [gammaPoleOrder_def, gammaPoleOrder_def]
  exact (h.map _).sum_eq

/-- The product of the empty list is `1`. -/
@[simp]
theorem hodgeGammaFactor_nil : hodgeGammaFactor [] = 1 := (rfl)

/-- The product of `f :: factors` is the first factor to its exponent times the product of
`factors`. -/
@[simp]
theorem hodgeGammaFactor_cons (f : ShiftedGamma × ℕ) (factors : List (ShiftedGamma × ℕ)) :
    hodgeGammaFactor (f :: factors) = f.1.eval ^ f.2 * hodgeGammaFactor factors :=
  (rfl)

/-- The product of a concatenation is the product of the two products. -/
@[simp]
theorem hodgeGammaFactor_append (l₁ l₂ : List (ShiftedGamma × ℕ)) :
    hodgeGammaFactor (l₁ ++ l₂) = hodgeGammaFactor l₁ * hodgeGammaFactor l₂ := by
  induction l₁ with
  | nil => simp
  | cons f l ih => simp [ih, mul_assoc]

/-- The pole count of the empty list is `0`. -/
@[simp]
theorem gammaPoleOrder_nil (m : ℤ) : gammaPoleOrder [] m = 0 := (rfl)

/-- The pole count of `f :: factors` is the pole count of the first factor times its exponent
plus the pole count of `factors`. -/
@[simp]
theorem gammaPoleOrder_cons (f : ShiftedGamma × ℕ) (factors : List (ShiftedGamma × ℕ))
    (m : ℤ) : gammaPoleOrder (f :: factors) m = f.1.poleOrder m * f.2 + gammaPoleOrder factors m :=
  (rfl)

/-- The pole count of a concatenation is the sum of the two pole counts. -/
@[simp]
theorem gammaPoleOrder_append (l₁ l₂ : List (ShiftedGamma × ℕ)) (m : ℤ) :
    gammaPoleOrder (l₁ ++ l₂) m = gammaPoleOrder l₁ m + gammaPoleOrder l₂ m := by
  simp [gammaPoleOrder]

/-- The product of a list of shifted factors is meromorphic on `ℂ`. -/
theorem meromorphic_hodgeGammaFactor (factors : List (ShiftedGamma × ℕ)) :
    Meromorphic (hodgeGammaFactor factors) := by
  have h := Meromorphic.fun_multisetProd (m := (factors : Multiset (ShiftedGamma × ℕ)))
    (f := fun g s ↦ g.1.eval s ^ g.2) fun g _ x ↦ (g.1.meromorphic_eval x).pow g.2
  rw [funext (hodgeGammaFactor_def factors)]
  simpa only [Multiset.map_coe, Multiset.prod_coe] using h

/-- At an integer `m`, the product of a list of shifted factors has meromorphic order minus the
pole count of the list. -/
theorem meromorphicOrderAt_hodgeGammaFactor (factors : List (ShiftedGamma × ℕ)) (m : ℤ) :
    meromorphicOrderAt (hodgeGammaFactor factors) (m : ℂ) =
      (-(gammaPoleOrder factors m : ℤ) : WithTop ℤ) := by
  have hm (g : ShiftedGamma) (x : ℂ) : MeromorphicAt g.eval x := g.meromorphic_eval x
  have hp (g : ShiftedGamma × ℕ) : meromorphicOrderAt (fun s ↦ g.1.eval s ^ g.2) (m : ℂ) =
      ((-(g.1.poleOrder m * g.2 : ℕ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (g.1.eval ^ g.2) _ = _
    rw [meromorphicOrderAt_pow (hm _ _), ShiftedGamma.meromorphicOrderAt_eval]
    norm_cast
    push_cast
    ring
  have h := meromorphicOrderAt_fun_multisetProd (m := (factors : Multiset (ShiftedGamma × ℕ)))
    (f := fun g s ↦ g.1.eval s ^ g.2) (x := (m : ℂ)) fun g _ ↦ (hm g.1 _).pow g.2
  simp only [Multiset.map_coe, Multiset.prod_coe, Multiset.sum_coe, hp] at h
  rw [funext (hodgeGammaFactor_def factors), h, gammaPoleOrder_def]
  clear h
  induction factors with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    norm_cast
    push_cast
    ring

end TauCeti
