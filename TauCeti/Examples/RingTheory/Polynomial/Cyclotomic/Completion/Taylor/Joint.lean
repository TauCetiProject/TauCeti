/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Joint

/-!
# The joint Taylor map: reference values

In every order `m`, the joint Taylor map expands `q`, `q ^ 2` and `1 - q` as `z_m (1 - u)`,
`z_m ^ 2 (1 - 2u + u ^ 2)` and `1 - z_m + z_m u`. At order one the universal root is `z_1 = 1`, so
`q` expands as `1 - u`. Its coefficient of `u` is `-1`, whereas the coefficient of `X` in the
additive Taylor expansion `1 + X` of `q` at `z_1` is `1`. The two differ in `A_1(ℤ) = ℤ[q]/(q - 1)`,
so the joint Taylor map does not identify the two conventions. Since `Φ_1 ^ 2 = (1 - q) ^ 2`
divides `P_2`, the coefficient of `u` in the order-one expansion of `P_2` vanishes: modulo `P_2`,
`P_2` is represented by `0`.
-/

public section

open Polynomial TauCeti TauCeti.CycloCompletion

namespace TauCeti.Examples

/-- In every order `m`, `q` expands as `z_m (1 - u)`. -/
example (m : ℕ+) : iota ℤ (fromPoly ℤ {n | 0 < n} X) m =
    PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℤ)) * (1 - PowerSeries.X) :=
  iota_fromPoly_X m

/-- In every order `m`, `q ^ 2` expands as `z_m ^ 2 (1 - 2u + u ^ 2)`. -/
example (m : ℕ+) : iota ℤ (fromPoly ℤ {n | 0 < n} (X ^ 2)) m =
    PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℤ) ^ 2) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) := by
  rw [iota_fromPoly, map_pow, aeval_X, map_pow]
  ring

/-- In every order `m`, `1 - q` expands as `1 - z_m + z_m u`. -/
example (m : ℕ+) : iota ℤ (fromPoly ℤ {n | 0 < n} (1 - X)) m =
    1 - PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℤ)) +
      PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℤ)) * PowerSeries.X := by
  rw [iota_fromPoly, map_sub, map_one, aeval_X]
  ring

/-- At order one, `q` expands as `1 - u`. -/
example : iota ℤ (fromPoly ℤ {n | 0 < n} X) 1 = 1 - PowerSeries.X := by
  -- The order `((1 : ℕ+) : ℕ)` is `1` only after unfolding, so neither `rw` nor `simp` finds
  -- `root_adjoinRoot_cyclotomic_one` here; it is restated at that order.
  have h : AdjoinRoot.root (cyclotomic ((1 : ℕ+) : ℕ) ℤ) = 1 := root_adjoinRoot_cyclotomic_one ℤ
  rw [iota_fromPoly_X, h, map_one, one_mul]

/-- At order one, the coefficient `-1` of `u` in the expansion of `q` is not the coefficient `1`
of `X` in its additive Taylor expansion at `z_1`. -/
example : PowerSeries.coeff 1 (iota ℤ (fromPoly ℤ {n | 0 < n} X) 1) ≠
    PowerSeries.coeff 1 (taylorAt (S := {n | 0 < n}) (1 : ℕ+).pos
      (AdjoinRoot.root (cyclotomic ((1 : ℕ+) : ℕ) ℤ))
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (fromPoly ℤ {n | 0 < n} X)) := by
  have h : AdjoinRoot.root (cyclotomic ((1 : ℕ+) : ℕ) ℤ) = 1 := root_adjoinRoot_cyclotomic_one ℤ
  rw [coeff_iota_fromPoly, taylorAt_fromPoly, h]
  -- `simp only`, as `simp` would also rewrite the order `((1 : ℕ+) : ℕ)` inside the types.
  simp only [Polynomial.map_X, taylor_X, map_one, Polynomial.coeff_coe, coeff_add, coeff_X_one,
    coeff_one, one_ne_zero, ite_false, add_zero, hasseDeriv_one, derivative_X, pow_one, mul_one]
  intro hne
  -- Evaluate at `q = 1`, the isomorphism `A_1(ℤ) ≅ ℤ`.
  have := congr_arg (AdjoinRoot.lift (RingHom.id ℤ) 1 (by simp)) hne
  rw [map_neg, map_one] at this
  omega

/-- The coefficient of `u` in the order-one expansion of `P_2`, of weight `2 ≤ 2`, vanishes, since
`P_2` represents `0` modulo `P_2`. -/
example : PowerSeries.coeff 1 (iota ℤ (fromPoly ℤ {n | 0 < n} (factorialPoly ℤ 2)) 1) = 0 := by
  rw [coeff_iota_of_proj_factorialIndex_eq_mk (N := 2) (g := 0) ?_ (by norm_num), map_zero,
    map_zero, Pi.zero_apply, map_zero]
  rw [PolyFamilyLimit.proj_fromPoly, map_zero, AdjoinRoot.mk_eq_zero]
  exact (associated_factorialIndex 2).dvd

end TauCeti.Examples
