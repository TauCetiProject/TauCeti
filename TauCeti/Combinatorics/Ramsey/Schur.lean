/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Dist
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Ramsey.SmallValues

/-!
# Schur's theorem from Ramsey numbers

Schur's theorem states that any colouring of `{1, …, N}` with finitely many colours contains a
monochromatic solution to `x + y = z` (with `x = y` allowed) as soon as `N + 1` is at least the
multicolour triangle Ramsey number `R(3, …, 3)`.

Given `c : ℕ → κ`, we colour each edge `{i, j}` of the complete graph on `Fin (N + 1)` by
`c (Nat.dist i j)` (`SimpleGraph.EdgeLabeling.mk`). A monochromatic triangle ordered by
`Finset.orderEmbOfFin` as `i < j < l` yields `x = j - i`, `y = l - j`, and `x + y = l - i ≤ N`,
all of the same colour. The Ramsey-property version `TauCeti.exists_add_eq_of_ramseyProp` needs no
finiteness hypothesis on `κ`; for finite `κ`, combining it with
`TauCeti.ramseyProp_iff_ramseyNumber_le` gives `TauCeti.exists_add_eq_of_ramseyNumber_le`.

For one, two and three colours the bound becomes explicit. With one colour `1 + 1 = 2` is always a
solution, and `N = 1` admits none. With two colours, `R(3, 3) = 6` gives a solution for `N ≥ 5`,
and colouring `1, 4` and `2, 3` differently shows that `N = 4` is not enough, so `5` is the least
such `N`. With three colours, `R(3, 3, 3) = 17` gives a solution for `N ≥ 16`, while the colouring
of `1, …, 13` by the three sum-free classes `{1, 4, 10, 13}`, `{2, 3, 11, 12}` and `{5, …, 9}` has
none; the largest `N` admitting a colouring without solutions, the Schur number of three colours, is
`13`, but this file does not prove that `N = 14` already forces a solution.

## Main results

* `TauCeti.exists_add_eq_of_ramseyProp`: Schur's theorem from the triangle Ramsey property on
  `N + 1` vertices, for any colour type `κ`.
* `TauCeti.exists_add_eq_of_ramseyNumber_le`: Schur's theorem with the explicit bound
  `ramseyNumber (fun _ : κ ↦ 3) ≤ N + 1` for finite `κ`.
* `TauCeti.forall_exists_add_eq_iff_of_card_eq_one`,
  `TauCeti.forall_exists_add_eq_iff_of_card_eq_two`: with one colour every colouring of
  `1, …, N` has a monochromatic solution exactly when `N ≥ 2`, and with two colours exactly when
  `N ≥ 5`.
* `TauCeti.exists_add_eq_of_card_le_two`, `TauCeti.exists_not_exists_add_eq_of_two_le_card`:
  with at most two colours `N ≥ 5` forces a solution, and with at least two colours some colouring
  of `1, …, 4` has none.
* `TauCeti.exists_add_eq_of_card_le_three`, `TauCeti.exists_not_exists_add_eq_of_three_le_card`:
  with at most three colours `N ≥ 16` forces a solution, and with at least three colours some
  colouring of `1, …, 13` has none.

## References

* I. Schur (1916), as attributed in Diestel and Radziszowski below.
* R. Diestel, *Graph Theory*, Chapter 9, Exercise 14, p. 320 (existence of a monochromatic solution
  to `x + y = z`).
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, §6.2, item (i), p. 58 (the Ramsey-number bound `R(3, …, 3) ≥ S + 2`).
* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7: the values `R(3, 3) = 6` and `R(3, 3, 3) = 17` used for the
  explicit bounds.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- **Schur's theorem** (Ramsey-property form): for any type of colours `κ`, if every `κ`-colouring
of the edges of the complete graph on `N + 1` vertices has a monochromatic triangle, then every
colouring `c : ℕ → κ` admits positive `x`, `y` with `x + y ≤ N` and `c x = c y = c (x + y)`
(`x = y` is allowed). -/
theorem exists_add_eq_of_ramseyProp {κ : Type*} (c : ℕ → κ) (N : ℕ)
    (hN : RamseyProp (fun _ : κ ↦ 3) (N + 1)) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x := by
  let C : TopEdgeLabeling (Fin (N + 1)) κ :=
    EdgeLabeling.mk (fun i j _ ↦ c (Nat.dist i j)) fun i j _ ↦ by rw [Nat.dist_comm]
  obtain ⟨k, s, hs⟩ := ramseyProp_iff.1 hN C
  let e : Fin 3 ↪o Fin (N + 1) := s.orderEmbOfFin hs.card_eq
  have hcol {p q : Fin 3} (hpq : p < q) : c ((e q : ℕ) - e p) = k := by
    have hadj : (C.labelGraph k).Adj (e p) (e q) :=
      hs.isClique (orderEmbOfFin_mem s hs.card_eq p) (orderEmbOfFin_mem s hs.card_eq q)
        (e.injective.ne hpq.ne)
    rw [TopEdgeLabeling.labelGraph_adj] at hadj
    obtain ⟨_, hk⟩ := hadj
    rw [EdgeLabeling.get_mk, Nat.dist_eq_sub_of_le (e.strictMono hpq).le] at hk
    exact hk
  have h01 : (e 0 : ℕ) < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (e 1 : ℕ) < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hsum : (e 1 - e 0 : ℕ) + (e 2 - e 1) = e 2 - e 0 := by omega
  refine ⟨e 1 - e 0, e 2 - e 1, by omega, by omega, by have := (e 2).isLt; omega, ?_, ?_⟩
  · rw [hcol (by decide : (0 : Fin 3) < 1), hcol (by decide : (1 : Fin 3) < 2)]
  · rw [hsum, hcol (by decide : (0 : Fin 3) < 2), hcol (by decide : (0 : Fin 3) < 1)]

/-- **Schur's theorem** with the Ramsey bound: if `κ` is finite and `R(3, …, 3)`, with demand `3`
for every colour in `κ`, is at most `N + 1`, then every colouring `c : ℕ → κ` admits positive `x`,
`y` with `x + y ≤ N` and `c x = c y = c (x + y)` (`x = y` is allowed). -/
theorem exists_add_eq_of_ramseyNumber_le {κ : Type*} [Finite κ] (c : ℕ → κ) (N : ℕ)
    (hN : ramseyNumber (fun _ : κ ↦ 3) ≤ N + 1) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x :=
  exists_add_eq_of_ramseyProp c N (ramseyProp_iff_ramseyNumber_le.2 hN)

/-! ### One, two and three colours -/

section SmallNumbersOfColours

variable {κ κ' : Type*}

/-- Composing a colouring with an injective map of colours does not change its monochromatic
solutions of `x + y = z`. -/
private theorem exists_add_eq_comp_iff {c : ℕ → κ'} {N : ℕ} {e : κ' → κ}
    (he : Function.Injective e) :
    (∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ e (c x) = e (c y) ∧ e (c (x + y)) = e (c x)) ↔
      ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x := by
  simp only [he.eq_iff]

/-- If some colouring `c : ℕ → Fin k` has no positive `x`, `y` with `x + y ≤ N` and `x`, `y`,
`x + y` of one colour, then for any type `κ` of at least `k` colours, possibly infinite, some
colouring `ℕ → κ` has none either. The hypothesis on `c` is stated over `Finset.Icc 1 N` so that
it can be checked by `decide`. -/
private theorem exists_not_exists_add_eq_of_le_card {k N : ℕ} (hκ : k ≤ ENat.card κ)
    (c : ℕ → Fin k)
    (hc : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ Finset.Icc 1 N, x + y ≤ N → c x = c y → c (x + y) ≠ c x) :
    ∃ c : ℕ → κ, ¬∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x := by
  obtain ⟨e⟩ : Nonempty (Fin k ↪ κ) := by
    rw [← Cardinal.toENat_mk, Cardinal.natCast_le_toENat] at hκ
    simpa [← Cardinal.lift_mk_le'.{0}] using hκ
  refine ⟨e ∘ c, fun h ↦ ?_⟩
  obtain ⟨x, y, hx, hy, hxy, h₁, h₂⟩ := (exists_add_eq_comp_iff e.injective).1 h
  exact hc x (Finset.mem_Icc.2 ⟨hx, by omega⟩) y (Finset.mem_Icc.2 ⟨hy, by omega⟩) hxy h₁ h₂

/-- If `R(3, …, 3)` with `k` colours is at most `N + 1`, then every colouring with at most `k`
colours has positive `x`, `y` with `x + y ≤ N` and `x`, `y`, `x + y` of one colour. -/
private theorem exists_add_eq_of_card_le [Finite κ] {k N : ℕ} (hκ : Nat.card κ ≤ k)
    (hN : ramseyNumber (fun _ : Fin k ↦ 3) ≤ N + 1) (c : ℕ → κ) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x := by
  let e : κ ↪ Fin k := (Finite.equivFin κ).toEmbedding.trans (Fin.castLEEmb hκ)
  exact (exists_add_eq_comp_iff e.injective).1 (exists_add_eq_of_ramseyNumber_le (e ∘ c) N hN)

/-- A colouring of `1, …, 4` in two colours, with classes `{1, 4}` and `{2, 3}`. -/
private def schurColouringTwo (n : ℕ) : Fin 2 :=
  match n with
  | 2 | 3 => 1
  | _ => 0

/-- A colouring of `1, …, 13` in three colours, with the sum-free classes `{1, 4, 10, 13}`,
`{2, 3, 11, 12}` and `{5, 6, 7, 8, 9}`. -/
private def schurColouringThree (n : ℕ) : Fin 3 :=
  match n with
  | 2 | 3 | 11 | 12 => 1
  | 5 | 6 | 7 | 8 | 9 => 2
  | _ => 0

/-- Some colouring with at least two colours has no positive `x`, `y` with `x + y ≤ 4` and `x`,
`y`, `x + y` of one colour. -/
theorem exists_not_exists_add_eq_of_two_le_card (hκ : 2 ≤ ENat.card κ) :
    ∃ c : ℕ → κ, ¬∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 4 ∧ c x = c y ∧ c (x + y) = c x :=
  exists_not_exists_add_eq_of_le_card (k := 2) hκ schurColouringTwo (by decide)

/-- Some colouring with at least three colours has no positive `x`, `y` with `x + y ≤ 13` and `x`,
`y`, `x + y` of one colour. -/
theorem exists_not_exists_add_eq_of_three_le_card (hκ : 3 ≤ ENat.card κ) :
    ∃ c : ℕ → κ, ¬∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 13 ∧ c x = c y ∧ c (x + y) = c x :=
  exists_not_exists_add_eq_of_le_card (k := 3) hκ schurColouringThree (by decide)

/-- **Schur's theorem in one colour**: every colouring with one colour has positive `x`, `y` with
`x + y ≤ N` and `x`, `y`, `x + y` of one colour exactly when `N ≥ 2`. -/
theorem forall_exists_add_eq_iff_of_card_eq_one (hκ : Nat.card κ = 1) {N : ℕ} :
    (∀ c : ℕ → κ, ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x) ↔ 2 ≤ N := by
  obtain ⟨_, ⟨k⟩⟩ := Nat.card_eq_one_iff_unique.1 hκ
  refine ⟨fun h ↦ ?_, fun hN c ↦ ⟨1, 1, one_pos, one_pos, hN, rfl, Subsingleton.elim _ _⟩⟩
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h fun _ ↦ k
  omega

/-- **Schur's theorem in two colours**: since `R(3, 3) = 6`, every colouring with at most two
colours has positive `x`, `y` with `x + y ≤ N` and `x`, `y`, `x + y` of one colour as soon as
`N ≥ 5`. -/
theorem exists_add_eq_of_card_le_two [Finite κ] (hκ : Nat.card κ ≤ 2) (c : ℕ → κ) {N : ℕ}
    (hN : 5 ≤ N) : ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x :=
  exists_add_eq_of_card_le hκ (by
    rw [← Matrix.vecCons_const, ← Matrix.vec_single_eq_const, ramseyNumber_three_three]
    omega) c

/-- **Schur's theorem in two colours**, sharp form: every colouring with two colours has positive
`x`, `y` with `x + y ≤ N` and `x`, `y`, `x + y` of one colour exactly when `N ≥ 5`. -/
theorem forall_exists_add_eq_iff_of_card_eq_two (hκ : Nat.card κ = 2) {N : ℕ} :
    (∀ c : ℕ → κ, ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x) ↔ 5 ≤ N := by
  have : Finite κ := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun h ↦ ?_, fun hN c ↦ exists_add_eq_of_card_le_two hκ.le c hN⟩
  by_contra hN
  obtain ⟨c, hc⟩ := exists_not_exists_add_eq_of_two_le_card (κ := κ) <| by
    simp [ENat.card_eq_coe_natCard, hκ]
  obtain ⟨x, y, hx, hy, hxy, h⟩ := h c
  exact hc ⟨x, y, hx, hy, by omega, h⟩

/-- **Schur's theorem in three colours**: since `R(3, 3, 3) = 17`, every colouring with at most
three colours has positive `x`, `y` with `x + y ≤ N` and `x`, `y`, `x + y` of one colour as soon
as `N ≥ 16`. -/
theorem exists_add_eq_of_card_le_three [Finite κ] (hκ : Nat.card κ ≤ 3) (c : ℕ → κ) {N : ℕ}
    (hN : 16 ≤ N) : ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ c x = c y ∧ c (x + y) = c x :=
  exists_add_eq_of_card_le hκ (by
    rw [← Matrix.vecCons_const, ← Matrix.vecCons_const, ← Matrix.vec_single_eq_const,
      ramseyNumber_three_three_three]
    omega) c

end SmallNumbersOfColours

end TauCeti
