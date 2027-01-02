/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.Analysis.ODE.RungeKutta.Order.Bound

/-!
# Butcher's simplifying assumptions imply the tree conditions

The moment of a stage weight against `b i * c i ^ q` accounts for adding `q` leaves at the
root when the nodes are the row sums. Working with moments directly also handles stage
order zero, where the row sums may differ from the nodes.

* `TauCeti.ButcherTableau.SimplifyingC.sum_A_mul_stageWeight_mul_density`
  evaluates the contribution of a branch up to the stage order.
* `TauCeti.ButcherTableau.sum_b_mul_pow_mul_stageWeight_of_simplifying` computes the
  moments of the normalized stage weights.
* `TauCeti.ButcherTableau.treeConditions_of_simplifying` reduces the tree conditions to
  the three families of polynomial identities `B`, `C` and `D`.

* `TauCeti.ButcherTableau.treeConditions_of_simplifyingB_of_simplifyingC` gives order
  `s + r` under `B(s + r)` and `C(s)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd ed., Springer, 1993, Theorem II.7.4, p. 208 (Butcher, 1964).
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed.,
  Springer, 1996, Theorem IV.5.1, p. 71.
-/

public section

open Finset

namespace TauCeti.ButcherTableau

open OrderedTree

variable {s η ζ p : ℕ} {T : ButcherTableau s}

-- Multiplying by the density cancels all denominators from the branches below the root.
private theorem normalized_stageWeight_node {m : ℕ} (ch : Fin m → OrderedTree) (i : Fin s) :
    (node m ch).stageWeight T i * (node m ch).density =
      ((node m ch).order : ℝ) *
        ∏ k, ∑ j, T.A i j * ((ch k).stageWeight T j * (ch k).density) := by
  simp only [stageWeight_node, density_node, Nat.cast_mul, Nat.cast_prod, ← mul_assoc,
    ← sum_mul, prod_mul_distrib]
  ring

/-- Under `C(η)`, summing the stage weights of a branch of order at most `η` against
a row of `A` gives the corresponding node power after normalization by the density. -/
theorem SimplifyingC.sum_A_mul_stageWeight_mul_density (hC : T.SimplifyingC η)
    (τ : OrderedTree) (hτ : τ.order ≤ η) (i : Fin s) :
    ∑ j, T.A i j * (τ.stageWeight T j * τ.density) = T.c i ^ τ.order := by
  induction τ generalizing i with
  | node m ch ih =>
    have hsmall (k : Fin m) := (order_child_lt_order_node m ch k).le.trans hτ
    have hq : ∑ k, (ch k).order < η := by rw [order_node] at hτ; omega
    simp_rw [normalized_stageWeight_node, fun k ↦ ih k (hsmall k), prod_pow_eq_pow_sum,
      mul_left_comm (T.A i _), ← mul_sum]
    rw [simplifyingC_iff.mp hC _ hq i, order_node, add_comm 1]
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]

-- Transpose the stage sum using D. The two moments on the right involve the child alone.
private theorem column_moment (hD : T.SimplifyingD ζ) {q : ℕ} (hq : q < ζ)
    (v : Fin s → ℝ) :
    ∑ i, T.b i * T.c i ^ q * (∑ j, T.A i j * v j) =
      ((∑ j, T.b j * v j) - ∑ j, T.b j * T.c j ^ (q + 1) * v j) / (q + 1) := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul, simplifyingD_iff.mp hD q hq j]
  ring

private theorem branch_moment (hD : T.SimplifyingD ζ) {q : ℕ} (hq : q < ζ)
    (τ : OrderedTree)
    (h₀ : ∑ i, T.b i * (τ.stageWeight T i * τ.density) = 1)
    (h₁ : ∑ i, T.b i * T.c i ^ (q + 1) * (τ.stageWeight T i * τ.density) =
      τ.order / ((τ.order : ℝ) + ↑(q + 1))) :
    ∑ i, T.b i * T.c i ^ q * (∑ j, T.A i j * (τ.stageWeight T j * τ.density)) =
      1 / ((τ.order : ℝ) + ↑(q + 1)) := by
  rw [column_moment hD hq, h₀, h₁]
  push_cast
  field_simp
  ring

private theorem small_branches (hC : T.SimplifyingC η) {m : ℕ} (ch : Fin m → OrderedTree)
    (u : Finset (Fin m)) (hu : ∀ k ∈ u, (ch k).order ≤ η) (i : Fin s) :
    ∏ k ∈ u, ∑ j, T.A i j * ((ch k).stageWeight T j * (ch k).density) =
      T.c i ^ ∑ k ∈ u, (ch k).order := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun k hk ↦ hC.sum_A_mul_stageWeight_mul_density _ (hu k hk) i

-- At most one child can exceed the stage order. Absorb the rest into the moment index.
private theorem forest_moment (hB : T.SimplifyingB p) (hC : T.SimplifyingC η)
    (hD : T.SimplifyingD ζ) (hp : p ≤ η + ζ + 1) (hp' : p ≤ 2 * η + 2)
    {m : ℕ} (ch : Fin m → OrderedTree) (q : ℕ) (hq : (node m ch).order + q ≤ p)
    (ih : ∀ k r, (ch k).order + r ≤ p →
      ∑ i, T.b i * T.c i ^ r * ((ch k).stageWeight T i * (ch k).density) =
        (ch k).order / ((ch k).order + (r : ℝ))) :
    ∑ i, T.b i * T.c i ^ q *
      (∏ k, ∑ j, T.A i j * ((ch k).stageWeight T j * (ch k).density)) =
        1 / (((node m ch).order : ℝ) + q) := by
  rw [order_node] at hq ⊢
  by_cases h : ∀ k ∈ univ, (ch k).order ≤ η
  · simp_rw [small_branches hC ch univ h, mul_assoc, ← pow_add]
    rw [simplifyingB_iff.mp hB _ (by omega)]
    push_cast
    ring
  push Not at h
  obtain ⟨k, hk, hlarge⟩ := h
  let u := univ.erase k
  let r := q + ∑ l ∈ u, (ch l).order
  have he : (ch k).order + (∑ l ∈ u, (ch l).order) = ∑ l, (ch l).order :=
    add_sum_erase _ (fun l ↦ (ch l).order) hk
  have hu (l) (hl : l ∈ u) : (ch l).order ≤ η := by
    have := single_le_sum (f := fun a ↦ (ch a).order) (fun _ _ ↦ Nat.zero_le _) hl
    omega
  have h₀ := ih k 0 (by omega)
  have ho : ((ch k).order : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (ch k).one_le_order
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, div_self ho] at h₀
  have hr : r < ζ := by unfold r; omega
  have h₁ := ih k (r + 1) (by unfold r; omega)
  have he' : 1 + (∑ l, (ch l).order) + q = (ch k).order + (r + 1) := by unfold r; omega
  rw [← Nat.cast_add, he', Nat.cast_add, ← branch_moment hD hr _ h₀ h₁]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_prod_erase _ _ hk, small_branches hC ch u hu, pow_add]
  ring

/-- Assume `B(p)`, `C(η)` and `D(ζ)` with `p ≤ η + ζ + 1` and `p ≤ 2η + 2`.
Whenever `|τ| + q ≤ p`, the sum of the normalized stage weights against `b i * c i ^ q`
equals the integral `∫ x in 0..1, x ^ q * (|τ| * x ^ (|τ| - 1))`, whose value is
`|τ| / (|τ| + q)`. -/
theorem sum_b_mul_pow_mul_stageWeight_of_simplifying (hB : T.SimplifyingB p)
    (hC : T.SimplifyingC η) (hD : T.SimplifyingD ζ) (hp : p ≤ η + ζ + 1)
    (hp' : p ≤ 2 * η + 2) (τ : OrderedTree) (q : ℕ) (hq : τ.order + q ≤ p) :
    ∑ i, T.b i * T.c i ^ q * (τ.stageWeight T i * τ.density) =
      τ.order / ((τ.order : ℝ) + q) := by
  induction τ generalizing q with
  | node m ch ih =>
    simp_rw [normalized_stageWeight_node, mul_left_comm (T.b _ * _), ← mul_sum]
    rw [forest_moment hB hC hD hp hp' ch q hq ih, ← mul_div_assoc, mul_one]

/-- **Butcher's simplifying assumptions theorem for elementary weights.** The assumptions
`B(p)`, `C(η)`, `D(ζ)` imply every tree condition through order `p` provided
`p ≤ η + ζ + 1` and `p ≤ 2η + 2`. This includes `η = 0` without any row-sum hypothesis. -/
theorem treeConditions_of_simplifying (hB : T.SimplifyingB p) (hC : T.SimplifyingC η)
    (hD : T.SimplifyingD ζ) (hp : p ≤ η + ζ + 1) (hp' : p ≤ 2 * η + 2) :
    T.TreeConditions p := by
  refine treeConditions_iff.mpr fun t ht ↦ ?_
  obtain ⟨τ, rfl⟩ := ButcherTree.mk_surjective t
  rw [ButcherTree.order_mk] at ht
  rw [ButcherTree.weight_mk_eq, ButcherTree.density_mk, weight_def]
  have hd : (τ.density : ℝ) ≠ 0 := by exact_mod_cast τ.density_pos.ne'
  have ho : (τ.order : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt τ.one_le_order
  rw [eq_div_iff hd, sum_mul]
  simpa only [pow_zero, mul_one, Nat.cast_zero, add_zero, div_self ho, mul_assoc] using
    sum_b_mul_pow_mul_stageWeight_of_simplifying hB hC hD hp hp' τ 0 (by simpa using ht)

/-- `B(s + r)` and `C(s)` give the tree conditions through order `s + r`. -/
theorem treeConditions_of_simplifyingB_of_simplifyingC {r : ℕ}
    (hB : T.SimplifyingB (s + r)) (hC : T.SimplifyingC s) : T.TreeConditions (s + r) :=
  treeConditions_of_simplifying hB hC (simplifyingD_of_simplifyingB_of_simplifyingC hB hC)
    (by omega) (by have := hB.le_two_mul; omega)

end TauCeti.ButcherTableau
