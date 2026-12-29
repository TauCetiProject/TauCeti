/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The order conditions through order four

A Runge–Kutta method of order `p ≤ 4` is characterised by at most eight polynomial equations in
its Butcher tableau `(A, b, c)`, one for each rooted tree with at most `p` vertices:

* order one: `∑ b i = 1`;
* order two: `∑ b i c i = 1/2`;
* order three: `∑ b i (c i)² = 1/3` and `∑ b i (A c) i = 1/6`;
* order four: `∑ b i (c i)³ = 1/4`, `∑ b i c i (A c) i = 1/8`, `∑ b i (A c²) i = 1/12` and
  `∑ b i (A A c) i = 1/24`.

`TauCeti.ButcherTableau.OrderConditions p` is the conjunction of the equations of order at most
`p`. The equations are written with the nodes `c`, so they describe the order only under the
row-sum condition `c = A 𝟙`; there they are the conditions `Φ(t) = 1 / γ(t)` on the trees with at
most four vertices. No equation of order five or more is included, so for `p ≥ 4` the predicate
does not depend on `p`.

## Main declarations

* `TauCeti.ButcherTableau.OrderConditions`: the order conditions through `min p 4`.

## Main results

* `TauCeti.ButcherTableau.orderConditions_zero`, `TauCeti.ButcherTableau.OrderConditions.mono`:
  the conditions are void for `p = 0` and antitone in `p`.
* `TauCeti.ButcherTableau.orderConditions_one_iff`,
  `TauCeti.ButcherTableau.orderConditions_two_iff`,
  `TauCeti.ButcherTableau.orderConditions_three_iff`,
  `TauCeti.ButcherTableau.orderConditions_four_iff`: the equations for each `p ≤ 4`.
* `TauCeti.ButcherTableau.orderConditions_iff_of_four_le`: for `p ≥ 4` the conditions through `p`
  are the conditions through `4`.
* `TauCeti.ButcherTableau.TreeConditions.orderConditions`: under `c = A 𝟙` the tree conditions
  through `p` imply the order conditions.
* `TauCeti.ButcherTableau.OrderConditions.dotProduct_pow_mulVec_one`: under `c = A 𝟙`,
  `bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`, `k < 4`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Sections II.1 and II.2.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Section 31.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **order conditions** through order `p`, for `p ≤ 4`: the equations of order at most `p`
among `∑ b i = 1`; `∑ b i c i = 1/2`; `∑ b i (c i)² = 1/3`, `∑ b i (A c) i = 1/6`;
`∑ b i (c i)³ = 1/4`, `∑ b i c i (A c) i = 1/8`, `∑ b i (A c²) i = 1/12`,
`∑ b i (A A c) i = 1/24`. For `p > 4` these are the conditions of order four only. -/
def OrderConditions (p : ℕ) : Prop :=
  (1 ≤ p → ∑ i, T.b i = 1) ∧
  (2 ≤ p → ∑ i, T.b i * T.c i = 1 / 2) ∧
  (3 ≤ p → ∑ i, T.b i * T.c i ^ 2 = 1 / 3 ∧ ∑ i, T.b i * (T.A *ᵥ T.c) i = 1 / 6) ∧
  (4 ≤ p → ∑ i, T.b i * T.c i ^ 3 = 1 / 4 ∧ ∑ i, T.b i * T.c i * (T.A *ᵥ T.c) i = 1 / 8 ∧
    ∑ i, T.b i * (T.A *ᵥ fun j ↦ T.c j ^ 2) i = 1 / 12 ∧
    ∑ i, T.b i * (T.A *ᵥ (T.A *ᵥ T.c)) i = 1 / 24)

variable {T} {p : ℕ}

/-- Unfolds `TauCeti.ButcherTableau.OrderConditions`. -/
theorem orderConditions_iff :
    T.OrderConditions p ↔
      (1 ≤ p → ∑ i, T.b i = 1) ∧
      (2 ≤ p → ∑ i, T.b i * T.c i = 1 / 2) ∧
      (3 ≤ p → ∑ i, T.b i * T.c i ^ 2 = 1 / 3 ∧ ∑ i, T.b i * (T.A *ᵥ T.c) i = 1 / 6) ∧
      (4 ≤ p → ∑ i, T.b i * T.c i ^ 3 = 1 / 4 ∧ ∑ i, T.b i * T.c i * (T.A *ᵥ T.c) i = 1 / 8 ∧
        ∑ i, T.b i * (T.A *ᵥ fun j ↦ T.c j ^ 2) i = 1 / 12 ∧
        ∑ i, T.b i * (T.A *ᵥ (T.A *ᵥ T.c)) i = 1 / 24) :=
  Iff.rfl

variable (T) in
/-- The order conditions through order zero hold for every tableau. -/
@[simp]
theorem orderConditions_zero : T.OrderConditions 0 := by
  simp [orderConditions_iff]

/-- The order conditions are antitone in `p`. -/
theorem OrderConditions.mono {q : ℕ} (hT : T.OrderConditions p) (hqp : q ≤ p) :
    T.OrderConditions q :=
  ⟨fun h ↦ hT.1 (h.trans hqp), fun h ↦ hT.2.1 (h.trans hqp), fun h ↦ hT.2.2.1 (h.trans hqp),
    fun h ↦ hT.2.2.2 (h.trans hqp)⟩

/-- The order condition of order one is `∑ i, b i = 1`. -/
theorem orderConditions_one_iff : T.OrderConditions 1 ↔ ∑ i, T.b i = 1 := by
  simp [orderConditions_iff]

/-- The order conditions through order two are `∑ i, b i = 1` and `∑ i, b i * c i = 1 / 2`. -/
theorem orderConditions_two_iff :
    T.OrderConditions 2 ↔ ∑ i, T.b i = 1 ∧ ∑ i, T.b i * T.c i = 1 / 2 := by
  simp [orderConditions_iff]

/-- The four order conditions through order three. -/
theorem orderConditions_three_iff :
    T.OrderConditions 3 ↔ ∑ i, T.b i = 1 ∧ ∑ i, T.b i * T.c i = 1 / 2 ∧
      ∑ i, T.b i * T.c i ^ 2 = 1 / 3 ∧ ∑ i, T.b i * (T.A *ᵥ T.c) i = 1 / 6 := by
  simp [orderConditions_iff]

/-- The eight order conditions through order four. -/
theorem orderConditions_four_iff :
    T.OrderConditions 4 ↔ ∑ i, T.b i = 1 ∧ ∑ i, T.b i * T.c i = 1 / 2 ∧
      (∑ i, T.b i * T.c i ^ 2 = 1 / 3 ∧ ∑ i, T.b i * (T.A *ᵥ T.c) i = 1 / 6) ∧
      ∑ i, T.b i * T.c i ^ 3 = 1 / 4 ∧ ∑ i, T.b i * T.c i * (T.A *ᵥ T.c) i = 1 / 8 ∧
      ∑ i, T.b i * (T.A *ᵥ fun j ↦ T.c j ^ 2) i = 1 / 12 ∧
      ∑ i, T.b i * (T.A *ᵥ (T.A *ᵥ T.c)) i = 1 / 24 := by
  simp [orderConditions_iff]

/-- For `p ≥ 4` the order conditions through `p` are the order conditions through `4`: no equation
of order five or more is included. -/
theorem orderConditions_iff_of_four_le (hp : 4 ≤ p) :
    T.OrderConditions p ↔ T.OrderConditions 4 := by
  refine ⟨fun h ↦ h.mono hp, fun h ↦ ⟨fun _ ↦ h.1 (by omega), fun _ ↦ h.2.1 (by omega),
    fun _ ↦ h.2.2.1 (by omega), fun _ ↦ h.2.2.2 (by omega)⟩⟩

/-- The order conditions through `p ≤ 4` contain the quadrature conditions `B(p)`. -/
theorem OrderConditions.simplifyingB (hT : T.OrderConditions p) (hp : p ≤ 4) :
    T.SimplifyingB p := by
  refine simplifyingB_iff.2 fun q hq ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hT
  have hq4 : q < 4 := by omega
  interval_cases q
  · simpa using h1 (by omega)
  · rw [Nat.cast_one, one_add_one_eq_two, ← h2 (by omega)]
    simp
  · rw [(h3 (by omega)).1]
    norm_num
  · rw [(h4 (by omega)).1]
    norm_num

/-! ### The tree conditions -/

/-- Under the row-sum condition `c = A 𝟙`, the vector `A 𝟙` is the node vector `c`. -/
private theorem mulVec_one_eq_c (hc : ∀ i, T.c i = ∑ j, T.A i j) :
    (T.A *ᵥ fun _ ↦ (1 : ℝ)) = T.c := by
  ext i
  simp [mulVec, dotProduct, hc]

/-- Under the row-sum condition `c = A 𝟙`, `bᵀ A² 𝟙 = ∑ i, b i * (A c) i`. -/
private theorem dotProduct_sq_mulVec_one (hc : ∀ i, T.c i = ∑ j, T.A i j) :
    T.b ⬝ᵥ (T.A ^ 2 *ᵥ fun _ ↦ 1) = ∑ i, T.b i * (T.A *ᵥ T.c) i := by
  rw [pow_two, ← mulVec_mulVec, mulVec_one_eq_c hc, dotProduct]

/-- Under the row-sum condition `c = A 𝟙`, `bᵀ A³ 𝟙 = ∑ i, b i * (A (A c)) i`. -/
private theorem dotProduct_cube_mulVec_one (hc : ∀ i, T.c i = ∑ j, T.A i j) :
    T.b ⬝ᵥ (T.A ^ 3 *ᵥ fun _ ↦ 1) = ∑ i, T.b i * (T.A *ᵥ (T.A *ᵥ T.c)) i := by
  rw [pow_succ', pow_two, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_one_eq_c hc, dotProduct]

/-- Under the row-sum condition `c = A 𝟙`, the order conditions are among the tree conditions:
the equations of order at most four are the conditions `Φ(t) = 1 / γ(t)` on the eight rooted trees
with at most four vertices. -/
theorem TreeConditions.orderConditions (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hT : T.TreeConditions p) : T.OrderConditions p := by
  have hB := fun q hq ↦ simplifyingB_iff.1 (hT.simplifyingB hc) q hq
  have hA (i : Fin s) : ∑ l, T.A i l * T.c l = (T.A *ᵥ T.c) i := by
    simp only [mulVec, dotProduct]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using hB 0 (by omega)
  · simpa [one_add_one_eq_two] using hB 1 (by omega)
  · rw [hB 2 (by omega)]
    norm_num
  · have := hT.dotProduct_pow_mulVec_one (k := 2) (by omega)
    rw [dotProduct_sq_mulVec_one hc] at this
    simpa [Nat.factorial] using this
  · rw [hB 3 (by omega)]
    norm_num
  · have := treeConditions_iff.1 hT (.node {.node 0, .tall 1}) (h.trans' <| by simp)
    simpa [ButcherTree.tall_succ, ButcherTree.unary_def, ← hc, hA, mul_assoc] using this
  · have := treeConditions_iff.1 hT (.node {.bushy 2}) (h.trans' <| by simp)
    simpa [mulVec, dotProduct, ← hc] using this
  · have := hT.dotProduct_pow_mulVec_one (k := 3) (by omega)
    rw [dotProduct_cube_mulVec_one hc] at this
    simpa [Nat.factorial] using this

/-- **The conditions of the tall trees.** Under the row-sum condition `c = A 𝟙`, the order
conditions through `p` give `bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`, `k < 4`. -/
theorem OrderConditions.dotProduct_pow_mulVec_one (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hT : T.OrderConditions p) {k : ℕ} (hk : k < p) (hk4 : k < 4) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) = 1 / (k + 1).factorial := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  interval_cases k
  · simpa [dotProduct] using h1 (by omega)
  · rw [pow_one, mulVec_one_eq_c hc]
    simpa [dotProduct] using h2 (by omega)
  · rw [dotProduct_sq_mulVec_one hc]
    simpa [Nat.factorial] using (h3 (by omega)).2
  · rw [dotProduct_cube_mulVec_one hc]
    simpa [Nat.factorial] using (h4 (by omega)).2.2.2

end ButcherTableau

end TauCeti
