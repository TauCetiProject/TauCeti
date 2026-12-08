/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ElementaryWeights
public import TauCeti.Analysis.ODE.RungeKutta.SimplifyingAssumptions

/-!
# The tree conditions of a Runge–Kutta method

A Butcher tableau `(A, b, c)` satisfies the *tree conditions* through `p` when
`Φ(t) = 1 / γ(t)` for every rooted tree `t` with at most `p` vertices, where `Φ` is the
elementary weight and `γ` the density. By Butcher's theorem these are the conditions for order
`p` on autonomous systems. The elementary weights are built from `A` and `b` alone, so the tree
conditions do not see the nodes `c`; they are compared with conditions on `c` under the row-sum
condition `c = A 𝟙`.

This file defines the tree conditions and evaluates them on the bushy and the tall trees: the
bushy trees give the quadrature conditions `B(p)`, and the tall trees give
`bᵀ A^k 𝟙 = 1 / (k + 1)!` for `k < p`.

## Main declarations

* `TauCeti.ButcherTableau.TreeConditions T p`: `Φ(t) = 1 / γ(t)` for every rooted tree with at
  most `p` vertices.

## Main results

* `TauCeti.ButcherTableau.TreeConditions.mono`, `TauCeti.ButcherTableau.treeConditions_zero`,
  `TauCeti.ButcherTableau.treeConditions_congr`: the tree conditions are antitone in `p`, hold
  for `p = 0`, and depend on `A` and `b` only.
* `TauCeti.ButcherTableau.treeConditions_one_iff`,
  `TauCeti.ButcherTableau.treeConditions_two_iff`: through order one they are `∑ b_i = 1`, and
  through order two also `∑ b_i (A 𝟙)_i = 1 / 2`.
* `TauCeti.ButcherTableau.TreeConditions.sum_b_mul_sum_pow`,
  `TauCeti.ButcherTableau.TreeConditions.dotProduct_pow_mulVec_one`: the conditions of the bushy
  and of the tall trees.
* `TauCeti.ButcherTableau.TreeConditions.simplifyingB`,
  `TauCeti.ButcherTableau.quadrature_of_treeConditions`: under `c = A 𝟙`, the tree conditions
  through `p` give `B(p)` and `bᵀ A^(k - 1) 𝟙 = 1 / k!` for `1 ≤ k ≤ p`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Theorem II.2.13, p. 153, and Section II.7, p. 208.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 315A, p. 175, and the proof of Theorem 324A, p. 200.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The tree conditions through `p`: the elementary weight of every rooted tree with at most `p`
vertices is the reciprocal of its density, `Φ(t) = 1 / γ(t)`. -/
def TreeConditions (p : ℕ) : Prop := ∀ t : ButcherTree, t.order ≤ p → t.weight T = 1 / t.density

variable {T} {p : ℕ}

/-- Unfolds `TauCeti.ButcherTableau.TreeConditions`. -/
theorem treeConditions_iff :
    T.TreeConditions p ↔ ∀ t : ButcherTree, t.order ≤ p → t.weight T = 1 / t.density :=
  Iff.rfl

/-- The tree conditions are antitone in `p`. -/
theorem TreeConditions.mono {p' : ℕ} (hT : T.TreeConditions p) (hp : p' ≤ p) :
    T.TreeConditions p' :=
  fun t ht ↦ hT t (ht.trans hp)

variable (T) in
/-- The tree conditions through `0` hold for every tableau: there is no tree without vertices. -/
@[simp]
theorem treeConditions_zero : T.TreeConditions 0 :=
  fun t ht ↦ absurd t.one_le_order (by omega)

/-- The tree conditions depend on the matrix `A` and the weights `b` only, not on the nodes
`c`. -/
theorem treeConditions_congr {T' : ButcherTableau s} (hA : T.A = T'.A) (hb : T.b = T'.b) :
    T.TreeConditions p ↔ T'.TreeConditions p := by
  simp only [treeConditions_iff, ButcherTree.weight_congr hA hb]

/-- The tree conditions through order one are the consistency condition `∑ i, b i = 1`. -/
theorem treeConditions_one_iff : T.TreeConditions 1 ↔ ∑ i, T.b i = 1 := by
  have h1 : (ButcherTree.node 0).weight T = ∑ i, T.b i := by
    simp
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [h1] using h (ButcherTree.node 0) (by simp)
  · obtain rfl := ButcherTree.order_eq_one_iff.1 (le_antisymm ht t.one_le_order)
    simp [h1, h]

/-- The tree conditions through order two are `∑ i, b i = 1` and
`∑ i, b i * ∑ j, A i j = 1 / 2`. -/
theorem treeConditions_two_iff :
    T.TreeConditions 2 ↔ ∑ i, T.b i = 1 ∧ ∑ i, T.b i * ∑ j, T.A i j = 1 / 2 := by
  have h1 : (ButcherTree.node 0).weight T = ∑ i, T.b i := by
    simp
  have h2 : (ButcherTree.tall 1).weight T = ∑ i, T.b i * ∑ j, T.A i j := by
    simpa [ButcherTree.bushy_one] using ButcherTree.weight_bushy T 1
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h t ht ↦ ?_⟩
  · simpa [h1] using h (ButcherTree.node 0) (by simp)
  · simpa [h2] using h (ButcherTree.tall 1) (by simp)
  · rcases Nat.lt_or_ge t.order 2 with h' | h'
    · obtain rfl := ButcherTree.order_eq_one_iff.1 (le_antisymm (by omega) t.one_le_order)
      simp [h1, h.1]
    · obtain rfl := ButcherTree.order_eq_two_iff.1 (le_antisymm ht h')
      simp [h2, h.2]

/-- The conditions of the bushy trees: the tree conditions through `p` give
`∑ j, b j * (∑ l, A j l) ^ q = 1 / (q + 1)` for `q < p`. -/
theorem TreeConditions.sum_b_mul_sum_pow (hT : T.TreeConditions p) {q : ℕ} (hq : q < p) :
    ∑ j, T.b j * (∑ l, T.A j l) ^ q = 1 / (q + 1) := by
  rw [← ButcherTree.weight_bushy, hT _ (by rw [ButcherTree.order_bushy]; omega),
    ButcherTree.density_bushy, Nat.cast_succ]

/-- The conditions of the tall trees: the tree conditions through `p` give
`bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`. -/
theorem TreeConditions.dotProduct_pow_mulVec_one (hT : T.TreeConditions p) {k : ℕ} (hk : k < p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) = 1 / (k + 1).factorial := by
  rw [← ButcherTree.weight_tall, hT _ (by rw [ButcherTree.order_tall]; omega),
    ButcherTree.density_tall]

/-- Under the row-sum condition `c = A 𝟙`, the tree conditions through `p` give the quadrature
conditions `B(p)`. -/
theorem TreeConditions.simplifyingB (hc : ∀ i, T.c i = ∑ j, T.A i j) (hT : T.TreeConditions p) :
    T.SimplifyingB p :=
  simplifyingB_iff.2 fun q hq ↦ by simp only [hc, hT.sum_b_mul_sum_pow hq]

/-- Under the row-sum condition `c = A 𝟙`, the tree conditions through `p` give the quadrature
conditions `∑ i, b i * c i ^ q = 1 / (q + 1)` for `q < p`, from the bushy trees, and
`bᵀ A ^ (k - 1) 𝟙 = 1 / k!` for `1 ≤ k ≤ p`, from the tall trees. -/
theorem quadrature_of_treeConditions (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hp : T.TreeConditions p) :
    (∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1)) ∧
      ∀ k, 1 ≤ k → k ≤ p → T.b ⬝ᵥ (T.A ^ (k - 1) *ᵥ fun _ ↦ 1) = 1 / k.factorial := by
  refine ⟨simplifyingB_iff.1 (hp.simplifyingB hc), fun k hk hkp ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hp.dotProduct_pow_mulVec_one (Nat.lt_of_succ_le hkp)

end ButcherTableau

end TauCeti
