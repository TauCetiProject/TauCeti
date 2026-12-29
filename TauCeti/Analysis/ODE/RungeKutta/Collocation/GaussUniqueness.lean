/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Gauss
public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions

/-!
# The Gauss methods are the only Runge–Kutta methods of order `2 s` with `s` stages

An `s`-stage tableau that satisfies the tree conditions through `p` has `p ≤ 2 s`
(`TauCeti.ButcherTableau.le_two_mul_of_treeConditions`). For `p = 2 s` the nodes `A 𝟙` are distinct
roots of the shifted Legendre polynomial of degree `s`, and `A` and `b` are those of the
collocation tableau of these nodes: the method is the Gauss method, up to the order of its stages.

The conditions of the bushy trees are the quadrature conditions `B(2 s)` for the nodes `A 𝟙`. They
make the nodes distinct and the weights positive, and applied to the products of the Legendre
polynomial with the Lagrange basis polynomials they show that the nodes are its roots. The trees
whose root has `k` leaves and one child with `q` leaves then give
`∑ i, b i * c i ^ k * (∑ j, A i j * c j ^ q - c i ^ (q + 1) / (q + 1)) = 0` for `k, q < s`. Since
the Vandermonde matrix of the nodes is invertible, this is the simplifying assumption `C(s)`,
which characterizes collocation.

## Main results

* `TauCeti.ButcherTableau.TreeConditions.sum_b_mul_sum_pow_mul_sum`: the condition of the tree
  whose root has `k` leaves and one child with `q` leaves.
* `TauCeti.ButcherTableau.TreeConditions.simplifyingC`: for nodes `c = A 𝟙` and `η ≥ s - 1`, the
  tree conditions through `s + η` give `C(η)`.
* `TauCeti.ButcherTableau.SimplifyingB.isRoot_gaussNodePoly`: the nodes of a tableau with `B(2 s)`
  are roots of the node polynomial of the Gauss methods.
* `TauCeti.ButcherTableau.TreeConditions.eq_collocationTableau`,
  `TauCeti.ButcherTableau.eq_gauss_of_treeConditions`: the uniqueness of the Gauss method.

## References

* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 342C and Corollary 342D, pp. 230–232.
-/

public section

open Finset Function Matrix Polynomial

namespace TauCeti.ButcherTableau

variable {s p : ℕ} {T : ButcherTableau s}

/-- The condition of the tree whose root has `k` leaves and one child with `q` leaves: the tree
conditions through `p` give
`∑ i, b i * (∑ l, A i l) ^ k * ∑ j, A i j * (∑ l, A j l) ^ q = 1 / ((q + 1) * (k + q + 2))` for
`k + q + 2 ≤ p`. -/
theorem TreeConditions.sum_b_mul_sum_pow_mul_sum (hT : T.TreeConditions p) {k q : ℕ}
    (hkq : k + q + 2 ≤ p) :
    ∑ i, T.b i * (∑ l, T.A i l) ^ k * ∑ j, T.A i j * (∑ l, T.A j l) ^ q =
      1 / (((q : ℝ) + 1) * (k + q + 2)) := by
  let t : ButcherTree :=
    ButcherTree.node (ButcherTree.bushy q ::ₘ Multiset.replicate k (ButcherTree.node 0))
  have horder : t.order = k + q + 2 := by
    simp [t]
    ring
  have hdensity : (t.density : ℝ) = (q + 1) * (k + q + 2) := by
    simp [t]
    ring
  have hweight : t.weight T =
      ∑ i, T.b i * (∑ l, T.A i l) ^ k * ∑ j, T.A i j * (∑ l, T.A j l) ^ q := by
    rw [ButcherTree.weight_node]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Multiset.map_cons, Multiset.prod_cons, ButcherTree.stageWeight_out_bushy,
      Multiset.map_replicate, Multiset.prod_replicate, ButcherTree.stageWeight_out_node,
      Multiset.map_zero, Multiset.prod_zero, mul_one]
    ring
  rw [← hweight, treeConditions_iff.1 hT t (horder.trans_le hkq), hdensity]

/-- **The tree conditions give the simplifying assumption `C(η)`.** If an `s`-stage tableau with
nodes `c = A 𝟙` satisfies the tree conditions through `s + η` with `η ≥ s - 1`, then it satisfies
`C(η)`: order `2 s` gives `C(s)`, and order `2 s - 1` gives `C(s - 1)`. -/
theorem TreeConditions.simplifyingC {η : ℕ} (hT : T.TreeConditions (s + η)) (hη : s ≤ η + 1)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) : T.SimplifyingC η := by
  -- The quadrature conditions make the nodes distinct and the weights positive.
  have hB : T.SimplifyingB (2 * s - 1) := (hT.simplifyingB hc).mono (by omega)
  refine simplifyingC_iff.2 fun q hq i ↦ ?_
  have hzero : (fun i ↦ T.b i * (∑ j, T.A i j * T.c j ^ q - T.c i ^ (q + 1) / (q + 1))) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hB.injective_c fun k ↦ ?_
    have h₁ := hT.sum_b_mul_sum_pow_mul_sum (k := k) (q := q) (by omega)
    have h₂ := simplifyingB_iff.1 (hT.simplifyingB hc) (k + (q + 1)) (by omega)
    simp only [← hc] at h₁
    calc ∑ i, T.b i * (∑ j, T.A i j * T.c j ^ q - T.c i ^ (q + 1) / (q + 1)) * T.c i ^ (k : ℕ)
        = ∑ i, T.b i * T.c i ^ (k : ℕ) * ∑ j, T.A i j * T.c j ^ q -
            (∑ i, T.b i * T.c i ^ ((k : ℕ) + (q + 1))) / (q + 1) := by
          rw [sum_div, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
          rw [h₁, h₂]
          push_cast
          field_simp
          ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 (congrFun hzero i)).resolve_left (hB.b_pos i).ne')

/-- The nodes of an `s`-stage tableau that satisfies the quadrature conditions `B(2 s)` are roots of
the node polynomial of the Gauss methods. -/
theorem SimplifyingB.isRoot_gaussNodePoly (hB : T.SimplifyingB (2 * s)) (i : Fin s) :
    (gaussNodePoly s).IsRoot (T.c i) := by
  have hB' : T.SimplifyingB (2 * s - 1) := hB.mono (Nat.sub_le _ _)
  have hinj : Set.InjOn T.c (univ : Finset (Fin s)) := hB'.injective_c.injOn
  -- Integrate the product with the Lagrange basis polynomial of the node `c i`.
  have hdeg : (Lagrange.basis univ T.c i).degree < s := by
    rw [Lagrange.degree_basis hinj (mem_univ i), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_lt i.pos one_pos
  have h := hB.sum_b_mul_eval (p := Lagrange.basis univ T.c i * gaussNodePoly s) (by
    rw [degree_mul, degree_gaussNodePoly, two_mul, Nat.cast_add]
    exact WithBot.add_lt_add_right (WithBot.natCast_ne_bot s) hdeg)
  simp only [eval_mul] at h
  rw [integral_eval_mul_eval_gaussNodePoly_eq_zero hdeg, sum_eq_single i
    (fun j _ hj ↦ by rw [Lagrange.eval_basis_of_ne hj.symm (mem_univ j), zero_mul, mul_zero])
    (fun hi ↦ absurd (mem_univ i) hi), Lagrange.eval_basis_self hinj (mem_univ i), one_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (hB'.b_pos i).ne'

/-- An `s`-stage tableau with nodes `c = A 𝟙` that satisfies the tree conditions through `2 s` is
the collocation tableau of its nodes. -/
theorem TreeConditions.eq_collocationTableau (hT : T.TreeConditions (2 * s))
    (hc : ∀ i, T.c i = ∑ j, T.A i j) : T = collocationTableau T.c := by
  have hB := hT.simplifyingB hc
  have hB' : T.SimplifyingB (2 * s - 1) := hB.mono (Nat.sub_le _ _)
  rw [two_mul] at hT
  exact (T.eq_collocationTableau_iff hB'.injective_c (hB.mono (by omega))).2
    (hT.simplifyingC (Nat.le_succ s) hc)

/-- **The Gauss method is the only method of order `2 s` with `s` stages.** If an `s`-stage tableau
satisfies the tree conditions through `2 s`, then the row sums `A 𝟙` are distinct roots of the
shifted Legendre polynomial of degree `s`, and `A` and `b` are those of the collocation tableau of
these nodes. Nothing is assumed about the nodes `c` of the tableau. -/
theorem eq_gauss_of_treeConditions (T : ButcherTableau s) (hT : T.TreeConditions (2 * s)) :
    Injective (T.A *ᵥ fun _ ↦ 1) ∧ (∀ i, (gaussNodePoly s).IsRoot ((T.A *ᵥ fun _ ↦ 1) i)) ∧
      T.A = (collocationTableau (T.A *ᵥ fun _ ↦ 1)).A ∧
      T.b = (collocationTableau (T.A *ᵥ fun _ ↦ 1)).b := by
  -- The tree conditions do not depend on `c`, so the nodes may be replaced by the row sums of `A`.
  let T' : ButcherTableau s := { T with c := T.A *ᵥ fun _ ↦ 1 }
  have hc (i : Fin s) : T'.c i = ∑ j, T'.A i j := by simp [T', mulVec, dotProduct]
  have hT' : T'.TreeConditions (2 * s) := (treeConditions_congr (T := T) (T' := T') rfl rfl).1 hT
  have hB := hT'.simplifyingB hc
  have h := hT'.eq_collocationTableau hc
  exact ⟨(hB.mono (Nat.sub_le _ 1)).injective_c, hB.isRoot_gaussNodePoly,
    (congrArg ButcherTableau.A h :), (congrArg ButcherTableau.b h :)⟩

end TauCeti.ButcherTableau
