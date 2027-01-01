/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Gauss.Basic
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

* `TauCeti.ButcherTableau.TreeConditions.eq_collocationTableau`,
  `TauCeti.ButcherTableau.eq_gauss_of_treeConditions`: the uniqueness of the Gauss method.

## References

* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 342C and Corollary 342D, pp. 230–232.
-/

public section

open Function Matrix

namespace TauCeti.ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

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
