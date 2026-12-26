/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Basic
public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.Combinatorics.ButcherTree.Ordering
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries

/-!
# Autonomous order implies the tree conditions

This file proves the necessity half of Butcher's theorem: if a Butcher tableau has autonomous
order `p`, then `Φ(t) = 1 / γ(t)` for every rooted tree `t` with at most `p` vertices.

The proof tests the order on one polynomial system for each tree `τ`. Its coordinates are
indexed by the finitely many ordered trees `σ` with at most `|τ|` vertices, and the field is
`y'_σ = ∏_k y_{σ_k}`, with `σ_k` the children of `σ`. The exact solution from `0` is
`y_σ(h) = h ^ |σ| / γ(σ)`, and the stage branch `k_i(h)_σ = h ^ (|σ| - 1) Φ_i(σ)`, with `Φ_i`
the stage weights, solves the stage equations for every step `h`. The local error at the
coordinate `σ` is therefore `h ^ |σ| (1 / γ(σ) - Φ(σ))`, a polynomial in `h` of degree at most
`|τ|`; if it is `O(h ^ (p + 1))` with `|τ| ≤ p`, its coefficients vanish, and the coefficient at
`σ = τ` gives `Φ(τ) = 1 / γ(τ)`. The tableau is arbitrary, explicit or implicit, and the nodes
`c` play no role.

## Main results

* `TauCeti.ButcherTableau.HasAutonomousOrder.treeConditions`: autonomous order `p` implies the
  tree conditions through `p`.
* `TauCeti.ButcherTableau.HasAutonomousOrder.dotProduct_pow_mulVec_one`: a method of autonomous
  order `p` satisfies `bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Theorem II.2.13, p. 153, and Exercise II.2.4, p. 155.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorems 314A and 315A, pp. 174–175.

The test system and the computation of its exact solution and stages are adapted from
B. Braams, `lean-NASC`, file `NASC/InitialValueProblems/Order.lean`
(`weight_eq_density_inv_of_hasAutonomousOrder`), <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Asymptotics Filter Finset
open scoped ContDiff Topology

namespace TauCeti

namespace OrderedTree

variable (τ : OrderedTree)

/-- The coordinates of the test system of `τ`: the ordered trees with at most `|τ|` vertices.
The children of such a tree are again such trees. -/
private abbrev TestIndex : Type := {σ : OrderedTree // σ.order ≤ τ.order}

private noncomputable instance : Fintype (TestIndex τ) :=
  (finite_setOf_order_le τ.order).fintype

/-- The coordinate at `σ = [σ₁, …, σ_m]` of the test field of `τ`: the product of the
coordinates at the children `σ_k`. -/
private def testFieldAt (y : TestIndex τ → ℝ) : (σ : OrderedTree) → σ.order ≤ τ.order → ℝ
  | node _ ch, h => ∏ k, y ⟨ch k, (order_child_lt_order_node _ ch k).le.trans h⟩

/-- The polynomial test field of `τ`, `y'_σ = ∏_k y_{σ_k}` on the coordinates indexed by the
ordered trees `σ` with at most `|τ|` vertices. -/
private def testField (y : TestIndex τ → ℝ) (σ : TestIndex τ) : ℝ := testFieldAt τ y σ σ.prop

/-- The exact solution `y_σ(h) = h ^ |σ| / γ(σ)` of the test system from `0`. -/
private noncomputable def testSolution (h : ℝ) (σ : TestIndex τ) : ℝ :=
  h ^ (σ : OrderedTree).order / (σ : OrderedTree).density

variable {s : ℕ} (T : ButcherTableau s)

/-- The stage branch `k_i(h)_σ = h ^ (|σ| - 1) Φ_i(σ)` of the test system from `0`. -/
private noncomputable def testBranch (h : ℝ) (i : Fin s) (σ : TestIndex τ) : ℝ :=
  h ^ ((σ : OrderedTree).order - 1) * (σ : OrderedTree).stageWeight T i

/-- The coefficient of `h ^ n` in the local error of the test system: `1 / γ(σ) - Φ(σ)` at the
coordinates `σ` with `n` vertices and `0` elsewhere. -/
private noncomputable def testErrorCoeff (n : ℕ) (σ : TestIndex τ) : ℝ :=
  if (σ : OrderedTree).order = n then 1 / (σ : OrderedTree).density - (σ : OrderedTree).weight T
  else 0

/-- The test field is smooth: each coordinate is a monomial. -/
private theorem contDiff_testField : ContDiff ℝ ∞ (testField τ) := by
  refine contDiff_pi.2 fun ⟨σ, hσ⟩ ↦ ?_
  cases σ
  simp only [testField, testFieldAt]
  exact contDiff_prod fun k _ ↦ by fun_prop

/-- The test solution solves the test system. -/
private theorem hasDerivAt_testSolution (h : ℝ) :
    HasDerivAt (testSolution τ) (testField τ (testSolution τ h)) h := by
  refine hasDerivAt_pi.2 fun ⟨σ, hσ⟩ ↦ ?_
  cases σ with
  | node m ch =>
    have hd : ∏ k, ((ch k).density : ℝ) ≠ 0 :=
      prod_ne_zero_iff.2 fun k _ ↦ Nat.cast_ne_zero.2 (ch k).density_pos.ne'
    have hF : testField τ (testSolution τ h) ⟨node m ch, hσ⟩ =
        (node m ch).order * h ^ ((node m ch).order - 1) / (node m ch).density := by
      simp only [testField, testFieldAt, testSolution, prod_div_distrib, prod_pow_eq_pow_sum,
        order_node, density_node, Nat.cast_mul, Nat.cast_prod, Nat.add_sub_cancel_left]
      field_simp
    simp only [hF, testSolution]
    exact (hasDerivAt_pow _ h).div_const _

/-- The test solution starts at `0`. -/
private theorem testSolution_zero : testSolution τ 0 = 0 := by
  funext σ
  simp [testSolution, zero_pow (Nat.one_le_iff_ne_zero.1 (σ : OrderedTree).one_le_order)]

/-- The test branch solves the stage equations of the test system from `0`, for every step. -/
private theorem isStage_testBranch (h : ℝ) :
    T.IsStage (fun _ ↦ testField τ) 0 (testSolution τ 0) h (testBranch τ T h) := by
  refine ButcherTableau.isStage_iff.2 fun i ↦ funext fun ⟨σ, hσ⟩ ↦ ?_
  cases σ with
  | node m ch =>
    have hk (k : Fin m) : h * ∑ j, T.A i j * (h ^ ((ch k).order - 1) * (ch k).stageWeight T j) =
        h ^ (ch k).order * ∑ j, T.A i j * (ch k).stageWeight T j := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 (ch k).one_le_order)]
      ring
    simp only [testField, testFieldAt, testBranch, testSolution_zero, zero_add, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, hk, prod_mul_distrib, prod_pow_eq_pow_sum, order_node,
      Nat.add_sub_cancel_left, stageWeight_node]

/-- The test branch is continuous in the step. -/
private theorem continuous_testBranch : Continuous (testBranch τ T) := by
  unfold testBranch
  fun_prop

/-- The local error of the test system is the polynomial `∑_{n ≤ p} hⁿ e_n` whose coefficient
`e_n` is `testErrorCoeff n`, when `τ` has at most `p` vertices. -/
private theorem testError_eq {p : ℕ} (hτ : τ.order ≤ p) (h : ℝ) :
    testSolution τ h - (testSolution τ 0 + h • ∑ i, T.b i • testBranch τ T h i) =
      ∑ n ∈ range (p + 1), h ^ n • testErrorCoeff τ T n := by
  funext ⟨σ, hσ⟩
  have hp : σ.order < p + 1 := Nat.lt_succ_of_le (hσ.trans hτ)
  simp only [testSolution_zero, testSolution, testBranch, testErrorCoeff, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_ite, mul_zero,
    sum_ite_eq, mem_range, hp, ite_true, zero_add, weight_def]
  rw [← mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 σ.one_le_order), mul_sub, mul_sum, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ ↦ by ring

end OrderedTree

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

/-- **Necessity in Butcher's theorem.** A tableau of autonomous order `p` satisfies the tree
conditions through `p`: `Φ(t) = 1 / γ(t)` for every rooted tree `t` with `|t| ≤ p`. -/
theorem HasAutonomousOrder.treeConditions {p : ℕ} (hT : T.HasAutonomousOrder p) :
    T.TreeConditions p := by
  refine treeConditions_iff.2 fun t ht ↦ ?_
  obtain ⟨τ, rfl⟩ := ButcherTree.mk_surjective t
  rw [ButcherTree.order_mk] at ht
  rw [ButcherTree.weight_mk_eq, ButcherTree.density_mk]
  have H := hT.isBigO (OrderedTree.contDiff_testField τ)
    (Eventually.of_forall (OrderedTree.hasDerivAt_testSolution τ))
    (OrderedTree.continuous_testBranch τ T).continuousAt
    (Eventually.of_forall (OrderedTree.isStage_testBranch τ T))
  -- The local error is a polynomial of degree at most `p` in the step that is `O(h ^ (p + 1))`,
  -- so its coefficient of `h ^ |τ|` vanishes, and that coefficient at `τ` is `1 / γ(τ) - Φ(τ)`.
  have he := eq_zero_of_isBigO_sum_pow_smul le_rfl
    ((H.congr_left (OrderedTree.testError_eq τ T ht)).mono nhdsWithin_le_nhds) τ.order (by omega)
  have := congrFun he ⟨τ, le_rfl⟩
  simp only [OrderedTree.testErrorCoeff, ite_true, Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

open scoped Matrix in
/-- A method of autonomous order `p`, explicit or implicit, satisfies `bᵀ A ^ k 𝟙 = 1 / (k + 1)!`
for `k < p`. -/
theorem HasAutonomousOrder.dotProduct_pow_mulVec_one {p : ℕ}
    (hT : T.HasAutonomousOrder p) {k : ℕ} (hk : k < p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) = 1 / (k + 1).factorial :=
  hT.treeConditions.dotProduct_pow_mulVec_one hk

end ButcherTableau

end TauCeti
