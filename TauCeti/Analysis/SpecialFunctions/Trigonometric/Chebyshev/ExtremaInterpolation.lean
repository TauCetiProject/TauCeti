/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.LinearAlgebra.Lagrange

/-!
# Chebyshev interpolation at extrema and aliasing

`TauCeti.chebyshevInterp` uses Mathlib’s `Lagrange.basis` at the extrema nodes
`Polynomial.Chebyshev.node`. It accepts data in any real module. For real data,
`TauCeti.chebyshevInterp_eq_eval_interpolate` identifies it with Mathlib’s
`Lagrange.interpolate`. Interpolation reproduces every real polynomial of degree at most
`n`; see also Mathlib’s `Lagrange.eq_interpolate`.

For positive degree `n`, `TauCeti.chebyshevAlias n k` lies in `[0, n]`, and
`TauCeti.eval_T_node_eq_eval_T_chebyshevAlias_node` states that `T_k` and the aliased
polynomial agree at all extrema nodes, so that the latter is the interpolant of the former
(`TauCeti.chebyshevInterp_T`). `TauCeti.node_chebyshevAlias` reduces node indices,
and `TauCeti.chebyshevInterp_node` proves agreement with the data there. At degree zero,
the alias leaves indices unchanged, while all node values equal the sole interpolation
point `1`, represented by index `0`.

At every `x ≥ 1` the signs of the Lagrange basis polynomials of these nodes alternate with the index
(`TauCeti.abs_eval_basis_range_node`).

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013,
  Theorem 4.1 and (4.4).
-/

public section

noncomputable section

open Polynomial Real

namespace TauCeti

/-- The Chebyshev interpolant of degree `n`: the interpolant of `f` in the Chebyshev points
`cos(jπ/n)`, `j ≤ n`, written with Mathlib’s `Lagrange.basis` so that `f` may take values in any
real module. For `n = 0` the only point is `cos 0 = 1` and the interpolant is the constant `f 1`. -/
def chebyshevInterp {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ℝ → M) (n : ℕ) (x : ℝ) :
    M :=
  ∑ j ∈ Finset.range (n + 1),
    (Lagrange.basis (Finset.range (n + 1)) (Chebyshev.node n) j).eval x • f (Chebyshev.node n j)

/-- The defining formula of `TauCeti.chebyshevInterp`. -/
theorem chebyshevInterp_def {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ℝ → M) (n : ℕ)
    (x : ℝ) :
    chebyshevInterp f n x = ∑ j ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (Chebyshev.node n) j).eval x •
        f (Chebyshev.node n j) :=
  (rfl)

/-- Every Chebyshev interpolant of the zero function is the zero function. -/
@[simp]
theorem chebyshevInterp_zero_fun {M : Type*} [AddCommMonoid M] [Module ℝ M] (n : ℕ) :
    chebyshevInterp (0 : ℝ → M) n = 0 := by
  funext x
  simp [chebyshevInterp_def]

/-- The degree-zero Chebyshev interpolant is the constant value at `1`. -/
@[simp]
theorem chebyshevInterp_zero {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ℝ → M)
    (x : ℝ) : chebyshevInterp f 0 x = f 1 := by
  simp [chebyshevInterp_def, Chebyshev.node, Lagrange.basis_singleton]

/-- Chebyshev interpolation preserves addition in any real module. -/
@[simp]
theorem chebyshevInterp_add {M : Type*} [AddCommMonoid M] [Module ℝ M] (f g : ℝ → M)
    (n : ℕ) : chebyshevInterp (f + g) n = chebyshevInterp f n + chebyshevInterp g n := by
  funext x
  simp [chebyshevInterp_def, smul_add, Finset.sum_add_distrib]

/-- Chebyshev interpolation commutes with scalar multiplication by any action commuting with the
real weights. -/
@[simp]
theorem chebyshevInterp_smul {M R : Type*} [AddCommMonoid M] [Module ℝ M]
    [Monoid R] [DistribMulAction R M] [SMulCommClass ℝ R M] (c : R) (f : ℝ → M)
    (n : ℕ) : chebyshevInterp (c • f) n = c • chebyshevInterp f n := by
  funext x
  simp [chebyshevInterp_def, Finset.smul_sum, smul_comm _ c]

/-- Chebyshev interpolation preserves negation in any real module with additive inverses. -/
@[simp]
theorem chebyshevInterp_neg {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ℝ → M)
    (n : ℕ) : chebyshevInterp (-f) n = -chebyshevInterp f n := by
  funext x
  simp [chebyshevInterp_def, Finset.sum_neg_distrib]

/-- Chebyshev interpolation preserves subtraction in any real module with additive inverses. -/
@[simp]
theorem chebyshevInterp_sub {M : Type*} [AddCommGroup M] [Module ℝ M] (f g : ℝ → M)
    (n : ℕ) : chebyshevInterp (f - g) n = chebyshevInterp f n - chebyshevInterp g n := by
  simp only [sub_eq_add_neg, chebyshevInterp_add, chebyshevInterp_neg]

/-- Every Chebyshev interpolant is continuous in a topological real module. -/
@[fun_prop]
theorem continuous_chebyshevInterp {M : Type*} [AddCommMonoid M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul ℝ M] (f : ℝ → M) (n : ℕ) :
    Continuous (chebyshevInterp f n) := by
  unfold chebyshevInterp
  fun_prop

/-- For real data the module-valued interpolant evaluates Mathlib’s `Lagrange.interpolate`. -/
theorem chebyshevInterp_eq_eval_interpolate (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    chebyshevInterp f n x =
      (Lagrange.interpolate (Finset.range (n + 1)) (Chebyshev.node n)
        (fun j ↦ f (Chebyshev.node n j))).eval x := by
  simp only [chebyshevInterp_def, Lagrange.interpolate_apply, eval_finsetSum,
    eval_mul, eval_C, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Interpolation depends only on the values at the `n + 1` interpolation nodes. -/
theorem chebyshevInterp_congr {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f g : ℝ → M} (n : ℕ) (h : ∀ j ≤ n, f (Chebyshev.node n j) = g (Chebyshev.node n j)) :
    chebyshevInterp f n = chebyshevInterp g n := by
  funext x
  simp only [chebyshevInterp_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (by simpa using hj)]

/-- Real Chebyshev interpolation is represented by a polynomial of degree at most `n`. -/
theorem exists_polynomial_chebyshevInterp (f : ℝ → ℝ) (n : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ n ∧ chebyshevInterp f n = fun x ↦ p.eval x := by
  refine ⟨Lagrange.interpolate (Finset.range (n + 1)) (Chebyshev.node n)
    (fun j ↦ f (Chebyshev.node n j)), ?_, funext (chebyshevInterp_eq_eval_interpolate f n)⟩
  simpa using Lagrange.degree_interpolate_le (fun j ↦ f (Chebyshev.node n j))
    (Chebyshev.strictAntiOn_node n).injOn

/-- A real polynomial of degree at most `n` matching the nodes evaluates to the interpolant.
This specializes Mathlib’s `Lagrange.eq_interpolate_of_eval_eq`. -/
theorem chebyshevInterp_eq_eval_of_degree_le {f : ℝ → ℝ} {p : ℝ[X]} (n : ℕ)
    (hp : p.degree ≤ n) (h : ∀ j ≤ n, p.eval (Chebyshev.node n j) = f (Chebyshev.node n j)) :
    chebyshevInterp f n = fun x ↦ p.eval x := by
  have hdeg : p.degree < (Finset.range (n + 1)).card := by
    simp only [Finset.card_range]
    exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  funext x
  rw [chebyshevInterp_eq_eval_interpolate,
    ← Lagrange.eq_interpolate_of_eval_eq _ (Chebyshev.strictAntiOn_node n).injOn hdeg
      (fun j hj ↦ h j (by simpa using hj))]

/-- Chebyshev interpolation of degree `n` reproduces every real polynomial of degree at most
`n`. -/
theorem chebyshevInterp_eval_of_degree_le {p : ℝ[X]} (n : ℕ) (hp : p.degree ≤ n) :
    chebyshevInterp (fun x ↦ p.eval x) n = fun x ↦ p.eval x :=
  chebyshevInterp_eq_eval_of_degree_le n hp fun _ _ ↦ rfl

/-- The aliased index `m = |(k + n − 1) mod 2n − (n − 1)|` (Trefethen (4.4)): on the `n + 1`
Chebyshev points, `T_k` agrees with `T_m`. For `n = 0` it is `k`. -/
def chebyshevAlias (n k : ℕ) : ℕ :=
  Int.natAbs (((k : ℤ) + n - 1) % (2 * n) - (n - 1))

/-- The defining formula of `TauCeti.chebyshevAlias`. -/
theorem chebyshevAlias_def (n k : ℕ) :
    chebyshevAlias n k = Int.natAbs (((k : ℤ) + n - 1) % (2 * n) - (n - 1)) :=
  (rfl)

/-- With degree zero, aliasing leaves every index unchanged. -/
@[simp]
theorem chebyshevAlias_zero_left (k : ℕ) : chebyshevAlias 0 k = k := by
  simp [chebyshevAlias_def]

/-- For `n ≠ 0` the aliased index lies in `[0, n]`. -/
theorem chebyshevAlias_le {n : ℕ} (hn : n ≠ 0) (k : ℕ) : chebyshevAlias n k ≤ n := by
  have h2n : (0 : ℤ) < 2 * n := by omega
  have h0 := Int.emod_nonneg ((k : ℤ) + n - 1) h2n.ne'
  have h1 := Int.emod_lt_of_pos ((k : ℤ) + n - 1) h2n
  rw [chebyshevAlias_def]
  omega

/-- **Aliasing of Chebyshev polynomials** (Trefethen, Theorem 4.1): at the Chebyshev points
`cos(jπ/n)`, the polynomial `T_k` takes the same values as `T_m`, `m = chebyshevAlias n k`. For
`n = 0` the only point is `1` and `m = k`. -/
theorem eval_T_node_eq_eval_T_chebyshevAlias_node (n k j : ℕ) :
    (Chebyshev.T ℝ k).eval (Chebyshev.node n j) =
      (Chebyshev.T ℝ (chebyshevAlias n k)).eval (Chebyshev.node n j) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set r : ℤ := ((k : ℤ) + n - 1) % (2 * n) - (n - 1) with hr
  -- `k = 2n q + r`, with `q = (k + n − 1) / 2n`
  obtain ⟨q, hk⟩ : ∃ q : ℤ, (k : ℤ) = 2 * n * q + r := by
    have := Int.mul_ediv_add_emod ((k : ℤ) + n - 1) (2 * n)
    exact ⟨((k : ℤ) + n - 1) / (2 * n), by omega⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [chebyshevAlias_def, ← hr, Chebyshev.T_natAbs, Chebyshev.node,
    Chebyshev.T_real_cos, Chebyshev.T_real_cos]
  push_cast
  -- `cos (k t) = cos (r t)` since `k t = r t + qj 2π`
  have hkt : (k : ℝ) * (j * π / n) =
      r * (j * π / n) + ((q * j : ℤ) : ℝ) * (2 * π) := by
    have hk' := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at hk' ⊢
    rw [hk']
    field_simp
    ring
  rw [hkt, Real.cos_add_int_mul_two_pi]

/-- The aliased index of `k ≤ n` is `k` itself. -/
@[simp]
theorem chebyshevAlias_of_le {n k : ℕ} (h : k ≤ n) : chebyshevAlias n k = k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [chebyshevAlias_def, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Every point `cos(jπ/n)`, `j : ℕ`, is the Chebyshev point of index `chebyshevAlias n j`, which
is at most `n` for `n ≠ 0`. -/
@[simp]
theorem node_chebyshevAlias (n j : ℕ) :
    Chebyshev.node n (chebyshevAlias n j) = Chebyshev.node n j := by
  -- `cos (iπ/n) = T_i (cos (π/n))`, and `T_j`, `T_m` agree at the Chebyshev point of index `1`
  have h (i : ℕ) : Chebyshev.node n i = (Chebyshev.T ℝ i).eval (Chebyshev.node n 1) := by
    simp [Chebyshev.node, Chebyshev.T_real_cos, mul_div_assoc]
  rw [h, h j]
  exact (eval_T_node_eq_eval_T_chebyshevAlias_node n j 1).symm

/-- The Chebyshev interpolant agrees with `f` at the Chebyshev points `cos(jπ/n)`; every `j : ℕ`
is allowed. -/
@[simp]
theorem chebyshevInterp_node {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ℝ → M) (n j : ℕ) :
    chebyshevInterp f n (Chebyshev.node n j) = f (Chebyshev.node n j) := by
  -- reduce to an index `i ≤ n`
  obtain ⟨i, hi, hij⟩ : ∃ i ≤ n, Chebyshev.node n i = Chebyshev.node n j := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0, le_rfl, by simp [Chebyshev.node]⟩
    · exact ⟨chebyshevAlias n j, chebyshevAlias_le hn j, node_chebyshevAlias n j⟩
  have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  have hinj : Set.InjOn (Chebyshev.node n) (Finset.range (n + 1)) :=
    (Chebyshev.strictAntiOn_node n).injOn
  rw [← hij, chebyshevInterp_def, Finset.sum_eq_single_of_mem i hi',
    Lagrange.eval_basis_self hinj hi', one_smul]
  intro l _ hli
  rw [Lagrange.eval_basis_of_ne hli hi', zero_smul]

/-- A linear map sends the Chebyshev interpolant of `f` to that of its composition with `f`. -/
theorem _root_.LinearMap.map_chebyshevInterp {M N : Type*} [AddCommMonoid M] [Module ℝ M]
    [AddCommMonoid N] [Module ℝ N] (φ : M →ₗ[ℝ] N) (f : ℝ → M) (n : ℕ) (x : ℝ) :
    φ (chebyshevInterp f n x) = chebyshevInterp (fun y ↦ φ (f y)) n x := by
  simp only [chebyshevInterp_def, map_sum, map_smul]

/-- For `n ≠ 0`, the Chebyshev interpolant of degree `n` of `T_k` is the aliased polynomial `T_m`,
`m = chebyshevAlias n k`. For `n = 0` it is the constant `1`, by `TauCeti.chebyshevInterp_zero`. -/
theorem chebyshevInterp_T {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    chebyshevInterp (fun x ↦ (Chebyshev.T ℝ k).eval x) n =
      fun x ↦ (Chebyshev.T ℝ (chebyshevAlias n k)).eval x := by
  refine chebyshevInterp_eq_eval_of_degree_le n ?_ fun j _ ↦
    (eval_T_node_eq_eval_T_chebyshevAlias_node n k j).symm
  rw [Chebyshev.degree_T, Int.natAbs_natCast]
  exact_mod_cast chebyshevAlias_le hn k

/-- The Chebyshev interpolants of the polynomials `T_k` are bounded by `1` on `[-1, 1]`. -/
theorem abs_chebyshevInterp_T_le_one (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |chebyshevInterp (fun y ↦ (Chebyshev.T ℝ k).eval y) n x| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chebyshevInterp_T hn]
    exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)

/-- For `1 ≤ x`, the Lagrange basis polynomial `ℓ_i` of the extremal point `cos(iπ/n)` satisfies
`|ℓ_i(x)| = (-1)^i ℓ_i(x)`, that is `(-1)^i ℓ_i(x) ≥ 0`. At `x = 1` every `ℓ_i` with `i ≠ 0`
vanishes. -/
theorem abs_eval_basis_range_node {n i : ℕ} (hi : i ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    |(Lagrange.basis (Finset.range (n + 1)) (Chebyshev.node n) i).eval x| =
      (Lagrange.basis (Finset.range (n + 1)) (Chebyshev.node n) i).eval x * (-1) ^ i := by
  have hnum : 0 ≤ ∏ j ∈ (Finset.range (n + 1)).erase i, (x - Chebyshev.node n j) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (Chebyshev.node_mem_Icc.2.trans hx)
  have hden := Chebyshev.zero_lt_prod_node_sub_node hi
  have h : (-1) ^ i * (Lagrange.basis (Finset.range (n + 1)) (Chebyshev.node n) i).eval x =
      (∏ j ∈ (Finset.range (n + 1)).erase i, (x - Chebyshev.node n j)) /
        ((-1) ^ i *
          ∏ j ∈ (Finset.range (n + 1)).erase i, (Chebyshev.node n i - Chebyshev.node n j)) := by
    rw [Lagrange.eval_basis, Finset.prod_div_distrib]
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> simp [div_neg]
  exact (abs_eq_mul_of_abs_eq_one (abs_neg_one_pow i) (h ▸ div_nonneg hnum hden.le)).trans
    (mul_comm _ _)

end TauCeti
