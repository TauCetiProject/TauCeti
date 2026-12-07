/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Chebyshev coefficients, projections, interpolants and aliasing

For a function `f : ℝ → E` with values in a real normed space, we define Chebyshev coefficients by

`a_k = (c_k/π) ∫₀^π cos(kθ) f(cos θ) dθ`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`.

When `E` is complete and the weighted integrands are interval integrable, these are the cosine
coefficients of `f ∘ cos`, so that formally `f = ∑ a_k T_k` on `[-1, 1]`.
For real `f` this is `(c_k/π) ∫ f T_k` against
Mathlib's Chebyshev measure `dx/√(1 - x²)` (`chebyshevCoeff_eq_integral_measureT`). The Chebyshev
projection of degree `n` is the truncation `f_n = ∑_{k ≤ n} a_k T_k`, and the Chebyshev
interpolant `p_n` of degree `n` interpolates `f` in the `n + 1` Chebyshev points
`cos(jπ/n)`, `j ≤ n` (Mathlib's `Polynomial.Chebyshev.node`), written with the Lagrange basis so
that `f` may be vector valued.

The coefficients use Mathlib's Bochner integral: a coefficient is defined to be zero when its
weighted integrand is not interval integrable. If `E` is incomplete, all coefficients and the
projection are defined to be zero, even for nonzero constant functions.

On the Chebyshev points of degree `n ≥ 1`, every Chebyshev polynomial `T_k` agrees with `T_m`
for the aliased index `m = |(k + n − 1) mod 2n − (n − 1)|`, which lies in `[0, n]`.

## Main definitions

* `TauCeti.chebyshevCoeff f k`: the Chebyshev coefficient `a_k` of `f`.
* `TauCeti.chebyshevProj f n`: the Chebyshev projection `∑_{k ≤ n} a_k T_k`.
* `TauCeti.chebyshevInterp f n`: the interpolant of `f` in the Chebyshev points of degree `n`.
* `TauCeti.chebyshevAlias n k`: the aliased index `|(k + n − 1) mod 2n − (n − 1)|`.

## Main results

* `TauCeti.chebyshevCoeff_eq_integral_measureT`: the weighted form of the coefficients.
* `TauCeti.chebyshevAlias_le`, `TauCeti.chebyshevAlias_of_le`: the aliased index is at most `n`
  for `n ≠ 0`, and it is `k` for `k ≤ n`.
* `TauCeti.eval_T_node_chebyshevAlias`: `T_k` and `T_m` agree at the Chebyshev points.
* `TauCeti.eval_T_node_eq_chebyshevAlias`: both facts together, for `n ≥ 1`.
* `TauCeti.node_chebyshevAlias`, `TauCeti.chebyshevInterp_node`: every point `cos(jπ/n)` is a
  Chebyshev point of index at most `n`, and the interpolant agrees with `f` there.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, (3.12) and
  Theorem 4.1 with (4.4).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Chebyshev coefficient `a_k = (c_k/π) ∫₀^π cos(kθ) f(cos θ) dθ` of `f`, with `c₀ = 1` and
`c_k = 2` for `k ≥ 1`. This is a cosine coefficient when `E` is complete and the weighted
integrand `θ ↦ cos (k * θ) • f (cos θ)` is interval integrable on `[0, π]`. If `E` is
incomplete or that integrand is not interval integrable, Mathlib's Bochner integral, and so
the coefficient, is defined to be `0`, even for nonzero constant functions in an incomplete
space. -/
def chebyshevCoeff (f : ℝ → E) (k : ℕ) : E :=
  ((if k = 0 then 1 else 2) / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ)

/-- The defining formula of `TauCeti.chebyshevCoeff`. -/
theorem chebyshevCoeff_def (f : ℝ → E) (k : ℕ) :
    chebyshevCoeff f k =
      ((if k = 0 then 1 else 2) / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ) :=
  (rfl)

/-- The coefficient `a₀ = π⁻¹ ∫₀^π f(cos θ) dθ`. When `E` is complete and `f ∘ cos` is
interval integrable, this is its mean over `[0, π]`; otherwise it is defined to be `0`. -/
@[simp]
theorem chebyshevCoeff_zero (f : ℝ → E) :
    chebyshevCoeff f 0 = π⁻¹ • ∫ θ in (0 : ℝ)..π, f (Real.cos θ) := by
  simp [chebyshevCoeff_def]

/-- For `k ≠ 0`, the coefficient is `a_k = (2/π) ∫₀^π cos(kθ) f(cos θ) dθ`. -/
theorem chebyshevCoeff_of_ne_zero (f : ℝ → E) {k : ℕ} (hk : k ≠ 0) :
    chebyshevCoeff f k = (2 / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ) := by
  simp [chebyshevCoeff_def, hk]

/-- **The weighted form of the coefficients.** For real `f`, the Chebyshev coefficient is the
integral of `f T_k` against Mathlib's Chebyshev measure `dx/√(1 - x²)` on `(-1, 1]`, times
`c_k/π`. -/
theorem chebyshevCoeff_eq_integral_measureT (f : ℝ → ℝ) (k : ℕ) :
    chebyshevCoeff f k =
      (if k = 0 then 1 else 2) / π * ∫ x, f x * (Chebyshev.T ℝ k).eval x ∂Chebyshev.measureT := by
  rw [chebyshevCoeff_def, Chebyshev.integral_measureT_eq_integral_cos, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [Chebyshev.T_real_cos, mul_comm]

/-- Chebyshev coefficients preserve addition when both weighted integrands are integrable. -/
theorem chebyshevCoeff_add {f g : ℝ → E} (k : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevCoeff (f + g) k = chebyshevCoeff f k + chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def, Pi.add_apply, smul_add, intervalIntegral.integral_add hf hg]

/-- Chebyshev coefficients preserve subtraction when both weighted integrands are integrable. -/
theorem chebyshevCoeff_sub {f g : ℝ → E} (k : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevCoeff (f - g) k = chebyshevCoeff f k - chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def, Pi.sub_apply, smul_sub, intervalIntegral.integral_sub hf hg]

/-- Chebyshev coefficients commute with real scalar multiplication, without integrability
assumptions. -/
theorem chebyshevCoeff_smul (c : ℝ) (f : ℝ → E) (k : ℕ) :
    chebyshevCoeff (c • f) k = c • chebyshevCoeff f k := by
  simp only [chebyshevCoeff_def, Pi.smul_apply, smul_comm _ c, intervalIntegral.integral_smul]

/-- The Chebyshev projection of degree `n`, the truncated Chebyshev series
`f_n = ∑_{k ≤ n} a_k T_k`, with coefficients as defined by `chebyshevCoeff`.
For incomplete `E` this is defined to be the zero function. -/
def chebyshevProj (f : ℝ → E) (n : ℕ) (x : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k

/-- The defining formula of `TauCeti.chebyshevProj`. -/
theorem chebyshevProj_def (f : ℝ → E) (n : ℕ) (x : ℝ) :
    chebyshevProj f n x =
      ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k :=
  (rfl)

/-- The Chebyshev projection of degree `0` is the constant `a₀`. -/
@[simp]
theorem chebyshevProj_zero (f : ℝ → E) (x : ℝ) : chebyshevProj f 0 x = chebyshevCoeff f 0 := by
  simp [chebyshevProj_def]

/-- The Chebyshev projection of degree `n + 1` adds the term `a_{n+1} T_{n+1}`. -/
theorem chebyshevProj_succ (f : ℝ → E) (n : ℕ) (x : ℝ) :
    chebyshevProj f (n + 1) x =
      chebyshevProj f n x + (Chebyshev.T ℝ (n + 1 : ℕ)).eval x • chebyshevCoeff f (n + 1) := by
  rw [chebyshevProj_def, chebyshevProj_def, Finset.sum_range_succ]

/-- Chebyshev projection preserves addition when all the weighted integrands used in the
projection are integrable. -/
theorem chebyshevProj_add {f g : ℝ → E} (n : ℕ)
    (hf : ∀ k ≤ n,
      IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : ∀ k ≤ n,
      IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevProj (f + g) n = chebyshevProj f n + chebyshevProj g n := by
  funext x
  simp only [chebyshevProj_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [chebyshevCoeff_add k (hf k (by simpa using hk)) (hg k (by simpa using hk)), smul_add]

/-- Chebyshev projection preserves subtraction when all the weighted integrands used in the
projection are integrable. -/
theorem chebyshevProj_sub {f g : ℝ → E} (n : ℕ)
    (hf : ∀ k ≤ n,
      IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : ∀ k ≤ n,
      IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevProj (f - g) n = chebyshevProj f n - chebyshevProj g n := by
  funext x
  simp only [chebyshevProj_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [chebyshevCoeff_sub k (hf k (by simpa using hk)) (hg k (by simpa using hk)), smul_sub]

/-- Chebyshev projection commutes with real scalar multiplication. -/
theorem chebyshevProj_smul (c : ℝ) (f : ℝ → E) (n : ℕ) :
    chebyshevProj (c • f) n = c • chebyshevProj f n := by
  funext x
  simp [chebyshevProj_def, chebyshevCoeff_smul, Finset.smul_sum, smul_comm _ c]

/-- The Chebyshev interpolant of degree `n`: the interpolant of `f` in the Chebyshev points
`cos(jπ/n)`, `j ≤ n`, written with the Lagrange basis so that `f` may take values in any real
module. For `n = 0` the only point is `cos 0 = 1` and the interpolant is the constant `f 1`. -/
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

/-- The degree-zero Chebyshev interpolant is the constant value at `1`. -/
@[simp]
theorem chebyshevInterp_zero {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ℝ → M)
    (x : ℝ) : chebyshevInterp f 0 x = f 1 := by
  simp [chebyshevInterp_def, Chebyshev.node, Lagrange.basis_singleton]

/-- Chebyshev interpolation preserves addition in any real module. -/
theorem chebyshevInterp_add {M : Type*} [AddCommMonoid M] [Module ℝ M] (f g : ℝ → M)
    (n : ℕ) : chebyshevInterp (f + g) n = chebyshevInterp f n + chebyshevInterp g n := by
  funext x
  simp [chebyshevInterp_def, smul_add, Finset.sum_add_distrib]

/-- Chebyshev interpolation commutes with real scalar multiplication in any real module. -/
theorem chebyshevInterp_smul {M : Type*} [AddCommMonoid M] [Module ℝ M] (c : ℝ) (f : ℝ → M)
    (n : ℕ) : chebyshevInterp (c • f) n = c • chebyshevInterp f n := by
  funext x
  simp [chebyshevInterp_def, Finset.smul_sum, smul_comm _ c]

/-- Chebyshev interpolation of degree `n` reproduces every real polynomial of degree at most
`n`. -/
theorem chebyshevInterp_eval_of_degree_le {p : ℝ[X]} (n : ℕ) (hp : p.degree ≤ n) :
    chebyshevInterp (fun x ↦ p.eval x) n = fun x ↦ p.eval x := by
  have hdeg : p.degree < (Finset.range (n + 1)).card := by
    simp only [Finset.card_range]
    exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have h := Lagrange.eq_interpolate (Chebyshev.strictAntiOn_node n).injOn hdeg
  funext x
  simpa [chebyshevInterp_def, Lagrange.interpolate_apply, eval_finsetSum, mul_comm] using
    congrArg (fun q : ℝ[X] ↦ q.eval x) h.symm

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
theorem eval_T_node_chebyshevAlias (n k j : ℕ) :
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
  rw [Chebyshev.node, Chebyshev.T_real_cos, Chebyshev.T_real_cos, chebyshevAlias_def,
    ← hr]
  push_cast
  -- `cos (|r| t) = cos (r t)`, and `cos (k t) = cos (r t)` since `k t = r t + qj 2π`
  have habs : Real.cos (|(r : ℝ)| * (j * π / n)) = Real.cos (r * (j * π / n)) := by
    rcases abs_choice (r : ℝ) with h | h <;> rw [h]
    rw [neg_mul, Real.cos_neg]
  have hkt : (k : ℝ) * (j * π / n) =
      r * (j * π / n) + ((q * j : ℤ) : ℝ) * (2 * π) := by
    have hk' := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at hk' ⊢
    rw [hk']
    field_simp
    ring
  rw [habs, hkt, Real.cos_add_int_mul_two_pi]

/-- **Aliasing** (Trefethen, Theorem 4.1 and (4.4)): for `n ≥ 1`, the aliased index of `k` is at
most `n`, and `T_k` agrees with `T_m`, `m = chebyshevAlias n k`, on the `n + 1` Chebyshev
points. -/
theorem eval_T_node_eq_chebyshevAlias {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    chebyshevAlias n k ≤ n ∧ ∀ j ≤ n,
      (Chebyshev.T ℝ k).eval (Chebyshev.node n j) =
        (Chebyshev.T ℝ (chebyshevAlias n k)).eval (Chebyshev.node n j) :=
  ⟨chebyshevAlias_le (by omega) k, fun j _ => eval_T_node_chebyshevAlias n k j⟩

/-- The aliased index of `k ≤ n` is `k` itself. -/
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
  exact (eval_T_node_chebyshevAlias n j 1).symm

/-- The Chebyshev interpolant agrees with `f` at the Chebyshev points `cos(jπ/n)`; every `j : ℕ`
is allowed, since `cos(jπ/n)` is the Chebyshev point of index `chebyshevAlias n j`. -/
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

end TauCeti
