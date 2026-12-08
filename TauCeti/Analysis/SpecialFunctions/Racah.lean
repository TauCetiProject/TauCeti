/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.SpecialFunctions.Hahn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Racah polynomials

The Racah polynomial of degree `n` is the terminating balanced hypergeometric sum
(DLMF 18.26.3)

`R_n(λ(y); α, β, γ, δ) = ₄F₃(-n, n + α + β + 1, -y, y + γ + δ + 1; α + 1, β + δ + 1, γ + 1; 1)`,

with `λ(y) = y (y + γ + δ + 1)`. Here it is a function of the real variable `y`; it depends on
`y` only through `λ(y)`, since the reflection `y ↦ -y - γ - δ - 1`, which fixes `λ(y)`, exchanges
the two upper parameters `-y` and `y + γ + δ + 1`. The Racah polynomials are the top family of
the discrete Askey scheme, and at integral parameters they are, up to explicit factors, the
6-j symbols of `SU(2)` read as functions of one intermediate spin [Vilenkin–Klimyk, §8.5.4].

Letting `δ → ∞` with `γ = -N - 1` gives the Hahn polynomials (DLMF 18.26.10): in each term of the
sum, the two factors that involve `δ`, `(y + γ + δ + 1)ₖ` above and `(β + δ + 1)ₖ` below, have
ratio tending to `1`, and the remaining factors are those of the Hahn polynomial `Q_n(y; α, β, N)`.

As for `TauCeti.hahn`, the definition is total: it is `List.terminatingSum`, in which a term with
a vanishing denominator has the value `0`.

## Main definitions

* `TauCeti.racahPolynomial n α β γ δ y`: the Racah polynomial `R_n(λ(y); α, β, γ, δ)`.

## Main results

* `TauCeti.racahPolynomial_eq_sum`: the terminating sum written with `ascPochhammer`.
* `TauCeti.racahPolynomial_reflect`: invariance under `y ↦ -y - γ - δ - 1`.
* `TauCeti.racahPolynomial_degree_zero`, `TauCeti.racahPolynomial_degree_one`: `R₀ = 1` and
  `R₁(λ(y)) = 1 + (α + β + 2) y (y + γ + δ + 1) / ((α + 1) (β + δ + 1) (γ + 1))`.
* `TauCeti.racahPolynomial_zero_right`: `R_n(λ(0)) = 1`.
* `TauCeti.tendsto_ascPochhammer_eval_add_div`: `(t + a)ₖ / (t + b)ₖ → 1` as `t → ∞`.
* `TauCeti.tendsto_racahPolynomial_hahn`: `R_n(λ(x); α, β, -N - 1, δ) → Q_n(x; α, β, N)` as
  `δ → ∞` (DLMF 18.26.10).

## References

* NIST *Digital Library of Mathematical Functions*, 18.26.3 and 18.26.10,
  <https://dlmf.nist.gov/18.26>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.5.4, pp. 552–553.

The name and the argument order of the Racah polynomial, and the statement of the limit, follow
the prior formalization lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>,
Apache-2.0), files `SFVK/ClebschGordan/Basic/Polynomials.lean` and
`SFVK/ClebschGordan/Polynomials.lean`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Topology

namespace TauCeti

/-- **The Racah polynomial** `R_n(λ(y); α, β, γ, δ) = ₄F₃(-n, n + α + β + 1, -y, y + γ + δ + 1;
α + 1, β + δ + 1, γ + 1; 1)` with `λ(y) = y (y + γ + δ + 1)` (DLMF 18.26.3), as a function of the
real variable `y`, by the terminating sum. A term whose denominator
`(α + 1)ₖ (β + δ + 1)ₖ (γ + 1)ₖ k!` vanishes has the value `0`. -/
def racahPolynomial (n : ℕ) (α β γ δ y : ℝ) : ℝ :=
  List.terminatingSum [-(n : ℝ), n + α + β + 1, -y, y + γ + δ + 1] [α + 1, β + δ + 1, γ + 1] n

/-- The Racah polynomial as a terminating hypergeometric sum. -/
theorem racahPolynomial_def (n : ℕ) (α β γ δ y : ℝ) :
    racahPolynomial n α β γ δ y =
      List.terminatingSum [-(n : ℝ), n + α + β + 1, -y, y + γ + δ + 1]
        [α + 1, β + δ + 1, γ + 1] n :=
  (rfl)

/-- The Racah polynomial written out with rising factorials:
`R_n(λ(y)) = Σ_{k ≤ n} (-n)ₖ (n + α + β + 1)ₖ (-y)ₖ (y + γ + δ + 1)ₖ /
((α + 1)ₖ (β + δ + 1)ₖ (γ + 1)ₖ k!)`. -/
theorem racahPolynomial_eq_sum (n : ℕ) (α β γ δ y : ℝ) :
    racahPolynomial n α β γ δ y =
      ∑ k ∈ range (n + 1),
        (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) *
            (ascPochhammer ℝ k).eval (-y) * (ascPochhammer ℝ k).eval (y + γ + δ + 1) /
          ((ascPochhammer ℝ k).eval (α + 1) * (ascPochhammer ℝ k).eval (β + δ + 1) *
            (ascPochhammer ℝ k).eval (γ + 1) * k.factorial) := by
  simp [racahPolynomial_def, List.terminatingSum_def, mul_assoc]

/-- **The Racah polynomial is a function of `λ(y) = y (y + γ + δ + 1)`**: it is invariant under
the reflection `y ↦ -y - γ - δ - 1`, which fixes `λ(y)` and exchanges the upper parameters `-y`
and `y + γ + δ + 1`. -/
theorem racahPolynomial_reflect (n : ℕ) (α β γ δ y : ℝ) :
    racahPolynomial n α β γ δ (-y - γ - δ - 1) = racahPolynomial n α β γ δ y := by
  simp only [racahPolynomial_eq_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show -(-y - γ - δ - 1) = y + γ + δ + 1 by ring, show -y - γ - δ - 1 + γ + δ + 1 = -y by ring,
    mul_right_comm _ ((ascPochhammer ℝ k).eval (y + γ + δ + 1))]

/-- The Racah polynomial of degree zero is `1`. -/
@[simp]
theorem racahPolynomial_degree_zero (α β γ δ y : ℝ) : racahPolynomial 0 α β γ δ y = 1 := by
  rw [racahPolynomial_def, Nat.cast_zero, List.terminatingSum_zero]

/-- The Racah polynomial of degree one:
`R₁(λ(y)) = 1 + (α + β + 2) y (y + γ + δ + 1) / ((α + 1) (β + δ + 1) (γ + 1))`. -/
theorem racahPolynomial_degree_one (α β γ δ y : ℝ) :
    racahPolynomial 1 α β γ δ y =
      1 + (α + β + 2) * y * (y + γ + δ + 1) / ((α + 1) * (β + δ + 1) * (γ + 1)) := by
  rw [racahPolynomial_eq_sum]
  simp [sum_range_succ]
  ring

/-- The Racah polynomials take the value `1` at `y = 0`, where `λ(y) = 0`. -/
@[simp]
theorem racahPolynomial_zero_right (n : ℕ) (α β γ δ : ℝ) : racahPolynomial n α β γ δ 0 = 1 := by
  rw [racahPolynomial_eq_sum, sum_range_succ', sum_eq_zero fun k _ ↦ by simp]
  simp

/-- A ratio of two rising factorials of the same length with shifted arguments tends to `1`:
`(t + a)ₖ / (t + b)ₖ → 1` as `t → ∞`, in an ordered field with the order topology. -/
theorem tendsto_ascPochhammer_eval_add_div {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] (k : ℕ) (a b : 𝕜) :
    Tendsto (fun t : 𝕜 ↦ (ascPochhammer 𝕜 k).eval (t + a) / (ascPochhammer 𝕜 k).eval (t + b))
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- the new factors `(t + a + k) / (t + b + k) = 1 + (a - b) / (t + b + k)` tend to `1`
    have hlin : Tendsto (fun t : 𝕜 ↦ (t + a + k) / (t + b + k)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := a - b)).div_atTop
        (tendsto_atTop_add_const_right _ (k : 𝕜) (tendsto_atTop_add_const_right _ b tendsto_id))
      rw [← add_zero (1 : 𝕜)]
      refine (h.const_add 1).congr' ?_
      filter_upwards [eventually_gt_atTop (-b - k)] with t ht
      have ht' : t + b + k ≠ 0 := by linarith
      rw [id_eq]
      field_simp
      ring
    simpa [ascPochhammer_succ_eval, mul_div_mul_comm] using ih.mul hlin

/-- **Hahn polynomials as limits of Racah polynomials** (DLMF 18.26.10):
`R_n(λ(x); α, β, -N - 1, δ) → Q_n(x; α, β, N)` as `δ → ∞`, for all real `α`, `β`, `x`. -/
theorem tendsto_racahPolynomial_hahn (N n : ℕ) (α β x : ℝ) :
    Tendsto (fun δ ↦ racahPolynomial n α β (-(N : ℝ) - 1) δ x) atTop
      (𝓝 (hahn N n α β x)) := by
  simp only [racahPolynomial_eq_sum, hahn_eq_sum]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  -- the `k`-th term is that of the Hahn polynomial times `(δ + (x - N))ₖ / (δ + (β + 1))ₖ`
  have h := (tendsto_const_nhds (x := (ascPochhammer ℝ k).eval (-(n : ℝ)) *
      (ascPochhammer ℝ k).eval (n + α + β + 1) * (ascPochhammer ℝ k).eval (-x) /
      ((ascPochhammer ℝ k).eval (α + 1) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
        k.factorial))).mul (tendsto_ascPochhammer_eval_add_div k (x - N) (β + 1))
  rw [mul_one] at h
  refine h.congr fun δ ↦ ?_
  rw [show x + (-(N : ℝ) - 1) + δ + 1 = δ + (x - N) by ring, show β + δ + 1 = δ + (β + 1) by ring,
    show -(N : ℝ) - 1 + 1 = -N by ring]
  ring

end TauCeti
