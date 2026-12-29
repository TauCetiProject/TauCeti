/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
-- Proof-only: the nodes `ν / n` lie in `[0, 1]`.
import TauCeti.Data.Nat.Cast.Order.Field

/-!
# Quantitative approximation by Bernstein polynomials

Mathlib proves that the Bernstein approximations `Bₙ f` of a continuous function `f` on `[0, 1]`
converge uniformly to `f` (`bernsteinApproximation_uniform`). This file makes that quantitative
with Popoviciu's estimate `‖Bₙ f - f‖ ≤ (3/2) ω(f, 1/√n)` for `n ≥ 1`, where `ω` is the modulus
of continuity `TauCeti.modulusOfContinuity`.

The proof bounds `|f (k/n) - f x|` by `(1 + √n |x - k/n|) ω(f, 1/√n)`, sums against the
Bernstein basis, which is a probability distribution on the nodes `k/n`, and bounds the first
absolute moment `∑ₖ |x - k/n| bₙₖ(x)` by the square root of the variance `x (1 - x)/n ≤ 1/(4n)`.

For a `K`-Lipschitz function the same first-moment bound gives `‖Bₙ f - f‖ ≤ K / (2√n)`. The
Bernstein polynomials of a Lipschitz function also keep its Lipschitz constant: the derivative of
`∑_{ν ≤ n} c ν • bₙ,ν` is `n` times the Bernstein sum of degree `n - 1` of the forward differences
`c (ν + 1) - c ν` (`bernsteinPolynomial.derivative_sum_smul`), a convex combination of the
difference quotients of the sampled function on `[0, 1]`. Transported to an interval `[a, b]`,
this approximates a Lipschitz function uniformly on `[a, b]` by polynomials whose derivatives on
`[a, b]` are bounded by its Lipschitz constant, the form in which polynomial functional calculus
passes Lipschitz estimates for polynomials to Lipschitz functions.

## Main declarations

* `TauCeti.sum_dist_mul_bernstein_le`: the first absolute moment of the Bernstein basis is at
  most `1/(2√n)`.
* `TauCeti.norm_bernsteinApproximation_sub_le`: Popoviciu's estimate.
* `LipschitzWith.norm_bernsteinApproximation_sub_le`: `‖Bₙ f - f‖ ≤ K / (2√n)` for a
  `K`-Lipschitz `f`.
* `bernsteinPolynomial.eval_sum_smul_le_eval_sum_smul`: the Bernstein operators are monotone.
* `bernsteinPolynomial.abs_eval_derivative_sum_smul_le`: on `[0, 1]` the derivative of a Bernstein
  sum of degree `n` is at most `n` times its largest coefficient difference.
* `TauCeti.eval_bernsteinPoly_eq_bernsteinApproximation`: on `[0, 1]` the Bernstein polynomial
  `TauCeti.bernsteinPoly n f` is Mathlib's Bernstein approximation of `f`.
* `LipschitzOnWith.abs_eval_sum_smul_bernsteinPolynomial_sub_le`,
  `LipschitzOnWith.abs_eval_derivative_sum_smul_bernsteinPolynomial_le`: the Bernstein polynomial
  of a `K`-Lipschitz function on `[0, 1]` is `K / (2√n)`-close to it and has derivative at most
  `K` there.
* `LipschitzOnWith.exists_polynomial_abs_sub_le_and_abs_derivative_le`,
  `LipschitzOnWith.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le`: a `K`-Lipschitz
  function on `[a, b]` is a uniform limit on `[a, b]` of polynomials with derivative at most `K`
  there, at the rate `K (b - a) / (2√n)`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), Theorem 3.6.1.
* Tiberiu Popoviciu, *Sur l'approximation des fonctions convexes d'ordre supérieur*,
  Mathematica (Cluj) 10 (1935), 49–54.
* G. G. Lorentz, *Bernstein Polynomials*, University of Toronto Press, 1953, Chapter 1
  (derivatives of Bernstein polynomials and approximation of Lipschitz functions).
-/

public section

open scoped unitInterval NNReal Polynomial Topology

namespace TauCeti

/-- The first absolute moment of the Bernstein basis about `x` is at most `1/(2√n)`:
`∑ₖ |k/n - x| bₙₖ(x) ≤ 1/(2√n)`. It is the square root of the bound `1/(4n)` on the variance
`bernstein.variance`. -/
theorem sum_dist_mul_bernstein_le {n : ℕ} (hn : n ≠ 0) (x : I) :
    ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x ≤ 1 / (2 * √n) := by
  set S := ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg dist_nonneg bernstein_nonneg
  -- Cauchy–Schwarz with the weights `bₙₖ(x)`, which sum to `1`.
  have hCS : S ^ 2 ≤ (x : ℝ) * (1 - x) / n := by
    rw [← bernstein.variance hn x, ← one_mul (∑ k : Fin (n + 1), _),
      ← bernstein.probability n x]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ bernstein_nonneg)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) bernstein_nonneg) fun k _ ↦ le_of_eq ?_
    rw [Subtype.dist_eq, Real.dist_eq, mul_pow, sq_abs]
    ring
  have hx : (x : ℝ) * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
  have hn' : (0 : ℝ) < n := by positivity
  have hsq : S ^ 2 ≤ (1 / (2 * √n)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn'.le]
    calc S ^ 2 ≤ (x : ℝ) * (1 - x) / n := hCS
      _ ≤ 1 / 4 / n := by gcongr
      _ = 1 ^ 2 / (2 ^ 2 * n) := by ring
  exact (sq_le_sq₀ hS (by positivity)).1 hsq

/-- **Popoviciu's estimate** for the rate of the Bernstein polynomials: for `f` continuous on
`[0, 1]` and `n ≥ 1`, `‖Bₙ f - f‖ ≤ (3/2) ω(f, 1/√n)`. -/
theorem norm_bernsteinApproximation_sub_le (f : C(I, ℝ)) {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinApproximation n f - f‖ ≤ 3 / 2 * modulusOfContinuity f (1 / √n) := by
  have hω := modulusOfContinuity_nonneg f (1 / √n)
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  -- Each node contributes at most `(1 + √n |x - k/n|) ω(f, 1/√n)`.
  have hterm (k : Fin (n + 1)) : dist (f (bernstein.z k)) (f x) ≤
      (1 + √n * dist (bernstein.z k) x) * modulusOfContinuity f (1 / √n) := by
    refine (dist_le_modulusOfContinuity f (le_of_eq ?_)).trans
      (modulusOfContinuity_mul_le (convex_Icc 0 1) f (by positivity) _)
    field_simp
  have hsum : bernsteinApproximation n f x - f x =
      ∑ k : Fin (n + 1), bernstein n k x * (f (bernstein.z k) - f x) := by
    simp only [bernsteinApproximation.apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, bernstein.probability, one_mul]
  rw [sub_apply, Real.norm_eq_abs, hsum]
  calc |∑ k : Fin (n + 1), bernstein n k x * (f (bernstein.z k) - f x)|
      ≤ ∑ k : Fin (n + 1), bernstein n k x * dist (f (bernstein.z k)) (f x) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg bernstein_nonneg, Real.dist_eq]
    _ ≤ ∑ k : Fin (n + 1), bernstein n k x *
          ((1 + √n * dist (bernstein.z k) x) * modulusOfContinuity f (1 / √n)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) bernstein_nonneg
    _ = ∑ k : Fin (n + 1), (bernstein n k x * modulusOfContinuity f (1 / √n) +
          √n * modulusOfContinuity f (1 / √n) * (dist (bernstein.z k) x * bernstein n k x)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 + √n * ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x) *
          modulusOfContinuity f (1 / √n) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, bernstein.probability]
        ring
    _ ≤ 3 / 2 * modulusOfContinuity f (1 / √n) := by
        have h := mul_le_mul_of_nonneg_left (sum_dist_mul_bernstein_le hn x) hsqrt.le
        rw [show √(n : ℝ) * (1 / (2 * √n)) = 1 / 2 by field_simp] at h
        gcongr
        linarith

end TauCeti

/-! ### Lipschitz functions and derivatives of Bernstein polynomials -/

/-- For a `K`-Lipschitz function `f` on `[0, 1]` and `n ≥ 1`, `‖Bₙ f - f‖ ≤ K / (2√n)`. -/
theorem LipschitzWith.norm_bernsteinApproximation_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : C(I, E)} {K : ℝ≥0} (hf : LipschitzWith K f) {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinApproximation n f - f‖ ≤ K / (2 * √n) := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  have hsum : bernsteinApproximation n f x - f x =
      ∑ k : Fin (n + 1), bernstein n k x • (f (bernstein.z k) - f x) := by
    simp only [bernsteinApproximation.apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      bernstein.probability, one_smul]
  rw [sub_apply, hsum]
  calc ‖∑ k : Fin (n + 1), bernstein n k x • (f (bernstein.z k) - f x)‖
      ≤ ∑ k : Fin (n + 1), K * (dist (bernstein.z k) x * bernstein n k x) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg bernstein_nonneg, ← dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) bernstein_nonneg).trans_eq (by ring)
    _ = K * ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x := by
        rw [Finset.mul_sum]
    _ ≤ K * (1 / (2 * √n)) := by gcongr; exact TauCeti.sum_dist_mul_bernstein_le hn x
    _ = K / (2 * √n) := mul_one_div _ _

/-- The Bernstein basis function `bernstein n ν` on `[0, 1]` is the evaluation of the Bernstein
basis polynomial `bₙ,ν`. -/
theorem TauCeti.bernstein_apply_eq_eval (n ν : ℕ) (x : I) :
    bernstein n ν x = (bernsteinPolynomial ℝ n ν).eval (x : ℝ) := by
  rw [bernstein, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]

/-- **Monotonicity of the Bernstein operators**: if `f ≤ g` on `[0, 1]`, then the Bernstein
polynomials `∑_{ν ≤ n} f (ν / n) • bₙ,ν` of `f` are at most those of `g` on `[0, 1]`. -/
theorem bernsteinPolynomial.eval_sum_smul_le_eval_sum_smul {f g : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ ν ∈ Finset.range (n + 1), f (ν / n) • bernsteinPolynomial ℝ n ν).eval x ≤
      (∑ ν ∈ Finset.range (n + 1), g (ν / n) • bernsteinPolynomial ℝ n ν).eval x := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
  exact Finset.sum_le_sum fun ν hν ↦ mul_le_mul_of_nonneg_right
    (h _ (Nat.cast_div_mem_Icc (Finset.mem_range_succ_iff.1 hν)))
    (bernsteinPolynomial.eval_nonneg n ν hx.1 hx.2)

/-- On `[0, 1]` the Bernstein polynomial of a function `f : ℝ → ℝ` agrees with Mathlib's Bernstein
approximation of any continuous function `g` on `[0, 1]` that `f` extends. -/
theorem TauCeti.eval_bernsteinPoly_eq_bernsteinApproximation (n : ℕ) {f : ℝ → ℝ} {g : C(I, ℝ)}
    (h : ∀ y : I, f y = g y) (x : I) :
    (bernsteinPoly n f).eval (x : ℝ) = bernsteinApproximation n g x := by
  simp only [bernsteinApproximation.apply, bernsteinPoly_eq_sum_smul, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, ← Fin.sum_univ_eq_sum_range
      (fun ν ↦ f (ν / n) * (bernsteinPolynomial ℝ n ν).eval (x : ℝ)) (n + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← h, bernstein_apply_eq_eval, mul_comm, bernstein.z]

/-- On `[0, 1]` the derivative of a Bernstein sum `∑_{ν ≤ n} c ν • bₙ,ν` of degree `n` is at most
`n L` in absolute value when consecutive coefficients differ by at most `L`. -/
theorem bernsteinPolynomial.abs_eval_derivative_sum_smul_le {n : ℕ} {c : ℕ → ℝ} {L : ℝ}
    (hc : ∀ ν < n, |c (ν + 1) - c ν| ≤ L) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(Polynomial.derivative
        (∑ ν ∈ Finset.range (n + 1), c ν • bernsteinPolynomial ℝ n ν)).eval x| ≤ n * L := by
  rcases n with _ | n
  · simp [bernsteinPolynomial]
  have hb (ν : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n ν).eval x :=
    bernsteinPolynomial.eval_nonneg n ν hx.1 hx.2
  have hsum : ∑ ν ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n ν).eval x = 1 := by
    simpa [Polynomial.eval_finsetSum] using
      congr_arg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  rw [bernsteinPolynomial.derivative_sum_smul, Polynomial.eval_smul, Polynomial.eval_finsetSum,
    nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_add_one]
  gcongr
  calc |∑ ν ∈ Finset.range (n + 1), ((c (ν + 1) - c ν) • bernsteinPolynomial ℝ n ν).eval x|
      ≤ ∑ ν ∈ Finset.range (n + 1), L * (bernsteinPolynomial ℝ n ν).eval x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν hν ↦ ?_)
        rw [Polynomial.eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hb ν)]
        exact mul_le_mul_of_nonneg_right (hc ν (by simpa using hν)) (hb ν)
    _ = L := by rw [← Finset.mul_sum, hsum, mul_one]

/-- The Bernstein polynomial `∑_{ν ≤ n} f (ν / n) • bₙ,ν` of a function `f` that is `K`-Lipschitz on
`[0, 1]` is within `K / (2√n)` of `f` on `[0, 1]`, for `n ≥ 1`. -/
theorem LipschitzOnWith.abs_eval_sum_smul_bernsteinPolynomial_sub_le {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Set.Icc 0 1)) {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ ν ∈ Finset.range (n + 1), f (ν / n) • bernsteinPolynomial ℝ n ν).eval x - f x| ≤
      K / (2 * √n) := by
  let g : C(I, ℝ) := ⟨fun y ↦ f y,
    hf.continuousOn.comp_continuous continuous_subtypeVal Subtype.property⟩
  have hgx : g ⟨x, hx⟩ = f x := by simp [g]
  have hBx : (∑ ν ∈ Finset.range (n + 1), f (ν / n) • bernsteinPolynomial ℝ n ν).eval x =
      bernsteinApproximation n g ⟨x, hx⟩ := by
    rw [← TauCeti.bernsteinPoly_eq_sum_smul]
    exact TauCeti.eval_bernsteinPoly_eq_bernsteinApproximation n (fun _ ↦ rfl) ⟨x, hx⟩
  rw [hBx, ← hgx, ← Real.norm_eq_abs, ← sub_apply]
  exact ((bernsteinApproximation n g - g).norm_coe_le_norm _).trans
    (hf.to_restrict.norm_bernsteinApproximation_sub_le hn)

/-- The Bernstein polynomial `∑_{ν ≤ n} f (ν / n) • bₙ,ν` of a function `f` that is `K`-Lipschitz on
`[0, 1]` has derivative at most `K` in absolute value on `[0, 1]`: the derivative is a convex
combination of the difference quotients of `f` at consecutive nodes. -/
theorem LipschitzOnWith.abs_eval_derivative_sum_smul_bernsteinPolynomial_le {f : ℝ → ℝ}
    {K : ℝ≥0} (hf : LipschitzOnWith K f (Set.Icc 0 1)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(Polynomial.derivative
        (∑ ν ∈ Finset.range (n + 1), f (ν / n) • bernsteinPolynomial ℝ n ν)).eval x| ≤ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bernsteinPolynomial]
  have hn' : (0 : ℝ) < n := by positivity
  -- consecutive nodes are `1 / n` apart, so the coefficients differ by at most `K / n`
  have hc : ∀ ν < n, |f ((ν + 1 : ℕ) / n) - f (ν / n)| ≤ K / n := by
    intro ν hν
    have hnode {k : ℕ} (hk : k ≤ n) : (k / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hn'.le⟩
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ (hnode hν) _ (hnode hν.le)).trans_eq ?_
    have hsub : ((ν + 1 : ℕ) / n : ℝ) - ν / n = 1 / n := by push_cast; ring
    have hdist : dist ((ν + 1 : ℕ) / n : ℝ) (ν / n) = 1 / n := by
      rw [Real.dist_eq, hsub, abs_of_pos (by positivity)]
    rw [hdist, mul_one_div]
  refine (bernsteinPolynomial.abs_eval_derivative_sum_smul_le
    (c := fun ν : ℕ ↦ f (ν / n)) hc hx).trans_eq ?_
  field_simp

/-- **Polynomial approximation of a Lipschitz function with controlled derivative.** A function
`F` that is `K`-Lipschitz on `[a, b]` is the uniform limit on `[a, b]` of polynomials whose
derivatives are bounded by `K` there, at the rate `K (b - a) / (2√n)`.

The `n`-th polynomial is the Bernstein approximation of `F` on `[a, b]`. -/
theorem LipschitzOnWith.exists_polynomial_abs_sub_le_and_abs_derivative_le {F : ℝ → ℝ} {K : ℝ≥0}
    {a b : ℝ} (hF : LipschitzOnWith K F (Set.Icc a b)) :
    ∃ q : ℕ → ℝ[X],
      (∀ n ≠ 0, ∀ s ∈ Set.Icc a b, |(q n).eval s - F s| ≤ K * (b - a) / (2 * √n)) ∧
      ∀ n, ∀ s ∈ Set.Icc a b, |(q n).derivative.eval s| ≤ K := by
  rcases le_or_gt b a with hba | hab
  · -- `[a, b]` has at most one point: take the constant polynomial `F a`
    refine ⟨fun _ ↦ Polynomial.C (F a), fun n _ s hs ↦ ?_, fun n s _ ↦ by simp⟩
    have hsa : s = a := le_antisymm (hs.2.trans hba) hs.1
    have hba' : b = a := le_antisymm hba (hs.1.trans hs.2)
    simp [hsa, hba']
  set ℓ := b - a
  have hℓ0 : 0 < ℓ := sub_pos.2 hab
  -- pull `F` back along the affine parametrization `y ↦ a + ℓ y` of `[a, b]` by `[0, 1]`
  have hmem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : a + ℓ * y ∈ Set.Icc a b :=
    ⟨le_add_of_nonneg_right (mul_nonneg hℓ0.le hy.1), by nlinarith [hy.2]⟩
  have hK : ((K * ℓ.toNNReal : ℝ≥0) : ℝ) = K * ℓ := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hℓ0.le]
  have hf : LipschitzOnWith (K * ℓ.toNNReal) (fun y ↦ F (a + ℓ * y)) (Set.Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      refine (hF.dist_le_mul _ (hmem hy) _ (hmem hz)).trans_eq ?_
      -- the affine map scales distances by `ℓ`
      have hsub : a + ℓ * y - (a + ℓ * z) = ℓ * (y - z) := by ring
      have hdist : dist (a + ℓ * y) (a + ℓ * z) = ℓ * dist y z := by
        rw [Real.dist_eq, Real.dist_eq, hsub, abs_mul, abs_of_pos hℓ0]
      rw [hdist, hK]
      ring
  let p (n : ℕ) : ℝ[X] :=
    ∑ ν ∈ Finset.range (n + 1), F (a + ℓ * (ν / n)) • bernsteinPolynomial ℝ n ν
  let r : ℝ[X] := Polynomial.C ℓ⁻¹ * (Polynomial.X - Polynomial.C a)
  have hr_eval (s : ℝ) : r.eval s = ℓ⁻¹ * (s - a) := by simp [r]
  have hr {s : ℝ} (hs : s ∈ Set.Icc a b) : r.eval s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hr_eval]
    exact ⟨by have := hs.1; positivity, by rw [inv_mul_le_one₀ hℓ0]; linarith [hs.2]⟩
  refine ⟨fun n ↦ (p n).comp r, fun n hn s hs ↦ ?_, fun n s hs ↦ ?_⟩
  · have hFs : F s = F (a + ℓ * r.eval s) := by
      rw [hr_eval, mul_inv_cancel_left₀ hℓ0.ne', add_sub_cancel]
    have h := hf.abs_eval_sum_smul_bernsteinPolynomial_sub_le hn (hr hs)
    rw [hK] at h
    rwa [Polynomial.eval_comp, hFs]
  · have hr' : (Polynomial.derivative r).eval s = ℓ⁻¹ := by simp [r]
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, abs_mul, hr',
      abs_of_pos (inv_pos.2 hℓ0), inv_mul_le_iff₀ hℓ0]
    have h := hf.abs_eval_derivative_sum_smul_bernsteinPolynomial_le n (hr hs)
    rw [hK] at h
    exact h.trans_eq (mul_comm _ _)

/-- A function `F` that is `K`-Lipschitz on `[a, b]` is the uniform limit on `[a, b]` of a sequence
of polynomials whose derivatives are bounded by `K` on `[a, b]`. -/
theorem LipschitzOnWith.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le {F : ℝ → ℝ}
    {K : ℝ≥0} {a b : ℝ} (hF : LipschitzOnWith K F (Set.Icc a b)) :
    ∃ q : ℕ → ℝ[X], TendstoUniformlyOn (fun n s ↦ (q n).eval s) F Filter.atTop (Set.Icc a b) ∧
      ∀ n, ∀ s ∈ Set.Icc a b, |(q n).derivative.eval s| ≤ K := by
  obtain ⟨q, happrox, hderiv⟩ := hF.exists_polynomial_abs_sub_le_and_abs_derivative_le
  refine ⟨q, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_, hderiv⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ K * (b - a) / (2 * √n)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <|
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  filter_upwards [hlim.eventually (gt_mem_nhds hε), Filter.eventually_ne_atTop 0]
    with n hn hn0 s hs
  rw [dist_comm, Real.dist_eq]
  exact (happrox n hn0 s hs).trans_lt hn
