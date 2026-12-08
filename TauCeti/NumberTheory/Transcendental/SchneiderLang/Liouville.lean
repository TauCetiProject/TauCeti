/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Transcendental.Baker.MDeriv
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.NumberTheory.Height.Evaluation
import TauCeti.NumberTheory.Height.FundamentalInequality

/-!
# Liouville's lower bound for the derivatives of Schneider–Lang auxiliary functions

Let `x₁, …, x_{d₁} ∈ ℂⁿ` and `y₁, …, yₙ ∈ ℂⁿ`, and consider an integer combination

`F(z) = ∑_λ p_λ z^{τ_λ} exp((t_λ x) · z)`,  `t_λ x = ∑ᵢ t_{λ,i} xᵢ`,

of exponential monomials with natural exponents `τ_λ ∈ ℕⁿ` and natural frequency multipliers
`t_λ ∈ ℕ^{d₁}`. Suppose that the coordinates of the `xᵢ`, the numbers `exp(xᵢ · yⱼ)`, and the
coordinates `y_{j,v}` in every direction `v` in which some `τ_λ` is nonzero, are the images of
elements of a number field `K` under an embedding `φ : K →+* ℂ`. By the Leibniz rule
(`TauCeti.Baker.mDeriv_monomial_mul_exp`) the mixed partial derivative `D^σ F` at a point
`s y = ∑ⱼ sⱼ yⱼ` with `s ∈ ℕⁿ` is the image under `φ` of the value at these algebraic numbers of
an integer polynomial

`∑_λ p_λ ∏_v (∑_k C(σ_v, k) τ_{λ,v} ⋯ (τ_{λ,v} - k + 1) (s y)_v ^ (τ_{λ,v} - k)
  (t_λ x)_v ^ (σ_v - k)) ∏_{i,j} exp(xᵢ · yⱼ) ^ (t_{λ,i} sⱼ)`.

Its partial degrees are at most `‖σ‖ = ∑_v σ_v` in the coordinates of the `xᵢ`, at most `D` in
the coordinates of the `yⱼ` when every `‖τ_λ‖ ≤ D`, and at most `T S` in the `exp(xᵢ · yⱼ)` when
every `t_{λ,i} ≤ T` and `sⱼ ≤ S`. Its length is at most
`(∑_λ |p_λ|) (1 + d₁ T) ^ ‖σ‖ (1 + n S + ‖σ‖) ^ D`
(`Nat.sum_range_choose_mul_descFactorial_mul_pow_mul_pow_le`). The height bound for values of
integer polynomials (`Height.logHeight₁_aeval_le`) and Liouville's inequality at the place of
`φ` then bound a nonzero `D^σ F(s y)` from below
(`TauCeti.SchneiderLang.le_log_norm_mDeriv`).

For the auxiliary functions of the Schneider–Lang criterion, with `τ_λ` bounded coordinatewise
by `T₀`, `t_λ` by `T₁ ≥ 2`, at most `(T₀ + 1) ^ n (T₁ + 1) ^ d₁` terms, coefficients
`|p_λ| ≤ e ^ N` and grid points with `sⱼ < S₁`, this becomes Waldschmidt's estimate (4.14):
there is a constant `c₁ ≥ 1` depending only on the fixed data such that every nonzero
`D^σ F(s y)` satisfies

`log |D^σ F(s y)| ≥ -c₁ (N + ‖σ‖ log T₁ + T₀ log (S₁ + ‖σ‖) + T₁ S₁)`

(`TauCeti.SchneiderLang.exists_le_log_norm_mDeriv`). It is the arithmetic input of the proof:
compared with an analytic upper bound, it forces the derivatives of the auxiliary function to
vanish on a grid.

## Main results

* `TauCeti.SchneiderLang.le_log_norm_mDeriv`: the explicit lower bound.
* `TauCeti.SchneiderLang.exists_le_log_norm_mDeriv`: Waldschmidt's form (4.14), with a constant
  `c₁` uniform in `T₀`, `T₁`, `S₁`, `N`, the coefficients, the derivative order and the grid
  point.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326,
  Springer (2000), §4.4, Lemma 4.9, and §4.6, the estimate (4.14).
-/

public section

open Finset MvPolynomial Height
open TauCeti.Baker

namespace TauCeti.SchneiderLang

universe u

variable {n d₁ : ℕ} {Λ : Type*} [Fintype Λ]

/-! ### The derivatives at grid points -/

/-- The Leibniz expansion of the derivative of an exponential polynomial at a grid point. -/
private theorem mDeriv_sum_mul_prod_pow_mul_cexp_eq (x : Fin d₁ → Fin n → ℂ)
    (y : Fin n → Fin n → ℂ) (τ : Λ → Fin n → ℕ) (t : Λ → Fin d₁ → ℕ) (c : Λ → ℂ)
    (σ s : Fin n → ℕ) :
    mDeriv σ (fun z ↦ ∑ a, c a * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) =
      ∑ a, c a * ((∏ v, ∑ k ∈ range (σ v + 1),
        ((σ v).choose k * (τ a v).descFactorial k : ℂ) *
          (∑ j, (s j : ℂ) * y j v) ^ (τ a v - k) * (∑ i, (t a i : ℂ) * x i v) ^ (σ v - k)) *
        ∏ i, ∏ j, Complex.exp (∑ v, x i v * y j v) ^ (t a i * s j)) := by
  have hF : (fun z ↦ ∑ a, c a * ((∏ v, z v ^ τ a v) *
      Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) =
      ∑ a, fun z ↦ c a * ((∏ v, z v ^ τ a v) *
        Complex.exp ((fun v ↦ ∑ i, (t a i : ℂ) * x i v) ⬝ᵥ z)) := by
    ext z
    simp [Finset.sum_apply, dotProduct]
  rw [hF, mDeriv_sum _ (fun a _ ↦ by simp only [dotProduct]; fun_prop) σ, Finset.sum_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mDeriv_const_mul, mDeriv_monomial_mul_exp]
  have hζ (v : Fin n) : (∑ j, (s j : ℂ) • y j) v = ∑ j, (s j : ℂ) * y j v := by
    simp [Finset.sum_apply]
  simp_rw [hζ, ← Complex.exp_natCast_mul, ← Complex.exp_sum, dotProduct, hζ]
  congr 3
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  push_cast
  ring

/-! ### The integer polynomial -/

/-- The variables of the integer polynomial: the coordinates `x i v` of the generators, the
coordinates `y j v` of the grid directions, and the values `exp (x i · y j)`. -/
private abbrev Var (d₁ n : ℕ) := (Fin d₁ × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin d₁ × Fin n)

/-- The coordinate `v` of the frequency `∑ i, t i • x i`. -/
private noncomputable def wPoly (t : Fin d₁ → ℕ) (v : Fin n) : MvPolynomial (Var d₁ n) ℤ :=
  ∑ i, C (t i : ℤ) * X (.inl (i, v))

/-- The coordinate `v` of the grid point `∑ j, s j • y j`. -/
private noncomputable def zPoly (d₁ : ℕ) (s : Fin n → ℕ) (v : Fin n) :
    MvPolynomial (Var d₁ n) ℤ :=
  ∑ j, C (s j : ℤ) * X (.inr (.inl (j, v)))

/-- The exponential factor `∏ i, ∏ j, exp (x i · y j) ^ (t i * s j)`. -/
private noncomputable def aPoly (t : Fin d₁ → ℕ) (s : Fin n → ℕ) : MvPolynomial (Var d₁ n) ℤ :=
  ∏ i, ∏ j, X (.inr (.inr (i, j))) ^ (t i * s j)

/-- The polynomial factor of the Leibniz expansion of `D^σ (z ^ τ exp ((t x) · z))`. -/
private noncomputable def gPoly (σ τ s : Fin n → ℕ) (t : Fin d₁ → ℕ) :
    MvPolynomial (Var d₁ n) ℤ :=
  ∏ v, ∑ k ∈ range (σ v + 1), C ((σ v).choose k * (τ v).descFactorial k : ℤ) *
    zPoly d₁ s v ^ (τ v - k) * wPoly t v ^ (σ v - k)

/-- The integer polynomial whose value is `D^σ F (s y)`. -/
private noncomputable def valuePoly (τ : Λ → Fin n → ℕ) (t : Λ → Fin d₁ → ℕ) (p : Λ → ℤ)
    (σ s : Fin n → ℕ) : MvPolynomial (Var d₁ n) ℤ :=
  ∑ a, C (p a) * (gPoly σ (τ a) s (t a) * aPoly (t a) s)

/-- The point of `K` at which `valuePoly` is evaluated. -/
private def varPoint {K : Type*} (xK : Fin d₁ → Fin n → K) (yK : Fin n → Fin n → K)
    (αK : Fin d₁ → Fin n → K) : Var d₁ n → K :=
  Sum.elim (fun q ↦ xK q.1 q.2) (Sum.elim (fun q ↦ yK q.1 q.2) (fun q ↦ αK q.1 q.2))

/-- Under `φ`, the value of `valuePoly` is the Leibniz expansion of `D^σ F (s y)`. -/
private theorem map_aeval_valuePoly {K : Type*} [Field K] (φ : K →+* ℂ)
    {x : Fin d₁ → Fin n → ℂ} {xK : Fin d₁ → Fin n → K} (hx : ∀ i v, φ (xK i v) = x i v)
    {y : Fin n → Fin n → ℂ} {yK : Fin n → Fin n → K} {αK : Fin d₁ → Fin n → K}
    (hα : ∀ i j, φ (αK i j) = Complex.exp (∑ v, x i v * y j v))
    {τ : Λ → Fin n → ℕ} (hy : ∀ a v, τ a v ≠ 0 → ∀ j, φ (yK j v) = y j v)
    (t : Λ → Fin d₁ → ℕ) (p : Λ → ℤ) (σ s : Fin n → ℕ) :
    φ (aeval (varPoint xK yK αK) (valuePoly τ t p σ s)) =
      ∑ a, (p a : ℂ) * ((∏ v, ∑ k ∈ range (σ v + 1),
        ((σ v).choose k * (τ a v).descFactorial k : ℂ) *
          (∑ j, (s j : ℂ) * y j v) ^ (τ a v - k) * (∑ i, (t a i : ℂ) * x i v) ^ (σ v - k)) *
        ∏ i, ∏ j, Complex.exp (∑ v, x i v * y j v) ^ (t a i * s j)) := by
  simp only [valuePoly, gPoly, aPoly, zPoly, wPoly, varPoint, map_sum, map_mul, map_prod,
    map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, eq_intCast, map_intCast, Int.cast_natCast,
    hx, hα]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hτ : τ a v = 0
  · simp [hτ]
  · simp [hy a v hτ]

/-- A linear form `∑ k ∈ s, c k X (f k)` has degree at most one in every variable. -/
private theorem degreeOf_sum_C_mul_X_le {ι κ : Type*} (s : Finset κ) (c : κ → ℤ) (f : κ → ι)
    (q : ι) : degreeOf q (∑ k ∈ s, C (c k) * X (f k)) ≤ 1 := by
  classical
  refine (degreeOf_sum_le q s _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (degreeOf_C_mul_le _ q _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> simp

/-- A linear form `∑ k ∈ s, c k X (f k)` has degree zero in a variable outside the `f k`. -/
private theorem degreeOf_sum_C_mul_X_eq_zero {ι κ : Type*} (s : Finset κ) (c : κ → ℤ)
    {f : κ → ι} {q : ι} (h : ∀ k, f k ≠ q) : degreeOf q (∑ k ∈ s, C (c k) * X (f k)) = 0 := by
  classical
  refine Nat.le_zero.1 ((degreeOf_sum_le q s _).trans (Finset.sup_le fun k _ ↦ ?_))
  refine (degreeOf_C_mul_le _ q _).trans ?_
  simp [degreeOf_X, (h k).symm]

private theorem degreeOf_gPoly_le (σ τ s : Fin n → ℕ) (t : Fin d₁ → ℕ) (q : Var d₁ n)
    {dZ dW : ℕ} (hZ : ∀ v, degreeOf q (zPoly d₁ s v) ≤ dZ)
    (hW : ∀ v, degreeOf q (wPoly t v) ≤ dW) :
    degreeOf q (gPoly σ τ s t) ≤ ∑ v, (τ v * dZ + σ v * dW) := by
  refine (degreeOf_prod_le q univ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (degreeOf_mul_le q _ _).trans (add_le_add ((degreeOf_C_mul_le _ q _).trans
    (degreeOf_pow_le q _ _)) (degreeOf_pow_le q _ _)) |>.trans ?_
  exact add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) (hZ v))
    (Nat.mul_le_mul (Nat.sub_le _ _) (hW v))

private theorem degreeOf_aPoly_le (t : Fin d₁ → ℕ) (s : Fin n → ℕ) (q : Var d₁ n) :
    degreeOf q (aPoly t s) ≤ ∑ i, ∑ j, if q = .inr (.inr (i, j)) then t i * s j else 0 := by
  classical
  refine (degreeOf_prod_le q univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (degreeOf_prod_le q univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (degreeOf_pow_le q _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> simp

/-- The partial degrees of `valuePoly`: at most `‖σ‖` in the coordinates of the generators, `D`
in the coordinates of the grid directions, and `T S` in the exponential values. -/
private theorem degreeOf_valuePoly_le {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} (p : Λ → ℤ)
    {D T S : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ D) (ht : ∀ a i, t a i ≤ T) (σ : Fin n → ℕ)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S) (q : Var d₁ n) :
    degreeOf q (valuePoly τ t p σ s) ≤
      Sum.elim (fun _ ↦ ∑ v, σ v) (Sum.elim (fun _ ↦ D) (fun _ ↦ T * S)) q := by
  classical
  refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  refine ((degreeOf_C_mul_le _ q _).trans (degreeOf_mul_le q _ _)).trans ?_
  have hA := degreeOf_aPoly_le (t a) s q
  rcases q with ⟨i, v⟩ | ⟨j, v⟩ | ⟨i, j⟩
  · have hG := degreeOf_gPoly_le σ (τ a) s (t a) (.inl (i, v)) (dZ := 0) (dW := 1)
      (fun _ ↦ (degreeOf_sum_C_mul_X_eq_zero _ _ fun _ ↦ by simp).le)
      (fun _ ↦ degreeOf_sum_C_mul_X_le _ _ _ _)
    simp only [mul_zero, zero_add, mul_one, reduceCtorEq, ↓reduceIte, sum_const_zero] at hG hA
    simpa using add_le_add hG hA
  · have hG := degreeOf_gPoly_le σ (τ a) s (t a) (.inr (.inl (j, v))) (dZ := 1) (dW := 0)
      (fun _ ↦ degreeOf_sum_C_mul_X_le _ _ _ _)
      (fun _ ↦ (degreeOf_sum_C_mul_X_eq_zero _ _ fun _ ↦ by simp).le)
    simp only [mul_zero, add_zero, mul_one, reduceCtorEq, ↓reduceIte, sum_const_zero,
      Sum.inr.injEq] at hG hA
    simpa using add_le_add (hG.trans (hτ a)) hA
  · have hG := degreeOf_gPoly_le σ (τ a) s (t a) (.inr (.inr (i, j))) (dZ := 0) (dW := 0)
      (fun _ ↦ (degreeOf_sum_C_mul_X_eq_zero _ _ fun _ ↦ by simp).le)
      (fun _ ↦ (degreeOf_sum_C_mul_X_eq_zero _ _ fun _ ↦ by simp).le)
    simp only [mul_zero, add_zero, sum_const_zero, Nat.le_zero] at hG
    rw [hG, zero_add]
    refine hA.trans ?_
    simp only [Sum.inr.injEq, Prod.mk.injEq]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi']) (by simp),
      Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj']) (by simp)]
    simpa using Nat.mul_le_mul (ht a i) (hs j)

private theorem l1Norm_sum_C_mul_X_le {ι κ : Type*} (s : Finset κ) (c : κ → ℕ) (f : κ → ι) :
    (∑ k ∈ s, C (c k : ℤ) * X (f k) : MvPolynomial ι ℤ).l1Norm ≤ ∑ k ∈ s, (c k : ℝ) := by
  refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (l1Norm_mul_le _ _).trans ?_
  rw [l1Norm_C, l1Norm_X, mul_one, Int.norm_natCast]

private theorem l1Norm_aPoly_le (t : Fin d₁ → ℕ) (s : Fin n → ℕ) : (aPoly t s).l1Norm ≤ 1 := by
  refine (l1Norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ ↦ l1Norm_nonneg _) fun i _ ↦ ?_)
  refine (l1Norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ ↦ l1Norm_nonneg _) fun j _ ↦ ?_)
  refine (l1Norm_pow_le _ _).trans ?_
  simp [l1Norm_X]

private theorem l1Norm_gPoly_le (σ τ s : Fin n → ℕ) (t : Fin d₁ → ℕ) :
    (gPoly σ τ s t).l1Norm ≤
      ∏ v, (1 + ∑ i, (t i : ℝ)) ^ σ v * (σ v + ∑ j, (s j : ℝ)) ^ τ v := by
  refine (l1Norm_prod_le _ _).trans (prod_le_prod₀ (fun v _ ↦ l1Norm_nonneg _) fun v _ ↦ ?_)
  refine (l1Norm_sum_le _ _).trans (le_trans ?_
    (Nat.sum_range_choose_mul_descFactorial_mul_pow_mul_pow_le (σ v) (τ v)
      (A := ∑ j, (s j : ℝ)) (B := ∑ i, (t i : ℝ)) (by positivity) (by positivity)))
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hZ : (zPoly d₁ s v).l1Norm ≤ ∑ j, (s j : ℝ) := l1Norm_sum_C_mul_X_le _ _ _
  have hW : (wPoly t v).l1Norm ≤ ∑ i, (t i : ℝ) := l1Norm_sum_C_mul_X_le _ _ _
  refine (l1Norm_mul_le _ _).trans ?_
  refine mul_le_mul ((l1Norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (l1Norm_nonneg _)
    (by positivity))) ((l1Norm_pow_le _ _).trans (by gcongr; exact l1Norm_nonneg _))
    (l1Norm_nonneg _) (by positivity)
  · rw [l1Norm_C, norm_mul, Int.norm_natCast, Int.norm_natCast]
  · exact (l1Norm_pow_le _ _).trans (by gcongr; exact l1Norm_nonneg _)

/-- The length of `valuePoly`. -/
private theorem l1Norm_valuePoly_le {τ : Λ → Fin n → ℕ} {t : Λ → Fin d₁ → ℕ} (p : Λ → ℤ)
    {D T S : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ D) (ht : ∀ a i, t a i ≤ T) (σ : Fin n → ℕ)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S) :
    (valuePoly τ t p σ s).l1Norm ≤
      (∑ a, |(p a : ℝ)|) * ((1 + d₁ * T) ^ (∑ v, σ v) * (1 + n * S + ∑ v, σ v) ^ D) := by
  have hsum : ∑ j, (s j : ℝ) ≤ n * S := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ (Nat.cast_le (α := ℝ)).2 (hs j)
  refine (l1Norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine (l1Norm_mul_le _ _).trans ?_
  rw [l1Norm_C, Int.norm_eq_abs]
  gcongr
  calc (gPoly σ (τ a) s (t a) * aPoly (t a) s).l1Norm
      ≤ (gPoly σ (τ a) s (t a)).l1Norm * 1 :=
        (l1Norm_mul_le _ _).trans (by gcongr; exacts [l1Norm_nonneg _, l1Norm_aPoly_le _ _])
    _ ≤ ∏ v, (1 + ∑ i, (t a i : ℝ)) ^ σ v * (σ v + ∑ j, (s j : ℝ)) ^ τ a v := by
        rw [mul_one]
        exact l1Norm_gPoly_le _ _ _ _
    _ ≤ ∏ v, (1 + d₁ * T : ℝ) ^ σ v * (1 + n * S + ∑ v, σ v : ℝ) ^ τ a v := by
        refine prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
        have ht' : ∑ i, (t a i : ℝ) ≤ d₁ * T := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ (Nat.cast_le (α := ℝ)).2 (ht a i)
        have hσ : (σ v : ℝ) ≤ ∑ v, (σ v : ℝ) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ v)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) (by positivity)
          (by positivity)
    _ = (1 + d₁ * T : ℝ) ^ (∑ v, σ v) * (1 + n * S + ∑ v, σ v : ℝ) ^ (∑ v, τ a v) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    _ ≤ _ := by
        gcongr
        · have : (0 : ℝ) ≤ n * S + ∑ v, (σ v : ℝ) := by positivity
          push_cast
          linarith
        · exact hτ a

/-! ### Liouville's lower bound -/

/-- **Liouville's lower bound for derivatives of exponential polynomials at grid points.** Let
`F(z) = ∑_λ p_λ z^{τ_λ} exp((∑ᵢ t_{λ,i} xᵢ) · z)` with integers `p_λ`, and suppose that
`φ (xK i v) = x i v`, `φ (αK i j) = exp (xᵢ · yⱼ)`, and `φ (yK j v) = y j v` in every direction
`v` in which some exponent `τ_{λ,v}` is nonzero, for an embedding `φ` of a number field `K`.
If `∑_v τ_{λ,v} ≤ D`, `t_{λ,i} ≤ T` and `sⱼ ≤ S`, then a nonzero value of `D^σ F` at
`s y = ∑ⱼ sⱼ yⱼ` satisfies `log |D^σ F(s y)| ≥ -B`, where

`B = [K : ℚ] (log ∑_λ |p_λ| + ‖σ‖ log (1 + d₁ T) + D log (1 + n S + ‖σ‖))
  + ‖σ‖ ∑_{i,v} h(x_{i,v}) + D ∑_{j,v} h(y_{j,v}) + T S ∑_{i,j} h(α_{i,j})`

and `h` is the logarithmic height relative to `K`. -/
theorem le_log_norm_mDeriv {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {x : Fin d₁ → Fin n → ℂ} {xK : Fin d₁ → Fin n → K} (hx : ∀ i v, φ (xK i v) = x i v)
    {y : Fin n → Fin n → ℂ} {yK : Fin n → Fin n → K} {αK : Fin d₁ → Fin n → K}
    (hα : ∀ i j, φ (αK i j) = Complex.exp (∑ v, x i v * y j v))
    {τ : Λ → Fin n → ℕ} (hy : ∀ a v, τ a v ≠ 0 → ∀ j, φ (yK j v) = y j v)
    {t : Λ → Fin d₁ → ℕ} (p : Λ → ℤ) {D T S : ℕ} (hτ : ∀ a, ∑ v, τ a v ≤ D)
    (ht : ∀ a i, t a i ≤ T) (σ : Fin n → ℕ) {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S)
    (h0 : mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) ≠ 0) :
    -(Module.finrank ℚ K * (Real.log (∑ a, |(p a : ℝ)|) + (∑ v, σ v) * Real.log (1 + d₁ * T) +
        D * Real.log (1 + n * S + ∑ v, σ v)) +
      (∑ v, σ v) * ∑ i, ∑ v, logHeight₁ (xK i v) + D * ∑ j, ∑ v, logHeight₁ (yK j v) +
      T * S * ∑ i, ∑ j, logHeight₁ (αK i j)) ≤
    Real.log ‖mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j)‖ := by
  set γ := aeval (varPoint xK yK αK) (valuePoly τ t p σ s)
  have hγ : φ γ = mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
      Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) := by
    rw [map_aeval_valuePoly φ hx hα hy, mDeriv_sum_mul_prod_pow_mul_cexp_eq]
  rw [← hγ] at h0 ⊢
  have hγ0 : γ ≠ 0 := fun h ↦ h0 (by rw [h, map_zero])
  have hP0 : valuePoly τ t p σ s ≠ 0 := fun h ↦ hγ0 (by simp [γ, h])
  -- Liouville's inequality at the place of `φ`: `|φ γ| ≥ H(γ)⁻¹`.
  have hL : -logHeight₁ γ ≤ Real.log ‖φ γ‖ := by
    have h1 := ((NumberField.InfinitePlace.mk φ).inv_mulHeight₁_le_min_one_apply hγ0).trans
      (min_le_right _ _)
    rw [NumberField.InfinitePlace.apply] at h1
    rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_inv]
    exact Real.log_le_log (by positivity) h1
  refine le_trans ?_ hL
  rw [neg_le_neg_iff]
  refine (logHeight₁_aeval_le (degreeOf_valuePoly_le p hτ ht σ hs) _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, ← l1Norm_eq_sum_abs_coeff]
  -- The length of the polynomial, through `l1Norm_valuePoly_le`.
  have hℓ1 : 1 ≤ (valuePoly τ t p σ s).l1Norm := by
    rw [l1Norm_eq_sum_abs_coeff]
    exact one_le_sum_abs_coeff hP0
  have hℓ := l1Norm_valuePoly_le p hτ ht σ hs (d₁ := d₁) (n := n)
  have hA : (0 : ℝ) < 1 + d₁ * T := by positivity
  have hB : (0 : ℝ) < 1 + n * S + (∑ v, σ v : ℕ) := by positivity
  have hp : 0 < ∑ a, |(p a : ℝ)| := by
    refine lt_of_le_of_ne (by positivity) fun h ↦ ?_
    rw [← h, zero_mul] at hℓ
    linarith
  have hlog : Real.log (valuePoly τ t p σ s).l1Norm ≤ Real.log (∑ a, |(p a : ℝ)|) +
      (∑ v, σ v : ℕ) * Real.log (1 + d₁ * T) + D * Real.log (1 + n * S + (∑ v, σ v : ℕ)) := by
    refine (Real.log_le_log (by linarith) hℓ).trans_eq ?_
    rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  -- The heights of the variables, grouped by kind.
  have hsum : ∑ q, ((Sum.elim (fun _ ↦ ∑ v, σ v) (Sum.elim (fun _ ↦ D) (fun _ ↦ T * S)) q : ℕ) :
      ℝ) * logHeight₁ (varPoint xK yK αK q) =
      (∑ v, σ v : ℕ) * ∑ i, ∑ v, logHeight₁ (xK i v) + D * ∑ j, ∑ v, logHeight₁ (yK j v) +
        T * S * ∑ i, ∑ j, logHeight₁ (αK i j) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, varPoint,
      ← Finset.mul_sum]
    push_cast
    ring
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))
  linarith

/-- With `σ = 0` and `s = 0` the value `D^σ F(s y) = F(0)` is the integer `∑_{τ_λ = 0} p_λ`, so its
logarithm is nonnegative (or the junk value `log 0 = 0`). -/
private theorem log_norm_mDeriv_zero_nonneg (x : Fin d₁ → Fin n → ℂ) (y : Fin n → Fin n → ℂ)
    (τ : Λ → Fin n → ℕ) (t : Λ → Fin d₁ → ℕ) (p : Λ → ℤ) :
    0 ≤ Real.log ‖mDeriv 0 (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v)))
      (∑ j, ((0 : Fin n → ℕ) j : ℂ) • y j)‖ := by
  rw [mDeriv_sum_mul_prod_pow_mul_cexp_eq]
  have h : ∑ a, (p a : ℂ) * ((∏ v, ∑ k ∈ range ((0 : Fin n → ℕ) v + 1),
      (((0 : Fin n → ℕ) v).choose k * (τ a v).descFactorial k : ℂ) *
        (∑ j, ((0 : Fin n → ℕ) j : ℂ) * y j v) ^ (τ a v - k) *
          (∑ i, (t a i : ℂ) * x i v) ^ ((0 : Fin n → ℕ) v - k)) *
      ∏ i, ∏ j, Complex.exp (∑ v, x i v * y j v) ^ (t a i * (0 : Fin n → ℕ) j)) =
      ((∑ a, p a * ∏ v, (0 : ℤ) ^ τ a v : ℤ) : ℂ) := by
    simp
  rw [h, Complex.norm_intCast, Real.log_abs]
  exact Real.log_intCast_nonneg _

/-- The logarithm of the total size of at most `(T₀ + 1) ^ n (T₁ + 1) ^ d₁` integer coefficients
of size at most `e ^ N`, not all zero, is at most `N + n T₀ + d₁ T₁`. -/
private theorem log_sum_abs_le_of_card_le (p : Λ → ℤ) {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {a₀ : Λ} (ha₀ : p a₀ ≠ 0) {T₀ T₁ : ℕ} (hcard : Fintype.card Λ ≤ (T₀ + 1) ^ n * (T₁ + 1) ^ d₁) :
    Real.log (∑ a, |(p a : ℝ)|) ≤ N + n * T₀ + d₁ * T₁ := by
  have hpos : 0 < ∑ a, |(p a : ℝ)| :=
    (abs_pos.2 (Int.cast_ne_zero.2 ha₀)).trans_le (Finset.single_le_sum (f := fun a ↦ |(p a : ℝ)|)
      (fun a _ ↦ abs_nonneg _) (mem_univ a₀))
  have hcard0 : (0 : ℝ) < Fintype.card Λ := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨a₀⟩
  have hle : ∑ a, |(p a : ℝ)| ≤ Fintype.card Λ * Real.exp N := by
    simpa using Finset.sum_le_card_nsmul univ _ _ fun a _ ↦ hp a
  have hcardle : Real.log (Fintype.card Λ) ≤ n * T₀ + d₁ * T₁ := by
    have hc : (Fintype.card Λ : ℝ) ≤ ((T₀ : ℝ) + 1) ^ n * ((T₁ : ℝ) + 1) ^ d₁ := by
      exact_mod_cast hcard
    refine (Real.log_le_log hcard0 hc).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h0 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < T₀ + 1 by positivity)
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < T₁ + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) n)
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d₁)
    linarith
  calc Real.log (∑ a, |(p a : ℝ)|) ≤ Real.log (Fintype.card Λ * Real.exp N) :=
        Real.log_le_log hpos hle
    _ = Real.log (Fintype.card Λ) + N := by
        rw [Real.log_mul hcard0.ne' (Real.exp_pos N).ne', Real.log_exp]
    _ ≤ N + n * T₀ + d₁ * T₁ := by linarith

/-- An exponential polynomial with all coefficients zero has vanishing derivatives. -/
private theorem exists_ne_zero_of_mDeriv_ne_zero {x : Fin d₁ → Fin n → ℂ} {τ : Λ → Fin n → ℕ}
    {t : Λ → Fin d₁ → ℕ} {p : Λ → ℤ} {σ : Fin n → ℕ} {ζ : Fin n → ℂ}
    (h0 : mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
      Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) ζ ≠ 0) : ∃ a, p a ≠ 0 := by
  by_contra! hp0
  have hF : (fun z : Fin n → ℂ ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
      Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) = 0 := by
    funext z
    simp [hp0]
  exact h0 (by rw [hF, mDeriv_zero_fun, Pi.zero_apply])

/-- `log (1 + a b) ≤ log (1 + a) + log b` for `a ≥ 0` and `b ≥ 1`. -/
private theorem log_one_add_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    Real.log (1 + a * b) ≤ Real.log (1 + a) + Real.log b := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- `log (1 + a b' + c) ≤ log (1 + a) + log (b + c)` for `a, b', c ≥ 0` and `b' + 1 ≤ b`. -/
private theorem log_one_add_mul_add_le {a b b' c : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (hc : 0 ≤ c)
    (hb : b' + 1 ≤ b) : Real.log (1 + a * b' + c) ≤ Real.log (1 + a) + Real.log (b + c) := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- A grid point `s` with `sⱼ < S₁` and a derivative order `σ`, not both zero, force `S₁ ≥ 1` and
`S₁ + ‖σ‖ ≥ 2`. -/
private theorem one_le_and_two_le_add_sum {σ s : Fin n → ℕ} {S₁ : ℕ} (hσs : ¬(σ = 0 ∧ s = 0))
    (hs : ∀ j, s j < S₁) : 1 ≤ S₁ ∧ 2 ≤ S₁ + ∑ v, σ v := by
  by_cases hs0 : s = 0
  · obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 0 := by
      by_contra! h
      exact hσs ⟨funext h, hs0⟩
    have h1 : σ v ≤ ∑ v, σ v := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
    have h2 := hs v
    omega
  · obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
      by_contra! h
      exact hs0 (funext h)
    have h2 := hs j
    omega

/-- The arithmetic step of `exists_le_log_norm_mDeriv`: after inserting the bounds `P`, `L₁`, `L₂`
for the three logarithms of `le_log_norm_mDeriv`, every term is absorbed into one of `N`,
`σ u`, `T₀ w` and `T₁ S`, using `u, w ≥ ℓ > 0` and `S ≥ 1`. -/
private theorem le_const_mul_of_log_le {A X Y Z ℓ ld ln n d N σ T₀ T₁ S S' P L₁ L₂ u w : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hℓ : 0 < ℓ) (hld : 0 ≤ ld)
    (hln : 0 ≤ ln) (hn : 0 ≤ n) (hd : 0 ≤ d) (hN : 0 ≤ N) (hσ : 0 ≤ σ) (hT₀ : 0 ≤ T₀)
    (hT₁ : 0 ≤ T₁) (hS : 1 ≤ S) (hS' : S' ≤ S) (hu : ℓ ≤ u) (hw : ℓ ≤ w)
    (hP : P ≤ N + n * T₀ + d * T₁) (hL₁ : L₁ ≤ ld + u) (hL₂ : L₂ ≤ ln + w) :
    A * (P + σ * L₁ + n * T₀ * L₂) + σ * X + n * T₀ * Y + T₁ * S' * Z ≤
      (1 + (A + (A + (A * ld + X) / ℓ) + (A * n + (A * n + A * n * ln + n * Y) / ℓ) +
        (A * d + Z))) * (N + σ * u + T₀ * w + T₁ * S) := by
  have hu0 : 0 ≤ u := hℓ.le.trans hu
  have hw0 : 0 ≤ w := hℓ.le.trans hw
  -- Insert the three logarithm bounds.
  have e1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hP
    (mul_le_mul_of_nonneg_left hL₁ hσ)) (mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hn hT₀))) hA
  have e2 : T₁ * S' * Z ≤ T₁ * S * Z := by gcongr
  -- Absorb `σ`, `T₀` and `T₁` into `σ u`, `T₀ w` and `T₁ S`.
  have g1 : (A * ld + X) * σ ≤ (A * ld + X) / ℓ * (σ * u) := by
    have h := mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity : 0 ≤ A * ld + X) hσ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
    linarith
  have g2 : (A * n + A * n * ln + n * Y) * T₀ ≤ (A * n + A * n * ln + n * Y) / ℓ * (T₀ * w) := by
    have h := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by positivity : 0 ≤ A * n + A * n * ln + n * Y) hT₀)
    rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
    linarith
  have g3 : A * d * T₁ ≤ A * d * (T₁ * S) := by
    have : T₁ ≤ T₁ * S := le_mul_of_one_le_right hT₁ hS
    gcongr
  -- The remaining parts of the constant multiply nonnegative quantities.
  have k1 := mul_nonneg (by positivity : 0 ≤ 1 + (A + (A * ld + X) / ℓ) +
    (A * n + (A * n + A * n * ln + n * Y) / ℓ) + (A * d + Z)) hN
  have k2 := mul_nonneg (by positivity : 0 ≤ 1 + A + (A * n + (A * n + A * n * ln + n * Y) / ℓ) +
    (A * d + Z)) (mul_nonneg hσ hu0)
  have k3 := mul_nonneg (by positivity : 0 ≤ 1 + A + (A + (A * ld + X) / ℓ) + (A * d + Z))
    (mul_nonneg hT₀ hw0)
  have k4 := mul_nonneg (by positivity : 0 ≤ 1 + A + (A + (A * ld + X) / ℓ) +
    (A * n + (A * n + A * n * ln + n * Y) / ℓ)) (mul_nonneg hT₁ (zero_le_one.trans hS))
  linarith [e1, e2, g1, g2, g3, k1, k2, k3, k4]

/-- **Waldschmidt's Liouville estimate (4.14)** for the auxiliary functions of the
Schneider–Lang criterion. Fix an embedding `φ` of a number field `K`, generators `x i` with
coordinates `φ (xK i v)`, grid directions `y j`, and `αK` with `φ (αK i j) = exp (xᵢ · yⱼ)`.
There is a constant `c₁ ≥ 1`, depending only on these data, with the following property. Let
`F(z) = ∑_λ p_λ z^{τ_λ} exp((∑ᵢ t_{λ,i} xᵢ) · z)` have at most `(T₀ + 1) ^ n (T₁ + 1) ^ d₁` terms,
with `τ_{λ,v} ≤ T₀`, `y j v = φ (yK j v)` whenever some `τ_{λ,v} ≠ 0`, `t_{λ,i} ≤ T₁` for some
`T₁ ≥ 2`, and integer coefficients `|p_λ| ≤ e ^ N`. Then for every `σ ∈ ℕⁿ` and every `s ∈ ℕⁿ`
with all `sⱼ < S₁`, a nonzero `D^σ F(s y)` satisfies
`log |D^σ F(s y)| ≥ -c₁ (N + ‖σ‖ log T₁ + T₀ log (S₁ + ‖σ‖) + T₁ S₁)`. -/
theorem exists_le_log_norm_mDeriv {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {x : Fin d₁ → Fin n → ℂ} {xK : Fin d₁ → Fin n → K} (hx : ∀ i v, φ (xK i v) = x i v)
    {y : Fin n → Fin n → ℂ} (yK : Fin n → Fin n → K) {αK : Fin d₁ → Fin n → K}
    (hα : ∀ i j, φ (αK i j) = Complex.exp (∑ v, x i v * y j v)) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ (Λ : Type u) [Fintype Λ] (τ : Λ → Fin n → ℕ) (t : Λ → Fin d₁ → ℕ)
      (p : Λ → ℤ) (T₀ T₁ S₁ : ℕ) (N : ℝ) (σ s : Fin n → ℕ),
      (∀ a v, τ a v ≠ 0 → ∀ j, φ (yK j v) = y j v) → (∀ a v, τ a v ≤ T₀) →
      (∀ a i, t a i ≤ T₁) → Fintype.card Λ ≤ (T₀ + 1) ^ n * (T₁ + 1) ^ d₁ → 2 ≤ T₁ →
      (∀ a, |(p a : ℝ)| ≤ Real.exp N) → (∀ j, s j < S₁) →
      mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
        Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j) ≠ 0 →
      -c₁ * (N + (∑ v, σ v) * Real.log T₁ + T₀ * Real.log (S₁ + ∑ v, σ v) + T₁ * S₁) ≤
        Real.log ‖mDeriv σ (fun z ↦ ∑ a, (p a : ℂ) * ((∏ v, z v ^ τ a v) *
          Complex.exp (∑ v, (∑ i, (t a i : ℂ) * x i v) * z v))) (∑ j, (s j : ℂ) • y j)‖ := by
  set A : ℝ := (Module.finrank ℚ K : ℝ) with hAdef
  set hX : ℝ := ∑ i, ∑ v, logHeight₁ (xK i v) with hXdef
  set hY : ℝ := ∑ j, ∑ v, logHeight₁ (yK j v) with hYdef
  set hZ : ℝ := ∑ i, ∑ j, logHeight₁ (αK i j) with hZdef
  set ld : ℝ := Real.log (1 + d₁)
  set ln : ℝ := Real.log (1 + n)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hld : 0 ≤ ld := Real.log_nonneg (by simp)
  have hln : 0 ≤ ln := Real.log_nonneg (by simp)
  -- The constant collects the coefficients of `N`, `‖σ‖ log T₁`, `T₀ log (S₁ + ‖σ‖)` and `T₁ S₁`.
  refine ⟨1 + (A + (A + (A * ld + hX) / Real.log 2) +
    (A * n + (A * n + A * n * ln + n * hY) / Real.log 2) + (A * d₁ + hZ)),
    le_add_of_nonneg_right (by positivity), ?_⟩
  intro Λ _ τ t p T₀ T₁ S₁ N σ s hy hτ ht hcard hT₁ hp hs h0
  -- Some coefficient is nonzero, so `N ≥ 0`.
  obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_mDeriv_ne_zero h0
  have hN : 0 ≤ N := Real.one_le_exp_iff.1
    ((by exact_mod_cast Int.one_le_abs ha₀ : (1 : ℝ) ≤ |(p a₀ : ℝ)|).trans (hp a₀))
  have hu : Real.log 2 ≤ Real.log T₁ := Real.log_le_log two_pos (by exact_mod_cast hT₁)
  -- At the origin with `σ = 0` the value is an integer.
  by_cases hσs : σ = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := hσs
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) ?_)
      (log_norm_mDeriv_zero_nonneg x y τ t p)
    have hw0 : 0 ≤ Real.log ((S₁ : ℝ) + ((∑ v, (0 : Fin n → ℕ) v : ℕ) : ℝ)) := by
      simpa using Real.log_natCast_nonneg S₁
    positivity
  -- Otherwise `S₁ ≥ 1` and `S₁ + ‖σ‖ ≥ 2`.
  have hS := one_le_and_two_le_add_sum hσs hs
  have hS₁ : (1 : ℝ) ≤ S₁ := by exact_mod_cast hS.1
  have hw : Real.log 2 ≤ Real.log ((S₁ : ℝ) + ((∑ v, σ v : ℕ) : ℝ)) :=
    Real.log_le_log two_pos (by exact_mod_cast hS.2)
  have hσ0 : (0 : ℝ) ≤ (∑ v, σ v : ℕ) := Nat.cast_nonneg _
  refine le_trans ?_ (le_log_norm_mDeriv φ hx hα hy p (D := n * T₀) (T := T₁) (S := S₁ - 1)
    (fun a ↦ by simpa using Finset.sum_le_card_nsmul univ _ T₀ fun v _ ↦ hτ a v) ht σ
    (fun j ↦ by have := hs j; omega) h0)
  rw [neg_mul, neg_le_neg_iff]
  -- The three logarithms of the explicit bound.
  have hlogp := log_sum_abs_le_of_card_le p hp ha₀ hcard
  have hlogT := log_one_add_mul_le (Nat.cast_nonneg d₁)
    (show (1 : ℝ) ≤ T₁ by exact_mod_cast one_le_two.trans hT₁)
  have hS1 : ((S₁ - 1 : ℕ) : ℝ) + 1 ≤ S₁ := by rw [Nat.cast_sub hS.1]; simp
  have hlogS := log_one_add_mul_add_le (Nat.cast_nonneg n) (Nat.cast_nonneg _) hσ0 hS1
  rw [← hAdef, ← hXdef, ← hYdef, ← hZdef]
  simp only [Nat.cast_mul]
  exact le_const_mul_of_log_le hA (by positivity) (by positivity) (by positivity)
    (Real.log_pos one_lt_two) hld hln (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN hσ0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hS₁ (by linarith) hu hw hlogp
    hlogT hlogS

end TauCeti.SchneiderLang
