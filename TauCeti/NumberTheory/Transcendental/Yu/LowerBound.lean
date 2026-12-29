/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.KummerCondition

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Yu's lower bound for `Θ` from uniform stage comparisons

`TauCeti.Yu.not_forall_auxiliary_comparison_lt_of_finrank_adjoin` says that, under Yu's
hypotheses (2.15) and (2.23)–(2.25), the analytic upper bounds of the auxiliary functions cannot
all be smaller than the arithmetic lower bounds. There is one comparison for every stage `J`,
every grid point `s` and every derivative order `(τ₀, τ)`, and the arithmetic side depends on
`s`, on `τ` and on the length of a row of the auxiliary coefficients at the point `s / q`.

This file replaces these comparisons by two inequalities for each stage `J` alone, as in the proof
of Yu's Proposition 2.1, where the bounds (2.83)–(2.87) are uniform in `s` and `τ`.

* **The arithmetic side.** At the points `s / q ^ (J + 1) + λ₋₁` with `s ≤ N'_{J + 1}` and
  `λ₋₁ ≤ L₋₁`, Baker's divided derivative `Δ(x; L₋₁ + 1, λ₀ + 1, τ₀)` is at most
  `(e (2 + N'_{J + 1} / q ^ (J + 1) / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1))`
  (`TauCeti.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le`), and when
  `|b_n| ⌊L_j / q ^ J⌋ + |b_j| ⌊L_n / q ^ J⌋ ≤ A'_J` the product of the Baker factors
  `Δ(b_n λ_j - b_j λ_n; τ_j)` at the exponents of stage `J` is at most
  `e ^ T' (1 + (n - 1) A'_J / T') ^ T'` for orders `∑ j, τ_j ≤ T' = T_{J + 1}`
  (`TauCeti.prod_norm_aeval_multichoose_X_add_one_le`). Counting the admissible indices gives an
  arithmetic exponent `Z_J` that depends on the stage only.
* **The analytic side.** The radius `c = p ^ θ` is at least `1` and `p`-adic factorials have norm
  at most `1`. So the first analytic term is largest at the order `|τ| = T_{J + 1}`, and the two
  terms with the factor `‖Θ‖` are at most the second one at the order `τ = 0`.

The result, `TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin`, is the
conditional lower bound for `Θ = ∏ j, α_j ^ b_j - 1` on which Yu's Proposition 2.1 rests: if the
Θ-free comparison holds at every stage `J < J₀`, then at some stage `‖Θ‖` is at least
`e ^ (-ρ Z_J) ‖b_n‖` divided by the explicit factor of the second analytic term. What remains for
Proposition 2.1 itself, `ord_p Θ < U`, is to check these inequalities for Yu's parameters
(2.27)–(2.31).

## Main results

* `TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin`: Yu's lower bound for
  `‖Θ‖` under the stage comparisons, uniform in the grid points and the derivative orders.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.1,
  Proposition 2.1, (2.31), §2.4, (2.80)–(2.87) in the proof of Lemma 2.3, and §2.5.
-/

public section

open Finset NormedSpace NumberField Polynomial IntermediateField
open scoped Nat

namespace TauCeti.Yu

variable {ι D : Type*} [Fintype ι]

/-- **The polynomial factor at stage `J`.** At a point `s / q ^ (J + 1) + m` with `s ≤ S` and
`m ≤ L₋₁`, and for exponents `l` in the box `L` whose stage-`J` cross terms are bounded by `A`,
the value of `Λ_J(s / q, τ)` at total order `τ₀ + ∑ j, τ_j ≤ T` is at most
`(e (2 + S / q ^ (J + 1) / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1)) e ^ T (1 + (n - 1) A / T) ^ T`. -/
private theorem abs_auxiliary_factor_le (b : Option ι → ℤ) {L : Option ι → ℕ} {L₁ L₀ q J : ℕ}
    {A : ℝ} (hA : ∀ j : ι, |(b none : ℝ)| * (L (some j) / q ^ J : ℕ) +
      |(b (some j) : ℝ)| * (L none / q ^ J : ℕ) ≤ A)
    {m e : ℕ} {l : Option ι → ℕ} (hm : m ≤ L₁) (he : e ≤ L₀) (hl : ∀ j, l j ≤ L j)
    {s S : ℕ} (hs : s ≤ S) {T τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ j, τ j ≤ T) :
    |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (e + 1))).eval
        ((s : ℚ) / q ^ (J + 1) + m) *
      ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
        ((b none * ((l (some j) : ℤ) / q ^ J) - b (some j) * ((l none : ℤ) / q ^ J) : ℤ) : ℚ) :
          ℚ) : ℝ)| ≤
      (Real.exp 1 * (2 + (S : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (Real.exp T * (1 + Fintype.card ι * A / T) ^ T) := by
  rw [Rat.cast_mul, Rat.cast_prod, abs_mul, abs_prod]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  · -- Baker's bound for the divided derivative at the point `s / q ^ (J + 1) + m`.
    rw [← aeval_ratCast_eq_ratCast_eval, ← Real.norm_eq_abs]
    refine (norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le _ _ _ _).trans ?_
    have hk : (0 : ℝ) < L₁ + 1 := by positivity
    have hS : 0 ≤ (S : ℝ) / q ^ (J + 1) / (L₁ + 1) := by positivity
    have h1 : 1 ≤ Real.exp 1 * (2 + (S : ℝ) / q ^ (J + 1) / (L₁ + 1)) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by linarith)
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
      (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left _ (by omega)))
    rw [mul_div_assoc]
    gcongr
    have hz : ‖((((s : ℚ) / q ^ (J + 1) + m : ℚ)) : ℝ)‖ ≤ (S : ℝ) / q ^ (J + 1) + L₁ := by
      push_cast
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    push_cast at hz ⊢
    rw [div_le_iff₀ (by positivity), add_mul, div_div, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hk.ne']
    linarith
  · -- Baker's product bound for the factors `Δ(b_n λ_j - b_j λ_n; τ_j)`.
    simp only [← aeval_ratCast_eq_ratCast_eval, ← Real.norm_eq_abs]
    refine prod_norm_aeval_multichoose_X_add_one_le _ τ (fun j ↦ ?_) (by omega)
    have hdiv (x : ℕ) : ((x : ℤ) / (q : ℤ) ^ J) = ((x / q ^ J : ℕ) : ℤ) := by
      rw [← Nat.cast_pow, Int.natCast_div]
    refine le_trans ?_ (hA j)
    rw [Rat.cast_intCast, Real.norm_eq_abs]
    push_cast
    rw [hdiv, hdiv, Int.cast_natCast, Int.cast_natCast]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, Nat.abs_cast] <;> gcongr <;> exact hl _

/-- **The arithmetic length at stage `J`.** For at most `n` indices `i` in the box `L` and a
coefficient bound `P ≥ 0`, the length term of Yu's arithmetic lower bound at a point `s ≤ S` and
total order `τ₀ + ∑ j, τ_j ≤ T` is at most its value with every `|Λ_i|` replaced by the bound of
`abs_auxiliary_factor_le` and the number of indices by `n`. -/
private theorem log_max_one_mul_sum_le (b : Option ι → ℤ) {L : Option ι → ℕ} {L₁ L₀ q J : ℕ}
    {A : ℝ} (hA : ∀ j : ι, |(b none : ℝ)| * (L (some j) / q ^ J : ℕ) +
      |(b (some j) : ℝ)| * (L none / q ^ J : ℕ) ≤ A)
    {t : Finset ((ℕ × ℕ × (Option ι → ℕ)) × D)}
    (ht : ∀ i ∈ t, i.1.1 ≤ L₁ ∧ i.1.2.1 ≤ L₀ ∧ ∀ j, i.1.2.2 j ≤ L j) {n : ℕ} (hn : #t ≤ n)
    {d P : ℝ} (hd : 0 ≤ d) (hP : 0 ≤ P) {s S : ℕ} (hs : s ≤ S) {T τ₀ : ℕ} {τ : ι → ℕ}
    (hτ : τ₀ + ∑ j, τ j ≤ T) :
    Real.log (max 1 (d * ∑ i ∈ t, P *
      |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (i.1.2.1 + 1))).eval
          ((s : ℚ) / q ^ (J + 1) + i.1.1) *
        ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * ((i.1.2.2 (some j) : ℤ) / q ^ J) -
            b (some j) * ((i.1.2.2 none : ℤ) / q ^ J) : ℤ) : ℚ) : ℚ) : ℝ)|)) ≤
      Real.log (max 1 (d * n * P *
        ((Real.exp 1 * (2 + (S : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          (Real.exp T * (1 + Fintype.card ι * A / T) ^ T)))) := by
  set Λ := (Real.exp 1 * (2 + (S : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
    (Real.exp T * (1 + Fintype.card ι * A / T) ^ T)
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl ?_)
  -- `Λ` bounds an absolute value, so it is nonnegative even when `A < 0`.
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (abs_auxiliary_factor_le (q := q) (J := J) (m := 0)
    (e := 0) (l := fun _ ↦ 0) (s := 0) b hA (Nat.zero_le _) (Nat.zero_le _)
    (fun _ ↦ Nat.zero_le _) (Nat.zero_le S) (τ₀ := 0) (τ := fun _ ↦ 0) (by simp))
  rw [mul_assoc _ _ Λ, mul_assoc d]
  refine mul_le_mul_of_nonneg_left ?_ hd
  refine (sum_le_sum (g := fun _ ↦ P * Λ) fun i hi ↦ mul_le_mul_of_nonneg_left
    (abs_auxiliary_factor_le b hA (ht i hi).1 (ht i hi).2.1 (ht i hi).2.2 hs hτ) hP).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hP hΛ)

/-- **The analytic terms at their extreme orders.** Yu's three analytic terms at an order
`τ₀ + τ ≤ T'` are smaller than `R` as soon as the first one is at the order `T'` and the second one
at the order `0`: the first has a base `x₁ ≤ 1` and the factor `c⁻¹ ^ τ₀ ≤ 1`, the second the bases
`x₂ ≥ 1` and `ξ ≥ 1`, and the third is the second without these factors. -/
private theorem max_max_lt_of_lt_of_lt {c A₁ A₂ x₁ x₂ ξ R : ℝ} {T T' τ₀ τ : ℕ} (hc : 1 ≤ c)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ 1) (hx₂ : 1 ≤ x₂) (hξ : 1 ≤ ξ)
    (hτ : τ₀ + τ ≤ T') (h₁ : A₁ * x₁ ^ (T + 1 - T') < R) (h₂ : A₂ * x₂ ^ (T + 1) * ξ ^ T < R) :
    max (max (c⁻¹ ^ τ₀ * A₁ * x₁ ^ (T + 1 - (τ₀ + τ)))
      (A₂ * x₂ ^ (T + 1 - (τ₀ + τ)) * ξ ^ (T - (τ₀ + τ)))) A₂ < R := by
  have hx₂0 : 0 ≤ x₂ := zero_le_one.trans hx₂
  have hξ0 : 0 ≤ ξ := zero_le_one.trans hξ
  refine max_lt (max_lt ?_ ?_) ?_
  · refine lt_of_le_of_lt ?_ h₁
    rw [mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg hA₁ (pow_nonneg hx₁ _))
      (pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans hc)) (inv_le_one_of_one_le₀ hc))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx₁ hx₁' (by omega)) hA₁
  · refine lt_of_le_of_lt ?_ h₂
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx₂ (Nat.sub_le _ _)) hA₂)
      (pow_le_pow_right₀ hξ (Nat.sub_le _ _)) (pow_nonneg hξ0 _)
      (mul_nonneg hA₂ (pow_nonneg hx₂0 _))
  · refine lt_of_le_of_lt ?_ h₂
    rw [mul_assoc]
    exact le_mul_of_one_le_right hA₂
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx₂) (one_le_pow₀ hξ))

variable [Fintype D] {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- **Yu's lower bound for `Θ` from uniform stage comparisons.** This is
`TauCeti.Yu.not_forall_auxiliary_comparison_lt_of_finrank_adjoin` with the comparisons at the
grid points `s` and the derivative orders `(τ₀, τ)` replaced by one comparison for each stage.
The hypotheses are those of that theorem, together with bounds
`|b_n| ⌊L_j / q ^ J⌋ + |b_j| ⌊L_n / q ^ J⌋ ≤ A'_J` for the cross terms of the stages `J < J₀`.

Let `Z_J` be the arithmetic exponent of stage `J`: the degree `[F : ℚ]` times the logarithm of
`max 1` of the denominator `(L₋₁ + 1)! ^ (L₀ + 1) (q ^ (J + 1)) ^ ((L₋₁ + 1) (L₀ + 1))`, the number
`[E : ℚ] (L₋₁ + 1) (L₀ + 1) ∏ j, (L_j + 1)` of indices, Yu's coefficient bound `P` and the bound
`(e (2 + N'_{J + 1} / q ^ (J + 1) / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1))`
`  e ^ T' (1 + (n - 1) A'_J / T') ^ T'`
of the polynomial factors (with `T' = T_{J + 1}`), plus the height terms at the largest point
`N'_{J + 1} / q`. If at every stage `J < J₀` the first analytic term at order `T_{J + 1}`,
`C (c ^ (L₋₁ + 1) / ‖(L₋₁ + 1)!‖) ^ (L₀ + 1)`
`  (‖⌊N'_J / q⌋!‖ ^ (q - 1) / c ^ g_J) ^ (T_J + 1 - T_{J + 1})`
with `c = p ^ θ` and `g_J` the number of integers `0 ≤ s < N'_J` prime to `q`, is smaller than
`e ^ (-ρ Z_J)`, then at some stage `J < J₀`

`e ^ (-ρ Z_J) ≤ C (L₋₁ + 1) ^ T_J ‖Θ‖ / ‖b_n‖ (c ^ (g_J - 1) / ‖(N'_J - 1)!‖) ^ (T_J + 1)`
`  (Ξ c max N'_J 1) ^ T_J`,

where `Θ = ∏ j, σ(β_j) ^ b_j - 1`. This is the lower bound for `‖Θ‖` in the proof of Yu 1990,
Proposition 2.1, with the parameter inequalities left explicit. -/
theorem exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin
    [CompleteSpace K]
    {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    [Algebra E K] (σ : F →+* K) (hσE : ∀ z, σ (algebraMap E F z) = algebraMap E K z)
    (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {δ : E} (hδ : IsOfFinOrder δ)
    (β : Option ι → E) {V : Option ι → ℝ} (hV : ∀ j, absLogHeight₁ (β j) ≤ V j)
    (e₀ : D → ℕ) (k : D → Option ι → ℕ) {M : ℕ} (hk : ∀ d j, k d j ≤ M)
    (hD : Fintype.card D = Module.finrank ℚ E)
    (hξ : LinearIndependent ℚ fun d ↦ algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))
    {C : ℝ} (hCξ : ∀ d, ‖σ (algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))‖ ≤ C)
    {ζ : F} {a G₀ G₁ q : ℕ}
    (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a)
    {e : ℕ} (he : 0 < e) {G : ℕ} (hζ : ζ ^ G = 1) (r r' : Option ι → ℕ)
    (hr : ∀ j, r j ≡ p ^ kappa p e * r' j [MOD G])
    (hβζ : ∀ j, ‖σ (algebraMap E F (β j)) * σ ζ ^ r' j - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹))
    (hq : p.Coprime q) (hqp : q.Prime) {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < 1)
    (hγq : ∀ j, γ j ^ q = algebraMap E F (β j) ^ p ^ kappa p e * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) (hG₁q : G₁.Coprime q)
    {x : Option ι → K} (hx : ∀ j, algebraMap E K (β j) = x j ^ q)
    (hy : ∀ j, σ (y j) = x j ^ p ^ kappa p e)
    {u : ℕ} {ζq : E} (hζq : IsPrimitiveRoot ζq (q ^ u)) (hu2 : q = 2 → u ≠ 1)
    {x₀ : K} {k₀ : ℕ} {d₀ : E} (hx₀ : algebraMap E K (ζq ^ k₀ * d₀ ^ q) = x₀ ^ q)
    (hdeg : Module.finrank E (adjoin E (insert x₀ (Set.range x))) =
      q ^ (Fintype.card ι + 2))
    {m : ℕ} (hε : (σ ε ^ G₁) ^ q ^ m = algebraMap E K ζq)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀) (A' : ℕ → ℝ)
    (hA' : ∀ J < J₀, ∀ j : ι, |(b none : ℝ)| * (L (some j) / q ^ J : ℕ) +
      |(b (some j) : ℝ)| * (L none / q ^ J : ℕ) ≤ A' J)
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hΞb : (p : ℝ) ^ (-theta p e) ≤ Ξ * ‖(b none : K)‖)
    (N' T : ℕ → ℕ) (hT : ∀ J < J₀, T (J + 1) ≤ T J)
    (hcount : (L₁ + 1) * (L₀ + 1) <
      (T J₀ + 1 - ∑ j : ι, L (some j) / q ^ J₀) * #((range (N' J₀)).filter (¬q ∣ ·)))
    {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hdeficit : c₀ * G₀ * #((range (N' 0)).filter (¬q ∣ ·)) *
      (T 0 + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    let P := ((((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
      (Θ ^ T 0 * (Real.exp 1 * (2 + (N' 0 - 1 : ℕ) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T 0) ^ T 0)) *
      Real.exp (∑ j, ((p ^ kappa p e * (N' 0 - 1) * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹
    let c : ℝ := (p : ℝ) ^ theta p e
    let Z : ℕ → ℝ := fun J ↦ Module.finrank ℚ F *
        Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) *
          ((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * P *
          ((Real.exp 1 * (2 + (N' (J + 1) : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^
              ((L₁ + 1) * (L₀ + 1)) *
            (Real.exp (T (J + 1)) * (1 + Fintype.card ι * A' J / T (J + 1)) ^ T (J + 1))))) +
      ((N' (J + 1) : ℝ) / q * ((p ^ kappa p e : ℕ) : ℝ) * ∑ j, ((L j / q ^ J : ℕ) : ℝ) *
          Height.logHeight₁ (algebraMap E F (β j)) +
        ∑ o : Option (Option ι), ((o.elim (univ.sup e₀) (fun _ ↦ M) : ℕ) : ℝ) *
          Height.logHeight₁ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)))
    (∀ J < J₀, C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ (L₀ + 1) *
        (‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range (N' J)).filter (¬q ∣ ·)).card) ^
          (T J + 1 - T (J + 1)) < Real.exp (-(ρ * Z J))) →
    ∃ J < J₀, Real.exp (-(ρ * Z J)) ≤
      C * (L₁ + 1) ^ T J * ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ / ‖(b none : K)‖ *
        (c ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) / ‖((N' J - 1)! : ℤ_[p])‖) ^
          (T J + 1) * (Ξ * c * max (N' J : ℝ) 1) ^ T J := by
  classical
  intro P c Z hfirst
  by_contra hcon
  push Not at hcon
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hc : 1 ≤ c := Real.one_le_rpow hp (theta_pos he).le
  have hρ : 0 < ρ := w.pos_of_forall_rpow_le_norm σ hσ
  have hD0 : Nonempty D :=
    Fintype.card_pos_iff.1 (hD ▸ Module.finrank_pos (R := ℚ) (M := E))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hCξ hD0.some)
  have hfac (n : ℕ) : 0 < ‖((n ! : ℕ) : ℤ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  have hP : 0 ≤ P := by
    have hnA : 0 ≤ (Fintype.card ι : ℝ) * A := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
      · simp
      · exact mul_nonneg (Nat.cast_nonneg _)
          ((add_nonneg (by positivity) (by positivity)).trans (hA j))
    have := (Real.exp_pos 1).le.trans hΘe
    positivity
  refine not_forall_auxiliary_comparison_lt_of_finrank_adjoin σ hσE w hσ hδ β hV e₀ k hk hD hξ
    hCξ hG₀ hG₁ hζG he hζ r r' hr hβζ hq hqp hγ hγq hγy hG₁q hx hy hζq hu2 hx₀ hdeg hε hb hb_le
    L₁ L₀ L hA hJ₀ hΞ hΞb N' T hT hcount hc₀ hdeficit hΘ hΘe ?_
  intro J hJ s hs _ τ₀ τ hτ
  -- The analytic terms are at most their values at the extreme orders.
  have hbase₁ : ‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) /
      c ^ ((range (N' J)).filter (¬q ∣ ·)).card ≤ 1 :=
    div_le_one_of_le₀ ((pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)).trans
      (one_le_pow₀ hc)) (by positivity)
  have hbase₂ : 1 ≤ c ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) /
      ‖((N' J - 1)! : ℤ_[p])‖ :=
    (one_le_div (hfac _)).2 ((PadicInt.norm_le_one _).trans (one_le_pow₀ hc))
  have hbase₃ : 1 ≤ Ξ * c * max (N' J : ℝ) 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hΞ hc) (le_max_right _ _)
  refine lt_of_lt_of_le (max_max_lt_of_lt_of_lt hc (by positivity) (by positivity)
    (by positivity) hbase₁ hbase₂ hbase₃ hτ (hfirst J hJ) (hcon J hJ)) ?_
  -- The arithmetic exponent at `(s, τ)` is at most the uniform exponent `Z J`.
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (add_le_add_left ?_ _))
    hρ.le))
  · refine log_max_one_mul_sum_le b (hA' J hJ) (fun i hi ↦ ?_) ?_ (by positivity) hP hs.le hτ
    · simpa only [mem_product, mem_range, Fintype.mem_piFinset, Nat.lt_succ_iff] using
        (mem_filter.1 (mem_product.1 hi).1).1
    · rw [card_product, card_univ, hD, mul_comm (Module.finrank ℚ E)]
      refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq ?_)
      simp only [card_product, card_range, Fintype.card_piFinset, mul_assoc]
  · gcongr

end TauCeti.Yu
