/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.LowerBound

import TauCeti.NumberTheory.Padics.Factorial

/-!
# Yu's Proposition 2.1 with explicit stage inequalities

`TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin` bounds
`‖Ψ‖`, `Ψ = ∏ j, σ(β_j) ^ b_j - 1`, from below at some stage `J`, provided the first analytic term
is smaller than the arithmetic bound at every stage. The first analytic term in that comparison,
and the lower bound itself, still contain `p`-adic norms of factorials and powers of the radius
`c = p ^ θ`. This file removes them, so that the two stage inequalities assumed and the conclusion
are inequalities between real parameters; the arithmetic exponent `Z_J` is unchanged:

* **Legendre's bounds.** `p ^ (-m / (p - 1)) ≤ ‖m!‖` (`Padic.rpow_neg_div_le_norm_factorial`)
  and `‖m!‖ ≤ p ^ (Nat.log p m + 1 - m / (p - 1))`
  (`Padic.norm_factorial_le_rpow_log_add_one_sub_div`)
  turn the factorials into powers of `p`; the radius is `c = p ^ θ`.
* **The coefficient `b_n`.** The hypothesis `p ^ (-θ) ≤ Ξ ‖b_n‖` already present gives
  `‖b_n‖⁻¹ ≤ Ξ c`, so `b_n` leaves the lower bound.

The result, `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin`, says: under all
the hypotheses of the lower bound, namely its height, Kummer-degree, root-of-unity and norm
hypotheses, and its parameter inequalities (the bound `L_n < q ^ J₀`, the cross-term bounds by `A`
and `A' J`, the monotonicity of `T`, the bounds `1 ≤ Ξ` and `p ^ (-θ) ≤ Ξ ‖b_n‖`, the last-stage
counting inequality, the initial equation deficit with `c₀ > 1`, and the bounds on `Θ`), if at
every stage `J < J₀`

`log C + E_J log p < -ρ Z_J`, where
`E_J = (L₀ + 1)(L₋₁ + 1)(θ + 1 / (p - 1))`
`  - (T_J + 1 - T_{J+1})(θ g_J - (q - 1)(Nat.log p m_J + 1 - m_J / (p - 1)))`,

with `Z_J` the arithmetic exponent defined in the docstring of
`TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin`, `g_J` the number of
`0 ≤ s < N'_J` prime to `q` and `m_J = ⌊N'_J / q⌋`, and

`ρ Z_J + log C + T_J log ((L₋₁ + 1) Ξ max(N'_J, 1)) + log Ξ`
`  + (T_J + 1)(θ max(g_J, 1) + (N'_J - 1) / (p - 1)) log p < U log p`,

then `p ^ (-U) < ‖Ψ‖`. Since the norm of `K` extends that of `ℚ_p`, `-log ‖Ψ‖ / log p` is the
valuation of `Ψ` normalized by `ord_p p = 1` (it is `ord_𝔭 Ψ / e` for a prime `𝔭` of ramification
index `e`), so this is the conclusion `ord_p Ψ < U` of Yu's Proposition 2.1. It is obtained
conditionally on the two stage inequalities above together with the inherited parameter
inequalities just listed, which replace Yu's own parameter inequalities; deriving them from Yu's
parameter inequalities is not done here.

## Main results

* `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin`: the conclusion
  `ord_p Ψ < U` of Yu's Proposition 2.1, conditionally on two real stage inequalities and the
  parameter inequalities inherited from the lower bound (counting, initial deficit, `L_n < q ^ J₀`,
  cross terms, `Θ`), which together replace Yu's parameter inequalities.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.1,
  Proposition 2.1, and §2.4, (2.80)–(2.87) in the proof of Lemma 2.3.
-/

public section

open Finset NormedSpace NumberField Polynomial IntermediateField
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime]

/-- **The first analytic term in powers of `p`.** With `c = p ^ θ`, Legendre's bounds give
`C (c ^ (L₋₁ + 1) / ‖(L₋₁ + 1)!‖) ^ (L₀ + 1) (‖m!‖ ^ (q - 1) / c ^ g) ^ k ≤ C p ^ E` for the
exponent
`E = (L₀ + 1)(L₋₁ + 1)(θ + 1 / (p - 1)) - k (θ g - (q - 1)(Nat.log p m + 1 - m / (p - 1)))`. -/
private theorem first_term_le {C θ : ℝ} (hC : 0 ≤ C) (L₁ L₀ m q g k : ℕ) (hq : 1 ≤ q) :
    C * (((p : ℝ) ^ θ) ^ (L₁ + 1) / ‖(((L₁ + 1)! : ℕ) : ℤ_[p])‖) ^ (L₀ + 1) *
        (‖((m ! : ℕ) : ℤ_[p])‖ ^ (q - 1) / ((p : ℝ) ^ θ) ^ g) ^ k ≤
      C * (p : ℝ) ^ ((L₀ + 1) * (L₁ + 1) * (θ + 1 / ((p : ℝ) - 1)) -
        k * (θ * g - ((q : ℝ) - 1) * (Nat.log p m + 1 - (m : ℝ) / ((p : ℝ) - 1)))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow (x : ℝ) (n : ℕ) : ((p : ℝ) ^ x) ^ n = (p : ℝ) ^ (x * n) :=
    (Real.rpow_mul_natCast hp.le x n).symm
  -- The base of the first factor.
  have h₁ : ((p : ℝ) ^ θ) ^ (L₁ + 1) / ‖(((L₁ + 1)! : ℕ) : ℤ_[p])‖ ≤
      (p : ℝ) ^ ((L₁ + 1) * (θ + 1 / ((p : ℝ) - 1))) := by
    rw [div_eq_mul_inv, hpow, PadicInt.norm_def, PadicInt.coe_natCast]
    refine (mul_le_mul_of_nonneg_left (Padic.inv_norm_factorial_le_rpow_div (L₁ + 1))
      (Real.rpow_nonneg hp.le _)).trans_eq ?_
    rw [← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  -- The base of the second factor.
  have h₂ : ‖((m ! : ℕ) : ℤ_[p])‖ ^ (q - 1) / ((p : ℝ) ^ θ) ^ g ≤
      (p : ℝ) ^ (((q : ℝ) - 1) * (Nat.log p m + 1 - (m : ℝ) / ((p : ℝ) - 1)) - θ * g) := by
    rw [hpow, Real.rpow_sub hp, PadicInt.norm_def, PadicInt.coe_natCast]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (Padic.norm_factorial_le_rpow_log_add_one_sub_div m) _).trans_eq ?_
    rw [hpow, Nat.cast_sub hq, Nat.cast_one, mul_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) hC)
    (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    (mul_nonneg hC (Real.rpow_nonneg hp.le _ |> pow_nonneg <| _))).trans_eq ?_
  rw [hpow, hpow, mul_assoc, ← Real.rpow_add hp]
  congr 2
  push_cast
  ring

/-- **The lower bound in powers of `p`.** With `c = p ^ θ` and `‖b_n‖⁻¹ ≤ Ξ c`, the right-hand side
of Yu's lower bound at a stage is at most `‖Ψ‖ exp S`, where
`S = log C + T log ((L₋₁ + 1) Ξ max(N, 1)) + log Ξ + (T + 1)(θ max(g, 1) + (N - 1) / (p - 1)) log p`
where `c` occurs with exponent `g - 1` in the factor `c ^ (g - 1) / ‖(N - 1)!‖`; in the
application `g` is the number of `0 ≤ s < N` prime to `q`. -/
private theorem right_side_le {C θ Ξ ψ β : ℝ} (hψ : 0 ≤ ψ) (hβ : 0 < β)
    (hΞβ : (p : ℝ) ^ (-θ) ≤ Ξ * β) (L₁ N g T : ℕ) :
    C * (L₁ + 1) ^ T * ψ / β * (((p : ℝ) ^ θ) ^ (g - 1) / ‖(((N - 1)! : ℕ) : ℤ_[p])‖) ^ (T + 1) *
        (Ξ * (p : ℝ) ^ θ * max (N : ℝ) 1) ^ T ≤
      ψ * Real.exp (Real.log C + T * Real.log ((L₁ + 1) * Ξ * max (N : ℝ) 1) + Real.log Ξ +
        (T + 1) * (θ * (max g 1 : ℕ) + ((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hΞ0 : 0 < Ξ := pos_of_mul_pos_left ((Real.rpow_pos_of_pos hp _).trans_le hΞβ) hβ.le
  -- For `C ≤ 0` the left-hand side is at most `0`.
  rcases le_or_gt C 0 with hC | hC
  · have hX : 0 ≤ (L₁ + 1 : ℝ) ^ T * ψ / β *
        (((p : ℝ) ^ θ) ^ (g - 1) / ‖(((N - 1)! : ℕ) : ℤ_[p])‖) ^ (T + 1) *
          (Ξ * (p : ℝ) ^ θ * max (N : ℝ) 1) ^ T := by positivity
    refine le_trans ?_ (mul_nonneg hψ (Real.exp_pos _).le)
    refine le_of_eq_of_le ?_ (mul_nonpos_of_nonpos_of_nonneg hC hX)
    ring
  have hM : 0 < (L₁ + 1) * Ξ * max (N : ℝ) 1 :=
    mul_pos (mul_pos (by positivity) hΞ0) (zero_lt_one.trans_le (le_max_right _ _))
  set c : ℝ := (p : ℝ) ^ θ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hp θ
  -- `‖b_n‖⁻¹ ≤ Ξ c`, since `c p ^ (-θ) = 1`.
  have hβ' : β⁻¹ ≤ Ξ * c := by
    rw [inv_le_iff_one_le_mul₀ hβ]
    calc (1 : ℝ) = c * (p : ℝ) ^ (-θ) := by rw [hc, ← Real.rpow_add hp, add_neg_cancel,
          Real.rpow_zero]
      _ ≤ c * (Ξ * β) := mul_le_mul_of_nonneg_left hΞβ hc0.le
      _ = Ξ * c * β := by ring
  have hfac : c ^ (g - 1) / ‖(((N - 1)! : ℕ) : ℤ_[p])‖ ≤
      c ^ (g - 1) * (p : ℝ) ^ (((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) := by
    rw [div_eq_mul_inv, PadicInt.norm_def, PadicInt.coe_natCast]
    exact mul_le_mul_of_nonneg_left (Padic.inv_norm_factorial_le_rpow_div _) (by positivity)
  calc C * (L₁ + 1) ^ T * ψ / β * (c ^ (g - 1) / ‖(((N - 1)! : ℕ) : ℤ_[p])‖) ^ (T + 1) *
          (Ξ * c * max (N : ℝ) 1) ^ T
      = ψ * (C * (L₁ + 1) ^ T * β⁻¹ * (c ^ (g - 1) / ‖(((N - 1)! : ℕ) : ℤ_[p])‖) ^ (T + 1) *
          (Ξ * c * max (N : ℝ) 1) ^ T) := by ring
    _ ≤ ψ * (C * (L₁ + 1) ^ T * (Ξ * c) *
          (c ^ (g - 1) * (p : ℝ) ^ (((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1))) ^ (T + 1) *
          (Ξ * c * max (N : ℝ) 1) ^ T) := by gcongr
    _ = ψ * (C * ((L₁ + 1) * Ξ * max (N : ℝ) 1) ^ T * Ξ * c ^ ((T + 1) * max g 1) *
          ((p : ℝ) ^ (((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1))) ^ (T + 1)) := by
        rw [show max g 1 = g - 1 + 1 by omega, mul_pow ((L₁ + 1 : ℝ) * Ξ), mul_pow (L₁ + 1 : ℝ)]
        ring
    _ = _ := by
        -- The powers of `p` combine into a single exponential.
        have hpw :
            c ^ ((T + 1) * max g 1) * ((p : ℝ) ^ (((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1))) ^ (T + 1) =
            Real.exp ((T + 1) * (θ * (max g 1 : ℕ) + ((N - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) *
              Real.log p) := by
          rw [hc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
            ← Real.rpow_add hp, Real.rpow_def_of_pos hp]
          congr 1
          push_cast
          ring
        simp only [Real.exp_add, ← Real.log_pow, Real.exp_log hC, Real.exp_log hΞ0,
          Real.exp_log (pow_pos hM _), ← hpw]
        ring

variable {ι D : Type*} [Fintype ι] [Fintype D] {K : Type*} [NormedField K]
  [NormedAlgebra ℚ_[p] K]

/-- **Yu's Proposition 2.1 with explicit stage inequalities.** Under the hypotheses of
`TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin`, with its arithmetic
exponent `Z_J`, write `θ = theta p e`, `g_J` for the number of integers `0 ≤ s < N'_J` prime to
`q` and `m_J = ⌊N'_J / q⌋`. Suppose that at every stage `J < J₀`

`log C + E_J log p < -ρ Z_J`, with
`E_J = (L₀ + 1)(L₋₁ + 1)(θ + 1 / (p - 1))`
`  - (T_J + 1 - T_{J+1})(θ g_J - (q - 1)(Nat.log p m_J + 1 - m_J / (p - 1)))`,

which bounds the first analytic term of stage `J`, and that

`ρ Z_J + log C + T_J log ((L₋₁ + 1) Ξ max(N'_J, 1)) + log Ξ`
`  + (T_J + 1)(θ max(g_J, 1) + (N'_J - 1) / (p - 1)) log p < U log p`.

Then `p ^ (-U) < ‖Ψ‖` for `Ψ = ∏ j, σ(β_j) ^ b_j - 1`: the valuation of `Ψ`, normalized by
`ord_p p = 1`, is less than `U`. This is the conclusion of Yu 1990, Proposition 2.1, conditionally
on the two stage inequalities together with the parameter inequalities inherited from the lower
bound (the counting inequality `hcount`, the initial deficit `hdeficit` with `c₀ > 1`,
`L_n < q ^ J₀`, the cross-term bounds `hA` and `hA'`, and the bounds `hΘ` and `hΘe`), in place of
Yu's parameter inequalities; deriving these from Yu's parameter inequalities is not done here. -/
theorem rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin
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
    (∀ J < J₀, Real.log C + ((L₀ + 1) * (L₁ + 1) * (theta p e + 1 / ((p : ℝ) - 1)) -
        (T J + 1 - T (J + 1) : ℕ) * (theta p e * #((range (N' J)).filter (¬q ∣ ·)) -
          ((q : ℝ) - 1) * (Nat.log p (N' J / q) + 1 - ((N' J / q : ℕ) : ℝ) / ((p : ℝ) - 1)))) *
        Real.log p < -(ρ * Z J)) →
    ∀ {U : ℝ}, (∀ J < J₀, ρ * Z J + Real.log C +
        T J * Real.log ((L₁ + 1) * Ξ * max (N' J : ℝ) 1) + Real.log Ξ +
        (T J + 1) * (theta p e * (max #((range (N' J)).filter (¬q ∣ ·)) 1 : ℕ) +
          ((N' J - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log p < U * Real.log p) →
    (p : ℝ) ^ (-U) < ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ := by
  intro P Z hfirst U hU
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : Nonempty D :=
    Fintype.card_pos_iff.1 (hD ▸ Module.finrank_pos (R := ℚ) (M := E))
  -- `C` bounds the norm of a basis vector, which is nonzero.
  have hC : 0 < C := (norm_pos_iff.2 ((map_ne_zero σ).2 (hξ.ne_zero hD0.some))).trans_le
    (hCξ hD0.some)
  obtain ⟨J, hJ, hlow⟩ := exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin σ hσE w
    hσ hδ β hV e₀ k hk hD hξ hCξ hG₀ hG₁ hζG he hζ r r' hr hβζ hq hqp hγ hγq hγy hG₁q hx hy hζq
    hu2 hx₀ hdeg hε hb hb_le L₁ L₀ L hA hJ₀ A' hA' hΞ hΞb N' T hT hcount hc₀ hdeficit hΘ hΘe
    fun J hJ ↦ (first_term_le hC.le L₁ L₀ _ q _ _ hqp.one_lt.le).trans_lt <| by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_exp,
        mul_comm (Real.log p)]
      exact hfirst J hJ
  -- The right-hand side of the lower bound is at most `‖Ψ‖ exp S_J`, and `S_J + ρ Z_J < U log p`.
  have hright := right_side_le (C := C) (norm_nonneg (∏ j, σ (algebraMap E F (β j)) ^ b j - 1))
    (norm_pos_iff.2 hb) hΞb
    L₁ (N' J) #((range (N' J)).filter (¬q ∣ ·)) (T J)
  have key := hlow.trans hright
  rw [Real.rpow_def_of_pos hp, mul_comm]
  calc Real.exp (-U * Real.log p) < Real.exp (-(ρ * Z J)) * Real.exp (-(Real.log C +
          T J * Real.log ((L₁ + 1) * Ξ * max (N' J : ℝ) 1) + Real.log Ξ +
          (T J + 1) * (theta p e * (max #((range (N' J)).filter (¬q ∣ ·)) 1 : ℕ) +
            ((N' J - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log p)) := by
        rw [← Real.exp_add, Real.exp_lt_exp]
        linarith [hU J hJ]
    _ ≤ _ := by
        rw [Real.exp_neg (Real.log C + _ + _ + _), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact key

end TauCeti.Yu
