/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.FinalStage
public import TauCeti.NumberTheory.Transcendental.Yu.InductiveStep

import TauCeti.Data.Int.Digits

/-!
# Yu's main inductive argument

In Yu's `p`-adic method for linear forms in logarithms, the auxiliary function of stage `J` on a
support class `t` is

`φ_J(y; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(q⁻ᴶ y + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l^J_{i j} - b_j l^J_{i n}; τ_j) exp (y ∑ j, l^J_{i j} log α_j)`,

where the `a_i` are rational integers, the `ξ_i = ∏ o, η_o ^ g_{i o}` are monomials in elements
`η_o` of the number field, `L₁` is Yu's `L₋₁` (not the bound `L_j` of the index `j = 1`),
`l^J_i = l_i / q ^ J` (integer division), `α_j = β_j ^ N ζ ^ r_j` and `q` is an auxiliary integer
prime to `p`. At stage `0` the class is the whole support, and the support class of stage `J`
collects the `i` whose exponents `l_i` have prescribed base-`q` digits
`(l_{i j} / q ^ J') % q = v_{J' j}` in the places `J' < J`. Yu's main inductive argument shows
that, if `φ_0` vanishes to order `T_0` at the integers `0 ≤ s < N'_0` prime to `q`, and the
analytic upper bounds stay below the arithmetic lower bounds at every stage, then each `φ_J`
vanishes to order `T_J` at the integers `0 ≤ s < N'_J` prime to `q`, for every choice of digits
(Yu 1990, Lemma 2.3). At a stage `J₀` with `q ^ J₀ > L_n`, the exponent of the distinguished
logarithm has become `0`, and the last stage of the induction forces every coefficient `a_i` to
vanish when the `ξ_i` sharing the data `(l_i, m_i, e_i)` are linearly independent over `ℚ`
(Yu 1990, §2.5). In Yu's application the `a_i` are the rational integers `p(λ, d)` of his
Lemma 2.1 (`TauCeti.Yu.exists_auxiliaryCoefficients`), not all zero, and `ξ_i` is the element
`ξ_d` of his basis (2.52) of the number field over `ℚ`, a monomial in a root of unity and the
`β_j`; so this is the contradiction on which his Proposition 2.1 rests. The comparisons of the
analytic and arithmetic bounds at each stage enter here as hypotheses.

This file assembles the induction from the steps already in Tau Ceti:

* the passage from stage `J` to stage `J + 1`,
  `TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt` (Yu's Lemmas 2.4 and
  2.5), whose Kummer splitting of the exponential at `s / q` is supplied here from `q`-th roots
  `γ_j = y_j ε ^ r_j ∈ F` of the `β_j ^ N ζ ^ r_j` with `σ(γ_j)` in the exponential disc: by
  `TauCeti.exp_div_mul_sum_intCast_mul_log_eq_prod_mul_prod` and the uniqueness of `q`-th roots
  in the disc, `TauCeti.exp_log_pow_div_natCast`, the exponential factor of `l_i` at `s / q` is
  `σ(ε) ^ (s ∑ j, r_j l_{i j}) ∏ j, (σ(y_j) ^ q) ^ (s (l_{i j} / q))` times the reduced monomial
  `∏ j, (σ(y_j) ^ s) ^ (l_{i j} % q)`;
* the last stage,
  `TauCeti.Yu.sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero`, which
  makes the coefficients `a_i σ(ξ_i)` with the same data `(l_i, m_i, e_i)` sum to zero.

The Kummer condition of the Kummer-independent case enters as the hypothesis that, for `q ∤ s`,
the reduced monomials `∏ j, (σ(y_j) ^ s) ^ (v_j)` with `0 ≤ v_j < q` are linearly independent
over a coefficient field `F₀` of `K` containing the `σ(y_j) ^ q`, `σ(ε) ^ G₁` and the images of
the `η_o`. This is Yu's shape (2.25): his `q`-th roots are
`γ_j = (α_j ^ (1 / q)) ^ (p ^ κ) ξ ^ r_j`, with `ξ` a root of unity of order `q G` and
`G = q ^ μ G₁`, `q ∤ G₁`. The factor `ξ ^ r_j` need not lie in his coefficient field `K(ξ ^ G₁)`,
and the reduced monomials in the `γ_j` themselves can be dependent over a field containing the
`γ_j ^ q`: for `p = 7`, `K = ℚ(i)`, `q = 2` and `α = 3`, the root of unity `ζ ^ r` has order `6`
and `√3 ∈ ℚ(ζ₁₂)`. What makes the root of unity factor harmless is Yu's restriction of the
support to `G₁ ∣ ∑ j, r_j l_{i j}`: since `q` is prime to `G₁`, the sum `∑ j, r_j (l_{i j} / q ^ J)`
is then constant modulo `G₁` on each support class of stage `J`, so the factor `σ(ε) ^ (…)` is a
common factor of the class times an element of `F₀`.

## Main results

* `TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_pow_eq_zero_of_lt`: Yu's Lemma 2.3,
  the vanishing of the auxiliary functions of every stage `J ≤ J₀` on every support class.
* `TauCeti.Yu.eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`: when moreover
  `q ^ J₀ > L_n`, the counting inequality of the last stage holds and the `ξ_i` sharing the data
  `(l_{i₀}, m_{i₀}, e_{i₀})` are linearly independent over `ℚ`, the coefficient `a_{i₀}` vanishes.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.4,
  Lemmas 2.3–2.5, and §2.5.
-/

public section

open Finset NormedSpace NumberField Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

/-- A `p`-adic integer `u` with `q ^ J u = 1` is the rational number `1 / q ^ J`. -/
private theorem coe_eq_ratCast_one_div_pow {q J : ℕ} {u : ℤ_[p]} (hu : (q : ℤ_[p]) ^ J * u = 1) :
    (u : ℚ_[p]) = ((1 / q ^ J : ℚ) : ℚ_[p]) := by
  have h := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hu
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_one] at h
  rw [eq_one_div_of_mul_eq_one_right h, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]

/-- If `q ^ J u = 1`, then `u s + m` is the rational number `s / q ^ J + m`. -/
private theorem coe_mul_natCast_add_natCast_eq {q J : ℕ} {u : ℤ_[p]}
    (hu : (q : ℤ_[p]) ^ J * u = 1) (s m : ℕ) :
    ((u * s + m : ℤ_[p]) : ℚ_[p]) = (((s : ℚ) / q ^ J + m : ℚ) : ℚ_[p]) := by
  rw [PadicInt.coe_add, PadicInt.coe_mul, coe_eq_ratCast_one_div_pow hu]
  push_cast
  ring

/-- The rational number `s / d + m` has denominator dividing `d`. -/
private theorem natCast_mul_div_add_mem_range_intCast {d : ℕ} (hd : d ≠ 0) (s m : ℕ) :
    (d : ℚ) * ((s : ℚ) / d + m) ∈ Set.range (Int.cast : ℤ → ℚ) :=
  ⟨s + d * m, by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
    push_cast
    field_simp⟩

/-- The exponents `l / q ^ J` of stage `J` are bounded by `L / q ^ J`. -/
private theorem ediv_pow_bounds {q : ℕ} (hq : 0 < q) (J : ℕ) {l : ℤ} {L : ℕ}
    (hl : 0 ≤ l ∧ l ≤ L) : 0 ≤ l / q ^ J ∧ l / q ^ J ≤ ((L / q ^ J : ℕ) : ℤ) := by
  have hqJ : (0 : ℤ) < q ^ J := pow_pos (by exact_mod_cast hq) J
  rw [Int.natCast_div, Nat.cast_pow]
  exact ⟨Int.ediv_nonneg hl.1 hqJ.le, Int.ediv_le_ediv hqJ hl.2⟩

/-- An index of the last stage with the base-`q` digits of `l_{i₀}` below `J₀`, the same
quotients `l_i / q ^ J₀` and the same `(m_i, e_i)` has the same data `(l_i, m_i, e_i)` as `i₀`. -/
private theorem coe_filter_filter_subset {q J₀ : ℕ} {t : Finset κ} {l : κ → Option ι → ℤ}
    {m e : κ → ℕ} (i₀ : κ) :
    (((t.filter fun i ↦ ∀ J' < J₀, ∀ j, l i j / q ^ J' % q = l i₀ j / q ^ J' % q).filter fun i ↦
      (fun j ↦ l i j / q ^ J₀) = (fun j ↦ l i₀ j / q ^ J₀) ∧ m i = m i₀ ∧ e i = e i₀ :
        Finset κ) : Set κ) ⊆ {i | i ∈ t ∧ l i = l i₀ ∧ m i = m i₀ ∧ e i = e i₀} := fun i hi ↦ by
  obtain ⟨hit, hl, hm, he⟩ := mem_filter.1 hi
  exact ⟨(mem_filter.1 hit).1, _root_.funext fun j ↦ Int.eq_of_forall_ediv_pow_emod_eq
    (fun J' hJ' ↦ (mem_filter.1 hit).2 J' hJ' j) (congrFun hl j), hm, he⟩

/-- **The root of unity exponent on a support class.** Let `G₁` be prime to `q`, and let the
exponent vectors `0 ≤ l_i` of `t` satisfy `G₁ ∣ ∑ j, r_j l_{i j}`. Then on the support class of
stage `J` with base-`q` digits `v`, the sums `∑ j, r_j (l_{i j} / q ^ J)` are `c + G₁ k_i` for a
common `c` and natural numbers `k_i`. -/
private theorem exists_sum_mul_toNat_ediv_pow_eq_add_mul {q G₁ : ℕ} (hG₁ : G₁.Coprime q)
    {r : Option ι → ℕ} {t : Finset κ} {l : κ → Option ι → ℤ}
    (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j) (hrl : ∀ i ∈ t, (G₁ : ℤ) ∣ ∑ j, (r j : ℤ) * l i j) (J : ℕ)
    (v : ℕ → Option ι → ℤ) :
    ∃ (c : ℕ) (k : κ → ℕ), ∀ i ∈ t.filter (fun i ↦ ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j),
      ∑ j, r j * (l i j / q ^ J).toNat = c + G₁ * k i := by
  set R : κ → ℕ := fun i ↦ ∑ j, r j * (l i j / q ^ J).toNat
  rcases (t.filter fun i ↦ ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j).eq_empty_or_nonempty
    with h | hne
  · exact ⟨0, 0, by simp [h]⟩
  -- measure from the least value `R i₁` on the class
  obtain ⟨i₁, hi₁, hmin⟩ := exists_min_image _ R hne
  refine ⟨R i₁, fun i ↦ (R i - R i₁) / G₁, fun i hi ↦ ?_⟩
  have hR (i : κ) (hi : i ∈ t) : (R i : ℤ) = ∑ j, (r j : ℤ) * (l i j / q ^ J) := by
    simp only [R, Nat.cast_sum, Nat.cast_mul,
      Int.toNat_of_nonneg (Int.ediv_nonneg (hl i hi _) (pow_nonneg (Int.natCast_nonneg q) J))]
  obtain ⟨hit, hiv⟩ := mem_filter.1 hi
  obtain ⟨hi₁t, hi₁v⟩ := mem_filter.1 hi₁
  -- `q ^ J (R i - R i₁) = ∑ j, r_j (l_{i j} - l_{i₁ j})` is divisible by `G₁`, prime to `q ^ J`
  have hdvd : (G₁ : ℤ) ∣ (R i : ℤ) - R i₁ := by
    refine ((Nat.isCoprime_iff_coprime.2 hG₁).pow_right (n := J)).dvd_of_dvd_mul_left ?_
    have h := dvd_sub (hrl i hit) (hrl i₁ hi₁t)
    simp only [← sum_sub_distrib, ← mul_sub,
      Int.sub_eq_pow_mul_sub_ediv_pow_of_forall_ediv_pow_emod_eq fun J' hJ' ↦
        (hiv J' hJ' _).trans (hi₁v J' hJ' _).symm] at h
    rw [hR i hit, hR i₁ hi₁t, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    simpa only [← mul_sub, mul_left_comm (r _ : ℤ), Nat.cast_pow] using h
  rw [← Nat.cast_sub (hmin i hi), Int.natCast_dvd_natCast] at hdvd
  rw [Nat.mul_div_cancel' hdvd]
  exact (Nat.add_sub_cancel' (hmin i hi)).symm

/-- **Kummer splitting at `s / q`.** Let `γ_j ∈ F` be `q`-th roots of `β_j ^ N ζ ^ r_j` with
`σ(γ_j)` in the exponential disc, and write `γ_j = y_j ε ^ r_j`. Let `α₀_j` be an element of a
field `F₀` of coefficients of `K` with image `σ(y_j) ^ q`. Then, for nonnegative exponents `l`,
the exponential factor of `l` at `s / q` is `σ(ε) ^ (s ∑ j, r_j l_j)` times
`∏ j, α₀_j ^ (s (l_j / q))` times the reduced monomial `∏ j, (σ(y_j) ^ s) ^ (l_j % q)`. -/
private theorem exp_div_mul_sum_intCast_mul_log_eq_pow_mul_algebraMap_mul_prod [CompleteSpace K]
    {F : Type*} [Field F] (σ : F →+* K) {β : Option ι → F} {ζ : F} {N q : ℕ} (hq : ¬p ∣ q)
    {r : Option ι → ℕ} {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0)
    (hγq : ∀ j, γ j ^ q = β j ^ N * ζ ^ r j) {y : Option ι → F} {ε : F}
    (hγy : ∀ j, γ j = y j * ε ^ r j) {F₀ : Type*} [Field F₀] [Algebra F₀ K]
    {α₀ : Option ι → F₀} (hα₀ : ∀ j, algebraMap F₀ K (α₀ j) = σ (y j) ^ q) (s : ℕ)
    {l : Option ι → ℤ} (hl : ∀ j, 0 ≤ l j) :
    exp ((s / q : K) * ∑ j, (l j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) =
      σ ε ^ (s * ∑ j, r j * (l j).toNat) * algebraMap F₀ K (∏ j, (α₀ j ^ s) ^ (l j / q)) *
        ∏ j, (σ (y j) ^ s) ^ (l j % q).toNat := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (dvd_zero p)
  -- `(z ^ q) ^ (l / q) z ^ (l % q) = z ^ l` for `0 ≤ l`
  have hsplit (z : K) {l : ℤ} (hl : 0 ≤ l) :
      (z ^ q) ^ (l / q) * z ^ (l % q).toNat = z ^ l.toNat := by
    lift l to ℕ using hl
    rw [← Int.natCast_div, zpow_natCast, ← Int.natCast_emod, Int.toNat_natCast, Int.toNat_natCast,
      ← pow_mul, ← pow_add, Nat.div_add_mod]
  -- both sides are `∏ j, (σ(γ_j) ^ s) ^ l_j`
  rw [exp_div_mul_sum_intCast_mul_log_eq_prod_mul_prod hq
    (fun j _ ↦ norm_map_pow_mul_map_pow_sub_one_lt σ (hγ j) (hγq j)), ← prod_mul_distrib,
    map_prod, mul_assoc, ← prod_mul_distrib]
  have hL (j : Option ι) : ((σ (β j) ^ N * σ ζ ^ r j) ^ s) ^ (l j / q) *
      (exp (log (σ (β j) ^ N * σ ζ ^ r j) / q) ^ s) ^ (l j % q).toNat =
        (σ (y j) ^ s) ^ (l j).toNat * σ ε ^ (s * (r j * (l j).toNat)) := by
    have hα : σ (β j) ^ N * σ ζ ^ r j = σ (γ j) ^ q := by
      rw [← map_pow, ← map_pow, ← map_mul, ← hγq, map_pow]
    rw [hα, exp_log_pow_div_natCast hq0 (hγ j), pow_right_comm, hsplit _ (hl j), hγy, map_mul,
      map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hR (j : Option ι) : algebraMap F₀ K ((α₀ j ^ s) ^ (l j / q)) *
      (σ (y j) ^ s) ^ (l j % q).toNat = (σ (y j) ^ s) ^ (l j).toNat := by
    rw [map_zpow₀, map_pow, hα₀, pow_right_comm, hsplit _ (hl j)]
  simp only [hL, hR, prod_mul_distrib, prod_pow_eq_pow_sum, mul_sum]
  ring

/-- **Yu's main inductive argument** (Yu 1990, Lemma 2.3). Let `F` be a number field with a
finite place `w` and an embedding `σ : F →+* K` into the complete `p`-adic field `K` with
`w(z) ^ ρ ≤ ‖σ z‖`. Let `β_j ∈ F`, let `ζ ∈ F` have finite order, let `q` be prime to `p` and let
`γ_j ∈ F` be `q`-th roots, `γ_j ^ q = β_j ^ N ζ ^ r_j`, whose images `σ(γ_j)` lie in the
exponential disc, and write `γ_j = y_j ε ^ r_j` with `y_j, ε ∈ F`. Let `a_i` be integers and
`ξ_i = ∏ o, η_o ^ g_{i o}` monomials in elements `η_o ∈ F`, with `g_{i o} ≤ G_o` and
`‖a_i σ(ξ_i)‖ ≤ C`. Let `G₁` be prime to `q`. Assume the Kummer condition: `σ(y_j) ^ q`,
`σ(ε) ^ G₁` and `σ(η_o)` lie in a field `F₀` of coefficients of `K`, and for `q ∤ s` the monomials
`∏ j, (σ(y_j) ^ s) ^ v_j`, `0 ≤ v_j < q`, are linearly independent over `F₀`. Let
`0 ≤ l_{i j} ≤ L_j` with `G₁ ∣ ∑ j, r_j l_{i j}`, let `e_i ≤ E`, let the `m_i` be natural numbers,
and let `L₁` be a natural number (Yu's `L₋₁`, not the bound `L_j` of the index `j = 1`). With
`y_j = γ_j`, `ε = 1` and `G₁ = 1` the Kummer condition is on the `γ_j` themselves; in Yu's
application `ε` is his root of unity `ξ` and the `y_j` are the `(α_j ^ (1 / q)) ^ (p ^ κ)`.

Suppose that the function of stage `0`,

`∑_{i ∈ t} a_i σ(ξ_i) Δ(s + m_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (s ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`,

vanishes at the integers `0 ≤ s < N'_0` prime to `q`, for all orders `τ₀ + ∑ j, τ_j ≤ T_0`. Suppose
that `T_{J + 1} ≤ T_J` and that at each stage `J < J₀` the hypotheses of the passage
`TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt` hold for the exponents
`l_i / q ^ J`, bounded by `L_j / q ^ J`, at the radius `c_J`, on the grid `N'_J` to order `T_J`: the
analytic upper bound is smaller than the arithmetic lower bound at every point `s / q` with
`s < N'_{J + 1}` prime to `q` and every order `τ₀ + ∑ j, τ_j ≤ T_{J + 1}`, on every support class.
Then for every `J ≤ J₀`, every choice `v` of base-`q` digits and `u = q⁻ᴶ`, the function of stage
`J` on the support class of `v`,

`∑_{i ∈ t, (l_{i j} / q ^ J') % q = v_{J' j} for J' < J} a_i σ(ξ_i) Δ(u s + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n (l_{i j} / q ^ J) - b_j (l_{i n} / q ^ J); τ_j)`
`  exp (s ∑ j, (l_{i j} / q ^ J) log (σ(β_j) ^ N σ(ζ) ^ r_j))`,

vanishes at the integers `0 ≤ s < N'_J` prime to `q`, for all orders `τ₀ + ∑ j, τ_j ≤ T_J`. Here
`none` is the index `n` and the divisions of integers are rounded down. -/
theorem sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_pow_eq_zero_of_lt [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N q : ℕ} (hq : p.Coprime q) {r : Option ι → ℕ} {γ : Option ι → F}
    (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) (hγq : ∀ j, γ j ^ q = β j ^ N * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) {G₁ : ℕ} (hG₁ : G₁.Coprime q)
    {F₀ : Type*} [Field F₀] [Algebra F₀ K] {α₀ : Option ι → F₀}
    (hα₀ : ∀ j, algebraMap F₀ K (α₀ j) = σ (y j) ^ q) {ε₀ : F₀}
    (hε₀ : algebraMap F₀ K ε₀ = σ ε ^ G₁) {ν : Type*} [Fintype ν] {η : ν → F} {η₀ : ν → F₀}
    (hη₀ : ∀ o, algebraMap F₀ K (η₀ o) = σ (η o))
    (hli : ∀ s : ℕ, ¬q ∣ s →
      LinearIndependent F₀ fun v : Option ι → Fin q ↦ ∏ j, (σ (y j) ^ s) ^ (v j : ℕ))
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    (hrl : ∀ i ∈ t, (G₁ : ℤ) ∣ ∑ j, (r j : ℤ) * l i j)
    {J₀ : ℕ} {c : ℕ → ℝ} (hc : ∀ J < J₀, 1 ≤ c J)
    (hγc : ∀ J < J₀, ∀ i ∈ t, ‖∑ j : ι, (((l i (some j) / q ^ J : ℤ) : K) -
      (b (some j) : K) / (b none : K) * ((l i none / q ^ J : ℤ) : K)) *
        log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c J < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {g : κ → ν → ℕ} {G : ν → ℕ}
    (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ t, ‖(a i : K) * σ (∏ o, η o ^ g i o)‖ ≤ C) {m : κ → ℕ}
    {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {N' T : ℕ → ℕ}
    (hT : ∀ J < J₀, T (J + 1) ≤ T J)
    (hzero : ∀ s < N' 0, ¬q ∣ s → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T 0 →
      ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((s + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    (hlt : ∀ J < J₀, ∀ v : ℕ → Option ι → ℤ, ∀ s < N' (J + 1), ¬q ∣ s →
      ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T (J + 1) →
      max (max ((c J)⁻¹ ^ τ₀ * (C * (c J ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) / c J ^ ((range (N' J)).filter (¬q ∣ ·)).card) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c J ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) / ‖((N' J - 1)! : ℤ_[p])‖) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)) *
              (Ξ * c J * max (N' J : ℝ) 1) ^ (T J - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F *
        Real.log ((L₁ + 1)! ^ E * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * E) *
          ∑ i ∈ t with ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j, |(a i : ℝ)| *
            |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval
                ((s : ℚ) / q ^ (J + 1) + m i) *
              ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
                ((b none * (l i (some j) / q ^ J) - b (some j) * (l i none / q ^ J) : ℤ) : ℚ) :
                  ℚ) : ℝ)|) +
        (s / q * N * ∑ j, ((L j / q ^ J : ℕ) : ℝ) * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o))))))
    {J : ℕ} (hJ : J ≤ J₀) (v : ℕ → Option ι → ℤ) {u : ℤ_[p]} (hu : (q : ℤ_[p]) ^ J * u = 1)
    {s : ℕ} (hs : s < N' J) (hsq : ¬q ∣ s) {τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T J) :
    ∑ i ∈ t with ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j, (a i : K) * σ (∏ o, η o ^ g i o) *
        algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * (l i (some j) / q ^ J) - b (some j) * (l i none / q ^ J) : ℤ) :
            ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, ((l i j / q ^ J : ℤ) : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
  have hq' : ¬p ∣ q := (Fact.out : p.Prime).coprime_iff_not_dvd.1 hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq' (dvd_zero p)
  have hqZ : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  -- the `p`-adic integers `U J = q⁻ᴶ`
  obtain ⟨z, hz⟩ :=
    (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hq)).exists_right_inv
  have hU (J : ℕ) : (q : ℤ_[p]) ^ J * z ^ J = 1 := by rw [← mul_pow, hz, one_pow]
  obtain rfl : u = z ^ J := mul_left_cancel₀ (pow_ne_zero J (left_ne_zero_of_mul_eq_one hz))
    (hu.trans (hU J).symm)
  clear hu
  revert v s τ₀ τ
  induction J with
  | zero =>
    intro v s hs hsq τ₀ τ hτ
    rw [filter_true_of_mem fun i _ J' hJ' ↦ absurd hJ' (Nat.not_lt_zero _)]
    simpa only [pow_zero, Int.ediv_one, one_mul] using hzero s hs hsq τ₀ τ hτ
  | succ J ih =>
    intro v s hs hsq τ₀ τ hτ
    have hJ' : J < J₀ := hJ
    have hsub : (t.filter fun i ↦ ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j) ⊆ t :=
      filter_subset _ _
    have hl' (i : κ) (hi : i ∈ t) (j : Option ι) : 0 ≤ l i j / q ^ J :=
      Int.ediv_nonneg (hl i hi j).1 (pow_nonneg hqZ J)
    -- the root of unity factor of `σ(γ_j) = σ(y_j) σ(ε) ^ r_j` on the support class is
    -- `σ(ε) ^ c` times a power of `σ(ε) ^ G₁ ∈ F₀`
    obtain ⟨c, k, hck⟩ := exists_sum_mul_toNat_ediv_pow_eq_add_mul hG₁
      (fun i hi j ↦ (hl i hi j).1) hrl J v
    -- Yu's Lemmas 2.4 and 2.5 at stage `J`, for the residue class `v J`
    have h := sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt σ w hσ hζ hq hγ hγq hb
      hb_le (l := fun i j ↦ l i j / q ^ J) (L := fun j ↦ L j / q ^ J)
      (fun i hi j ↦ ediv_pow_bounds (Nat.pos_of_ne_zero hq0) J (hl i (hsub hi) j))
      (hc J hJ') (fun i hi ↦ hγc J hJ' i (hsub hi)) hΞ hℓ (fun i hi ↦ hg i (hsub hi)) hC
      (fun i hi ↦ ha i (hsub hi))
      (u := z ^ J) (PadicInt.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ (hU J)))
      (m := fun i ↦ (m i : ℤ_[p])) (fun i hi ↦ he i (hsub hi)) hq
      (fun s hs hsq τ₀ τ hτ ↦ ih hJ'.le v hs hsq hτ) hη₀ (hli s hsq)
      (θ := σ ε ^ (s * c))
      (f := fun i ↦ ε₀ ^ (s * k i) * ∏ j, (α₀ j ^ s) ^ (l i j / q ^ J / q))
      (fun i hi ↦ by
        rw [exp_div_mul_sum_intCast_mul_log_eq_pow_mul_algebraMap_mul_prod σ hq' hγ hγq hγy hα₀ s
          (hl' i (hsub hi)), hck i hi, map_mul, map_pow, hε₀]
        ring)
      (u' := z ^ (J + 1)) (by rw [pow_succ, mul_left_comm, hz, mul_one])
      (x := fun i ↦ (s : ℚ) / q ^ (J + 1) + m i)
      (fun i _ ↦ coe_mul_natCast_add_natCast_eq (hU (J + 1)) s (m i))
      (d := q ^ (J + 1)) (pow_pos (Nat.pos_of_ne_zero hq0) _)
      (fun i _ ↦ by
        simpa only [Nat.cast_pow] using
          natCast_mul_div_add_mem_range_intCast (pow_ne_zero (J + 1) hq0) s (m i))
      (hT J hJ') (fun τ hτ ↦ by
        simpa only [Nat.cast_pow] using hlt J hJ' v s hs hsq τ₀ τ hτ) (v J) hτ
    -- the support class of stage `J + 1` is the residue class `v J` of that of stage `J`
    rw [filter_congr fun i _ ↦ Nat.forall_lt_succ_right, ← filter_filter]
    simpa only [Int.ediv_ediv_of_nonneg (pow_nonneg hqZ J), ← pow_succ] using h

/-- **Yu's main inductive argument: a coefficient with ℚ-independent class vanishes**
(Yu 1990, §§2.4–2.5). Assume
the hypotheses of `TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_pow_eq_zero_of_lt`,
with `m_i ≤ L₁` and `1 ≤ e_i ≤ L₀ + 1` (so `E = L₀ + 1`). Suppose that the last stage `J₀` is
so large that `L_n < q ^ J₀`, and that the counting inequality of the last stage holds:
`(L₁ + 1) (L₀ + 1) < (T_{J₀} + 1 - ∑ j, L_j / q ^ J₀) · #{s < N'_{J₀} | q ∤ s}`. Let `i₀ ∈ t`
be such that the monomials `ξ_i` of the indices `i ∈ t` with the same data
`(l_i, m_i, e_i) = (l_{i₀}, m_{i₀}, e_{i₀})` are linearly independent over `ℚ`. Then `a_{i₀} = 0`.

In Yu's application the indices are pairs `i = (λ, d)`, the class of `i₀` is `{λ₀} × J` and the
`ξ_d`, `d ∈ J`, form a basis of the number field over `ℚ`; the coefficients of stage `0` are not
all zero (his Lemma 2.1), so the hypotheses cannot all hold: one of the comparisons of analytic and
arithmetic bounds fails. When there are no `η_o`, so that every `ξ_i = 1`, the independence
hypothesis says that `i₀` is the only index of `t` with its data `(l_i, m_i, e_i)`. -/
theorem eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N q : ℕ} (hq : p.Coprime q) {r : Option ι → ℕ} {γ : Option ι → F}
    (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) (hγq : ∀ j, γ j ^ q = β j ^ N * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) {G₁ : ℕ} (hG₁ : G₁.Coprime q)
    {F₀ : Type*} [Field F₀] [Algebra F₀ K] {α₀ : Option ι → F₀}
    (hα₀ : ∀ j, algebraMap F₀ K (α₀ j) = σ (y j) ^ q) {ε₀ : F₀}
    (hε₀ : algebraMap F₀ K ε₀ = σ ε ^ G₁) {ν : Type*} [Fintype ν] {η : ν → F} {η₀ : ν → F₀}
    (hη₀ : ∀ o, algebraMap F₀ K (η₀ o) = σ (η o))
    (hli : ∀ s : ℕ, ¬q ∣ s →
      LinearIndependent F₀ fun v : Option ι → Fin q ↦ ∏ j, (σ (y j) ^ s) ^ (v j : ℕ))
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    (hrl : ∀ i ∈ t, (G₁ : ℤ) ∣ ∑ j, (r j : ℤ) * l i j)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀) {c : ℕ → ℝ} (hc : ∀ J < J₀, 1 ≤ c J)
    (hγc : ∀ J < J₀, ∀ i ∈ t, ‖∑ j : ι, (((l i (some j) / q ^ J : ℤ) : K) -
      (b (some j) : K) / (b none : K) * ((l i none / q ^ J : ℤ) : K)) *
        log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c J < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {g : κ → ν → ℕ} {G : ν → ℕ}
    (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ t, ‖(a i : K) * σ (∏ o, η o ^ g i o)‖ ≤ C) {m : κ → ℕ}
    {L₁ : ℕ} (hm : ∀ i ∈ t, m i ≤ L₁) {e : κ → ℕ} {L₀ : ℕ}
    (he : ∀ i ∈ t, 1 ≤ e i ∧ e i ≤ L₀ + 1)
    {N' T : ℕ → ℕ} (hT : ∀ J < J₀, T (J + 1) ≤ T J)
    (hcount : (L₁ + 1) * (L₀ + 1) <
      (T J₀ + 1 - ∑ j : ι, L (some j) / q ^ J₀) * #((range (N' J₀)).filter (¬q ∣ ·)))
    (hzero : ∀ s < N' 0, ¬q ∣ s → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T 0 →
      ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((s + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    (hlt : ∀ J < J₀, ∀ v : ℕ → Option ι → ℤ, ∀ s < N' (J + 1), ¬q ∣ s →
      ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T (J + 1) →
      max (max ((c J)⁻¹ ^ τ₀ * (C * (c J ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ (L₀ + 1)) *
          (‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) / c J ^ ((range (N' J)).filter (¬q ∣ ·)).card) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c J ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) / ‖((N' J - 1)! : ℤ_[p])‖) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)) *
              (Ξ * c J * max (N' J : ℝ) 1) ^ (T J - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F *
        Real.log ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) *
          ∑ i ∈ t with ∀ J' < J, ∀ j, l i j / q ^ J' % q = v J' j, |(a i : ℝ)| *
            |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval
                ((s : ℚ) / q ^ (J + 1) + m i) *
              ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
                ((b none * (l i (some j) / q ^ J) - b (some j) * (l i none / q ^ J) : ℤ) : ℚ) :
                  ℚ) : ℝ)|) +
        (s / q * N * ∑ j, ((L j / q ^ J : ℕ) : ℝ) * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o))))))
    {i₀ : κ} (hi₀ : i₀ ∈ t)
    (hξ : LinearIndepOn ℚ (fun i ↦ ∏ o, η o ^ g i o)
      {i | i ∈ t ∧ l i = l i₀ ∧ m i = m i₀ ∧ e i = e i₀}) : a i₀ = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne' ((Nat.coprime_zero_right p).1 hq)
  -- the support class of `i₀` at the last stage, given by the base-`q` digits of `l_{i₀}`
  set v : ℕ → Option ι → ℤ := fun J' j ↦ l i₀ j / q ^ J' % q
  obtain ⟨z, hz⟩ :=
    (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hq)).exists_right_inv
  have hU : (q : ℤ_[p]) ^ J₀ * z ^ J₀ = 1 := by rw [← mul_pow, hz, one_pow]
  have hα (j : Option ι) := norm_map_pow_mul_map_pow_sub_one_lt σ (hγ j) (hγq j)
  -- the class of `i₀` at the last stage is that of the data `(l_{i₀}, m_{i₀}, e_{i₀})`
  set S := (t.filter fun i ↦ ∀ J' < J₀, ∀ j, l i j / q ^ J' % q = v J' j).filter fun i ↦
    (fun j ↦ l i j / q ^ J₀) = (fun j ↦ l i₀ j / q ^ J₀) ∧ m i = m i₀ ∧ e i = e i₀
  have hi₀S : i₀ ∈ S := mem_filter.2 ⟨mem_filter.2 ⟨hi₀, fun _ _ _ ↦ rfl⟩, rfl, rfl, rfl⟩
  -- the last stage: the coefficients `a_i σ(ξ_i)` of the class sum to zero
  have h := sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero
    (t := t.filter fun i ↦ ∀ J' < J₀, ∀ j, l i j / q ^ J' % q = v J' j)
    (a := fun i ↦ (a i : K) * σ (∏ o, η o ^ g i o))
    (fun h ↦ hb (by rw [h, Int.cast_zero])) (l := fun i j ↦ l i j / q ^ J₀)
    (L := fun j ↦ L (some j) / q ^ J₀)
    (fun i hi ↦ by
      have hl' := hl i (mem_filter.1 hi).1
      exact ⟨Int.ediv_eq_zero_of_lt (hl' none).1 ((hl' none).2.trans_lt (by exact_mod_cast hJ₀)),
        fun j ↦ ediv_pow_bounds (Nat.pos_of_ne_zero hq0) J₀ (hl' (some j))⟩)
    (α := fun j ↦ log (σ (β j) ^ N * σ ζ ^ r j)) (u := z ^ J₀) (u₀ := 1 / q ^ J₀)
    (one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq0))) (coe_eq_ratCast_one_div_pow hU)
    (fun i hi ↦ hm i (mem_filter.1 hi).1) (fun i hi ↦ he i (mem_filter.1 hi).1)
    hcount
    (fun s hs hsq τ₀ τ hτ ↦ sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_pow_eq_zero_of_lt σ w hσ
      hζ hq hγ hγq hγy hG₁ hα₀ hε₀ hη₀ hli hb hb_le hl hrl hc hγc hΞ hℓ hg hC ha
      (fun i hi ↦ (he i hi).2) hT hzero hlt le_rfl v hU hs hsq hτ)
    (i₀ := i₀)
    (fun s _ _ ↦ by
      rw [mul_sum]
      simp_rw [← mul_assoc, ← Int.cast_natCast (R := K) s, ← Int.cast_mul]
      rw [Finset.exp_sum_intCast_mul_log _ fun j _ ↦ hα j]
      refine prod_ne_zero_iff.2 fun j _ ↦ zpow_ne_zero _ fun h0 ↦ ?_
      have := hα j
      rw [h0, zero_sub, norm_neg, norm_one] at this
      exact (amiceRadius_lt_one 0).not_gt this)
  -- the `ξ_i` of the class are linearly independent over `ℚ`, and `σ` is injective
  have hF : ∑ i ∈ S, ((a i : ℚ) • ∏ o, η o ^ g i o : F) = 0 := by
    refine σ.injective ?_
    rw [map_zero, ← h, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Rat.smul_def, map_mul, map_ratCast, Rat.cast_intCast]
  exact_mod_cast linearIndepOn_iff'.1 hξ S (fun i ↦ (a i : ℚ)) (coe_filter_filter_subset i₀) hF i₀
    hi₀S

end TauCeti.Yu
