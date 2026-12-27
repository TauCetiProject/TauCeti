/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Evaluation
public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Yu's arithmetic lower bound

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, each step
of Yu's Lemma 2.3 compares two bounds for the values of the auxiliary function

`φ(y; τ₀, τ) = ∑_{λ, d} p(λ, d) ξ_d Δ(u y + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀)`
`  ∏ j, Δ(b_n λ_j - b_j λ_n; τ_j) exp (y ∑ j, λ_j log (β_j ^ N ζ ^ r_j))`

at a natural number `y = s`. Here the `p(λ, d)` are the rational integers of Yu's Lemma 2.1
(`TauCeti.Yu.exists_auxiliaryCoefficients`) and `ξ_d` runs over a basis of the number field over `ℚ`
consisting of monomials in a root of unity and the `β_j` (Yu 1990, (2.52)). The analytic upper
bound, `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow`, holds at every
`p`-adic integer once `φ` vanishes on Yu's grid. This file proves the other half, a lower bound for
a nonzero value at a natural number `s` (Yu 1990, Lemma 1.3, as used in the proof of Lemma 2.3).

* **The value is algebraic.** Let `β_j` and the root of unity `ζ` lie in a number field `F`
  embedded in the `p`-adic field `K` by `σ`. When each `σ(β_j) ^ N σ(ζ) ^ r_j` lies in the
  exponential disc,
  `exp (s ∑ j, λ_j log (σ(β_j) ^ N σ(ζ) ^ r_j)) = ∏ j, σ(β_j ^ N ζ ^ r_j) ^ (λ_j s)`
  (`Finset.exp_sum_intCast_mul_log`). So for integer coefficients `p(λ, d)`, monomials
  `ξ_d ∈ F` and rational evaluation points `u s + λ₋₁ = x_λ`, the value `φ(s; τ₀, τ)` is the image
  under `σ` of `y = ∑_{λ, d} p(λ, d) ξ_d Λ_λ ∏ j, (β_j ^ N ζ ^ r_j) ^ (λ_j s)` with rational
  `Λ_λ` (`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_map`).
* **Denominators.** If `d x_λ` is an integer, then `D Λ_λ` is an integer for
  `D = (L₋₁ + 1)! ^ E d ^ ((L₋₁ + 1) E)` when every `λ₀ + 1 ≤ E`
  (`TauCeti.factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`),
  since `Δ(w; k)` is an integer at integers `w`.
* **Liouville's inequality.** At a finite place `w` of `F`,
  `NumberField.FinitePlace.neg_log_apply_sum_mul_prod_pow_le` bounds `-log w(D y)`, a sum of
  monomials in the `β_j ^ N ζ ^ r_j` and in the factors `η_o` of the `ξ_d = ∏ o, η_o ^ g_{d o}`,
  and `w(D) ≤ 1`. The height of `β_j ^ N ζ ^ r_j` is at most `N h(β_j)` because `ζ` has height
  zero. If `w(z) ^ ρ ≤ ‖σ z‖` for all `z ∈ F`, then
  `NumberField.FinitePlace.neg_mul_le_log_norm_of_neg_log_le` transfers this through `σ`, giving
  `log ‖φ(s; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑ |p(λ, d)| |Λ_λ|) + s N ∑ j, L_j h(β_j)`
  `  + ∑ o, G_o h(η_o))` when `g_{d o} ≤ G_o`
  (`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp`).

For `K` a finite extension of `ℚ_p` with the norm extending that of `ℚ_p`, and `σ` inducing the
place `w`, one can take `ρ = 1 / (e f)`, where `e` and `f` are the ramification index and residue
degree of `w` over `p`.

Comparing with the analytic upper bound gives the extrapolation step of Yu's Lemma 2.3,
`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`: if `φ` vanishes on Yu's grid to
order `T`, and the analytic bound at a natural number `s` is smaller than
`exp (-ρ ([F : ℚ] log (D ∑ |p(λ, d)| |Λ_λ|) + s N ∑ j, L_j h(β_j) + ∑ o, G_o h(η_o)))`, then
`φ(s; τ₀, τ) = 0`.
It is proved in `TauCeti.NumberTheory.Transcendental.Yu.InductiveStep`, as the case `k = 1` of
the vanishing at the points `s / k`.

## Main results

* `TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_map`: at a natural number, the value of the
  auxiliary function is the image under `σ` of an element of the number field.
* `TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp`: Yu's arithmetic lower bound
  for the values of the auxiliary function at natural numbers.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.3, and §2.4, the proof of Lemma 2.3 following (2.80)–(2.87).
-/

public section

open Finset NormedSpace NumberField Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

/-- At a natural number `s`, the exponential factors of Yu's auxiliary function are the images of
products of powers in `F`. -/
private theorem exp_natCast_mul_sum_eq [CompleteSpace K] {F : Type*} [Field F] (σ : F →+* K)
    {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) {l : Option ι → ℤ}
    (hl : ∀ j, 0 ≤ l j) (s : ℕ) :
    exp ((s : K) * ∑ j, (l j : K) * log (σ (γ j))) = σ (∏ j, γ j ^ (l j * s).toNat) := by
  have h := Finset.exp_sum_intCast_mul_log (p := p) univ (fun j _ ↦ hγ j) fun j ↦ l j * s
  simp only [Int.cast_mul, Int.cast_natCast] at h
  rw [mul_sum, map_prod]
  convert h using 2 with j _
  · exact sum_congr rfl fun j _ ↦ by ring
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (mul_nonneg (hl j) (Nat.cast_nonneg s))]

/-- `D Λ` is an integer for `D = k! ^ E d ^ (k E)` and
`Λ = Δ(x; k, e, τ₀) ∏ j, Δ(w_j; τ_j)` with `e ≤ E`, integers `w_j` and `d x ∈ ℤ`. -/
private theorem exists_intCast_eq_mul_eval_mul_prod_eval (k : ℕ) {e E : ℕ} (he : e ≤ E)
    (τ₀ : ℕ) (τ : ι → ℕ) {d : ℕ} {x : ℚ} (hx : (d : ℚ) * x ∈ Set.range (Int.cast : ℤ → ℚ))
    (w : ι → ℤ) : ∃ z : ℤ, (z : ℚ) = ((k ! ^ E * d ^ (k * E) : ℕ) : ℚ) *
      ((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) k ^ e)).eval x *
        ∏ j, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval ((w j : ℤ) : ℚ)) := by
  obtain ⟨z, hz⟩ :=
    factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast k e τ₀ hx
  -- `Δ(w_j; τ_j)` is an integer, by the denominator bound with `l = 1` and `m = 0`.
  have hcj (j : ι) : ∃ c : ℤ, (c : ℚ) = (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval (w j : ℚ) := by
    obtain ⟨c, hc⟩ := lcm_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
      (τ j) 1 0 (w j)
    exact ⟨c, by simpa using hc⟩
  choose cj hcj using hcj
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨((k ! ^ c * d ^ (k * c) : ℕ) : ℤ) * z * ∏ j, cj j, ?_⟩
  simp only [Int.cast_mul, Int.cast_prod, hz, hcj, Nat.cast_mul, Nat.cast_pow, mul_add, pow_add]
  push_cast
  ring

/-- Suppose each `σ(β_j) ^ N σ(ζ) ^ r_j` lies in the exponential disc, `l_{i j} ≥ 0` for
`i ∈ t`, and `x_i ∈ ℚ` is the value of `u s + m_i` for `i ∈ t`. Then at a natural number `s`,
Yu's auxiliary function with coefficients `a_i σ(ξ_i)`, `a_i ∈ ℤ` and `ξ_i ∈ F`, is the image
under `σ` of an element of `F`, namely of
`∑ i ∈ t, a_i ξ_i Λ_i ∏ j, (β_j ^ N ζ ^ r_j) ^ (l_{i j} s)` with the rational values
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`. -/
theorem sum_mul_aeval_hasseDeriv_mul_exp_eq_map [CompleteSpace K] {F : Type*} [Field F]
    (σ : F →+* K) {t : Finset κ} (a : κ → ℤ) (ξ : κ → F) (β : Option ι → F) (ζ : F) {N : ℕ}
    {r : Option ι → ℕ} (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0)
    (b : Option ι → ℤ) {l : κ → Option ι → ℤ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j) (u : ℤ_[p])
    (m : κ → ℤ_[p]) (L₁ : ℕ) (e : κ → ℕ) (s : ℕ) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i) (τ₀ : ℕ) (τ : ι → ℕ) :
    ∑ i ∈ t, (a i : K) * σ (ξ i) * algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) =
      σ (∑ i ∈ t, (a i : F) * ξ i *
        (((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
          ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
            ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : F) *
        ∏ j, (β j ^ N * ζ ^ r j) ^ (l i j * s).toNat) := by
  rw [map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hexp := exp_natCast_mul_sum_eq σ (γ := fun j ↦ β j ^ N * ζ ^ r j)
    (fun j ↦ by simpa using hα j) (fun j ↦ hl i hi j) s
  simp only [map_mul, map_pow] at hexp
  -- The rational factor, through `ℚ → ℚ_[p] → K`.
  have hprod : ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
      (Ring.multichoose (X + 1 : ℚ[X]) (τ j)) = algebraMap ℚ ℚ_[p]
        (∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ)) := by
    rw [map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← map_intCast (algebraMap ℚ ℚ_[p]), aeval_algebraMap_apply_eq_algebraMap_eval]
  have hΔ : aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) =
      algebraMap ℚ ℚ_[p] ((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval
        (x i)) := by
    rw [← eq_ratCast (algebraMap ℚ ℚ_[p]), aeval_algebraMap_apply_eq_algebraMap_eval]
  -- Both sides are `a_i σ(ξ_i) Λ_i ∏ j, σ(γ_j) ^ (l_{i j} s)`, with `Λ_i` cast along
  -- `ℚ → ℚ_[p] → K`.
  rw [hexp, hx i hi, hΔ, hprod, ← map_mul, eq_ratCast, map_ratCast]
  simp only [map_mul, map_intCast, map_ratCast]

/-- The height term of Liouville's inequality for the monomials in `η` and the
`β_j ^ N ζ ^ r_j`: since `ζ` has height zero, it is `s N ∑ j, L_j h(β_j) + ∑ o, G_o h(η_o)`. -/
private theorem sum_mul_logHeight₁_sum_elim_eq {F : Type*} [Field F] [NumberField F] {ν : Type*}
    [Fintype ν]
    (η : ν → F) (G : ν → ℕ) (β : Option ι → F) {ζ : F} (hζ : IsOfFinOrder ζ) (N : ℕ)
    (r : Option ι → ℕ) (L : Option ι → ℕ) (s : ℕ) :
    ∑ o, ((Sum.elim G (fun j ↦ L j * s) o : ℕ) : ℝ) *
        Height.logHeight₁ (Sum.elim η (fun j ↦ β j ^ N * ζ ^ r j) o) =
      s * N * ∑ j, L j * Height.logHeight₁ (β j) + ∑ o, G o * Height.logHeight₁ (η o) := by
  rw [Fintype.sum_sum_type, add_comm]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Height.logHeight₁_mul_of_isOfFinOrder _ (hζ.pow), Height.logHeight₁_pow]
  push_cast
  ring

/-- **Yu's arithmetic lower bound** (Yu 1990, Lemma 1.3 in the proof of Lemma 2.3). Let `F`
be a number field with a finite place `w`, and `σ : F →+* K` an embedding into the `p`-adic field
`K` with `w(z) ^ ρ ≤ ‖σ z‖` for some real `ρ` (necessarily `ρ > 0`). Let `β_j ∈ F`, let `ζ ∈ F`
have finite order, and suppose that each `σ(β_j) ^ N σ(ζ) ^ r_j` lies in the exponential disc.
Consider, at a natural number `s`, the value

`φ(s; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(u s + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) exp (s ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`

with integer coefficients `a_i`, monomials `ξ_i = ∏ o, η_o ^ g_{i o}` in elements `η_o ∈ F` with
`g_{i o} ≤ G_o`, exponents `0 ≤ l_{i j} ≤ L_j` and `e_i ≤ E`. Suppose that the `p`-adic integers
`u s + m_i` are rational numbers `x_i` with `d x_i ∈ ℤ` for some `d > 0`, and let
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) ∈ ℚ` and
`D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)`. Then

`log ‖φ(s; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + s N ∑ j, L_j h(β_j)`
`  + ∑ o, G_o h(η_o))`,

where `h` is the logarithmic height `logHeight₁`, relative to `F`. The bound is meaningful for
`φ(s; τ₀, τ) ≠ 0`; for `φ(s; τ₀, τ) = 0` the left side is `0`.

In Yu's application `u = q⁻ᴶ`, `m_i = λ₋₁`, `e_i = λ₀ + 1`, `d = q ^ J`, `none` is the index
`n`, and `ξ_i` is the element `ξ_d` of the basis of the number field over `ℚ` attached to the
coefficient `a_i = p(λ, d)`, a monomial in a root of unity and the `β_j` (Yu 1990, (2.52)); with
no `η_o` it is `1`. -/
theorem neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp [CompleteSpace K] {F : Type*} [Field F]
    [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖)
    {t : Finset κ} (a : κ → ℤ) {ν : Type*} [Fintype ν] (η : ν → F) (g : κ → ν → ℕ)
    {G : ν → ℕ} (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) (β : Option ι → F) {ζ : F}
    (hζ : IsOfFinOrder ζ) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0)
    (b : Option ι → ℤ) {l : κ → Option ι → ℤ} {L : Option ι → ℕ}
    (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j) (u : ℤ_[p]) (m : κ → ℤ_[p]) (L₁ : ℕ)
    {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) (s : ℕ) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ)) (τ₀ : ℕ) (τ : ι → ℕ) :
    -(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        (s * N * ∑ j, L j * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o)))) ≤
      Real.log ‖∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j))‖ := by
  classical
  -- The rational factors `Λ_i`, kept opaque, and the integers `z_i = D Λ_i`.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : κ → ℚ, ∀ i, Λ i =
      (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
        ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) := ⟨_, fun _ ↦ rfl⟩
  set D : ℕ := (L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E)
  have hint (i : κ) (hi : i ∈ t) : ∃ z : ℤ, (z : ℚ) = D * Λ i := by
    rw [hΛ]
    exact exists_intCast_eq_mul_eval_mul_prod_eval (L₁ + 1) (he i hi) τ₀ τ (hdx i hi) _
  choose! z hz using hint
  rw [sum_mul_aeval_hasseDeriv_mul_exp_eq_map σ a (fun i ↦ ∏ o, η o ^ g i o) β ζ hα b
    (fun i hi j ↦ (hl i hi j).1) u m L₁ e s hx τ₀ τ]
  simp only [← hΛ]
  refine w.neg_mul_le_log_norm_of_neg_log_le σ hσ (D := D) (by positivity) ?_
  -- Liouville's inequality for `D y = ∑_i a_i z_i ∏ o, η_o ^ g_{i o} ∏ j, γ_j ^ (l_{i j} s)`, a
  -- sum of monomials in the family `(η, γ)` indexed by `ν ⊕ Option ι`.
  set y : ν ⊕ Option ι → F := Sum.elim η fun j ↦ β j ^ N * ζ ^ r j
  have hDy :
      (D : F) * ∑ i ∈ t, (a i : F) * (∏ o, η o ^ g i o) * (Λ i : F) *
        ∏ j, (β j ^ N * ζ ^ r j) ^ (l i j * s).toNat =
      ∑ i ∈ t, ((a i * z i : ℤ) : F) *
        ∏ o, y o ^ Sum.elim (g i) (fun j ↦ (l i j * s).toNat) o := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have := congrArg (Rat.cast : ℚ → F) (hz i hi)
    push_cast at this ⊢
    rw [Fintype.prod_sum_type, this]
    simp only [y, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [hDy]
  refine (FinitePlace.neg_log_apply_sum_mul_prod_pow_le w t (fun i ↦ a i * z i)
    (L := Sum.elim G fun j ↦ L j * s) (fun i hi o ↦ ?_) y).trans_eq ?_
  · rcases o with o | j
    · exact hg i hi o
    · simp only [Sum.elim_inr]
      rw [Int.toNat_le]
      push_cast
      exact mul_le_mul_of_nonneg_right (hl i hi j).2 (Nat.cast_nonneg s)
  -- The coefficient sum is `D ∑_i |a_i| |Λ_i|`, and `h(β_j ^ N ζ ^ r_j) = N h(β_j)`.
  congr 1
  · congr 2
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have := congrArg (Rat.cast : ℚ → ℝ) (hz i hi)
    push_cast at this ⊢
    rw [abs_mul, this, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ D by positivity)]
    simp only [D]
    push_cast
    ring
  · exact sum_mul_logHeight₁_sum_elim_eq η G β hζ N r L s

end TauCeti.Yu
