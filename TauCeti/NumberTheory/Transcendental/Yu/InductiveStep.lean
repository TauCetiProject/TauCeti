/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.Liouville
public import TauCeti.NumberTheory.Transcendental.Yu.Refinement
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Algebra.Logarithm.Ultrametric
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Transcendental.Yu.AnalyticBound

/-!
# Yu's inductive step: the vanishing at `s / k` and the next stage

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function of stage `J` is

`φ(y; τ₀, τ) = ∑_{λ, d} p(λ, d) ξ_d Δ(u y + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀)`
`  ∏ j, Δ(b_n λ_j - b_j λ_n; τ_j) exp (y ∑ j, λ_j log (β_j ^ N ζ ^ r_j))`,

with `u = q⁻ᴶ`, rational integers `p(λ, d)` and monomials `ξ_d = ∏ o, η_o ^ g_{d o}` in elements
`η_o` of the number field (Yu's basis (2.52) of the number field over `ℚ`), and it vanishes, to
order `T`, at the integers of a grid prime to an auxiliary integer `q` prime to `p`. Yu's Lemma 2.4
extends this vanishing to the points `y = s / q`, and his Lemma 2.5 turns the vanishing at `s / q`
into the vanishing at `s` of the functions of stage `J + 1`, one for each residue class of the
exponents `λ` modulo `q`. This file proves both steps, for a point denominator `k` (in Yu's
application `k = q`); the first holds for every `k`, the second needs `k` prime to `p`.

* **The value at `s / k` is algebraic.** Suppose that the number field `F` contains `k`-th roots
  `γ_j` of `β_j ^ N ζ ^ r_j` whose images `σ(γ_j)` lie in the exponential disc. If `k y = s`, then
  `exp (y ∑ j, l_j log (σ(β_j) ^ N σ(ζ) ^ r_j)) = exp (s ∑ j, l_j log σ(γ_j))`, so Yu's arithmetic
  lower bound at the natural number `s`,
  `TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp`, applies to the `γ_j`. Since
  `k h(γ_j) = N h(β_j)`, this gives
  `log ‖φ(y; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑ |p(λ, d)| |Λ_λ|) + (s / k) N ∑ j, L_j h(β_j)`
  `  + ∑ o, G_o h(η_o))` when `g_{d o} ≤ G_o`
  (`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp_of_natCast_mul_eq`). Here
  `[F : ℚ]` is the degree of a field containing the `k`-th roots.
* **Yu's Lemma 2.4.** Comparing this lower bound with the analytic upper bound
  `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow` at the `p`-adic
  integer `y` shows that `φ(y; τ₀, τ) = 0` whenever the analytic bound is the smaller
  (`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq`). For `k = 1`
  this is the extrapolation step of Yu's Lemma 2.3 at the natural numbers `s`
  (`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`).
* **The next stage.** At a fixed order `τ₀`, the factors `p(λ, d) Δ(u s / k + λ₋₁; …, τ₀)` are
  rational, so the coefficients `p(λ, d) ξ_d Δ(u s / k + λ₋₁; …, τ₀)` lie in every coefficient
  field `F₀` of `K` containing the images of the `η_o`, and the vanishing at `s / k` for all
  orders `τ₀ + ∑ j, τ_j ≤ T'` is a vanishing over `F₀`. Under the Kummer condition on `F₀`, Yu's
  refinement of the support classes,
  `TauCeti.Yu.sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero`, splits it along the
  residue classes `λ ≡ v (mod k)`. The result,
  `TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt`, is the vanishing at
  the natural number `s` of the functions of stage `J + 1`: the exponents are `λ / k`, the
  polynomial factor is evaluated at `u' s + λ₋₁` with `k u' = u`, and the orders are those
  `τ₀ + ∑ j, τ_j ≤ T'` at which the comparison of Lemma 2.4 holds.

## Main results

* `TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp_of_natCast_mul_eq`: Yu's
  arithmetic lower bound at the points `s / k`.
* `TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq`: Yu's Lemma 2.4,
  the vanishing at `s / k`.
* `TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`: its case `k = 1`, the
  extrapolation step of Yu's Lemma 2.3 at the natural numbers `s`.
* `TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt`: the passage from stage
  `J` to stage `J + 1` (Lemmas 2.4 and 2.5).

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.3, and §2.4, the proof of Lemma 2.3 following (2.80)–(2.87), and Lemmas 2.4 and 2.5
  and their proofs.
-/

public section

open Finset NormedSpace NumberField Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

/-- If `σ(γ)` lies in the exponential disc and `γ ^ k = β ^ N ζ ^ r`, then so does
`σ(β) ^ N σ(ζ) ^ r = σ(γ) ^ k`. -/
theorem norm_map_pow_mul_map_pow_sub_one_lt {F : Type*} [Field F] (σ : F →+* K)
    {β ζ γ : F} {N k r : ℕ} (hγ : ‖σ γ - 1‖ < amiceRadius p 0) (hγk : γ ^ k = β ^ N * ζ ^ r) :
    ‖σ β ^ N * σ ζ ^ r - 1‖ < amiceRadius p 0 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have h1 : ‖σ γ‖ = 1 := norm_eq_one_of_norm_one_sub_lt_one
    (by rw [norm_sub_rev]; exact hγ.trans (amiceRadius_lt_one 0))
  rw [← map_pow, ← map_pow, ← map_mul, ← hγk, map_pow]
  exact (norm_pow_sub_one_le_norm_sub_one h1.le k).trans_lt hγ

/-- At a rational point `x` of `ℚ_[p]`, the coefficient `a ξ P(x)` of Yu's auxiliary function
lies in every coefficient field `F₀` of `K` that contains `ξ`. -/
private theorem intCast_mul_mul_algebraMap_aeval_mul_eq {F₀ : Type*} [Field F₀] [Algebra F₀ K]
    (a : ℤ) {ξ : K} {ξ₀ : F₀} (hξ : algebraMap F₀ K ξ₀ = ξ) {z : ℚ_[p]} {x : ℚ} (hx : z = x)
    (P : ℚ[X]) (w : ℚ_[p]) :
    (a : K) * ξ * algebraMap ℚ_[p] K (aeval z P * w) =
      algebraMap F₀ K ((a * P.eval x : ℚ) * ξ₀) * algebraMap ℚ_[p] K w := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [hx, ← eq_ratCast (algebraMap ℚ ℚ_[p]) x, aeval_algebraMap_apply_eq_algebraMap_eval,
    map_mul, map_mul, hξ, eq_ratCast, map_ratCast, map_ratCast, Rat.cast_mul, Rat.cast_intCast]
  ring

/-- **Yu's arithmetic lower bound at the points `s / k`** (Yu 1990, Lemma 1.3 in the proof of
Lemma 2.4). Let `F` be a number field with a finite place `w`, and `σ : F →+* K` an embedding into
the `p`-adic field `K` with `w(z) ^ ρ ≤ ‖σ z‖`. Let `β_j ∈ F`, let `ζ ∈ F` have finite order, and
let `γ_j ∈ F` be `k`-th roots, `γ_j ^ k = β_j ^ N ζ ^ r_j`, whose images `σ(γ_j)` lie in the
exponential disc. Let `y` be a `p`-adic integer with `k y = s` for a natural number `s`. Consider
the value

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(u y + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`

with integer coefficients `a_i`, monomials `ξ_i = ∏ o, η_o ^ g_{i o}` in elements `η_o ∈ F` with
`g_{i o} ≤ G_o`, exponents `0 ≤ l_{i j} ≤ L_j` and `e_i ≤ E`. Suppose that the `p`-adic integers
`u y + m_i` are rational numbers `x_i` with `d x_i ∈ ℤ` for some `d > 0`, and let
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) ∈ ℚ` and
`D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)`. Then

`log ‖φ(y; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + (s / k) N ∑ j, L_j h(β_j)`
`  + ∑ o, G_o h(η_o))`,

where `h` is the logarithmic height `logHeight₁`. The bound is meaningful for `φ(y; τ₀, τ) ≠ 0`;
for `φ(y; τ₀, τ) = 0` the left side is `0`. For `k = 1` and `γ_j = β_j ^ N ζ ^ r_j` this is the
bound `TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp` at `s`. -/
theorem neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp_of_natCast_mul_eq [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} (a : κ → ℤ) {ν : Type*} [Fintype ν] (η : ν → F)
    (g : κ → ν → ℕ) {G : ν → ℕ} (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) (β : Option ι → F) {ζ : F}
    (hζ : IsOfFinOrder ζ) {N k : ℕ} {r : Option ι → ℕ} {γ : Option ι → F}
    (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) (hγk : ∀ j, γ j ^ k = β j ^ N * ζ ^ r j)
    (b : Option ι → ℤ) {l : κ → Option ι → ℤ} {L : Option ι → ℕ}
    (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j) (u : ℤ_[p]) (m : κ → ℤ_[p]) (L₁ : ℕ)
    {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {s : ℕ} {y : ℤ_[p]} (hy : (k : ℤ_[p]) * y = s)
    {x : κ → ℚ} (hx : ∀ i ∈ t, ((u * y + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ)) (τ₀ : ℕ) (τ : ι → ℕ) :
    -(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        (s / k * N * ∑ j, L j * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o)))) ≤
      Real.log ‖∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (algebraMap ℚ_[p] K y * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j))‖ := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have h := neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp σ w hσ a η g hg γ
    IsOfFinOrder.one
    (N := 1) (r := 0) (fun j ↦ by simpa using hγ j) b hl 0 (fun i ↦ u * y + m i) L₁ he s
    (fun i hi ↦ by simpa using hx i hi) hd hdx τ₀ τ
  simp only [zero_mul, zero_add, pow_one, map_one, Pi.zero_apply, pow_zero, mul_one] at h
  convert h using 5
  · -- the heights: `k h(γ_j) = N h(β_j)`, and `s = 0` when `k = 0`
    have hh (j : Option ι) :
        (k : ℝ) * Height.logHeight₁ (γ j) = N * Height.logHeight₁ (β j) := by
      rw [← Height.logHeight₁_pow, hγk, Height.logHeight₁_mul_of_isOfFinOrder _ hζ.pow,
        Height.logHeight₁_pow]
    rcases eq_or_ne k 0 with rfl | hk
    · obtain rfl : s = 0 := by exact_mod_cast (by simpa using hy.symm : (s : ℤ_[p]) = 0)
      simp
    · rw [Nat.cast_one, mul_one, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
      field_simp
      linear_combination -(s * L j : ℝ) * hh j
  · -- the exponents: `log (σ(β_j) ^ N σ(ζ) ^ r_j) = k log σ(γ_j)` and `k y = s`
    have hlog (j : Option ι) : log (σ (β j) ^ N * σ ζ ^ r j) = k * log (σ (γ j)) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← hγk j, map_pow]
      exact log_pow_of_norm_sub_one_lt_one ((hγ j).trans (amiceRadius_lt_one 0)) k
    have hyK : (k : K) * algebraMap ℚ_[p] K y = s := by
      simpa using congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K z) hy
    simp_rw [hlog, ← hyK, mul_sum]
    congr 2
    exact _root_.funext fun j ↦ by ring

/-- **Yu's Lemma 2.4: the vanishing at `s / k`.** Assume the hypotheses of Yu's analytic upper
bound `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow` for the
auxiliary function

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(u y + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`,

in particular its vanishing at the integers `0 ≤ j < N'` not divisible by `q`, to order `T`.
Assume moreover the hypotheses of the arithmetic lower bound
`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp_of_natCast_mul_eq` at a
`p`-adic integer `y` with `k y = s`: the number field `F` contains `k`-th roots `γ_j` of
`β_j ^ N ζ ^ r_j` with `σ(γ_j)` in the exponential disc, and the `p`-adic integers `u y + m_i` are
rational numbers `x_i` with `d x_i ∈ ℤ`. If the analytic upper bound at `y` is smaller than the
arithmetic lower bound

`exp (-ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + (s / k) N ∑ j, L_j h(β_j) + ∑ o, G_o h(η_o)))`,

with `D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)` and
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`, then `φ(y; τ₀, τ) = 0`.

In Yu's application `k = q`, so that `y = s / q` (Yu 1990, §2.4, Lemma 2.4). -/
theorem sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N k : ℕ} {r : Option ι → ℕ} {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0)
    (hγk : ∀ j, γ j ^ k = β j ^ N * ζ ^ r j)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    {c : ℝ} (hc : 1 ≤ c)
    (hγc : ∀ i ∈ t, ‖∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
      (l i none : K)) * log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c <
        (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {ν : Type*} [Fintype ν] {η : ν → F} {g : κ → ν → ℕ} {G : ν → ℕ}
    (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ t, ‖(a i : K) * σ (∏ o, η o ^ g i o)‖ ≤ C) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    {m : κ → ℤ_[p]} {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {q : ℕ}
    (hq : p.Coprime q) {N' T : ℕ}
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T) {s : ℕ} {y : ℤ_[p]}
    (hy : (k : ℤ_[p]) * y = s) {x : κ → ℚ} (hx : ∀ i ∈ t, ((u * y + m i : ℤ_[p]) : ℚ_[p]) = x i)
    {d : ℕ} (hd : 0 < d) (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ))
    (hlt : max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N').filter (¬q ∣ ·)).card) ^
            (T + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range N').filter (¬q ∣ ·)).card - 1) / ‖((N' - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N' : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        (s / k * N * ∑ j, L j * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o)))))) :
    ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
        (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp (algebraMap ℚ_[p] K y * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  by_contra hne
  have hα (j : Option ι) := norm_map_pow_mul_map_pow_sub_one_lt σ (hγ j) (hγk j)
  -- The analytic bound is stated over a `ℚ`-algebra; any `ℚ`-algebra structure on `K` will do.
  let : Algebra ℚ K := ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  have hup := norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow
    (σ.toMonoidHom.isOfFinOrder hζ) hα hb hb_le hc hγc hΞ hℓ hC ha hu he hq hzero hτ y
  have hlow := neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp_of_natCast_mul_eq σ w hσ a η g
    hg β hζ hγ hγk b hl u m L₁ he hy hx hd hdx τ₀ τ
  rw [Real.le_log_iff_exp_le (norm_pos_iff.2 hne)] at hlow
  exact (hlow.trans hup).not_gt hlt

/-- **The extrapolation step of Yu's Lemma 2.3.** Assume the hypotheses of Yu's analytic upper
bound `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow` for the
auxiliary function

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(u y + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`,

in particular its vanishing at the integers `0 ≤ j < N'` not divisible by `q`, to order `T`. Assume
moreover the hypotheses of Yu's arithmetic lower bound
`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp` at a natural number `s`: the
data `β_j`, `ζ`, the integer coefficients `a_i` and the monomials `ξ_i = ∏ o, η_o ^ g_{i o}` with
`g_{i o} ≤ G_o` come from a number field `F` with a finite place
`w` and an embedding `σ : F →+* K` with `w(z) ^ ρ ≤ ‖σ z‖`, the exponents satisfy
`0 ≤ l_{i j} ≤ L_j`, and the `p`-adic integers `u s + m_i` are rational numbers `x_i` with
`d x_i ∈ ℤ`. If the analytic upper bound at `s` is smaller than the arithmetic lower bound

`exp (-ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + s N ∑ j, L_j h(β_j) + ∑ o, G_o h(η_o)))`,

with `D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)` and
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`, then `φ(s; τ₀, τ) = 0`.

This is how each step of Yu's Lemma 2.3 enlarges the set of zeros of `φ_{J,t}` (Yu 1990,
§2.4, the proof of Lemma 2.3). It is the special case `k = 1`, `γ_j = β_j ^ N ζ ^ r_j` of Yu's
Lemma 2.4, `TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq`. -/
theorem sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N : ℕ} {r : Option ι → ℕ} (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    {c : ℝ} (hc : 1 ≤ c)
    (hγ : ∀ i ∈ t, ‖∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
      (l i none : K)) * log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c <
        (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {ν : Type*} [Fintype ν] {η : ν → F} {g : κ → ν → ℕ} {G : ν → ℕ}
    (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ t, ‖(a i : K) * σ (∏ o, η o ^ g i o)‖ ≤ C) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    {m : κ → ℤ_[p]} {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {q : ℕ}
    (hq : p.Coprime q) {N' T : ℕ}
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T) (s : ℕ) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ))
    (hlt : max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N').filter (¬q ∣ ·)).card) ^
            (T + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range N').filter (¬q ∣ ·)).card - 1) / ‖((N' - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N' : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        (s * N * ∑ j, L j * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o)))))) :
    ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
  simpa using sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq σ w hσ hζ
    (k := 1) (γ := fun j ↦ β j ^ N * ζ ^ r j) (by simpa using hα) (fun j ↦ pow_one _) hb hb_le hl
    hc hγ hΞ hℓ hg hC ha hu he hq hzero hτ (s := s) (y := s) (by simp) hx hd hdx
    (by simpa using hlt)

/-- **Yu's passage from stage `J` to stage `J + 1`** (Yu 1990, Lemmas 2.4 and 2.5). Assume the
hypotheses of Yu's Lemma 2.4,
`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq`, for the auxiliary
function

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i σ(ξ_i) Δ(u y + m_i; L₁ + 1, e_i, τ₀)`
`  ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} log α_j)`, `α_j = σ(β_j) ^ N σ(ζ) ^ r_j`,

at the point `y = s / k`, for a fixed order `τ₀` and all orders `τ` with `τ₀ + ∑ j, τ_j ≤ T'`,
where `k` is prime to `p` and `T' ≤ T`. Write the rational number `u y + m_i` as `u' s + m_i`
with `k u' = u`. Assume moreover the hypotheses of Yu's refinement of the support classes,
`TauCeti.Yu.sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero`, for a coefficient field
`F₀` of `K` containing the images `σ(η_o)` of the factors of the `ξ_i`: at `s / k` the exponential
factor of `l_i` is
`θ f_i ∏ j, δ_j ^ (l_{i j} mod k)` with `f_i ∈ F₀`, and the reduced monomials in the `δ_j` are
linearly independent over `F₀`. Then for every residue class `v` modulo `k`, the function of stage
`J + 1` on that class,

`∑_{l_i ≡ v} a_i σ(ξ_i) Δ(u' s + m_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l'_{i j} - b_j l'_{i n}; τ_j)`
`  exp (s ∑ j, l'_{i j} log α_j)`, `l' = l / k`,

vanishes for all orders `τ₀ + ∑ j, τ_j ≤ T'`. Here `none` is the index `n`. -/
theorem sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N k : ℕ} (hk : p.Coprime k) {r : Option ι → ℕ} {γ : Option ι → F}
    (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) (hγk : ∀ j, γ j ^ k = β j ^ N * ζ ^ r j)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    {c : ℝ} (hc : 1 ≤ c)
    (hγc : ∀ i ∈ t, ‖∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
      (l i none : K)) * log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c <
        (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {ν : Type*} [Fintype ν] {η : ν → F} {g : κ → ν → ℕ} {G : ν → ℕ}
    (hg : ∀ i ∈ t, ∀ o, g i o ≤ G o) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ t, ‖(a i : K) * σ (∏ o, η o ^ g i o)‖ ≤ C) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    {m : κ → ℤ_[p]} {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {q : ℕ}
    (hq : p.Coprime q) {N' T : ℕ}
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, (a i : K) * σ (∏ o, η o ^ g i o) * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    {F₀ : Type*} [Field F₀] [Algebra F₀ K] {η₀ : ν → F₀}
    (hη₀ : ∀ o, algebraMap F₀ K (η₀ o) = σ (η o)) {δ : Option ι → K}
    (hli : LinearIndependent F₀ fun v : Option ι → Fin k ↦ ∏ j, δ j ^ (v j : ℕ))
    {s : ℕ} {θ : K} {f : κ → F₀}
    (hE : ∀ i ∈ t, exp ((s / k : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) =
      θ * algebraMap F₀ K (f i) * ∏ j, δ j ^ (l i j % k).toNat)
    {u' : ℤ_[p]} (hu' : (k : ℤ_[p]) * u' = u) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u' * s + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ)) {τ₀ T' : ℕ} (hT' : T' ≤ T)
    (hlt : ∀ τ : ι → ℕ, τ₀ + ∑ i, τ i ≤ T' →
      max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N').filter (¬q ∣ ·)).card) ^
            (T + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range N').filter (¬q ∣ ·)).card - 1) / ‖((N' - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N' : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        (s / k * N * ∑ j, L j * Height.logHeight₁ (β j) +
          ∑ o, G o * Height.logHeight₁ (η o))))))
    (v : Option ι → ℤ) {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T') :
    ∑ i ∈ t with ∀ j, l i j % k = v j, (a i : K) * σ (∏ o, η o ^ g i o) *
        algebraMap ℚ_[p] K
        (aeval ((u' * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * (l i (some j) / k) - b (some j) * (l i none / k) : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, ((l i j / k : ℤ) : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
  have hk' : ¬ p ∣ k := (Fact.out : p.Prime).coprime_iff_not_dvd.1 hk
  -- the point `y = s / k` of `ℤ_[p]`, at which `u y = u' s`
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], (k : ℤ_[p]) * y = s := by
    obtain ⟨z, hz⟩ :=
      (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hk)).exists_right_inv
    exact ⟨z * s, by rw [← mul_assoc, hz, one_mul]⟩
  have huy (i : κ) : u * y + m i = u' * s + m i := by rw [← hu', ← hy]; ring
  have hyK : algebraMap ℚ_[p] K y = s / k := by
    have hk0 : (k : K) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_natCast_eq_one_of_not_dvd hk']
      exact one_ne_zero)
    rw [eq_div_iff hk0, mul_comm]
    simpa using congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K z) hy
  -- the coefficients `a_i ξ_i Δ(x_i; L₁ + 1, e_i, τ₀)` of the support classes, in `F₀`
  have hξ (i : κ) : algebraMap F₀ K (∏ o, η₀ o ^ g i o) = σ (∏ o, η o ^ g i o) := by
    simp only [map_prod, map_pow, hη₀]
  set c' : κ → F₀ := fun i ↦ ((a i * (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^
    e i)).eval (x i) : ℚ) : F₀) * ∏ o, η₀ o ^ g i o
  -- Yu's Lemma 2.4: the vanishing at `s / k`, to order `T' - τ₀` in the remaining variables
  have hzero' (τ : ι → ℕ) (hτ : ∑ j, τ j ≤ T' - τ₀) : ∑ i ∈ t, algebraMap F₀ K (c' i) *
      algebraMap ℚ_[p] K (∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
        (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s / k : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
    have h := sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt_of_natCast_mul_eq σ w hσ hζ hγ hγk
      hb hb_le hl hc hγc hΞ hℓ hg hC ha hu he hq hzero (τ₀ := τ₀) (τ := τ) (by omega) hy
      (fun i hi ↦ by rw [huy]; exact hx i hi) hd hdx (hlt τ (by omega))
    rw [hyK] at h
    rw [← h]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [huy, intCast_mul_mul_algebraMap_aeval_mul_eq (a i) (hξ i) (hx i hi)]
  -- Yu's Lemma 2.5: the refinement of the support classes
  have h := sum_filter_mul_prod_aeval_multichoose_mul_exp_ediv_eq_zero hk
    (fun j ↦ norm_map_pow_mul_map_pow_sub_one_lt σ (hγ j) (hγk j)) hli hE b c' hzero' v
    (τ := τ) (by omega)
  rw [← h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [intCast_mul_mul_algebraMap_aeval_mul_eq (a i) (hξ i) (hx i (mem_filter.1 hi).1)]

end TauCeti.Yu
