/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Levy.Gaussian
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.GaltonWatson.LocalLimit.DomainOfAttraction
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.LocalLimit.Stable
import TauCeti.Probability.GaltonWatson.TailBounds
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming

/-!
# The total progeny of many ancestors in a stable domain of attraction

Let `ν` be an offspring law on `ℕ` of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let
`|F_r|` be the total number of vertices of `r` independent Bienaymé–Galton–Watson (BGW) trees with
offspring law `ν`. By `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw`
this is also the total progeny of the Galton–Watson process started from `r` individuals. Suppose
that `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a stable law of index `α`,
where `a n > 0` for large `n`, and let `g` be the continuous density of this law. This file gives
the asymptotics of `P(|F_r| = n)` as the number `r` of trees tends to infinity, uniformly in `n`.

If `a ⌈A r⌉₊ ∼ r`, then as `r → ∞`, uniformly over all `n ≡ r (mod d)`,

`(A r / d) P(|F_r| = n) - h(n / A r) → 0`, where `h(t) = t ^ (-(1 + 1 / α)) g(-t ^ (-1 / α))`.

If `1 < α ≤ 2`, then `h` is a probability density: in continuous time, by Kendall's identity, it is
the density of the first passage time at `-1` of the stable Lévy process whose value at time `1` has
density `g`. The first cases are the following.

* If the generating function of `ν` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit
  circle, with `α > 1` and `c ≠ 0`, then one can take `A r = r ^ α` and `g = stableDensity α c`.
* If `ν` is critical of finite variance `σ² > 0`, then one can take `A r = r²`, `g` is the density
  of `N(0, σ²)` and `h` is the density of the Lévy law of location `0` and scale `1 / σ²`.

As `n → ∞`, the estimate of `TauCeti.Probability.GaltonWatson.LocalLimit.DomainOfAttraction` has an
error proportional to `r`, and is informative for `r` at most of the order of `a n`. This file also
gives an estimate uniform over all `r ≡ n (mod d)`: `(n / d) P(|F_r| = n) - (r / a n) g(-r / a n)`
tends to `0` as `n → ∞`.

The interesting case is `1 < α ≤ 2`. With the centering `n` the limit law is strictly stable, so for
the index `1` it would be a Cauchy law, which has two heavy tails and is not the limit of sums of
offspring numbers. If `α < 1`, then `g` vanishes on `(-∞, 0]`, so that `h = 0` is not a probability
density, and the estimates only say that `P(|F_r| = n)` is `o(1 / A r)` or `o(1 / n)`, uniformly.
In this case a tree is infinite with positive probability, so that `P(|F_r| < ∞) → 0` as `r → ∞`,
and `|F_r| / A r` does not converge in distribution to a stable law.

## Proof

The main step is the bound `n a n P(|F_r| = n) ≤ C r exp (-c r / a n)` for large `n` and all `r`. By
the local limit theorem for one tree, `P(|T| > n)` is at least of order `1 / a n` when `g(0) > 0`,
that is for `α ≥ 1`; for `α < 1` the tree `T` is infinite with positive probability. If `|F_r| ≤ n`,
each of the `r` trees has at most `n` vertices, so `P(|F_r| ≤ n) ≤ exp (-c r / a n)`. Now split a
forest with `n` vertices into two halves: one of them has at least `n / 2` vertices, which has
probability `O(r / (n a n))` at each such size, and the other has at most `n` vertices.

The estimate as `r → ∞` then follows from the one as `n → ∞`. If `n` is of the order of `A r`, or
larger, then `r / a n` is close to `(n / A r) ^ (-1 / α)`, since `a` is regularly varying with index
`1 / α`. If `n` is of smaller order, then by Potter's bounds `A r / n` is at most a power of
`r / a n`, and the exponential bound shows that both terms are small.

If `1 < α ≤ 2`, the size `|T|` of one tree is almost surely finite but not integrable, and `|F_r|`
is a sum of `r` independent copies of it. So in this case the estimate as `r → ∞` can also be seen
as the local limit theorem for this sum, with a stable limit law of index `1 / α`. The proof here
does not need the tail of `|T|` up to a constant factor `1 + o(1)`, and identifies the limit
density.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_atTop`: the local limit
  theorem as the number of trees tends to infinity.
* `ProbabilityTheory.iIndepFun.localLimit_natCast_mul_bgwForestLaw_sum_vertexCount`: the local limit
  theorem as `n → ∞`, uniformly over all numbers of trees.
* `ProbabilityTheory.iIndepFun.exists_eventually_mul_bgwForestLaw_sum_vertexCount_le_mul_exp`: the
  exponential decay in the number of trees.
* `ProbabilityTheory.iIndepFun.exists_eventually_le_mul_bgwLaw_real_lt_vertexCount`:
  `P(|T| > n)` is at least of order `1 / a n`.
* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_atTop_of_isLittleO`: the case of an
  expansion of the generating function with `α > 1` and `c ≠ 0`, with the scale `r ^ α`.
* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal`: the case of a
  critical law of finite variance, with the Lévy limit.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3, p. 550, for the estimate as
  `n → ∞` with `r` of the order of the norming constants.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the local limit theorem for sums of
  independent integer variables in a stable domain of attraction, such as `|F_r|` when
  `1 < α ≤ 2`.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.ForestLocalLimitLocal`, theorem `BGW.StableTrees.forestLocalLimit_uniform`: an
  earlier Lean formalization of a local limit theorem for forests, uniform over `n` of the order of
  `N` and `r` at most of the order of the norming constant at `N`, as `N → ∞`. The statements and
  proofs here are not adapted from it.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.iIndepFun

/-! ### Exponential decay in the number of trees -/

section Decay

variable {ν : Measure ℕ} {a : ℕ → ℝ}

/-- If one BGW tree has more than `n` vertices with probability at least `c / x`, then a forest of
`r` independent BGW trees has at most `n` vertices with probability at most `exp (-c r / x)`. -/
private theorem sum_range_bgwForestLaw_real_sum_vertexCount_le_exp {c x : ℝ} {n : ℕ}
    (h : c / x ≤ (bgwLaw ν).real {T | (n : ℕ∞) < T.vertexCount}) (r : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = j} ≤
      Real.exp (-(c * (r / x))) := by
  have hm : Measurable fun F : Fin r → LocallyFiniteTree ↦ ∑ i, (F i).vertexCount :=
    Finset.measurable_fun_sum _ fun i _ ↦
      LocallyFiniteTree.measurable_vertexCount.comp (measurable_pi_apply i)
  calc _ = (bgwForestLaw ν r).real ((fun F ↦ ∑ i, (F i).vertexCount) ⁻¹'
        ((Finset.range (n + 1)).map Nat.castEmbedding : Finset ℕ∞)) :=
        (Finset.sum_map ..).symm.trans <|
          sum_measureReal_preimage_singleton _ fun _ _ ↦ hm (measurableSet_singleton _)
    _ ≤ (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount < (n + 1 : ℕ)} := by
        refine measureReal_mono fun F hF ↦ ?_
        obtain ⟨j, hj, hjF⟩ := Finset.mem_map.1 (Finset.mem_coe.1 (Set.mem_preimage.1 hF))
        exact hjF.symm.trans_lt (Nat.cast_lt.2 (Finset.mem_range.1 hj))
    _ ≤ (1 - (bgwLaw ν).real {T | ((n + 1 : ℕ) : ℕ∞) ≤ T.vertexCount}) ^ r :=
        bgwForestLaw_real_setOf_sum_vertexCount_lt_le_pow r _
    _ ≤ Real.exp (-(c / x)) ^ r := by
        gcongr
        · exact sub_nonneg.2 measureReal_le_one
        · simp only [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top n)]
          linarith [Real.one_sub_le_exp_neg (c / x)]
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- Split a forest of `r + s` BGW trees with `n` vertices into `r` and `s` trees: one of the two
parts has at least `n / 2` vertices. If `x P(|F_t| = j) ≤ M t` for all `t` and all `j` between
`n / 2` and `n`, then `x P(|F_{r + s}| = n)` is at most
`M (r + s) (P(|F_r| ≤ n) + P(|F_s| ≤ n))`. -/
private theorem mul_bgwForestLaw_real_add_sum_vertexCount_le {M x : ℝ} {n : ℕ}
    (h : ∀ t j : ℕ, n ≤ 2 * j → j ≤ n →
      x * (bgwForestLaw ν t).real {F | ∑ i, (F i).vertexCount = j} ≤ M * t) (r s : ℕ) :
    x * (bgwForestLaw ν (r + s)).real {F | ∑ i, (F i).vertexCount = n} ≤
      M * (r + s : ℕ) *
        (∑ j ∈ Finset.range (n + 1), (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = j} +
          ∑ j ∈ Finset.range (n + 1),
            (bgwForestLaw ν s).real {F | ∑ i, (F i).vertexCount = j}) := by
  set u : ℕ → ℕ → ℝ := fun t j ↦ (bgwForestLaw ν t).real {F | ∑ i, (F i).vertexCount = j} with hu
  have hu0 (t j : ℕ) : 0 ≤ u t j := measureReal_nonneg
  have hM : 0 ≤ M := by
    by_contra! hM
    obtain ⟨t, ht⟩ := exists_nat_gt (|x| / -M)
    rw [div_lt_iff₀ (neg_pos.2 hM)] at ht
    have h1 := h t n (by omega) le_rfl
    have h2 : |x * u t n| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg (hu0 t n)]
      exact mul_le_of_le_one_right (abs_nonneg x) measureReal_le_one
    linarith [neg_abs_le (x * u t n)]
  have hsplit : u (r + s) n = ∑ p ∈ Finset.antidiagonal n, u r p.1 * u s p.2 := by
    simp only [hu, measureReal_def, bgwForestLaw_add_sum_vertexCount]
    rw [ENNReal.toReal_sum fun p _ ↦ by finiteness]
    simp
  have hfst : ∑ p ∈ Finset.antidiagonal n, u r p.1 = ∑ j ∈ Finset.range (n + 1), u r j :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ u r i) n
  have hsnd : ∑ p ∈ Finset.antidiagonal n, u s p.2 = ∑ j ∈ Finset.range (n + 1), u s j := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ u s i) n
  have hterm (p : ℕ × ℕ) (hp : p.1 + p.2 = n) : x * (u r p.1 * u s p.2) ≤
      M * (r + s : ℕ) * u r p.1 + M * (r + s : ℕ) * u s p.2 := by
    have h1 := hu0 r p.1
    have h2 := hu0 s p.2
    rcases le_total p.1 p.2 with hle | hle
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ = x * u s p.2 * u r p.1 := by ring
        _ ≤ M * s * u r p.1 :=
          mul_le_mul_of_nonneg_right (h s p.2 (by omega) (by omega)) h1
        _ ≤ _ := by gcongr; omega
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      calc _ = x * u r p.1 * u s p.2 := by ring
        _ ≤ M * r * u s p.2 :=
          mul_le_mul_of_nonneg_right (h r p.1 (by omega) (by omega)) h2
        _ ≤ _ := by gcongr; omega
  calc x * u (r + s) n = ∑ p ∈ Finset.antidiagonal n, x * (u r p.1 * u s p.2) := by
        rw [hsplit, Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.antidiagonal n, (M * (r + s : ℕ) * u r p.1 + M * (r + s : ℕ) * u s p.2) :=
        Finset.sum_le_sum fun p hp ↦ hterm p (Finset.mem_antidiagonal.1 hp)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfst, hsnd, mul_add]

/-- Let `a` be regularly varying. If `n a n P(|F_r| = n) ≤ C r` for large `n` and all `r`, then for
some `M`, `n a n P(|F_r| = j) ≤ M r` for large `n`, all `r` and all `j` between `n / 2` and `n`. -/
private theorem exists_eventually_forall_mul_bgwForestLaw_le_of_le_two_mul {ρ : ℝ}
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {C : ℝ}
    (hU : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤ C * r) :
    ∃ M, ∀ᶠ n : ℕ in atTop, ∀ s j : ℕ, n ≤ 2 * j → j ≤ n →
      n * a n * (bgwForestLaw ν s).real {F | ∑ i, (F i).vertexCount = j} ≤ M * s := by
  obtain ⟨σ, hσ⟩ := exists_gt (max ρ 0)
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.eventually_forall_le_mul_rpow_mul_of_natCeil
    ((le_max_left _ _).trans_lt hσ) one_lt_two).and
      ((tendsto_natCast_atTop_atTop.eventually h.eventually_pos).and hU))
  refine ⟨2 * (2 * 2 ^ σ) * C, eventually_atTop.2 ⟨2 * N + 1, fun n hn s j hj hjn ↦ ?_⟩⟩
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  obtain ⟨hpot, haj, hUj⟩ := hN j (by omega)
  rw [Nat.ceil_natCast] at haj
  have h2 : (n : ℝ) ≤ 2 * j := by exact_mod_cast hj
  have haK : a n ≤ 2 * 2 ^ σ * a j := (hpot n hjn).trans (by
    have : (n : ℝ) / j ≤ 2 := (div_le_iff₀ hj0).2 h2
    gcongr)
  set p := (bgwForestLaw ν s).real {F | ∑ i, (F i).vertexCount = j}
  calc n * a n * p ≤ n * (2 * 2 ^ σ * a j) * p := by gcongr
    _ ≤ 2 * j * (2 * 2 ^ σ * a j) * p := by gcongr
    _ = 2 * (2 * 2 ^ σ) * (j * a j * p) := by ring
    _ ≤ 2 * (2 * 2 ^ σ) * (C * s) := mul_le_mul_of_nonneg_left (hUj s) (by positivity)
    _ = _ := by ring

/-- The exponential bound for `P(|F_r| = n)`, from the bound `n a n P(|F_r| = n) ≤ C r`, uniform in
`r`, and the lower bound `P(|T| > n) ≥ c / a n`: one half of the forest has at least `n / 2`
vertices, and the other at most `n`. -/
private theorem exists_eventually_forall_mul_bgwForestLaw_le_mul_exp {ρ : ℝ}
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {C c : ℝ} (hc : 0 < c)
    (hU : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤ C * r)
    (hT : ∀ᶠ n : ℕ in atTop, c ≤ a n * (bgwLaw ν).real {T | (n : ℕ∞) < T.vertexCount}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤
        C * r * Real.exp (-(c * (r / a n))) := by
  obtain ⟨M, hhalf⟩ := exists_eventually_forall_mul_bgwForestLaw_le_of_le_two_mul h hU
  refine ⟨2 * max M 0 * Real.exp (1 / 2), c / 2, by positivity, ?_⟩
  filter_upwards [hhalf, tendsto_natCast_atTop_atTop.eventually h.eventually_pos, hT]
    with n hn han hTn r
  rw [Nat.ceil_natCast] at han
  -- Since `P(|T| > n) ≤ 1`, the lower bound gives `c ≤ a n`.
  have hca : c / a n ≤ 1 := (div_le_one han).2
    (hTn.trans (mul_le_of_le_one_right han.le measureReal_le_one))
  have hsum (s : ℕ) (hs : r ≤ 2 * s + 1) : ∑ j ∈ Finset.range (n + 1),
      (bgwForestLaw ν s).real {F | ∑ i, (F i).vertexCount = j} ≤
        Real.exp (1 / 2) * Real.exp (-(c / 2 * (r / a n))) := by
    refine (sum_range_bgwForestLaw_real_sum_vertexCount_le_exp
      ((div_le_iff₀' han).2 hTn) s).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hs' : (r : ℝ) ≤ 2 * s + 1 := by exact_mod_cast hs
    calc -(c * (s / a n)) = 1 / 2 * (c / a n) - c / a n * ((2 * s + 1) / 2) := by ring
      _ ≤ 1 / 2 * 1 - c / a n * (r / 2) := by gcongr
      _ = 1 / 2 + -(c / 2 * (r / a n)) := by ring
  -- Split the forest into forests of `⌊r / 2⌋` and `⌈r / 2⌉` trees.
  obtain ⟨r₁, r₂, rfl, hr₁, hr₂⟩ : ∃ r₁ r₂, r = r₁ + r₂ ∧ r ≤ 2 * r₁ + 1 ∧ r ≤ 2 * r₂ + 1 :=
    ⟨r / 2, r - r / 2, by omega, by omega, by omega⟩
  calc _ ≤ _ := mul_bgwForestLaw_real_add_sum_vertexCount_le hn r₁ r₂
    _ ≤ max M 0 * (r₁ + r₂ : ℕ) *
          (Real.exp (1 / 2) * Real.exp (-(c / 2 * ((r₁ + r₂ : ℕ) / a n))) +
            Real.exp (1 / 2) * Real.exp (-(c / 2 * ((r₁ + r₂ : ℕ) / a n)))) := by
        gcongr
        exacts [le_max_left _ _, hsum r₁ hr₁, hsum r₂ hr₂]
    _ = _ := by ring

/-- If `n a n P(|F_r| = n) ≤ C r` for large `n` and all `r`, and `∑ 1 / a n` converges, then the BGW
tree is infinite with positive probability. Otherwise the forest `F_r` would be finite almost
surely, while `P(|F_r| < ∞)` is the sum of `P(|F_r| = n) ≤ C / a n` over `n ≥ r`, so that it tends
to `0` as `r → ∞`. -/
private theorem bgwLaw_real_vertexCount_eq_top_pos [IsProbabilityMeasure ν]
    (ha : ∀ᶠ n in atTop, 0 < a n) (hsum : Summable fun n ↦ (a n)⁻¹) {C : ℝ}
    (hU : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤ C * r) :
    0 < (bgwLaw ν).real {T | T.vertexCount = ⊤} := by
  set u : ℕ → ℕ → ℝ := fun r n ↦ (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} with hu
  have hzero {r n : ℕ} (h : n < r) : u r n = 0 := by
    simp only [hu, measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν h,
      ENNReal.toReal_zero]
  by_contra! hpos
  have hfin : ∀ᵐ T ∂bgwLaw ν, T.vertexCount ≠ ⊤ := by
    have h := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (hpos.antisymm measureReal_nonneg)
    simpa [ae_iff] using h
  -- By dominated convergence, the sum of `u r n` over `n` tends to `0` as `r → ∞`.
  have hlim : Tendsto (fun r ↦ ∑' n, u r n) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hsum.norm.mul_left |C|)
      (fun n ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun r hr ↦ (hzero hr).symm))
      ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and hU)
    filter_upwards [eventually_ge_atTop (N + 1)] with r hr n
    rcases lt_or_ge n r with hnr | hnr
    · rw [hzero hnr, norm_zero]
      positivity
    obtain ⟨han, hUn⟩ := hN n (by omega)
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hnr' : (r : ℝ) ≤ n := Nat.cast_le.2 hnr
    rw [Real.norm_of_nonneg measureReal_nonneg, norm_inv, Real.norm_of_nonneg han.le,
      ← div_eq_mul_inv, le_div_iff₀' han]
    refine le_of_mul_le_mul_left ?_ hn
    calc n * (a n * u r n) = n * a n * u r n := (mul_assoc _ _ _).symm
      _ ≤ C * r := hUn r
      _ ≤ |C| * n := by gcongr; exact le_abs_self C
      _ = n * |C| := mul_comm _ _
  simp only [hu, tsum_bgwForestLaw_real_sum_vertexCount_eq_one ν hfin, tsum_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Decay

/-! ### From many vertices to many trees

The lemmas of this section are about real functions. Here `p r n` stands for `P(|F_r| = n)`, `d` for
the span, `g` for the density of the limit law and `ρ` for the index of the norming sequence. -/

section Transfer

variable {a A : ℕ → ℝ} {ρ C c : ℝ} {g : ℝ → ℝ} {d : ℕ} {p : ℕ → ℕ → ℝ}

/-- The limit function `g` inherits the exponential decay of `p`, along numbers of trees `r n` with
`r n ≡ n (mod d)` and `r n / a n → x`. -/
private theorem forall_neg_le_mul_exp (hd : d ≠ 0) (ha : Tendsto a atTop atTop)
    (hg : Continuous g)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD d] →
      |a n / d * n * p r n - r * g (-(r / a n))| ≤ ε * r)
    (hexp : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n * a n * p r n ≤ C * r * Real.exp (-(c * (r / a n))))
    {x : ℝ} (hx : 0 < x) : g (-x) ≤ C / d * Real.exp (-(c * x)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  -- Numbers of trees `r n ≡ n (mod d)` with `r n / a n → x`.
  set r : ℕ → ℕ := fun n ↦ n % d + d * ⌊x / d * a n⌋₊
  have hmod (n : ℕ) : n ≡ r n [MOD d] := by simp [r, Nat.ModEq]
  have hrlim : Tendsto (fun n ↦ (r n : ℝ) / a n) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n ↦ ((n % d : ℕ) : ℝ) / a n) atTop (𝓝 0) := by
      refine squeeze_zero' ((ha.eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
        ((ha.eventually_gt_atTop 0).mono fun n hn ↦ ?_) (ha.const_div_atTop (d : ℝ))
      gcongr
      exact (Nat.mod_lt n (Nat.pos_of_ne_zero hd)).le
    have h2 := ((tendsto_nat_floor_mul_div_atTop (div_nonneg hx.le hd0.le)).comp ha).const_mul
      (d : ℝ)
    have h3 := h1.add h2
    rw [zero_add, mul_div_cancel₀ _ hd0.ne'] at h3
    refine h3.congr fun n ↦ ?_
    simp only [r, Function.comp_apply]
    push_cast
    ring
  refine le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto_of_tendsto
    ((hg.tendsto _).comp hrlim.neg)
    (((Real.continuous_exp.tendsto _).comp (hrlim.const_mul c).neg).const_mul (C / d)
      |>.add_const ε) ?_
  filter_upwards [hloc ε hε, hexp, hrlim.eventually_const_lt hx, ha.eventually_gt_atTop 0]
    with n h1 h2 h3 han
  have hr0 : (0 : ℝ) < r n := (div_pos_iff_of_pos_right han).1 h3
  have h4 := (abs_le.1 (h1 (r n) (hmod n))).1
  refine le_of_mul_le_mul_left ?_ hr0
  calc r n * g (-(r n / a n)) ≤ (n * a n * p (r n) n) / d + ε * r n := by
        have : a n / d * n * p (r n) n = (n * a n * p (r n) n) / d := by ring
        linarith
    _ ≤ (C * r n * Real.exp (-(c * (r n / a n)))) / d + ε * r n := by
        gcongr ?_ / _ + _
        exact h2 _
    _ = _ := by
      simp only [Function.comp_apply]
      ring

/-- The estimate with an error proportional to `r`, and the exponential decay for `r` large compared
with `a n`, give an estimate uniform over all `r`. -/
private theorem localLimit_natCast_mul (ha : ∀ᶠ n in atTop, 0 < a n)
    (hp : ∀ r n, 0 ≤ p r n) (hg0 : ∀ x, 0 ≤ g x) (hc : 0 < c)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD d] →
      |a n / d * n * p r n - r * g (-(r / a n))| ≤ ε * r)
    (hexp : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n * a n * p r n ≤ C * r * Real.exp (-(c * (r / a n))))
    (hdecay : ∀ x > 0, g (-x) ≤ C / d * Real.exp (-(c * x))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD d] →
      |n / d * p r n - r / a n * g (-(r / a n))| ≤ ε := by
  intro ε hε
  have hlim : Tendsto (fun w : ℝ ↦ C / d * (w * Real.exp (-(c * w)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).const_mul (C / d)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  have _hK1 : 0 < max K 1 := by positivity
  filter_upwards [hloc (ε / max K 1) (by positivity), hexp, ha]
    with n h1 h2 han r hr
  set w := (r : ℝ) / a n with hw
  have hw0 : 0 ≤ w := by positivity
  have hrw : (r : ℝ) = w * a n := by rw [hw, div_mul_cancel₀ _ han.ne']
  rcases le_total w (max K 1) with hwK | hwK
  · refine le_of_mul_le_mul_left ?_ han
    calc a n * |n / d * p r n - w * g (-w)| = |a n * (n / d * p r n - w * g (-w))| := by
          rw [abs_mul, abs_of_pos han]
      _ = |a n / d * n * p r n - r * g (-w)| := by
          rw [hrw]
          congr 1
          ring
      _ ≤ ε / max K 1 * r := h1 r hr
      _ ≤ ε / max K 1 * (max K 1 * a n) := by rw [hrw]; gcongr
      _ = a n * ε := by field_simp
  · have hb := hK w ((le_max_left _ _).trans hwK)
    have hwpos : 0 < w := one_pos.trans_le ((le_max_right _ _).trans hwK)
    have hA : n / d * p r n ≤ ε := by
      refine le_trans (le_of_mul_le_mul_left ?_ han) hb
      calc a n * (n / d * p r n) = (n * a n * p r n) / d := by ring
        _ ≤ (C * r * Real.exp (-(c * w))) / d := div_le_div_of_nonneg_right (h2 r) d.cast_nonneg
        _ = _ := by rw [hrw]; ring
    have hB : w * g (-w) ≤ ε := by
      refine le_trans ?_ hb
      calc w * g (-w) ≤ w * (C / d * Real.exp (-(c * w))) := by gcongr; exact hdecay w hwpos
        _ = _ := by ring
    have hA0 : 0 ≤ n / d * p r n := mul_nonneg (by positivity) (hp r n)
    have hB0 : 0 ≤ w * g (-w) := mul_nonneg hw0 (hg0 _)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The limit function of the regime of many trees, in the variable `s = A r / n`, tends to `0` as
`s → ∞`. -/
private theorem tendsto_rpow_mul_neg_rpow_atTop (hρ : 0 < ρ) (hc : 0 < c)
    (hg0 : ∀ x, 0 ≤ g x) (hdecay : ∀ x > 0, g (-x) ≤ C * Real.exp (-(c * x))) :
    Tendsto (fun s : ℝ ↦ s ^ (1 + ρ) * g (-s ^ ρ)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 + ρ) / ρ) c hc).comp
    (tendsto_rpow_atTop hρ)).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun s hs ↦
    mul_nonneg (by positivity) (hg0 _)) ((eventually_gt_atTop 0).mono fun s hs ↦ ?_) h
  have hs' : 0 < s ^ ρ := by positivity
  calc s ^ (1 + ρ) * g (-s ^ ρ) ≤ s ^ (1 + ρ) * (C * Real.exp (-(c * s ^ ρ))) := by
        gcongr
        exact hdecay _ hs'
    _ = _ := by
        simp only [Function.comp_apply]
        rw [← Real.rpow_mul hs.le, mul_div_cancel₀ _ hρ.ne', neg_mul]
        ring

/-- The limit of `(A r / d) p r n` when `n → ∞` and `A r / n → s`. -/
private theorem tendsto_mul_of_tendsto_div
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) (hg : Continuous g)
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1))
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD d] →
      |n / d * p r n - r / a n * g (-(r / a n))| ≤ ε)
    {ι : Type*} {l : Filter ι} {r n : ι → ℕ} (hn : Tendsto n l atTop)
    (hmod : ∀ᶠ i in l, n i ≡ r i [MOD d]) {s : ℝ}
    (hs : Tendsto (fun i ↦ A (r i) / n i) l (𝓝 s)) :
    Tendsto (fun i ↦ A (r i) / d * p (r i) (n i)) l (𝓝 (s ^ (1 + ρ) * g (-s ^ ρ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hs0 : 0 ≤ s := by
    -- `A` is bounded below, since it tends to infinity.
    obtain ⟨B, hB⟩ :=
      bddBelow_range_of_tendsto_atTop_atTop (hA.tendsto_atTop_of_natCeil_div one_ne_zero)
    refine le_of_tendsto_of_tendsto' ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop B) hs
      fun i ↦ ?_
    exact div_le_div_of_nonneg_right (hB (Set.mem_range_self (r i))) (n i).cast_nonneg
  have hw := h.tendsto_natCast_div_of_natCeil_div hρ hA hn hs
  -- By the uniform estimate, `(n / d) p r n → s ^ ρ * g (-s ^ ρ)`.
  have hlim : Tendsto (fun i ↦ (n i : ℝ) / d * p (r i) (n i)) l (𝓝 (s ^ ρ * g (-s ^ ρ))) := by
    have h1 : Tendsto (fun i ↦ (n i : ℝ) / d * p (r i) (n i) -
        r i / a (n i) * g (-(r i / a (n i)))) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hn.eventually (hunif (ε / 2) (half_pos hε)), hmod] with i hi hmi
      rw [Real.dist_0_eq_abs]
      exact (hi _ hmi).trans_lt (half_lt_self hε)
    simpa using h1.add (hw.mul ((hg.tendsto _).comp hw.neg))
  have hfin := hs.mul hlim
  rw [← mul_assoc, ← Real.rpow_one_add' hs0 (by positivity)] at hfin
  refine hfin.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  field_simp

/-- `(A r / d) p r n → 0` when `n → ∞` and `A r / n → ∞`: the exponential decay in `r / a n` beats
the factor `A r / n`. -/
private theorem tendsto_mul_of_tendsto_div_atTop
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ)
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1)) (hp0 : ∀ r n, 0 ≤ p r n)
    (hc : 0 < c)
    (hexp : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n * a n * p r n ≤ C * r * Real.exp (-(c * (r / a n))))
    {ι : Type*} {l : Filter ι} {r n : ι → ℕ} (hn : Tendsto n l atTop)
    (hs : Tendsto (fun i ↦ A (r i) / n i) l atTop) :
    Tendsto (fun i ↦ A (r i) / d * p (r i) (n i)) l (𝓝 0) := by
  -- By Potter's bound, `(A r / n) ^ (ρ / 2) ≤ r / a n`.
  have hle := (h.isLittleO_rpow_natCast_div_of_natCeil_div (half_lt_self hρ) hA hn hs).bound one_pos
  have han := (tendsto_natCast_atTop_atTop.comp hn).eventually h.eventually_pos
  replace hle : ∀ᶠ i in l, (A (r i) / n i) ^ (ρ / 2) ≤ r i / a (n i) := by
    filter_upwards [hle, han, hs.eventually_ge_atTop 0] with i h1 h2 h3
    simp only [Function.comp_apply, Nat.ceil_natCast] at h2
    rwa [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
  have hw : Tendsto (fun i ↦ (r i : ℝ) / a (n i)) l atTop :=
    tendsto_atTop_mono' l hle ((tendsto_rpow_atTop (half_pos hρ)).comp hs)
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ρ + 1) c hc).comp hw).const_mul
    (C / d)
  rw [mul_zero] at hlim
  have hA0 : ∀ᶠ i in l, 0 < A (r i) := by
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    have hn0 : (n i : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hi
    exact (div_pos_iff_of_pos_right (by positivity)).1 hi
  refine squeeze_zero' (hA0.mono fun i hi ↦ mul_nonneg (by positivity) (hp0 _ _)) ?_ hlim
  filter_upwards [hle, hn.eventually hexp, hn.eventually_gt_atTop 0, han, hA0,
    hw.eventually_gt_atTop 0] with i h1 h2 h3 h4 h5 hw0
  simp only [Function.comp_apply, Nat.ceil_natCast] at h4 ⊢
  set w := (r i : ℝ) / a (n i) with hw'
  have hsw : A (r i) / n i ≤ w ^ (2 / ρ) := by
    have h7 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 / ρ)
    rwa [← Real.rpow_mul (by positivity), show ρ / 2 * (2 / ρ) = 1 by field_simp,
      Real.rpow_one] at h7
  have hp := hp0 (r i) (n i)
  calc A (r i) / d * p (r i) (n i)
      = A (r i) / n i / d * ((n i * a (n i) * p (r i) (n i)) / a (n i)) := by field_simp
    _ ≤ w ^ (2 / ρ) / d * ((C * r i * Real.exp (-(c * w))) / a (n i)) := by
        have := h2 (r i)
        gcongr
    _ = C / d * (w ^ (2 / ρ + 1) * Real.exp (-c * w)) := by
        rw [Real.rpow_add_one hw0.ne', hw', neg_mul]
        ring

/-- A function `F r n` with `F r n = 0` for `n < r` is close to `H (A r / n)` for large `r`,
uniformly over the `n ≡ r (mod d)`, if it has the limit `H s` whenever `r → ∞`, `n → ∞` and
`A r / n → s`, and the limit `0` whenever `r → ∞`, `n → ∞` and `A r / n → ∞`. The proof is by
compactness: along an ultrafilter, one of these cases holds, or `n` is bounded. -/
private theorem eventually_forall_abs_sub_le_of_tendsto {F : ℕ → ℕ → ℝ} {H : ℝ → ℝ}
    (hH : Continuous H) (hH0 : H 0 = 0) (hHtop : Tendsto H atTop (𝓝 0))
    (hA : Tendsto A atTop atTop) (hF0 : ∀ r n, n < r → F r n = 0)
    (hfin : ∀ (l : Filter (ℕ × ℕ)) (s : ℝ), Tendsto Prod.fst l atTop → Tendsto Prod.snd l atTop →
      (∀ᶠ q in l, q.2 ≡ q.1 [MOD d]) → Tendsto (fun q ↦ A q.1 / q.2) l (𝓝 s) →
      Tendsto (fun q ↦ F q.1 q.2) l (𝓝 (H s)))
    (hinf : ∀ l : Filter (ℕ × ℕ), Tendsto Prod.fst l atTop → Tendsto Prod.snd l atTop →
      Tendsto (fun q ↦ A q.1 / q.2) l atTop → Tendsto (fun q ↦ F q.1 q.2) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ n, n ≡ r [MOD d] → |F r n - H (A r / n)| ≤ ε := by
  suffices h : Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 - H (A q.1 / q.2))
      (comap Prod.fst atTop ⊓ 𝓟 {q | q.2 ≡ q.1 [MOD d]}) (𝓝 0) by
    intro ε hε
    have h1 := eventually_comap.1 (eventually_inf_principal.1
      (h.abs.eventually_le_const (by simpa using hε)))
    filter_upwards [h1] with r hr n hn using hr (r, n) rfl hn
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_
  have hr : Tendsto Prod.fst (U : Filter (ℕ × ℕ)) atTop :=
    tendsto_comap.mono_left (hU.trans inf_le_left)
  have hmod : ∀ᶠ q in (U : Filter (ℕ × ℕ)), q.2 ≡ q.1 [MOD d] :=
    le_principal_iff.1 (hU.trans inf_le_right)
  have hAr := hA.comp hr
  -- Either `A r / n` converges along `U`, or it tends to infinity.
  have hs : (∃ s, Tendsto (fun q : ℕ × ℕ ↦ A q.1 / q.2) U (𝓝 s)) ∨
      Tendsto (fun q : ℕ × ℕ ↦ A q.1 / q.2) U atTop := by
    refine or_iff_not_imp_right.2 fun hs ↦ ?_
    simp only [tendsto_atTop, not_forall, ← Ultrafilter.eventually_not, not_le] at hs
    obtain ⟨K, hK⟩ := hs
    have hmem : ∀ᶠ q : ℕ × ℕ in U, A q.1 / q.2 ∈ Set.Icc 0 K := by
      filter_upwards [hK, hAr.eventually_ge_atTop 0] with q hq hq0
      exact ⟨div_nonneg hq0 q.2.cast_nonneg, hq.le⟩
    obtain ⟨s, -, hs⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map fun q : ℕ × ℕ ↦ A q.1 / q.2) hmem
    exact ⟨s, hs⟩
  by_cases hn : Tendsto Prod.snd (U : Filter (ℕ × ℕ)) atTop
  · rcases hs with ⟨s, hs⟩ | hs
    · simpa using (hfin U s hr hn hmod hs).sub ((hH.tendsto s).comp hs)
    · simpa using (hinf U hr hn hs).sub (hHtop.comp hs)
  -- If `n` stays bounded, both terms vanish or tend to `0`.
  simp only [tendsto_atTop, not_forall, ← Ultrafilter.eventually_not, not_le] at hn
  obtain ⟨N, hN⟩ := hn
  have hF : ∀ᶠ q in (U : Filter (ℕ × ℕ)), F q.1 q.2 = 0 := by
    filter_upwards [hN, hr.eventually_ge_atTop N] with q h1 h2 using hF0 _ _ (h1.trans_le h2)
  have hHlim : Tendsto (fun q : ℕ × ℕ ↦ H (A q.1 / q.2)) U (𝓝 0) := by
    rcases U.em fun q ↦ q.2 = 0 with h0 | h0
    · exact tendsto_const_nhds.congr' (h0.mono fun q hq ↦ by simp [hq, hH0])
    · refine hHtop.comp (tendsto_atTop_mono' _ ?_ (hAr.atTop_div_const (r := (N : ℝ) + 1)
        (by positivity)))
      filter_upwards [hN, h0, hAr.eventually_ge_atTop 0] with q h1 h2 h3
      simp only [Function.comp_apply] at h3 ⊢
      have : (0 : ℝ) < q.2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero h2)
      have : (q.2 : ℝ) ≤ N + 1 := by exact_mod_cast (h1.trans N.lt_succ_self).le
      gcongr
  simpa using (tendsto_const_nhds.congr' (hF.mono fun _ h ↦ h.symm)).sub hHlim

end Transfer

/-! ### Forests in a stable domain of attraction -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℕ} {ξ : ℕ → Ω → ℕ} {a : ℕ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

/-- The norming constants of offspring numbers in the domain of attraction of a stable law of index
`α` are regularly varying with index `1 / α`. -/
private theorem isRegularlyVarying_natCast_norming (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : IsStableLawWithIndex α μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    IsRegularlyVarying α⁻¹ fun x ↦ a ⌈x⌉₊ :=
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  (hindep.comp _ fun _ ↦ hcast).isRegularlyVarying_norming
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv

/-- The estimate for `P(|F_r| = n)` with an error proportional to `r`, for the centering `n`. -/
private theorem localLimit_neg_div (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |a n / ν.offspringSpan * n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r * μ.charFunDensity (-(r / a n))| ≤ ε * r := by
  intro ε hε
  filter_upwards [hindep.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution hlaw ha
    hμ hconv ε hε] with n hn r hr
  simpa only [sub_sub_cancel_left, neg_div] using hn r hr

/-- The bound `n a n P(|F_r| = n) ≤ C r` for large `n`, uniformly in `r`. -/
private theorem exists_eventually_forall_mul_bgwForestLaw_le (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤ C * r := by
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  have hd : (0 : ℝ) < ν.offspringSpan := Nat.cast_pos.2 <| Nat.pos_of_ne_zero <|
    offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ hconv
  set G : ℝ := (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖
  have _hG0 : 0 ≤ G := (charFunDensity_nonneg 0).trans (charFunDensity_le μ 0)
  refine ⟨ν.offspringSpan * (G + 1), ?_⟩
  filter_upwards [hindep.localLimit_neg_div hlaw ha hμ hconv 1 one_pos] with n hn r
  by_cases hr : n ≡ r [MOD ν.offspringSpan]
  · have h1 := (abs_le.1 (hn r hr)).2
    have h2 : r * μ.charFunDensity (-(r / a n)) ≤ r * G := by
      gcongr
      exact charFunDensity_le μ _
    calc _ = ν.offspringSpan * (a n / ν.offspringSpan * n *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}) := by field_simp
      _ ≤ ν.offspringSpan * (r * G + 1 * r) := by gcongr; linarith
      _ = _ := by ring
  · have h0 : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 :=
      not_ne_iff.1 (mt modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero hr)
    rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]
    positivity

/-- The norming constants of offspring numbers whose normalized sums have a limit law that is not a
point mass are regularly varying, with a positive index. -/
private theorem exists_isRegularlyVarying_natCast_norming (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ α, IsStableLawWithIndex α μ ∧ 0 < α⁻¹ ∧ IsRegularlyVarying α⁻¹ fun x ↦ a ⌈x⌉₊ := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  obtain ⟨α, hα, hstable, -⟩ :=
    (hindep.comp _ fun _ ↦ hcast).exists_eq_stableMeasure_of_tendstoInDistribution
      (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv
  exact ⟨α, hstable, inv_pos.2 hα.1,
    hindep.isRegularlyVarying_natCast_norming hlaw ha hstable hconv⟩

/-- **The size of a BGW tree exceeds `n` with probability at least of order `1 / a n`.** Let `ν` be
an offspring law, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large `n`. If
`(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a law that is not a point mass, then
there is `c > 0` such that `a n P(|T| > n) ≥ c` for large `n`, where `|T|` is the number of
vertices, possibly infinite, of the BGW tree. -/
theorem exists_eventually_le_mul_bgwLaw_real_lt_vertexCount (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ a n * (bgwLaw ν).real {T | (n : ℕ∞) < T.vertexCount} := by
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ hconv
  obtain ⟨α, hstable, hρ, hreg⟩ := hindep.exists_isRegularlyVarying_natCast_norming hlaw ha hμ hconv
  rcases le_or_gt 1 α with hα | hα
  · -- The density `g` is positive at `0`, so `n a n P(|T| = n)` has a positive limit.
    have hL : 0 < ν.offspringSpan * μ.charFunDensity 0 :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (hstable.charFunDensity_pos hα 0)
    have hlim := hindep.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution hlaw ha hμ hconv
      (y := 0) (by simp)
    rw [neg_zero] at hlim
    exact Measure.exists_eventually_le_mul_bgwLaw_real_lt_vertexCount hreg hd (half_pos hL)
      (hlim.eventually_const_le (half_lt_self hL))
  · -- The sum of `1 / a n` converges, so the tree is infinite with positive probability.
    obtain ⟨C, hU⟩ := hindep.exists_eventually_forall_mul_bgwForestLaw_le hlaw ha hμ hconv
    refine ⟨_, bgwLaw_real_vertexCount_eq_top_pos ha
      (hreg.summable_inv_of_natCeil ((one_lt_inv₀ hstable.index_pos).2 hα)) hU, ?_⟩
    filter_upwards [(hreg.tendsto_atTop_of_natCeil hρ).eventually_ge_atTop 1] with n hn
    refine (measureReal_mono fun T hT ↦ ?_).trans (le_mul_of_one_le_left measureReal_nonneg hn)
    exact (ENat.natCast_lt_top n).trans_eq hT.out.symm

/-- **Exponential decay in the number of trees.** Let `ν` be an offspring law, let `ξ 0, ξ 1, …` be
independent of law `ν`, and let `a n > 0` for large `n`. Suppose that
`(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a law that is not a point mass. Then
there are `C` and `c > 0` such that the total number of vertices `|F_r|` of `r` independent BGW
trees satisfies `n a n P(|F_r| = n) ≤ C r exp (-c r / a n)` for large `n` and all `r`. -/
theorem exists_eventually_mul_bgwForestLaw_sum_vertexCount_le_mul_exp
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      n * a n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤
        C * r * Real.exp (-(c * (r / a n))) := by
  obtain ⟨α, -, -, hreg⟩ := hindep.exists_isRegularlyVarying_natCast_norming hlaw ha hμ hconv
  obtain ⟨C, hU⟩ := hindep.exists_eventually_forall_mul_bgwForestLaw_le hlaw ha hμ hconv
  obtain ⟨c, hc, hT⟩ :=
    hindep.exists_eventually_le_mul_bgwLaw_real_lt_vertexCount hlaw ha hμ hconv
  exact exists_eventually_forall_mul_bgwForestLaw_le_mul_exp hreg hc hU hT

/-- **The local limit theorem for the size of a forest, uniformly over all numbers of trees.** Let
`ν` be an offspring law of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0`
for large `n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in distribution to a law `μ`
that is not a point mass, and let `g` be the continuous density `Measure.charFunDensity μ` of the
stable law `μ`. Then, uniformly over the `r ≡ n (mod d)`,
`(n / d) P(|F_r| = n) - (r / a n) g(-r / a n) → 0` as `n → ∞`. The number `r` of trees is not
restricted to be of the order of `a n`. -/
theorem localLimit_natCast_mul_bgwForestLaw_sum_vertexCount (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : ¬ IsDegenerate μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |n / ν.offspringSpan * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r / a n * μ.charFunDensity (-(r / a n))| ≤ ε := by
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hμ hconv
  obtain ⟨α, -, hρ, hreg⟩ := hindep.exists_isRegularlyVarying_natCast_norming hlaw ha hμ hconv
  obtain ⟨C, c, hc, hexp⟩ :=
    hindep.exists_eventually_mul_bgwForestLaw_sum_vertexCount_le_mul_exp hlaw ha hμ hconv
  have hloc := hindep.localLimit_neg_div hlaw ha hμ hconv
  exact localLimit_natCast_mul ha (fun _ _ ↦ measureReal_nonneg) charFunDensity_nonneg hc
    hloc hexp fun x hx ↦ forall_neg_le_mul_exp hd (hreg.tendsto_atTop_of_natCeil hρ)
      continuous_charFunDensity hloc hexp hx

/-- **The local limit theorem for the total progeny of many ancestors, in a stable domain of
attraction.** Let `ν` be an offspring law of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`,
and let `a n > 0` for large `n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - n) / a n` converges in
distribution to a stable law `μ` of index `α`, with continuous density `g`. Let `A` be an
asymptotic inverse of `a`, in the sense that `a ⌈A r⌉₊ ∼ r` as `r → ∞`. Then the total number of
vertices `|F_r|` of `r` independent BGW trees satisfies, uniformly over the `n ≡ r (mod d)`,
`(A r / d) P(|F_r| = n) - h(n / A r) → 0` as `r → ∞`, where
`h(t) = t ^ (-(1 + 1 / α)) g(-t ^ (-1 / α))` for `t > 0`, and `h(0) = 0`. If `α < 1`, then
`h = 0`. For the norming `a n = n ^ (1 / α)` one can take `A r = r ^ α`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_atTop (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) (hμ : IsStableLawWithIndex α μ)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / a n)
      atTop id (fun _ ↦ P) μ) {A : ℕ → ℝ}
    (hA : Tendsto (fun r : ℕ ↦ a ⌈A r⌉₊ / r) atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |A r / ν.offspringSpan * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        (n / A r) ^ (-(1 + α⁻¹)) * μ.charFunDensity (-(n / A r) ^ (-α⁻¹))| ≤ ε := by
  have hdeg := hμ.not_isDegenerate
  have hd := offspringSpan_ne_zero_of_tendstoInDistribution hlaw hdeg hconv
  have hρ : 0 < α⁻¹ := inv_pos.2 hμ.index_pos
  have hreg := hindep.isRegularlyVarying_natCast_norming hlaw ha hμ hconv
  obtain ⟨C, c, hc, hexp⟩ :=
    hindep.exists_eventually_mul_bgwForestLaw_sum_vertexCount_le_mul_exp hlaw ha hdeg hconv
  have hdecay := tendsto_rpow_mul_neg_rpow_atTop hρ hc charFunDensity_nonneg fun x hx ↦
    forall_neg_le_mul_exp hd (hreg.tendsto_atTop_of_natCeil hρ) continuous_charFunDensity
      (hindep.localLimit_neg_div hlaw ha hdeg hconv) hexp hx
  -- In terms of `s = A r / n` the limit function is `s ^ (1 + 1 / α) * g (-s ^ (1 / α))`.
  simp only [Real.rpow_neg_eq_inv_rpow, inv_div]
  refine eventually_forall_abs_sub_le_of_tendsto
    (F := fun r n ↦ A r / ν.offspringSpan *
      (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n})
    (H := fun s ↦ s ^ (1 + α⁻¹) * μ.charFunDensity (-s ^ α⁻¹))
    ((Real.continuous_rpow_const (by positivity)).mul
      (continuous_charFunDensity.comp (Real.continuous_rpow_const hρ.le).neg))
    (by simp [(by positivity : 1 + α⁻¹ ≠ 0)]) hdecay (hA.tendsto_atTop_of_natCeil_div one_ne_zero)
    (fun r n hrn ↦ ?_) (fun l s _ hn hmod hs ↦ ?_) fun l _ hn hs ↦ ?_
  · rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν hrn, ENNReal.toReal_zero,
      mul_zero]
  · exact tendsto_mul_of_tendsto_div hreg hρ continuous_charFunDensity hA
      (hindep.localLimit_natCast_mul_bgwForestLaw_sum_vertexCount hlaw ha hdeg hconv) hn hmod hs
  · exact tendsto_mul_of_tendsto_div_atTop hreg hρ hA (fun _ _ ↦ measureReal_nonneg) hc hexp hn hs

end ProbabilityTheory.iIndepFun

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {α c : ℝ}

/-- **The total progeny of many ancestors, stable case.** Let `ν` be an offspring law of span `d`
whose generating function is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit circle,
with `α > 1` and `c ≠ 0`; then `ν` is a critical probability law, `α ≤ 2` and `c > 0`. The total
number of vertices `|F_r|` of `r` independent BGW trees satisfies, uniformly over the
`n ≡ r (mod d)`, `(r ^ α / d) P(|F_r| = n) - h(n / r ^ α) → 0` as `r → ∞`, where
`h(t) = t ^ (-(1 + 1 / α)) p_c(-t ^ (-1 / α))` for `t > 0`, `h(0) = 0` and
`p_c = stableDensity α c`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_atTop_of_isLittleO (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |(r : ℝ) ^ α / ν.offspringSpan *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        (n / (r : ℝ) ^ α) ^ (-(1 + α⁻¹)) *
          stableDensity α c (-(n / (r : ℝ) ^ α) ^ (-α⁻¹))| ≤ ε := by
  obtain ⟨hα2, hc0⟩ := le_two_and_pos_of_isLittleO_integral_pow_sub_cpow hα hc hν
  have hα0 : 0 < α := one_pos.trans hα
  have := isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow hα0.ne' hν
  set s := Real.toNNReal (c ^ α⁻¹) * stableScale α
  set m := c ^ α⁻¹ * stableLocation α
  have hstable : IsStableLawWithIndex α (stableMeasure α 1 s m) :=
    isStableLawWithIndex_stableMeasure ⟨hα0, hα2⟩ (by simp)
      (mul_pos (Real.toNNReal_pos.2 (by positivity)) (stableScale_pos ⟨hα, hα2⟩)) m
  have := hstable.isProbabilityMeasure
  -- The limit law has location `0` in the parametrization in which sums need no centering.
  have hcent (n : ℕ) : stableCentering α 1 s m n = 0 := by
    have hS1 : stableS1Location α 1 s m = 0 := by
      simpa using stableS1Location_rpow_inv_mul_stableScale hc0.le α 0
    rw [stableCentering_of_ne_one hα.ne', hS1, mul_zero]
  have hdens (y : ℝ) : (stableMeasure α 1 s m).charFunDensity y = stableDensity α c y := by
    simpa [stablePDFReal_def] using stablePDFReal_rpow_inv_mul_stableScale hc0.le α 0 y
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hstep := hiid.comp (f := fun k : ℕ ↦ (k - 1 : ℝ)) .of_discrete
  have hconv := hstep.iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
    (α := α) (β := 1) (s := s) (m := m) (fun i ↦ hstep.identDistrib i 0) <| by
      rw [hstep.map_eq 0]
      simpa using isLittleO_sub_charFun_stableMeasure_stableScale ⟨hα, hα2⟩ hc0.le 0
        (by simpa using hν.charFun_map_natCast_sub_one_sub_cpow)
  simp only [Function.comp_apply, hcent, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hconv
  simpa only [hdens] using hiid.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_atTop hiid.hasLaw
    (a := fun n ↦ (n : ℝ) ^ α⁻¹) ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) hstable
    hconv (A := fun r ↦ (r : ℝ) ^ α) <| by
      simpa [Function.comp_def] using
        (Real.tendsto_natCeil_rpow_inv_rpow_div_atTop_nhds_one (inv_pos.2 hα0)).comp
          tendsto_natCast_atTop_atTop

/-- **The local limit theorem for the total progeny of many ancestors, finite variance.** Let `ν` be
a critical offspring law of span `d` and finite variance `σ²`, and let `F_r` be a forest of `r`
independent BGW trees. Then, uniformly over the `n ≡ r (mod d)`,
`(r² / d) P(|F_r| = n) - ℓ(n / r²) → 0` as `r → ∞`, where `ℓ` is the density of the Lévy law of
location `0` and scale `1 / σ²`, a stable law of index `1/2`. For `ν = δ₁` both terms are `0`. The
variance has to be finite: otherwise `|F_r|` is of smaller order than `r²`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |r ^ 2 / ν.offspringSpan *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        levyPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ (n / r ^ 2)| ≤ ε := by
  by_cases h0 : ν {0} = 0
  · -- The offspring law is `δ₁`, and the trees are infinite.
    refine fun ε hε ↦ (eventually_ne_atTop 0).mono fun r hr n _ ↦ ?_
    rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero h0 hr,
      eq_dirac_one_of_offspringMean_le_one hcrit.le h0, variance_dirac,
      levyPDFReal_of_nonpos (by simp)]
    simpa using hε.le
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hd := (offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])).ne'
  have hv : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν] := by
    simpa using (hasMaximalSpan_map_natCast_offspringSpan h0 hd).variance_pos (by simpa using hν)
  have hclt := ν.tendstoInDistribution_sum_eval_infinitePi hν
  simp only [integral_natCast_eq_one_of_offspringMean_eq_one hcrit, mul_one] at hclt
  have h := hiid.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_atTop hiid.hasLaw
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (isStableLawWithIndex_two_gaussianReal 0 (Real.toNNReal_pos.2 hv).ne') hclt
    (A := fun r ↦ (r : ℝ) ^ 2) <| by
      simpa [Real.sqrt_eq_rpow, Function.comp_def] using
        (Real.tendsto_natCeil_rpow_inv_rpow_div_atTop_nhds_one one_half_pos).comp
          tendsto_natCast_atTop_atTop
  -- The limit function is the Lévy density.
  have hlevy (t : ℝ) : levyPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ t =
      t ^ (-(1 + (2 : ℝ)⁻¹)) *
        gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal (-t ^ (-(2 : ℝ)⁻¹)) := by
    have hsqrt : t ^ (-(2 : ℝ)⁻¹) = (√t)⁻¹ := by
      rw [Real.rpow_neg_eq_inv_rpow, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have hexp : -(1 + (2 : ℝ)⁻¹) = -(3 / 2) := by norm_num
    rw [hsqrt, hexp, gaussianPDFReal_zero_neg, ← levyPDFReal_zero_inv_eq_rpow_mul_gaussianPDFReal,
      Real.coe_toNNReal _ hv.le]
  simpa only [hlevy, charFunDensity_gaussianReal] using h

end MeasureTheory.Measure
