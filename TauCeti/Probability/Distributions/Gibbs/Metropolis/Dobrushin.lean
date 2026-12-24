/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Probability.Distributions.Gibbs.Metropolis
public import TauCeti.Probability.MarkovChain.Dobrushin
import TauCeti.Probability.Kernel.Composition.ListProd

/-!
# The Dobrushin coefficient of a block of Metropolis kernels

Let `q` be a symmetric proposal on a finite set `S`, `U` an energy, and `z`, `y₀` two states with
`U z ≤ U y₀`. Let `a ≥ 0` bound the positive entries of `q` from below, let `L ≥ 0` bound the
increase `U y - U x` of the energy along a proposal (`q x y > 0`), and let the eccentricity of `z`
in the proposal graph `SimpleGraph.fromRel fun x y ↦ 0 < q x y` be at most `r`. For inverse
temperatures `0 ≤ β_lo ≤ β_1, …, β_r ≤ β_hi`, every entry in column `z` of the product of the
Metropolis kernels `TauCeti.metropolis q U β_i` is at least `m ^ r * exp (-(β_hi * (r * L)))`,
where `m = min a (q z y₀ * (1 - exp (-(β_lo * (U y₀ - U z)))))`
(`TauCeti.le_list_prod_metropolis_real_singleton`). By the bound of Dobrushin's coefficient
through column minima, the coefficient of the product is at most
`1 - m ^ r * exp (-(β_hi * (r * L)))` (`TauCeti.dobrushinCoeff_list_prod_metropolis_le`).

The route: from any state, follow a shortest walk of the proposal graph to `z`; each step is
proposed with probability at least `a` and accepted with probability at least `exp (-(β_hi * L))`
(`TauCeti.mul_exp_neg_le_metropolisMatrix`). Then stay at `z` for the remaining steps: staying
has probability at least `q z y₀ * (1 - exp (-(β_i * (U y₀ - U z))))`, the part of the proposal
of `y₀` that is rejected (`TauCeti.mul_one_sub_exp_neg_le_metropolisMatrix_apply_self`). The
product of the kernels is that of a list, in which the last entry acts first; it is Markov for
nonnegative inverse temperatures (`TauCeti.isMarkovKernel_list_prod_metropolis`), and the bounds
do not depend on the order of the inverse temperatures.

When `z` has a proposal neighbour `y₀` of strictly higher energy, `m` is positive as soon as
`β_lo > 0`, and the bound on the coefficient is below `1`. This is the input of the weak
ergodicity of the annealing chain under logarithmic cooling.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, (5.1)–(5.8), for
  weighted proposals and the centre minimizing the eccentricity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

open scoped ENNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a nonnegative row of the proposal summing to at most `1`, `β ≥ 0` and `U z ≤ U y₀`, the
probability of staying at `z` is at least the rejected part
`q z y₀ * (1 - exp (-(β * (U y₀ - U z))))` of the proposal of `y₀`. -/
theorem mul_one_sub_exp_neg_le_metropolisMatrix_apply_self {q : S → S → ℝ} {U : S → ℝ} {β : ℝ}
    {z y₀ : S} (hq₀ : ∀ y, 0 ≤ q z y) (hq₁ : ∑ y, q z y ≤ 1) (hβ : 0 ≤ β) (hU : U z ≤ U y₀) :
    q z y₀ * (1 - exp (-(β * (U y₀ - U z)))) ≤ metropolisMatrix q U β z z := by
  rcases eq_or_ne y₀ z with rfl | hy₀
  · simpa using metropolisMatrix_nonneg U hq₀ hq₁ hβ y₀
  have hacc (w : S) : 0 ≤ q z w * (1 - exp (-(β * max (U w - U z) 0))) :=
    mul_nonneg (hq₀ w) (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (le_max_right _ _)))))
  have hterm := single_le_sum (fun w _ ↦ hacc w) (mem_erase.mpr ⟨hy₀, mem_univ y₀⟩)
  rw [max_eq_left (sub_nonneg.mpr hU)] at hterm
  have hself := metropolisMatrix_apply_self q U β z
  have hrow := add_sum_erase univ (q z) (mem_univ z)
  simp only [mul_sub, mul_one, sum_sub_distrib] at hterm ⊢
  have := hq₀ z
  linarith

/-- For a step `x ≠ y` with `q x y ≥ 0`, `0 ≤ β` and an energy increase `U y - U x ≤ L` with
`0 ≤ L`, the Metropolis transition probability from `x` to `y` is at least
`q x y * exp (-(β * L))`. -/
theorem mul_exp_neg_le_metropolisMatrix {q : S → S → ℝ} {U : S → ℝ} {β L : ℝ} {x y : S}
    (hxy : x ≠ y) (hq : 0 ≤ q x y) (hβ : 0 ≤ β) (hL₀ : 0 ≤ L) (hL : U y - U x ≤ L) :
    q x y * exp (-(β * L)) ≤ metropolisMatrix q U β x y := by
  simp only [acceptRejectMatrix_apply_of_ne _ _ hxy, Matrix.of_apply]
  gcongr
  exact max_le hL hL₀

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a nonnegative proposal whose rows sum to at most `1`, the product of the Metropolis
kernels at a list of nonnegative inverse temperatures is Markov. -/
theorem isMarkovKernel_list_prod_metropolis {q : S → S → ℝ} (U : S → ℝ) {βs : List ℝ}
    (hq₀ : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hβs : ∀ β ∈ βs, 0 ≤ β) :
    IsMarkovKernel (βs.map (metropolis q U)).prod :=
  Kernel.mem_markovSubmonoid.mp <| Submonoid.list_prod_mem _ fun κ hκ ↦ by
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hκ
    exact Kernel.mem_markovSubmonoid.mpr (isMarkovKernel_metropolis U hq₀ hq₁ (hβs β hβ))

/-- **The column of a block of Metropolis kernels at a centre**
(Mitra–Romeo–Sangiovanni-Vincentelli, (5.1)–(5.8)). Let `q` be a nonnegative symmetric proposal
with rows summing to at most `1`, `a ≥ 0` a lower bound for its positive entries, `L ≥ 0` a bound
for the increase of `U` along a proposal, and `z`, `y₀` states with `U z ≤ U y₀`. If the
eccentricity of `z` in the proposal graph is at most the length `r` of a list `βs` of inverse
temperatures in `[β_lo, β_hi]` with `0 ≤ β_lo`, then the product of the Metropolis kernels at these
temperatures moves every state to `z` with probability at least
`m ^ r * exp (-(β_hi * (r * L)))`, where
`m = min a (q z y₀ * (1 - exp (-(β_lo * (U y₀ - U z)))))`. -/
theorem le_list_prod_metropolis_real_singleton {q : S → S → ℝ} {U : S → ℝ} {z y₀ : S}
    {a L βlo βhi : ℝ} {βs : List ℝ} (hq₀ : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hqs : ∀ x y, q x y = q y x) (ha₀ : 0 ≤ a) (ha : ∀ x y, 0 < q x y → a ≤ q x y)
    (hU : U z ≤ U y₀) (hL₀ : 0 ≤ L) (hL : ∀ x y, 0 < q x y → U y - U x ≤ L)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ βs.length) (hβlo : 0 ≤ βlo)
    (hβs : ∀ β ∈ βs, βlo ≤ β ∧ β ≤ βhi) (x : S) :
    min a (q z y₀ * (1 - exp (-(βlo * (U y₀ - U z))))) ^ βs.length *
        exp (-(βhi * (βs.length * L))) ≤
      ((βs.map (metropolis q U)).prod x).real {z} := by
  set m := min a (q z y₀ * (1 - exp (-(βlo * (U y₀ - U z)))))
  set c := m * exp (-(βhi * L))
  have hm₀ : 0 ≤ m := le_min ha₀ <| mul_nonneg (hq₀ z y₀) <|
    sub_nonneg.mpr <| exp_le_one_iff.mpr <| neg_nonpos.mpr (mul_nonneg hβlo (sub_nonneg.mpr hU))
  have hc₀ : 0 ≤ c := mul_nonneg hm₀ (exp_pos _).le
  have hβ₀ {β : ℝ} (hβ : β ∈ βs) : 0 ≤ β := hβlo.trans (hβs β hβ).1
  have hacc {β : ℝ} (hβ : β ∈ βs) : exp (-(βhi * L)) ≤ exp (-(β * L)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hβs β hβ).2 hL₀))
  -- The one-step bounds, at the level of measures.
  have hmeas {β : ℝ} {x y : S} (h : c ≤ metropolisMatrix q U β x y) :
      ENNReal.ofReal c ≤ metropolis q U β x {y} := by
    simpa using ENNReal.ofReal_le_ofReal h
  have hz : ∀ κ ∈ βs.map (metropolis q U), ENNReal.ofReal c ≤ κ z {z} := by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ β hβ rfl
    refine hmeas ?_
    have hβhi : 0 ≤ βhi := (hβ₀ hβ).trans (hβs β hβ).2
    calc c ≤ m := mul_le_of_le_one_right hm₀
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβhi hL₀)))
      _ ≤ q z y₀ * (1 - exp (-(βlo * (U y₀ - U z)))) := min_le_right _ _
      _ ≤ q z y₀ * (1 - exp (-(β * (U y₀ - U z)))) := by
          gcongr
          exacts [hq₀ z y₀, (hβs β hβ).1]
      _ ≤ metropolisMatrix q U β z z :=
          mul_one_sub_exp_neg_le_metropolisMatrix_apply_self (hq₀ z) (hq₁ z) (hβ₀ hβ) hU
  have hadj : ∀ κ ∈ βs.map (metropolis q U), ∀ x y,
      (SimpleGraph.fromRel fun x y ↦ 0 < q x y).Adj x y → ENNReal.ofReal c ≤ κ x {y} := by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ β hβ rfl x y ⟨hxy, hpos⟩
    have hpos : 0 < q x y := hpos.elim id fun h ↦ hqs x y ▸ h
    refine hmeas ?_
    calc c ≤ q x y * exp (-(β * L)) :=
          mul_le_mul ((min_le_left _ _).trans (ha x y hpos)) (hacc hβ) (exp_pos _).le hpos.le
      _ ≤ metropolisMatrix q U β x y :=
          mul_exp_neg_le_metropolisMatrix hxy hpos.le (hβ₀ hβ) hL₀ (hL x y hpos)
  have hx : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).edist x z ≤
      (βs.map (metropolis q U)).length := by
    rw [List.length_map, SimpleGraph.edist_comm]
    exact SimpleGraph.edist_le_eccent.trans hr
  have := isMarkovKernel_list_prod_metropolis U hq₀ hq₁ fun _ hβ ↦ hβ₀ hβ
  have key := Kernel.pow_length_le_list_prod_apply_singleton _ hz hadj hx
  rw [List.length_map, ← ENNReal.ofReal_pow hc₀] at key
  have hpow : c ^ βs.length = m ^ βs.length * exp (-(βhi * (βs.length * L))) := by
    rw [mul_pow, ← exp_natCast_mul]
    ring_nf
  rw [← hpow, measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp key

/-- **The Dobrushin coefficient of a block of Metropolis kernels**
(Mitra–Romeo–Sangiovanni-Vincentelli, (5.1)–(5.8)). Under the hypotheses of
`TauCeti.le_list_prod_metropolis_real_singleton`, the Dobrushin coefficient of the product of the
Metropolis kernels at the inverse temperatures `βs` is at most
`1 - m ^ r * exp (-(β_hi * (r * L)))`, where `r` is the length of `βs` and
`m = min a (q z y₀ * (1 - exp (-(β_lo * (U y₀ - U z)))))`. -/
theorem dobrushinCoeff_list_prod_metropolis_le {q : S → S → ℝ} {U : S → ℝ} {z y₀ : S}
    {a L βlo βhi : ℝ} {βs : List ℝ} (hq₀ : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hqs : ∀ x y, q x y = q y x) (ha₀ : 0 ≤ a) (ha : ∀ x y, 0 < q x y → a ≤ q x y)
    (hU : U z ≤ U y₀) (hL₀ : 0 ≤ L) (hL : ∀ x y, 0 < q x y → U y - U x ≤ L)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ βs.length) (hβlo : 0 ≤ βlo)
    (hβs : ∀ β ∈ βs, βlo ≤ β ∧ β ≤ βhi) :
    (βs.map (metropolis q U)).prod.dobrushinCoeff ≤
      1 - min a (q z y₀ * (1 - exp (-(βlo * (U y₀ - U z))))) ^ βs.length *
        exp (-(βhi * (βs.length * L))) := by
  set κ := (βs.map (metropolis q U)).prod
  have : IsMarkovKernel κ :=
    isMarkovKernel_list_prod_metropolis U hq₀ hq₁ fun β hβ ↦ hβlo.trans (hβs β hβ).1
  have hcol : (⨅ x, (κ x).real {z}) ≤ ∑ w : S, ⨅ x, (κ x).real {w} :=
    single_le_sum (f := fun w ↦ ⨅ x, (κ x).real {w})
      (fun w _ ↦ Real.iInf_nonneg fun _ ↦ measureReal_nonneg) (mem_univ z)
  have : Nonempty S := ⟨z⟩
  have hmin := le_ciInf (le_list_prod_metropolis_real_singleton hq₀ hq₁ hqs ha₀ ha hU hL₀ hL hr
    hβlo hβs)
  linarith [κ.dobrushinCoeff_le_one_sub_sum_iInf fun _ ↦ prob_le_one]

end TauCeti
