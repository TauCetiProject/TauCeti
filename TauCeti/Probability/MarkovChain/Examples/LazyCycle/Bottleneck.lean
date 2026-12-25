/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Cheeger
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Induction
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.UniformSampling

/-!
# The bottleneck ratio of the lazy walk on the cycle

For the lazy walk `TauCeti.Probability.cycleWalk n p` on `ZMod n` and its uniform stationary law
`π`, this file computes the edge mass `Q(A, Aᶜ) = (π ⊗ₘ κ)(A ×ˢ Aᶜ)` of every set `A` of states:
it is `b(A) / (2 n)`, where `b(A)` is the number of `x ∈ A` with `x + 1 ∉ A`, the number of
maximal arcs that make up `A` (unless `A` is everything). The drift `p` does not enter: every arc
is left to the right through its last point with probability `p / 2` and to the left through its
first point with probability `(1 - p) / 2`. The bottleneck ratio of `A` is therefore
`Φ(A) = b(A) / (2 |A|)`.

A nonempty proper subset of the cycle has `b(A) ≥ 1`, and an arc of `k` points with `0 < k < n`
has `b(A) = 1`. So the sets with `0 < π(A) ≤ 1/2` have `Φ(A) ≥ 1 / (2 ⌊n/2⌋)`, with equality for an
arc of `⌊n/2⌋` points: the bottleneck ratio of the chain is `Φ⋆ = 1 / (2 ⌊n/2⌋)`, which is `1 / n`
when `n` is even. For `n = 1` both sides are the junk value `0`.

Fed into the general bottleneck bound and Cheeger's inequality, this gives
`t_mix(1/4) ≥ ⌊n/2⌋ / 2` and `1 / (8 ⌊n/2⌋²) ≤ γ ≤ 1 / ⌊n/2⌋` for the spectral gap `γ`; for even `n`
these read `t_mix(1/4) ≥ n/4` and `1/(2 n²) ≤ γ ≤ 2/n`, for every drift `p`. The coupling bound
`TauCeti.Probability.mixingTime_cycleWalk_le` gives `t_mix(1/4) ≤ n²` in the other direction.

## Main declarations

* `TauCeti.Probability.measureReal_compProd_cycleWalk_prod_compl`: `Q(A, Aᶜ) = b(A) / (2 n)`.
* `TauCeti.Probability.bottleneckRatioOf_cycleWalk`: `Φ(A) = b(A) / (2 |A|)`.
* `TauCeti.Probability.bottleneckRatioOf_cycleWalk_setOf_val_lt`: an arc of `k < n` points has
  `Φ = 1 / (2 k)`.
* `TauCeti.Probability.bottleneckRatio_cycleWalk`: `Φ⋆ = 1 / (2 ⌊n/2⌋)`.
* `TauCeti.Probability.bottleneckRatio_cycleWalk_of_even`: `Φ⋆ = 1 / n` for even `n`.
* `TauCeti.Probability.ceil_div_two_le_mixingTime_cycleWalk`: `⌈⌊n/2⌋ / 2⌉₊ ≤ t_mix(1/4)`.
* `TauCeti.Probability.spectralGap_cycleWalk_le` and
  `TauCeti.Probability.one_div_eight_mul_sq_le_spectralGap_cycleWalk`: the two sides of
  Cheeger's inequality, `1 / (8 ⌊n/2⌋²) ≤ γ ≤ 1 / ⌊n/2⌋`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 7.2 and Theorem 13.10.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The uniform law on the cycle gives a set of states its proportion of the `n` states; this is
`TauCeti.Probability.uniformOn_toReal` for the whole cycle. -/
private theorem uniformOn_univ_real (A : Set (ZMod n)) :
    (uniformOn (univ : Set (ZMod n))).real A = A.ncard / n := by
  rw [measureReal_def, uniformOn_toReal, univ_inter, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_univ, Nat.card_zmod]

/-- From a state of `A`, the lazy walk leaves `A` by stepping to `x + 1 ∉ A` with probability
`p / 2` and to `x - 1 ∉ A` with probability `(1 - p) / 2`. -/
private theorem cycleWalk_real_compl_of_mem (p : I) {A : Set (ZMod n)} {x : ZMod n} (hx : x ∈ A) :
    (cycleWalk n p x).real Aᶜ =
      2⁻¹ * ((p : ℝ) * Aᶜ.indicator 1 (x + 1) + (1 - p) * Aᶜ.indicator 1 (x - 1)) := by
  rw [measureReal_def, cycleWalk_eq_lazyKernel,
    Kernel.lazyKernel_apply_of_notMem _ .of_discrete (notMem_compl_iff.2 hx)]
  by_cases h₁ : x + 1 ∈ A <;> by_cases h₂ : x - 1 ∈ A <;>
    simp [bernoulliMeasure_def, Measure.dirac_apply', h₁, h₂, ENNReal.toReal_add,
      ENNReal.toReal_mul]

/-- The points of `A` whose right neighbour lies outside `A` are as many as those whose left
neighbour lies outside `A`: both are `|A|` minus the number of pairs `x, x + 1` inside `A`. -/
private theorem sum_indicator_mul_indicator_compl_sub_one (A : Set (ZMod n)) :
    ∑ x, A.indicator (1 : ZMod n → ℝ) x * Aᶜ.indicator 1 (x - 1) =
      ∑ x, A.indicator (1 : ZMod n → ℝ) x * Aᶜ.indicator 1 (x + 1) := by
  simp_rw [indicator_compl, Pi.sub_apply, Pi.one_apply, mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight 1) _ _ fun x ↦ by simp [mul_comm]

/-- The number of points of `A` whose right neighbour lies outside `A`, as a sum of indicators. -/
private theorem sum_indicator_mul_indicator_compl_add_one (A : Set (ZMod n)) :
    ∑ x, A.indicator (1 : ZMod n → ℝ) x * Aᶜ.indicator 1 (x + 1) =
      {x | x ∈ A ∧ x + 1 ∉ A}.ncard := by
  classical
  rw [ncard_eq_toFinset_card', toFinset_ofPred, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h₁ : x ∈ A <;> by_cases h₂ : x + 1 ∈ A <;> simp [h₁, h₂]

variable (p : I)

/-- **The edge mass of a set for the lazy walk on the cycle.** Under the uniform law, the mass
`Q(A, Aᶜ)` of the transitions out of `A` is `b(A) / (2 n)`, where `b(A)` is the number of points
`x ∈ A` with `x + 1 ∉ A`. It does not depend on the drift `p`. -/
theorem measureReal_compProd_cycleWalk_prod_compl (A : Set (ZMod n)) :
    (uniformOn (univ : Set (ZMod n)) ⊗ₘ cycleWalk n p).real (A ×ˢ Aᶜ) =
      {x | x ∈ A ∧ x + 1 ∉ A}.ncard / (2 * n) := by
  -- Row `x` contributes `π {x} κ x Aᶜ` if `x ∈ A`, and nothing otherwise.
  have hrow (x : ZMod n) :
      ∑ y, A.indicator 1 x * Aᶜ.indicator 1 y *
          ((uniformOn (univ : Set (ZMod n))).real {x} * (cycleWalk n p x).real {y}) =
        (2 * n : ℝ)⁻¹ * (p * (A.indicator 1 x * Aᶜ.indicator 1 (x + 1)) +
          (1 - p) * (A.indicator 1 x * Aᶜ.indicator 1 (x - 1))) := by
    by_cases hx : x ∈ A
    · have hκ := Measure.measureReal_eq_sum_indicator_one_mul (cycleWalk n p x) Aᶜ
      rw [cycleWalk_real_compl_of_mem p hx] at hκ
      have hsum : ∑ y, A.indicator 1 x * Aᶜ.indicator 1 y *
            ((uniformOn (univ : Set (ZMod n))).real {x} * (cycleWalk n p x).real {y}) =
          (uniformOn (univ : Set (ZMod n))).real {x} *
            ∑ y, Aᶜ.indicator 1 y * (cycleWalk n p x).real {y} := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [indicator_of_mem hx, mul_left_comm]
      rw [hsum, ← hκ, uniformOn_univ_real, ncard_singleton, Nat.cast_one]
      simp only [indicator_of_mem hx, Pi.one_apply]
      ring
    · simp [hx]
  rw [Measure.measureReal_compProd_prod, Fintype.sum_congr _ _ hrow, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_indicator_mul_indicator_compl_sub_one, sum_indicator_mul_indicator_compl_add_one]
  ring

/-- **The bottleneck ratio of a set for the lazy walk on the cycle.** Under the uniform law,
`Φ(A) = b(A) / (2 |A|)`, where `b(A)` is the number of points `x ∈ A` with `x + 1 ∉ A`. -/
theorem bottleneckRatioOf_cycleWalk (A : Set (ZMod n)) :
    (cycleWalk n p).bottleneckRatioOf (uniformOn univ) A =
      {x | x ∈ A ∧ x + 1 ∉ A}.ncard / (2 * A.ncard) := by
  rw [Kernel.bottleneckRatioOf_def, measureReal_compProd_cycleWalk_prod_compl,
    uniformOn_univ_real]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rcases eq_or_ne (A.ncard : ℝ) 0 with hA | hA
  · simp [hA]
  · field_simp

/-- An arc `{x | x.val < k}` with `0 < k < n` has exactly one point whose right neighbour lies
outside it, its last point `k - 1`. -/
private theorem ncard_setOf_val_lt_add_one {k : ℕ} (hk₀ : 0 < k) (hkn : k < n) :
    {x : ZMod n | x ∈ {y : ZMod n | y.val < k} ∧ x + 1 ∉ {y : ZMod n | y.val < k}}.ncard = 1 := by
  rw [ncard_eq_one]
  refine ⟨((k - 1 : ℕ) : ZMod n), ext fun x ↦ ?_⟩
  have hcast : x = ((k - 1 : ℕ) : ZMod n) ↔ x.val = k - 1 := by
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_cast_of_lt (by omega)]
  simp only [mem_ofPred_eq, mem_singleton_iff, hcast, not_lt]
  constructor
  · rintro ⟨hx, hx'⟩
    rw [ZMod.val_add_one_of_lt (by omega)] at hx'
    omega
  · intro hx
    rw [ZMod.val_add_one_of_lt (by omega)]
    omega

/-- **An arc is a bottleneck of the lazy walk on the cycle.** Under the uniform law, an arc
`{x | x.val < k}` of `k < n` points has bottleneck ratio `1 / (2 k)`. For `k = 0` the arc is
empty and both sides are the junk value `0`. -/
theorem bottleneckRatioOf_cycleWalk_setOf_val_lt {k : ℕ} (hkn : k < n) :
    (cycleWalk n p).bottleneckRatioOf (uniformOn univ) {x : ZMod n | x.val < k} = 1 / (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp
  rw [bottleneckRatioOf_cycleWalk, ncard_setOf_val_lt_add_one hk₀ hkn,
    ZMod.ncard_setOf_val_lt hkn.le, Nat.cast_one]

/-- A nonempty proper subset of the cycle has a point whose right neighbour lies outside it, so
the count `b(A)` of such points is positive. -/
private theorem one_le_ncard_setOf_mem_and_add_one_notMem {A : Set (ZMod n)} (hA : A.Nonempty)
    (hA' : A ≠ univ) : 1 ≤ {x | x ∈ A ∧ x + 1 ∉ A}.ncard := by
  rw [Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero, ← not_nonempty_iff_eq_empty, not_not]
  by_contra h
  refine hA' (ZMod.eq_univ_of_forall_add_one_mem hA fun x hx ↦ ?_)
  by_contra hx'
  exact h ⟨x, hx, hx'⟩

/-- Under the uniform law, a set `A` with `0 < π(A) ≤ 1/2` has at most `⌊n/2⌋` points and at
least one point `x` with `x + 1 ∉ A`, so its bottleneck ratio is at least `1 / (2 ⌊n/2⌋)`. -/
private theorem one_div_le_bottleneckRatioOf_cycleWalk {A : Set (ZMod n)}
    (h₀ : 0 < (uniformOn (univ : Set (ZMod n))).real A)
    (h₁ : (uniformOn (univ : Set (ZMod n))).real A ≤ 1 / 2) :
    1 / (2 * ((n / 2 : ℕ) : ℝ)) ≤ (cycleWalk n p).bottleneckRatioOf (uniformOn univ) A := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [uniformOn_univ_real] at h₀ h₁
  have hA₀ : 0 < A.ncard := by
    rcases Nat.eq_zero_or_pos A.ncard with h | h
    · simp [h] at h₀
    · exact h
  have hA₁ : A.ncard ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have : (A.ncard : ℝ) * 2 ≤ n := by
      rw [div_le_iff₀ hn] at h₁
      linarith
    exact_mod_cast this
  have hb := one_le_ncard_setOf_mem_and_add_one_notMem ((ncard_pos).1 hA₀) fun h ↦ by
    rw [h, ncard_univ, Nat.card_zmod] at hA₀ hA₁
    omega
  rw [bottleneckRatioOf_cycleWalk]
  have hA₀' : (0 : ℝ) < A.ncard := by exact_mod_cast hA₀
  have hb' : (1 : ℝ) ≤ {x | x ∈ A ∧ x + 1 ∉ A}.ncard := by exact_mod_cast hb
  have hA₁' : (A.ncard : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hA₁
  calc 1 / (2 * ((n / 2 : ℕ) : ℝ)) ≤ 1 / (2 * A.ncard) :=
        one_div_le_one_div_of_le (mul_pos two_pos hA₀') (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right hb' (by positivity)

/-- **The bottleneck ratio of the lazy walk on the cycle.** Under the uniform law, for every
drift `p`, `Φ⋆ = 1 / (2 ⌊n/2⌋)`: every set with `0 < π(A) ≤ 1/2` has at most `⌊n/2⌋` points and
is left through at least one boundary point, and an arc of `⌊n/2⌋` points attains the bound. For
`n = 1` there is no such set, and both sides are the junk value `0`. -/
theorem bottleneckRatio_cycleWalk :
    (cycleWalk n p).bottleneckRatio (uniformOn univ) = 1 / (2 * (n / 2 : ℕ)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rcases Nat.eq_zero_or_pos (n / 2) with hm | hm
  · -- On one state, every set of positive mass is everything.
    rw [hm, Nat.cast_zero, mul_zero, div_zero]
    refine Kernel.bottleneckRatio_eq_zero_of_forall fun A _ h₀ ↦ ?_
    rw [uniformOn_univ_real] at h₀ ⊢
    have h₁ : (1 : ℝ) ≤ A.ncard := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ by simp [h] at h₀
    have hn₂ : (n : ℝ) < 2 := by exact_mod_cast (Nat.div_eq_zero_iff_lt two_pos).1 hm
    rw [lt_div_iff₀ hn]
    linarith
  -- The arc of `⌊n/2⌋` points is an admissible set.
  have hmn : n / 2 < n := Nat.div_lt_self (NeZero.pos n) one_lt_two
  have harc₀ : 0 < (uniformOn (univ : Set (ZMod n))).real {x : ZMod n | x.val < n / 2} := by
    rw [uniformOn_univ_real, ZMod.ncard_setOf_val_lt hmn.le]
    positivity
  have harc₁ : (uniformOn (univ : Set (ZMod n))).real {x : ZMod n | x.val < n / 2} ≤ 1 / 2 := by
    rw [uniformOn_univ_real, ZMod.ncard_setOf_val_lt hmn.le, div_le_iff₀ hn]
    have : ((2 * (n / 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    push_cast at this
    linarith
  refine le_antisymm ?_ ((Kernel.le_bottleneckRatio_iff ⟨_, .of_discrete, harc₀, harc₁⟩).2 ?_)
  · rw [← bottleneckRatioOf_cycleWalk_setOf_val_lt p hmn]
    exact Kernel.bottleneckRatio_le_bottleneckRatioOf .of_discrete harc₀ harc₁
  exact fun A _ h₀ h₁ ↦ one_div_le_bottleneckRatioOf_cycleWalk p h₀ h₁

/-- **The bottleneck ratio of the lazy walk on an even cycle.** Under the uniform law, for every
drift `p` and even `n`, `Φ⋆ = 1 / n`, attained by a half-cycle. -/
theorem bottleneckRatio_cycleWalk_of_even (hn : Even n) :
    (cycleWalk n p).bottleneckRatio (uniformOn univ) = 1 / n := by
  rw [bottleneckRatio_cycleWalk, ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.two_mul_div_two_of_even hn]

/-- **The bottleneck lower bound for the lazy walk on the cycle.** For every drift `p`,
`t_mix(1/4) ≥ ⌊n/2⌋ / 2`; for even `n` this is `t_mix(1/4) ≥ n / 4`. -/
theorem ceil_div_two_le_mixingTime_cycleWalk :
    (⌈((n / 2 : ℕ) : ℝ) / 2⌉₊ : ℕ∞) ≤
      (cycleWalk n p).mixingTime (uniformOn (univ : Set (ZMod n))) (1 / 4) := by
  have h := Kernel.ceil_one_div_four_mul_bottleneckRatio_le_mixingTime
    (cycleWalk_invariant_uniformOn (n := n) p)
  rwa [bottleneckRatio_cycleWalk, show ∀ m : ℝ, 1 / (4 * (1 / (2 * m))) = m / 2 by
    intro m; simp only [one_div, mul_inv, inv_inv]; ring] at h

/-- **Cheeger's inequality for the lazy walk on the cycle**, upper bound. For every drift `p`, the
spectral gap is at most `1 / ⌊n/2⌋`, that is `2 / n` for even `n`. -/
theorem spectralGap_cycleWalk_le :
    (cycleWalk n p).spectralGap (uniformOn univ) ≤ 1 / (n / 2 : ℕ) := by
  have h := (cycleWalk_invariant_uniformOn (n := n) p).spectralGap_le_two_mul_bottleneckRatio
  rwa [bottleneckRatio_cycleWalk, show ∀ m : ℝ, 2 * (1 / (2 * m)) = 1 / m by
    intro m; ring] at h

/-- **Cheeger's inequality for the lazy walk on the cycle**, lower bound. For every drift `p`, the
spectral gap is at least `1 / (8 ⌊n/2⌋²)`, that is `1 / (2 n²)` for even `n`. -/
theorem one_div_eight_mul_sq_le_spectralGap_cycleWalk :
    1 / (8 * ((n / 2 : ℕ) : ℝ) ^ 2) ≤ (cycleWalk n p).spectralGap (uniformOn univ) := by
  have h := (cycleWalk_invariant_uniformOn (n := n) p).bottleneckRatio_sq_div_two_le_spectralGap
  rwa [bottleneckRatio_cycleWalk, show ∀ m : ℝ, (1 / (2 * m)) ^ 2 / 2 = 1 / (8 * m ^ 2) by
    intro m; ring] at h

end TauCeti.Probability
