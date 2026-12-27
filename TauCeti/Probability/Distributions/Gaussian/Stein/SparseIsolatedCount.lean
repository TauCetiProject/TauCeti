/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Probability.Distributions.Gaussian.Stein.IsolatedCount
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.SpecificLimits.OneSubDivPow
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet

/-!
# The constant in the normal approximation of isolated vertices of sparse random graphs

Let `X` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n` vertices,
with standard deviation `s`. The explicit bound of
`TauCeti.Probability.wassersteinEDist_isolatedCount_le` on the `1`-Wasserstein distance of the
standardized count from the standard normal law is a long expression in `n` and `p`. This file
finds its size for sparse graphs, that is, when `n → ∞` and the mean degree `n p` tends to `0`:

* the bound is asymptotic to `(√2 + 2 / √π) / (n √p)`;
* since `s² ∼ 2 n² p`, it is also asymptotic to `(2 + 2 √(2/π)) / s`, where
  `2 + 2 √(2/π) = 3.5957…`.

So for every constant `K > 2 + 2 √(2/π)` the distance is at most `K / s` once `n` is large and `n p`
is small. If `n ^ α p → c > 0` for some `α > 1`, then the distance is at most a constant times
`n ^ (α / 2 - 1)`, with every constant above `(√2 + 2 / √π) / √c` allowed.

These are the asymptotics of the bound. They give no lower bound on the distance.

## Main definitions

* `TauCeti.Probability.isolatedCountNormalBound`: the explicit bound, as a function of the number
  `n` of vertices and the edge probability `p`.

## Main results

* `TauCeti.Probability.wassersteinEDist_isolatedCount_le_isolatedCountNormalBound`: it bounds the
  distance;
* `TauCeti.Probability.isolatedCountNormalBound_eq_div`: the bound with the factor `1 / (n √p)`
  taken out;
* `TauCeti.Probability.isEquivalent_isolatedCountNormalBound` and
  `TauCeti.Probability.isEquivalent_isolatedCountNormalBound_div_sqrt_variance`: its asymptotics;
* `TauCeti.Probability.eventually_wassersteinEDist_isolatedCount_le_div_sqrt_variance` and
  `TauCeti.Probability.eventually_wassersteinEDist_isolatedCount_le_mul_rpow`: the resulting
  bounds on the distance.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17, pp. 25–27. There the order `1 / s` is proved, without the constant.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped Topology

namespace TauCeti.Probability

/-- The bound of `TauCeti.Probability.wassersteinEDist_isolatedCount_le` on the distance of the
standardized number of isolated vertices of `G(n, p)` from the standard normal law, as a function
of `n` and `p`. Here `s` is the standard deviation of the number of isolated vertices. -/
noncomputable def isolatedCountNormalBound (n : ℕ) (p : ℝ) : ℝ :=
  let r : ℝ := 1 - p
  let μ : ℝ := n * r ^ (n - 1)
  let s : ℝ := √(μ * (1 + (n * p - 1) * r ^ (n - 2)))
  let e₁ : ℝ := (n - 1) * p * r ^ (n - 2)
  let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * n - 5)
  let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
    (p * r ^ (2 * n - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * n - 5) - e₁ ^ 2)
  μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) + μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (n - 1))

/-- The standardized number of isolated vertices of `G(V, p)` on at least two vertices, with
`0 < p < 1`, is within `isolatedCountNormalBound` of the standard normal law in the
`1`-Wasserstein distance. -/
theorem wassersteinEDist_isolatedCount_le_isolatedCountNormalBound {V : Type*} [Fintype V]
    [Nontrivial V] (p : I) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)])
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (isolatedCountNormalBound (Fintype.card V) p) := by
  have hv := variance_isolatedCount_pos (V := V) p hp₀ hp₁
  have h := wassersteinEDist_isolatedCount_le p (Real.sqrt_pos.2 hv)
    ((Real.sq_sqrt hv.le).trans (variance_isolatedCount p))
  rw [variance_isolatedCount] at h ⊢
  exact h

section Factors

variable {n p a : ℝ}

/-- The variance of the number of vertices of degree one, with the factor `n² p` taken out. Here
`a` stands for `(1 - p) ^ (n - 2)`. -/
private theorem variance_leafCount_eq_mul (hn : n ≠ 0) (hp : 1 - p ≠ 0) :
    n * ((n - 1) * p * a) * (1 - (n - 1) * p * a) + n * (n - 1) *
        (p * a ^ 2 + (n - 2) ^ 2 * p ^ 2 * (a ^ 2 / (1 - p)) - ((n - 1) * p * a) ^ 2) =
      n ^ 2 * p * (a * (1 - 1 / n) * (1 - n * p * a * (1 - 1 / n)) +
        (1 - 1 / n) * a ^ 2 / (1 - p) * (1 + 2 * p - 2 * (n * p) + (n * p - p) ^ 2)) := by
  field_simp
  ring

/-- The second moment of the increment of the size-bias coupling, with the factor `n p` taken out.
Here `a` stands for `(1 - p) ^ (n - 2)`. -/
private theorem secondMoment_increment_eq_mul (hn : n ≠ 0) (hp₀ : p ≠ 0) (hp : 1 - p ≠ 0) :
    (n - 1) * p * a + (n - 1) * (n - 2) * p ^ 2 * (a ^ 2 / (1 - p)) +
        2 * ((n - 1) * p * a) + 1 - (1 - p) * a =
      n * p * (3 * a * (1 - 1 / n) + n * p * (1 - 1 / n) * (1 - 2 / n) * a ^ 2 / (1 - p) +
        (1 - a) / (n * p) + a / n) := by
  field_simp
  ring

end Factors

/-- **The factored form of the bound for isolated vertices.** Let `n ≥ 3` and `0 < p < 1`, and write
`a = (1 - p) ^ (n - 2)`, `b = (1 - p) a`, `t = 1 - 1 / n` and `k = (1 - a) / (n p) + a`. Then the
variance of the number of isolated vertices is `n² p b k`, and `isolatedCountNormalBound n p` is
`1 / (n √p)` times `√(2/π) √(2 (v + b k)) / k + e / (k √(b k))`. Here `n² p v` is the variance of
the number of vertices of degree one and `n p e` is the second moment of the increment of the
size-bias coupling. If `n` is large and `n p` is small, then `a`, `b` and `t` are close to `1`, `k`
and `v` to `2`, and `e` to `4`. -/
theorem isolatedCountNormalBound_eq_div {n : ℕ} {p : ℝ} (hn : 3 ≤ n) (hp₀ : 0 < p) (hp₁ : p < 1) :
    let a : ℝ := (1 - p) ^ (n - 2)
    let b : ℝ := (1 - p) * a
    let t : ℝ := 1 - 1 / n
    let k : ℝ := (1 - a) / (n * p) + a
    let v : ℝ := a * t * (1 - n * p * a * t) +
      t * a ^ 2 / (1 - p) * (1 + 2 * p - 2 * (n * p) + (n * p - p) ^ 2)
    let e : ℝ := 3 * a * t + n * p * t * (1 - 2 / n) * a ^ 2 / (1 - p) + (1 - a) / (n * p) + a / n
    isolatedCountNormalBound n p =
      (√(2 / π) * √(2 * (v + b * k)) / k + e / (k * √(b * k))) / (n * √p) := by
  intro a b t k v e
  have hr : 0 < 1 - p := sub_pos.2 hp₁
  have hn₀ : (0 : ℝ) < n := by positivity
  have ha₀ : 0 < a := pow_pos hr _
  have ha₁ : a ≤ 1 := pow_le_one₀ hr.le (by linarith)
  have hb : 0 < b := mul_pos hr ha₀
  have hk : 0 < k := add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 ha₁) (by positivity)) ha₀
  -- all powers in terms of `a`
  have h₁ : (1 - p) ^ (n - 1) = b := by
    rw [show n - 1 = n - 2 + 1 by omega, pow_succ, mul_comm]
  have h₄ : (1 - p) ^ (2 * n - 4) = a ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have h₅ : (1 - p) ^ (2 * n - 5) = a ^ 2 / (1 - p) := by
    rw [eq_div_iff hr.ne', ← pow_succ, ← h₄]
    congr 1
    omega
  have hw : 0 < n * √p := mul_pos hn₀ (Real.sqrt_pos.2 hp₀)
  have hw₂ : (n * √p) ^ 2 = n ^ 2 * p := by rw [mul_pow, Real.sq_sqrt hp₀.le]
  have hq : 0 < √(b * k) := Real.sqrt_pos.2 (mul_pos hb hk)
  have hq₂ : √(b * k) ^ 2 = b * k := Real.sq_sqrt (mul_pos hb hk).le
  -- the standard deviation, the variance inside the square root and the second moment
  have hs : √(n * b * (1 + (n * p - 1) * a)) = n * √p * √(b * k) := by
    rw [← Real.sqrt_sq (mul_pos hw hq).le, mul_pow, hw₂, hq₂]
    congr 1
    simp only [k]
    field_simp
    ring
  have hV : n * ((n - 1) * p * a) * (1 - (n - 1) * p * a) + n * (n - 1) *
      (p * a ^ 2 + (n - 2) ^ 2 * p ^ 2 * (a ^ 2 / (1 - p)) - ((n - 1) * p * a) ^ 2) +
        (n * √p * √(b * k)) ^ 2 = (n * √p) ^ 2 * (v + b * k) := by
    rw [mul_pow _ (√(b * k)), hq₂, hw₂, variance_leafCount_eq_mul hn₀.ne' hr.ne', ← mul_add]
  have hE := secondMoment_increment_eq_mul (a := a) hn₀.ne' hp₀.ne' hr.ne'
  rw [isolatedCountNormalBound]
  simp only [h₁, h₄, h₅]
  rw [hs, hV, hE, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le, Real.sqrt_mul zero_le_two]
  have hμ : n * b / (n * √p * √(b * k)) ^ 2 = n / ((n * √p) ^ 2 * k) := by
    rw [mul_pow _ (√(b * k)), hq₂]
    field_simp
  have hμ' : n * b / (n * √p * √(b * k)) ^ 3 * (n * p * e) = e / (k * √(b * k)) / (n * √p) := by
    rw [pow_succ, ← div_div, hμ, hw₂]
    field_simp
  rw [hμ, hμ', add_div]
  field_simp

/-- The value of the numerator in `isolatedCountNormalBound_eq_div` at `b = 1`, `k = v = 2` and
`e = 4`. -/
private theorem sqrt_two_div_pi_mul_sqrt_add_eq :
    √(2 / π) * √(2 * (2 + 1 * 2)) / 2 + 4 / (2 * √2) = √2 + 2 / √π := by
  rw [show (2 : ℝ) * (2 + 1 * 2) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq zero_le_two, Real.sqrt_div zero_le_two]
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have := Real.sqrt_pos.2 pi_pos
  field_simp
  linear_combination (2 * √2 - 2 * √π) * h2

/-- `isEquivalent_isolatedCountNormalBound` for positive edge probabilities. -/
private theorem isEquivalent_isolatedCountNormalBound_of_pos {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {p : ι → ℝ} (hn : Tendsto n l atTop) (hp₀ : ∀ᶠ i in l, 0 < p i)
    (h : Tendsto (fun i ↦ n i * p i) l (𝓝 0)) :
    (fun i ↦ isolatedCountNormalBound (n i) (p i)) ~[l]
      fun i ↦ (√2 + 2 / √π) / (n i * √(p i)) := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp : Tendsto p l (𝓝 0) := by
    refine squeeze_zero' (hp₀.mono fun i hi ↦ hi.le) ?_ h
    filter_upwards [hp₀, hn.eventually_ge_atTop 1] with i h₀ h₁
    exact le_mul_of_one_le_left h₀.le (by exact_mod_cast h₁)
  have hp₁ : ∀ᶠ i in l, p i < 1 := hp.eventually_lt_const one_pos
  have hpow := isEquivalent_one_sub_one_sub_pow_sub hn h 2
  have ha : Tendsto (fun i ↦ (1 - p i) ^ (n i - 2)) l (𝓝 1) := by
    simpa using (hpow.symm.tendsto_nhds h).const_sub 1
  have hα : Tendsto (fun i ↦ (1 - (1 - p i) ^ (n i - 2)) / (n i * p i)) l (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).1 hpow
    filter_upwards [hp₀, hn.eventually_gt_atTop 0] with i h₀ h₁
    positivity
  have hr : Tendsto (fun i ↦ 1 - p i) l (𝓝 1) := by simpa using hp.const_sub 1
  have hb := hr.mul ha
  have ht (c : ℝ) : Tendsto (fun i ↦ 1 - c / n i) l (𝓝 1) := by
    simpa using (hn'.const_div_atTop c).const_sub 1
  have hk := hα.add ha
  have hv := ((ha.mul (ht 1)).mul (((h.mul ha).mul (ht 1)).const_sub 1)).add
    ((((ht 1).mul (ha.pow 2)).div hr one_ne_zero).mul
      ((((hp.const_mul 2).const_add 1).sub (h.const_mul 2)).add ((h.sub hp).pow 2)))
  have he := ((((ha.const_mul 3).mul (ht 1)).add
    ((((h.mul (ht 1)).mul (ht 2)).mul (ha.pow 2)).div hr one_ne_zero)).add hα).add
      (ha.div_atTop hn')
  have hq := (hb.mul hk).sqrt
  norm_num at hb hk hv he hq
  have hlim := (((hv.add (hb.mul hk)).const_mul 2).sqrt.const_mul √(2 / π)).div hk two_ne_zero
    |>.add (he.div (hk.mul hq) (by positivity))
  rw [sqrt_two_div_pi_mul_sqrt_add_eq] at hlim
  have hnum := ((isEquivalent_const_iff_tendsto (by positivity)).2 hlim).mul
    (IsEquivalent.refl (u := fun i ↦ (n i * √(p i))⁻¹))
  refine (hnum.congr_left ?_).congr_right (.of_forall fun i ↦ ?_)
  · filter_upwards [hp₀, hp₁, hn.eventually_ge_atTop 3] with i h₀ h₁ h₃
    rw [isolatedCountNormalBound_eq_div h₃ h₀ h₁]
    simp only [Pi.mul_apply, Pi.div_apply, div_eq_mul_inv, one_mul]
  · simp only [Pi.mul_apply, Function.const_apply, div_eq_mul_inv]

/-- **The size of the bound for isolated vertices of sparse graphs.** If `n → ∞` and `n p → 0` with
`p ≥ 0`, then the bound on the distance of the standardized number of isolated vertices of
`G(n, p)` from the standard normal law is asymptotic to `(√2 + 2 / √π) / (n √p)`. Where `p = 0`,
both sides are `0`. -/
theorem isEquivalent_isolatedCountNormalBound {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → ℝ}
    (hn : Tendsto n l atTop) (hp₀ : ∀ᶠ i in l, 0 ≤ p i)
    (h : Tendsto (fun i ↦ n i * p i) l (𝓝 0)) :
    (fun i ↦ isolatedCountNormalBound (n i) (p i)) ~[l]
      fun i ↦ (√2 + 2 / √π) / (n i * √(p i)) := by
  have hl : l = l ⊓ 𝓟 {i | p i = 0} ⊔ l ⊓ 𝓟 {i | p i = 0}ᶜ := by
    rw [← inf_sup_left, sup_principal, Set.union_compl_self, principal_univ, inf_top_eq]
  rw [hl]
  refine IsLittleO.sup (IsEquivalent.isLittleO ?_) (IsEquivalent.isLittleO ?_)
  · refine EventuallyEq.isEquivalent (eventually_inf_principal.2 (.of_forall fun i hi ↦ ?_))
    simp [isolatedCountNormalBound, Set.mem_ofPred.1 hi]
  · refine isEquivalent_isolatedCountNormalBound_of_pos (hn.mono_left inf_le_left)
      (eventually_inf_principal.2 ?_) (h.mono_left inf_le_left)
    exact hp₀.mono fun i hi hne ↦ hi.lt_of_ne' hne

/-- **The bound for isolated vertices of sparse graphs in terms of the standard deviation.** If
`n → ∞` and `n p → 0`, and `s` is the standard deviation of the number of isolated vertices of
`G(V, p)`, then the bound on the distance of the standardized count from the standard normal law
is asymptotic to `(2 + 2 √(2/π)) / s`. -/
theorem isEquivalent_isolatedCountNormalBound_div_sqrt_variance {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 0)) :
    (fun i ↦ isolatedCountNormalBound (Fintype.card (V i)) (p i)) ~[l]
      fun i ↦ (2 + 2 * √(2 / π)) / √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)] := by
  have hvar := (isEquivalent_variance_isolatedCount hV h).symm.rpow (r := 1 / 2)
    fun i ↦ variance_nonneg _ _
  have hdiv := (IsEquivalent.refl (l := l) (u := fun _ : ι ↦ 2 + 2 * √(2 / π))).div hvar
  refine (isEquivalent_isolatedCountNormalBound hV
    (.of_forall fun i ↦ unitInterval.nonneg (p i)) h).trans
    ((hdiv.congr_left (.of_forall fun i ↦ ?_)).congr_right (.of_forall fun i ↦ ?_))
  · have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    simp only [Pi.div_apply, Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_div zero_le_two, ← div_div]
    congr 1
    field_simp
    linear_combination -(√π) * h2
  · simp only [Pi.div_apply, Pi.pow_apply]
    rw [← Real.sqrt_eq_rpow]

/-- If `n → ∞` and `n p → 0`, then eventually `n ≥ 2` and `p < 1`. -/
private theorem eventually_nontrivial_and_lt_one {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] {p : ι → I} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 0)) :
    ∀ᶠ i in l, Nontrivial (V i) ∧ (p i : ℝ) < 1 := by
  filter_upwards [hV.eventually_ge_atTop 2, h.eventually_lt_const one_pos] with i hn hi
  refine ⟨Fintype.one_lt_card_iff_nontrivial.1 hn, lt_of_le_of_lt ?_ hi⟩
  exact le_mul_of_one_le_left (unitInterval.nonneg _) (by exact_mod_cast one_le_two.trans hn)

/-- If `f ∼ g`, `g w → c` and `w > 0`, then eventually `f ≤ K / w` for every `K > c`. -/
private theorem eventually_le_div {ι : Type*} {l : Filter ι} {f g w : ι → ℝ} {c K : ℝ}
    (hfg : f ~[l] g) (hw : ∀ᶠ i in l, 0 < w i) (hg : Tendsto (fun i ↦ g i * w i) l (𝓝 c))
    (hK : c < K) : ∀ᶠ i in l, f i ≤ K / w i := by
  have hf : Tendsto (f * w) l (𝓝 c) := (hfg.mul .refl).symm.tendsto_nhds hg
  filter_upwards [hw, hf.eventually_le_const hK] with i h₀ h₁
  exact (le_div_iff₀ h₀).2 h₁

/-- **Normal approximation of the number of isolated vertices of sparse graphs, with constant.** Let
`n → ∞` and `n p → 0` with `p > 0`. For every `K > 2 + 2 √(2/π) = 3.5957…`, the standardized number
of isolated vertices of `G(V, p)`, with standard deviation `s`, is eventually within `K / s` of the
standard normal law in the `1`-Wasserstein distance. -/
theorem eventually_wassersteinEDist_isolatedCount_le_div_sqrt_variance {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) (hp₀ : ∀ᶠ i in l, 0 < (p i : ℝ))
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 0)) {K : ℝ}
    (hK : 2 + 2 * √(2 / π) < K) :
    ∀ᶠ i in l, wassersteinEDist 1 (G(V i, p i).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)])
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (K / √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]) := by
  have hp := eventually_nontrivial_and_lt_one hV h
  have hs : ∀ᶠ i in l, 0 < √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)] := by
    filter_upwards [hp₀, hp] with i h₀ ⟨_, h₁⟩
    exact Real.sqrt_pos.2 (variance_isolatedCount_pos (p i) h₀ h₁)
  have hbound := eventually_le_div
    (isEquivalent_isolatedCountNormalBound_div_sqrt_variance hV h) hs
    (tendsto_const_nhds.congr' (hs.mono fun i hi ↦ (div_mul_cancel₀ _ hi.ne').symm)) hK
  filter_upwards [hp₀, hp, hbound] with i h₀ ⟨_, h₁⟩ hi
  exact (wassersteinEDist_isolatedCount_le_isolatedCountNormalBound (p i) h₀ h₁).trans
    (ENNReal.ofReal_le_ofReal hi)

/-- **Normal approximation of the number of isolated vertices for `p` of order `n ^ (-α)`, with
constant.** If `n ^ α p → c > 0` for some `α > 1`, then for every `K > (√2 + 2 / √π) / √c` the
standardized number of isolated vertices of `G(n, p)` is eventually within `K n ^ (α / 2 - 1)` of
the standard normal law in the `1`-Wasserstein distance. For `α < 2` this tends to `0`. -/
theorem eventually_wassersteinEDist_isolatedCount_le_mul_rpow {p : ℕ → I} {α c K : ℝ}
    (hα : 1 < α) (hc : 0 < c) (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * p n) atTop (𝓝 c))
    (hK : (√2 + 2 / √π) / √c < K) :
    ∀ᶠ n : ℕ in atTop, wassersteinEDist 1 (G(Fin n, p n).map fun G ↦
        ((G.isolatedCount : ℝ) - n * (1 - p n : ℝ) ^ (n - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p n)])
        (gaussianReal 0 1) ≤ ENNReal.ofReal (K * (n : ℝ) ^ (α / 2 - 1)) := by
  have hp₀ : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [h.eventually_const_lt hc] with n hn
    exact pos_of_mul_pos_right hn (by positivity)
  have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (sub_pos.2 hα)).comp tendsto_natCast_atTop_atTop
    have hmul := hpow.mul h
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, ← mul_assoc, ← rpow_add hn]
    norm_num
  have hlim : Tendsto (fun n : ℕ ↦ (√2 + 2 / √π) / (n * √(p n)) * (n : ℝ) ^ (1 - α / 2)) atTop
      (𝓝 ((√2 + 2 / √π) / √c)) := by
    refine ((tendsto_const_nhds (x := √2 + 2 / √π)).div h.sqrt (Real.sqrt_pos.2 hc).ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Pi.div_apply, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ α),
      ← rpow_mul hn.le, rpow_sub hn, rpow_one, mul_one_div]
    field_simp
  have hbound := eventually_le_div (isEquivalent_isolatedCountNormalBound tendsto_id
    (hp₀.mono fun _ hn ↦ hn.le) hnp)
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) hlim hK
  have hcard : Tendsto (fun n ↦ Fintype.card (Fin n)) atTop atTop := by
    simpa using! tendsto_id (α := ℕ)
  filter_upwards [hp₀, eventually_nontrivial_and_lt_one hcard (by simpa using hnp), hbound]
    with n h₀ ⟨_, h₁⟩ hn
  have key := wassersteinEDist_isolatedCount_le_isolatedCountNormalBound (V := Fin n) (p n) h₀ h₁
  rw [Fintype.card_fin] at key
  refine key.trans (ENNReal.ofReal_le_ofReal (hn.trans_eq ?_))
  rw [div_eq_mul_inv, ← rpow_neg (Nat.cast_nonneg n), neg_sub]

end TauCeti.Probability
