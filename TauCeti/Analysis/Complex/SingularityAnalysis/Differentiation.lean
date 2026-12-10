/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Singular differentiation on Δ-domains

If `g` is holomorphic on a Δ-domain `Δ(φ, R)` with `1 < R` and `g(z) = O(|1 - z| ^ A)` as `z → 1`
in `Δ(φ, R)`, for a real exponent `A`, then `g′(z) = O(|1 - z| ^ (A - 1))` as `z → 1` in every
narrower Δ-domain `Δ(φ', R)`, `φ < φ'`, and the same holds with `o` in place of `O`
(Flajolet–Sedgewick, Theorem VI.8). Iterating, the `r`-th derivative is
`O(|1 - z| ^ (A - r))`. This is what allows a singular expansion
`f(z) = ∑ cⱼ (1 - z) ^ αⱼ + O(|1 - z| ^ A)` to be differentiated termwise: the remainder keeps
its order, lowered by one for each derivative, at the price of narrowing the Δ-domain.

The proof is Cauchy's estimate on discs whose radius is a fixed multiple of the distance of their
center to the vertex `1`. For `z ∈ Δ(φ', R)` near `1` the closed disc of radius `c |1 - z|` about
`z` lies in `Δ(φ, R)` (`TauCeti.exists_pos_eventually_closedBall_subset_deltaDomain`), and on it
`|1 - w|` is between `|1 - z| / 2` and `2 |1 - z|`. The angular part of this is the strict cone
inequality `(z - 1).re < ‖z - 1‖ cos φ'` of `TauCeti.mem_deltaDomain_iff_re_lt`, which survives
a perturbation of `z - 1` by `(cos φ - cos φ') / 4` times its norm.

This is the vertex-at-a-point counterpart of Ritt's theorem on sectors at infinity,
`Asymptotics.isBigO_deriv_of_isBigO_sector`, and the arrangement of the argument follows it: a
Cauchy estimate with a constant independent of the function
(`TauCeti.exists_pos_eventually_norm_deriv_le_sector`), from which the `O` and `o` forms follow.
Those statements were adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>).

## Main results

* `TauCeti.exists_pos_eventually_closedBall_subset_deltaDomain`: discs of radius `c |1 - z|`
  about the points `z` of `Δ(φ', R)` near `1` lie in `Δ(φ, R)`.
* `TauCeti.exists_pos_eventually_norm_deriv_le_deltaDomain`: the corresponding Cauchy estimate,
  with a constant independent of the function.
* `TauCeti.deriv_isBigO_of_isBigO`, `TauCeti.deriv_isLittleO_of_isLittleO`: singular
  differentiation with `O` and with `o`.
* `TauCeti.iteratedDeriv_isBigO_of_isBigO`: the `r`-th derivative.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Theorem VI.8, p. 419, proof
  pp. 419–420.
-/

public section

open Asymptotics Complex Filter Metric Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ φ' R A : ℝ}

namespace TauCeti

/-- On a closed disc of radius `c |1 - z|` about `z` with `c ≤ 1 / 2`, the distance to `1` is
between `|1 - z| / 2` and `2 |1 - z|`. -/
private theorem norm_one_sub_mem_Icc_of_mem_closedBall {c : ℝ} {z u : ℂ} (hc : c ≤ 1 / 2)
    (hu : u ∈ closedBall z (c * ‖1 - z‖)) :
    ‖1 - z‖ / 2 ≤ ‖1 - u‖ ∧ ‖1 - u‖ ≤ 2 * ‖1 - z‖ := by
  rw [mem_closedBall, dist_eq_norm] at hu
  have hcz : c * ‖1 - z‖ ≤ ‖1 - z‖ / 2 := by nlinarith [norm_nonneg (1 - z)]
  have h1 := norm_sub_le (1 - z) (u - z)
  have h2 := norm_sub_le (1 - u) (z - u)
  rw [show 1 - z - (u - z) = 1 - u by ring] at h1
  rw [show 1 - u - (z - u) = 1 - z by ring, norm_sub_rev z u] at h2
  constructor <;> linarith

/-- **Discs in a Δ-domain.** For `φ < φ'` and `1 < R` there is `0 < c ≤ 1 / 2` such that, for
`z → 1` in the narrower Δ-domain `Δ(φ', R)`, the closed disc of radius `c |1 - z|` about `z` lies
in `Δ(φ, R)`. -/
theorem exists_pos_eventually_closedBall_subset_deltaDomain (hφφ' : φ < φ') (hR : 1 < R) :
    ∃ c > 0, c ≤ 1 / 2 ∧ ∀ᶠ z in 𝓝[deltaDomain φ' R] 1,
      closedBall z (c * ‖1 - z‖) ⊆ deltaDomain φ R := by
  -- The angular condition, for every point of `Δ(φ', R)`; the radial one is local at `1`.
  obtain ⟨c, hc, hc2, hang⟩ : ∃ c > 0, c ≤ 1 / 2 ∧ ∀ z ∈ deltaDomain φ' R,
      ∀ u ∈ closedBall z (c * ‖1 - z‖), ‖u‖ < R → u ∈ deltaDomain φ R := by
    rcases lt_or_ge φ 0 with hφ | hφ
    · -- `Δ(φ, R)` is the punctured disc, and the disc about `z` avoids `1`.
      refine ⟨1 / 2, by norm_num, le_rfl, fun z hz u hu huR ↦ ?_⟩
      rw [deltaDomain_of_neg hφ]
      refine ⟨mem_ball_zero_iff.2 huR, fun hu1 ↦ ?_⟩
      have hz1 : 0 < ‖1 - z‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (mem_deltaDomain.1 hz).2.1))
      have := (norm_one_sub_mem_Icc_of_mem_closedBall le_rfl hu).1
      rw [mem_singleton_iff.1 hu1, sub_self, norm_zero] at this
      linarith
    rcases lt_or_ge φ' π with hφ'π | hφ'π
    · have hcos : Real.cos φ' < Real.cos φ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hφ hφ'π.le hφφ'
      refine ⟨(Real.cos φ - Real.cos φ') / 4, by linarith, by
        linarith [Real.neg_one_le_cos φ', Real.cos_le_one φ], fun z hz u hu huR ↦ ?_⟩
      rw [mem_deltaDomain_iff_re_lt (hφ.trans hφφ'.le) hφ'π.le] at hz
      rw [mem_deltaDomain_iff_re_lt hφ (hφφ'.trans hφ'π).le]
      refine ⟨huR, ?_⟩
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev 1 z] at hu
      -- Perturbing `z - 1` by `u - z` moves the real part and the norm by at most `‖u - z‖`.
      have hre : (u - 1).re ≤ (z - 1).re + ‖u - z‖ := by
        have := re_le_norm (u - z)
        simp only [sub_re] at this ⊢
        linarith
      have hnorm : -‖u - z‖ ≤ (‖u - 1‖ - ‖z - 1‖) * Real.cos φ := by
        have h1 : |‖u - 1‖ - ‖z - 1‖| ≤ ‖u - z‖ := by
          simpa using abs_norm_sub_norm_le (u - 1) (z - 1)
        have h2 := neg_abs_le ((‖u - 1‖ - ‖z - 1‖) * Real.cos φ)
        rw [abs_mul] at h2
        nlinarith [mul_le_of_le_one_right (abs_nonneg (‖u - 1‖ - ‖z - 1‖))
          (Real.abs_cos_le_one φ)]
      nlinarith [hz.2, norm_nonneg (z - 1)]
    · rw [deltaDomain_eq_empty hφ'π]
      exact ⟨1 / 2, by norm_num, le_rfl, fun _ hz ↦ hz.elim⟩
  refine ⟨c, hc, hc2, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by linarith : 0 < (R - 1) / 2))]
    with z hz hzR u hu
  refine hang z hz u hu ?_
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzR
  have h1 := (norm_one_sub_mem_Icc_of_mem_closedBall hc2 hu).2
  have h2 := norm_sub_le 1 (1 - u)
  rw [sub_sub_cancel, norm_one] at h2
  linarith

/-- **Cauchy's estimate in a Δ-domain.** For `φ < φ'` and `1 < R` there is `K > 0` such that every
`g` holomorphic on `Δ(φ, R)` with `‖g z‖ ≤ B |1 - z| ^ A` as `z → 1` in `Δ(φ, R)` satisfies
`‖g′ z‖ ≤ K B |1 - z| ^ (A - 1)` as `z → 1` in `Δ(φ', R)`. The constant does not depend on `g`
or `B`. -/
theorem exists_pos_eventually_norm_deriv_le_deltaDomain (hφφ' : φ < φ') (hR : 1 < R) (A : ℝ) :
    ∃ K > 0, ∀ (g : ℂ → E) (B : ℝ), DifferentiableOn ℂ g (deltaDomain φ R) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖g z‖ ≤ B * ‖1 - z‖ ^ A) →
      ∀ᶠ z in 𝓝[deltaDomain φ' R] 1, ‖deriv g z‖ ≤ K * B * ‖1 - z‖ ^ (A - 1) := by
  obtain ⟨c, hc, hc2, hball⟩ := exists_pos_eventually_closedBall_subset_deltaDomain hφφ' hR
  refine ⟨2 ^ |A| / c, by positivity, fun g B hg hbound ↦ ?_⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hbound
  filter_upwards [hball, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ)
    (half_pos hε))] with z hzb hz hzε
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzε
  have hz1 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (mem_deltaDomain.1 hz).2.1))
  have hbu (u : ℂ) (hu : u ∈ closedBall z (c * ‖1 - z‖)) :
      ‖g u‖ ≤ B * 2 ^ |A| * ‖1 - z‖ ^ A := by
    obtain ⟨h1, h2⟩ := norm_one_sub_mem_Icc_of_mem_closedBall hc2 hu
    have hgu : ‖g u‖ ≤ B * ‖1 - u‖ ^ A :=
      hεB ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith, hzb hu⟩
    have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hgu)
      (Real.rpow_pos_of_pos (by linarith) A)
    calc ‖g u‖ ≤ B * ‖1 - u‖ ^ A := hgu
      _ ≤ B * (2 ^ |A| * ‖1 - z‖ ^ A) :=
        mul_le_mul_of_nonneg_left (rpow_le_two_rpow_abs_mul h1 h2) hB
      _ = B * 2 ^ |A| * ‖1 - z‖ ^ A := by ring
  refine (norm_deriv_le_of_forall_mem_closedBall_norm_le hg (mul_pos hc hz1) hzb hbu).trans_eq ?_
  rw [Real.rpow_sub hz1, Real.rpow_one]
  field_simp

/-- **Singular differentiation** (Flajolet–Sedgewick, Theorem VI.8): if `g` is holomorphic on
`Δ(φ, R)` with `1 < R` and `g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, then
`g′(z) = O(|1 - z| ^ (A - 1))` as `z → 1` in every narrower Δ-domain `Δ(φ', R)`, `φ < φ'`. -/
theorem deriv_isBigO_of_isBigO (hφφ' : φ < φ') (hR : 1 < R) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) :
    deriv g =O[𝓝[deltaDomain φ' R] 1] fun z ↦ ‖1 - z‖ ^ (A - 1) := by
  obtain ⟨K, -, hK⟩ := exists_pos_eventually_norm_deriv_le_deltaDomain (E := E) hφφ' hR A
  obtain ⟨C, hC⟩ := hO.bound
  refine IsBigO.of_bound (K * C) ?_
  filter_upwards [hK g C hg (by
    filter_upwards [hC] with z hz
    rwa [Real.norm_of_nonneg (by positivity)] at hz)] with z hz
  rwa [Real.norm_of_nonneg (by positivity)]

/-- **Singular differentiation** with `o`: if `g` is holomorphic on `Δ(φ, R)` with `1 < R` and
`g(z) = o(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, then `g′(z) = o(|1 - z| ^ (A - 1))` as `z → 1`
in every narrower Δ-domain `Δ(φ', R)`, `φ < φ'`. -/
theorem deriv_isLittleO_of_isLittleO (hφφ' : φ < φ') (hR : 1 < R) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (ho : g =o[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) :
    deriv g =o[𝓝[deltaDomain φ' R] 1] fun z ↦ ‖1 - z‖ ^ (A - 1) := by
  obtain ⟨K, hK, hb⟩ := exists_pos_eventually_norm_deriv_le_deltaDomain (E := E) hφφ' hR A
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [hb g (ε / K) hg (by
    filter_upwards [ho.bound (div_pos hε hK)] with z hz
    rwa [Real.norm_of_nonneg (by positivity)] at hz)] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  rwa [mul_div_cancel₀ _ hK.ne'] at hz

/-- **Repeated singular differentiation**: if `g` is holomorphic on `Δ(φ, R)` with `1 < R` and
`g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, then its `r`-th derivative is
`O(|1 - z| ^ (A - r))` as `z → 1` in every narrower Δ-domain `Δ(φ', R)`, `φ < φ'`. -/
theorem iteratedDeriv_isBigO_of_isBigO [CompleteSpace E] (hφφ' : φ < φ') (hR : 1 < R)
    {g : ℂ → E} (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (r : ℕ) :
    iteratedDeriv r g =O[𝓝[deltaDomain φ' R] 1] fun z ↦ ‖1 - z‖ ^ (A - r) := by
  induction r generalizing g φ A with
  | zero =>
    simpa using hO.mono (nhdsWithin_mono _ (deltaDomain_subset_deltaDomain hφφ'.le le_rfl))
  | succ r ih =>
    -- Differentiate once into the Δ-domain of the middle angle, then `r` more times.
    have hφ₁ : φ < (φ + φ') / 2 := by linarith
    have hg' : DifferentiableOn ℂ (deriv g) (deltaDomain ((φ + φ') / 2) R) :=
      (hg.deriv (isOpen_deltaDomain φ R)).mono
        (deltaDomain_subset_deltaDomain hφ₁.le le_rfl)
    have h := ih (by linarith) hg' (deriv_isBigO_of_isBigO hφ₁ hR hg hO)
    rw [iteratedDeriv_succ']
    convert h using 3
    push_cast
    ring

end TauCeti
