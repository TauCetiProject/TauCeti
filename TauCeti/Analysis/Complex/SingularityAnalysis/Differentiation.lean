/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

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
`z` lies in `Δ(φ, R)`, and on it `|1 - w|` is between `|1 - z| / 2` and `2 |1 - z|`
(`TauCeti.exists_pos_eventually_forall_mem_closedBall_mem_deltaDomain`). Under `w ↦ 1 - w`,
and since `|arg (-x)| = π - |arg x|` (`Complex.abs_arg_neg`), the points of `Δ(φ', R)` go to
the sector `|arg w| ≤ π - φ'`, and a point `u ≠ 1` with `‖u‖ < R` lies in `Δ(φ, R)` once `1 - u`
is in the sector `|arg w| < π - φ`. So this is the sector statement
`TauCeti.exists_pos_forall_mem_closedBall_abs_arg_lt` together with a radial bound.

This is the vertex-at-a-point counterpart of Ritt's theorem on sectors at infinity,
`Asymptotics.isBigO_deriv_of_isBigO_sector`, and the arrangement of the argument follows it: a
Cauchy estimate with a constant independent of the function
(`TauCeti.exists_pos_eventually_norm_deriv_le_sector`), from which the `O` and `o` forms follow.
Those statements were adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>).

## Main results

* `TauCeti.exists_pos_eventually_forall_mem_closedBall_mem_deltaDomain`: discs of radius
  `c |1 - z|` about the points `z` of `Δ(φ', R)` near `1` lie in `Δ(φ, R)`, with `|1 - w|`
  comparable to `|1 - z|` on them.
* `TauCeti.exists_pos_eventually_norm_deriv_le_deltaDomain_of_isRegularlyVarying`: the
  corresponding Cauchy estimate, with a constant independent of the function, for functions of size
  `U(1/|1 - z|)` with `U` measurable and regularly varying, such as `U x = x ^ α * (log x) ^ β`;
  `TauCeti.exists_pos_eventually_norm_deriv_le_deltaDomain`: the case of a power of `|1 - z|`.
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

/-- **Discs in a Δ-domain.** For `φ < φ'` and `1 < R` there is `c > 0` such that, for
`z → 1` in the narrower Δ-domain `Δ(φ', R)`, the closed disc of radius `c |1 - z|` about `z` lies
in `Δ(φ, R)`, and on it `|1 - u|` is between `|1 - z| / 2` and `2 |1 - z|`. -/
theorem exists_pos_eventually_forall_mem_closedBall_mem_deltaDomain (hφφ' : φ < φ')
    (hR : 1 < R) :
    ∃ c > 0, ∀ᶠ z in 𝓝[deltaDomain φ' R] 1, ∀ u ∈ closedBall z (c * ‖1 - z‖),
      u ∈ deltaDomain φ R ∧ ‖1 - z‖ / 2 ≤ ‖1 - u‖ ∧ ‖1 - u‖ ≤ 2 * ‖1 - z‖ := by
  -- Under `w ↦ 1 - w`, `Δ(φ', R)` lies in the sector `|arg w| ≤ π - φ'`.
  obtain ⟨c, hc, -, h⟩ :=
    exists_pos_forall_mem_closedBall_abs_arg_lt (θ' := π - φ') (θ := π - φ) (by linarith)
  refine ⟨c, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by linarith : 0 < (R - 1) / 2))]
    with z hz hzR u hu
  obtain ⟨-, hz1, hzarg⟩ := mem_deltaDomain.1 hz
  rw [← neg_sub, Complex.abs_arg_neg (sub_ne_zero.2 (Ne.symm hz1))] at hzarg
  rw [mem_closedBall, ← dist_sub_left 1] at hu
  obtain ⟨harg, h1, h2⟩ := h (1 - z) (by linarith) (1 - u) hu
  have hz0 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  have hu1 : 1 - u ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨mem_deltaDomain.2 ⟨?_, (sub_ne_zero.1 hu1).symm, ?_⟩, h1, h2⟩
  · rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzR
    have h3 := norm_sub_le 1 (1 - u)
    rw [sub_sub_cancel, norm_one] at h3
    linarith
  · rw [← neg_sub, Complex.abs_arg_neg hu1]
    linarith

/-- **Cauchy's estimate in a Δ-domain**, for a regularly varying scale. Let `φ < φ'`, `1 < R`, and
let `U` be measurable and regularly varying at `∞`. There is `K > 0` such that every `g` holomorphic
on `Δ(φ, R)` with `‖g z‖ ≤ B U(1/|1 - z|)` as `z → 1` in `Δ(φ, R)` satisfies
`‖g′ z‖ ≤ K B |1 - z|⁻¹ U(1/|1 - z|)` as `z → 1` in `Δ(φ', R)`. The constant does not depend on `g`
or `B`. -/
theorem exists_pos_eventually_norm_deriv_le_deltaDomain_of_isRegularlyVarying {ρ : ℝ} {U : ℝ → ℝ}
    (hU : IsRegularlyVarying ρ U) (hUm : Measurable U) (hφφ' : φ < φ') (hR : 1 < R) :
    ∃ K > 0, ∀ (g : ℂ → E) (B : ℝ), DifferentiableOn ℂ g (deltaDomain φ R) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖g z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ z in 𝓝[deltaDomain φ' R] 1, ‖deriv g z‖ ≤ K * B * (‖1 - z‖⁻¹ * U ‖1 - z‖⁻¹) := by
  obtain ⟨c, hc, hball⟩ :=
    exists_pos_eventually_forall_mem_closedBall_mem_deltaDomain hφφ' hR
  obtain ⟨D, hD, hUD⟩ :=
    hU.exists_pos_eventually_forall_mem_Icc_le_mul hUm (b := 2) (half_pos one_pos)
  refine ⟨D / c, by positivity, fun g B hg hbound ↦ ?_⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hbound
  have htop := tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop φ' R
  filter_upwards [hball, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ)
    (half_pos hε)), htop.eventually hUD, htop.eventually hU.eventually_pos]
    with z hzb hz hzε hzD hzU
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzε
  have hz1 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (mem_deltaDomain.1 hz).2.1))
  have hgz : ‖g z‖ ≤ B * U ‖1 - z‖⁻¹ :=
    hεB ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith,
      deltaDomain_subset_deltaDomain hφφ'.le le_rfl hz⟩
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hgz) hzU
  have hbu (u : ℂ) (hu : u ∈ closedBall z (c * ‖1 - z‖)) :
      ‖g u‖ ≤ B * D * U ‖1 - z‖⁻¹ := by
    obtain ⟨hu, h1, h2⟩ := hzb u hu
    have hu1 : 0 < ‖1 - u‖ := by linarith
    -- On the disc the argument `1 / |1 - u|` of `U` is between half and twice `1 / |1 - z|`.
    have hratio : ‖1 - z‖ / ‖1 - u‖ ∈ Icc (1 / 2) 2 :=
      ⟨(le_div_iff₀ hu1).2 (by linarith), (div_le_iff₀ hu1).2 (by linarith)⟩
    have hUu := hzD _ hratio
    rw [← mul_div_assoc, inv_mul_cancel₀ hz1.ne', one_div] at hUu
    calc ‖g u‖ ≤ B * U ‖1 - u‖⁻¹ :=
          hεB ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith, hu⟩
      _ ≤ B * (D * U ‖1 - z‖⁻¹) := mul_le_mul_of_nonneg_left hUu hB
      _ = B * D * U ‖1 - z‖⁻¹ := by ring
  refine (norm_deriv_le_of_forall_mem_closedBall_norm_le hg (mul_pos hc hz1)
    (fun u hu ↦ (hzb u hu).1) hbu).trans_eq ?_
  field_simp

/-- **Cauchy's estimate in a Δ-domain.** For `φ < φ'` and `1 < R` there is `K > 0` such that every
`g` holomorphic on `Δ(φ, R)` with `‖g z‖ ≤ B |1 - z| ^ A` as `z → 1` in `Δ(φ, R)` satisfies
`‖g′ z‖ ≤ K B |1 - z| ^ (A - 1)` as `z → 1` in `Δ(φ', R)`. The constant does not depend on `g`
or `B`. -/
theorem exists_pos_eventually_norm_deriv_le_deltaDomain (hφφ' : φ < φ') (hR : 1 < R) (A : ℝ) :
    ∃ K > 0, ∀ (g : ℂ → E) (B : ℝ), DifferentiableOn ℂ g (deltaDomain φ R) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖g z‖ ≤ B * ‖1 - z‖ ^ A) →
      ∀ᶠ z in 𝓝[deltaDomain φ' R] 1, ‖deriv g z‖ ≤ K * B * ‖1 - z‖ ^ (A - 1) := by
  have hrpow (z : ℂ) : ‖1 - z‖⁻¹ ^ (-A) = ‖1 - z‖ ^ A := by
    rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _), inv_inv]
  obtain ⟨K, hK, h⟩ := exists_pos_eventually_norm_deriv_le_deltaDomain_of_isRegularlyVarying
    (E := E) (isRegularlyVarying_rpow (-A)) (by fun_prop) hφφ' hR
  refine ⟨K, hK, fun g B hg hbound ↦ ?_⟩
  filter_upwards [h g B hg (by simpa only [hrpow] using hbound), self_mem_nhdsWithin] with z hz hzΔ
  have hz1 : 0 < ‖1 - z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (mem_deltaDomain.1 hzΔ).2.1))
  rwa [hrpow, inv_mul_eq_div, ← Real.rpow_sub_one hz1.ne'] at hz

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
