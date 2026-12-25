/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Complex.SingularityAnalysis.Differentiation
import TauCeti.Analysis.Complex.SingularityAnalysis.DiscTransfer
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose

/-!
# Transfer theorems of singularity analysis

Let `f z = ∑ zⁿ • aₙ` on the open unit disc, and suppose that `f` extends holomorphically to a
Δ-domain `Δ(φ, R)` with `φ < π / 2` and `1 < R`. The transfer theorems of Flajolet and Odlyzko
translate the size of `f` near its singularity `1` into the size of its coefficients: as `z → 1` in
`Δ(φ, R)` and `n → ∞`,

* `f z = O(|1 - z| ^ (-α) * log (1 / |1 - z|) ^ β)` implies `aₙ = O(n ^ (α - 1) * log n ^ β)`, and
  the same with `o` in place of `O`, for all real `α` and `β`;
* `f z ∼ (1 - z) ^ (-α) • C` implies `aₙ ∼ (n ^ (α - 1) / Γ(α)) • C`, for every complex `α` other
  than `0, -1, -2, …`; a dominant singularity at another point `ρ ≠ 0` contributes the factor
  `ρ ^ (-n)`.

The scale `x ^ α * log x ^ β` enters only through regular variation: if `U` is measurable and
regularly varying at `∞`, of any real index, then `f z = O(U(1 / |1 - z|))` implies
`aₙ = O(U(n) / n)`, and likewise for `o`. Iterated logarithms, for instance, are covered as well.

Neither condition on the domain can be dropped. The lacunary series `∑ k⁻² z ^ (2 ^ k)` is bounded
on the unit disc, but its coefficients are not `O(1 / n)`; and `exp (-1 / (1 - z))` is bounded on
the half-plane `re z < 1`, while `n` times its `n`-th coefficient is unbounded.

## Proof

The usual proof estimates Cauchy's integral over a Hankel-type contour. Here the statement is
reduced to one on the open unit disc instead. When the index `α` of `U` exceeds `1`, the values of
`f` on the disc suffice (`TauCeti.exists_pos_eventually_norm_coeff_le_of_ball`). Otherwise
differentiate: by Cauchy's estimate `f' z = O(|1 - z|⁻¹ U(1 / |1 - z|))` in a narrower Δ-domain
(`TauCeti.exists_pos_eventually_norm_deriv_le_of_isRegularlyVarying`). This scale has index
`α + 1`, and the coefficients of `f'` are `(n + 1) • aₙ₊₁`, so the bound for `f'` gives the one for
`f`. After finitely many steps the index exceeds `1`. Every constant is independent of `f`, so
the `O` and `o` statements both follow.

For `f z ∼ (1 - z) ^ (-α) • C` the `o` statement is applied to the difference of the two sides, and
the coefficients of `(1 - z) ^ (-α)` are the binomial coefficients `Ring.choose (α + n - 1) n`,
which are asymptotic to `n ^ (α - 1) / Γ(α)`.

## Main results

* `TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying`: the quantitative transfer
  theorem, with a constant independent of the function.
* `TauCeti.coeff_isBigO_of_isRegularlyVarying`, `TauCeti.coeff_isLittleO_of_isRegularlyVarying`:
  transfer of `O` and `o` for a regularly varying scale.
* `TauCeti.coeff_isBigO_of_isBigO`, `TauCeti.coeff_isLittleO_of_isLittleO`: the case of the scale
  `x ^ α * log x ^ β`.
* `TauCeti.coeff_isEquivalent_of_isEquivalent`: transfer of an algebraic singularity.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions*, SIAM J. Discrete
  Math. 3 (1990), 216–240.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.3, p. 390, Corollary VI.1, p. 392, and Theorem VI.4, p. 393.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  Theorem 3.15, pp. 71–72.
-/

public section

open Asymptotics Complex Filter Metric Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ R : ℝ} {f : ℂ → E} {a : ℕ → E}

/-! ### Regularly varying scales -/

/-- The transfer theorem for a scale of index greater than `1`: it only uses the values of `f` on
the unit disc, where `f` is bounded away from `1` by compactness. -/
private theorem exists_pos_eventually_norm_coeff_le_of_one_lt {α : ℝ} {U : ℝ → ℝ}
    (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    (hα : 1 < α) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (deltaDomain φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_of_ball (E := E) hα hU hUm
  refine ⟨C, hC, fun f a B hB hf ha hbound ↦ h f a B hB ha (fun η hη ↦ ?_)
    (hbound.filter_mono (nhdsWithin_mono _ (ball_subset_deltaDomain hφ.le hR.le)))⟩
  have hsub : closedBall (0 : ℂ) 1 \ ball 1 η ⊆ deltaDomain φ R :=
    (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_ball_self hη))).trans
      (closedBall_sdiff_singleton_subset_deltaDomain hφ.le hR)
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  refine ⟨K, fun z hz hzη ↦ hK z ⟨ball_subset_closedBall hz, ?_⟩⟩
  rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt]

/-- The coefficients of the derivative of `∑ zⁿ • aₙ`. -/
private theorem hasSum_deriv_of_hasSum [CompleteSpace E]
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • ((n : ℂ) + 1) • a (n + 1)) (deriv f z) := by
  have hz' : z ∈ eball (0 : ℂ) 1 := by rwa [← ENNReal.ofReal_one, eball_ofReal]
  have h : HasFPowerSeriesOnBall f (mkPiRingSeries ℂ a) 0 1 :=
    hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum one_pos fun w hw ↦ by
      simpa only [zero_add] using ha w (by rwa [← eball_ofReal, ENNReal.ofReal_one])
  simpa only [mkPiRingSeries_apply, coeff_mkPiRingSeries, zero_add] using h.deriv.hasSum hz'

/-- The transfer theorem for values in a complete space, by induction on the number `k` of
derivatives needed to raise the index above `1`. -/
private theorem exists_pos_eventually_norm_coeff_le_of_one_sub_lt [CompleteSpace E] (k : ℕ)
    {α : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U)
    (hUm : Measurable U) (hα : 1 - k < α) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (deltaDomain φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  induction k generalizing α U φ with
  | zero => exact exists_pos_eventually_norm_coeff_le_of_one_lt hφ hR hU hUm (by simpa using hα)
  | succ k ih =>
    have hφ₁ : φ < (φ + π / 2) / 2 := by linarith
    obtain ⟨K, hK, hderiv⟩ :=
      exists_pos_eventually_norm_deriv_le_of_isRegularlyVarying (E := E) hU hUm hφ₁ hR
    -- The derivative has the scale `x * U x`, of index `1 + α`.
    have hV : IsRegularlyVarying (1 + α) fun x ↦ x * U x := by
      simpa only [Real.rpow_one] using (isRegularlyVarying_rpow 1).mul hU
    obtain ⟨C, hC, h⟩ := ih (φ := (φ + π / 2) / 2) (by linarith) hV (measurable_id.mul hUm)
      (by push_cast at hα; linarith)
    obtain ⟨D, hD, hUD⟩ :=
      hU.exists_pos_eventually_forall_mem_Icc_le_mul hUm (b := 1) (half_pos one_pos)
    refine ⟨C * K * D, by positivity, fun f a B hB hf ha hbound ↦ ?_⟩
    have hb := h (deriv f) (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) (K * B) (by positivity)
      ((hf.deriv (isOpen_deltaDomain φ R)).mono (deltaDomain_subset_deltaDomain hφ₁.le le_rfl))
      (fun z hz ↦ hasSum_deriv_of_hasSum ha hz) (hderiv f B hf hbound)
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hb, (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually hUD,
      eventually_ge_atTop 1] with n hn hnD hn1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hUn : U n ≤ D * U (n + 1) := by
      have h := hnD (n / (n + 1)) ⟨(div_le_div_iff₀ two_pos (by linarith)).2 (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at h
      rwa [mul_div_cancel₀ _ (by linarith : (n : ℝ) + 1 ≠ 0)] at h
    have hnorm : ‖(n : ℂ) + 1‖ = n + 1 := by
      exact_mod_cast Complex.norm_natCast (n + 1)
    rw [norm_smul, hnorm, mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0)] at hn
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ (by linarith), mul_comm]
    calc ((n : ℝ) + 1) * ‖a (n + 1)‖ ≤ C * (K * B) * U n := hn
      _ ≤ C * (K * B) * (D * U (n + 1)) := by gcongr
      _ = C * K * D * B * U (n + 1) := by ring

/-- **The transfer theorem**, quantitatively and for a regularly varying scale. Let `φ < π / 2`,
`1 < R`, and let `U` be measurable and regularly varying at `∞`, of any index. There is `C > 0` such
that, if `f` is holomorphic on `Δ(φ, R)` with `f z = ∑ zⁿ • aₙ` on the open unit disc, and
`‖f z‖ ≤ B U(1/|1 - z|)` as `z → 1` in `Δ(φ, R)` for some `B > 0`, then `‖aₙ‖ ≤ C B U(n) / n` for
all large `n`. The constant does not depend on `f` or `B`. -/
theorem exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying {α : ℝ} {U : ℝ → ℝ}
    (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (deltaDomain φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 - α)
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_of_one_sub_lt
    (E := UniformSpace.Completion E) k hφ hR hU hUm (by linarith)
  let ι := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine ⟨C, hC, fun f a B hB hf ha hbound ↦ ?_⟩
  simpa only [Function.comp_apply, ι.norm_map] using h (ι ∘ f) (ι ∘ a) B hB
    (ι.toContinuousLinearMap.differentiable.comp_differentiableOn hf)
    (fun z hz ↦ by simpa only [Function.comp_def, map_smul] using (ha z hz).map ι ι.continuous)
    (by simpa only [Function.comp_apply, ι.norm_map] using hbound)

/-- **Big-O transfer** for a regularly varying scale: let `U` be measurable and regularly varying
at `∞`, and let `f` be holomorphic on `Δ(φ, R)`, `φ < π / 2`, `1 < R`, with coefficients `aₙ` on
the unit disc. If `f z = O(U(1/|1 - z|))` as `z → 1` in `Δ(φ, R)`, then `aₙ = O(U(n) / n)`. -/
theorem coeff_isBigO_of_isRegularlyVarying {α : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hO : f =O[𝓝[deltaDomain φ R] 1] fun z ↦ U ‖1 - z‖⁻¹) :
    a =O[atTop] fun n ↦ U n / n := by
  obtain ⟨C, -, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying (E := E) hφ hR hU hUm
  obtain ⟨B, hB, hfB⟩ := hO.exists_pos
  refine IsBigO.of_bound (C * B) ?_
  filter_upwards [h f a B hB hf ha (by
      filter_upwards [hfB.bound, (tendsto_inv_norm_one_sub_atTop φ R).eventually hU.eventually_pos]
        with z hz hUz
      rwa [Real.norm_of_nonneg hUz.le] at hz),
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [Real.norm_of_nonneg (by positivity)]

/-- **Little-o transfer** for a regularly varying scale: let `U` be measurable and regularly varying
at `∞`, and let `f` be holomorphic on `Δ(φ, R)`, `φ < π / 2`, `1 < R`, with coefficients `aₙ` on
the unit disc. If `f z = o(U(1/|1 - z|))` as `z → 1` in `Δ(φ, R)`, then `aₙ = o(U(n) / n)`. -/
theorem coeff_isLittleO_of_isRegularlyVarying {α : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (ho : f =o[𝓝[deltaDomain φ R] 1] fun z ↦ U ‖1 - z‖⁻¹) :
    a =o[atTop] fun n ↦ U n / n := by
  obtain ⟨C, hC, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying (E := E) hφ hR hU hUm
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [h f a (ε / C) (by positivity) hf ha (by
      filter_upwards [ho.bound (div_pos hε hC),
        (tendsto_inv_norm_one_sub_atTop φ R).eventually hU.eventually_pos] with z hz hUz
      rwa [Real.norm_of_nonneg hUz.le] at hz),
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [mul_div_cancel₀ _ hC.ne', ← Real.norm_of_nonneg (by positivity : 0 ≤ U n / n)] at hn

/-! ### Powers and logarithms -/

private theorem isRegularlyVarying_rpow_mul_log_rpow (α β : ℝ) :
    IsRegularlyVarying α fun x ↦ x ^ α * Real.log x ^ β := by
  simpa only [zero_mul, add_zero] using
    (isRegularlyVarying_rpow α).mul (isRegularlyVarying_log.rpow β)

private theorem inv_norm_rpow_eq (α : ℝ) (z : ℂ) : ‖1 - z‖⁻¹ ^ α = ‖1 - z‖ ^ (-α) := by
  rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

private theorem rpow_mul_div_eventuallyEq (α : ℝ) (v : ℝ → ℝ) :
    (fun n : ℕ ↦ (n : ℝ) ^ α * v n / n) =ᶠ[atTop] fun n ↦ (n : ℝ) ^ (α - 1) * v n := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.rpow_sub_one (by exact_mod_cast hn), mul_div_right_comm]

/-- **Big-O transfer** (Flajolet–Sedgewick, Theorem VI.3 (i)): let `f` be holomorphic on `Δ(φ, R)`,
`φ < π / 2`, `1 < R`, with coefficients `aₙ` on the unit disc, and let `α` and `β` be real. If
`f z = O(|1 - z| ^ (-α) * log (1 / |1 - z|) ^ β)` as `z → 1` in `Δ(φ, R)`, then
`aₙ = O(n ^ (α - 1) * log n ^ β)`. -/
theorem coeff_isBigO_of_isBigO {α β : ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hO : f =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (-α) * Real.log ‖1 - z‖⁻¹ ^ β) :
    a =O[atTop] fun n ↦ (n : ℝ) ^ (α - 1) * Real.log n ^ β :=
  (coeff_isBigO_of_isRegularlyVarying hφ hR (isRegularlyVarying_rpow_mul_log_rpow α β)
    (by fun_prop) hf ha (by simpa only [inv_norm_rpow_eq] using hO)).trans_eventuallyEq
    (rpow_mul_div_eventuallyEq α fun x ↦ Real.log x ^ β)

/-- **Little-o transfer** (Flajolet–Sedgewick, Theorem VI.3 (ii)): let `f` be holomorphic on
`Δ(φ, R)`, `φ < π / 2`, `1 < R`, with coefficients `aₙ` on the unit disc, and let `α` and `β` be
real. If `f z = o(|1 - z| ^ (-α) * log (1 / |1 - z|) ^ β)` as `z → 1` in `Δ(φ, R)`, then
`aₙ = o(n ^ (α - 1) * log n ^ β)`. -/
theorem coeff_isLittleO_of_isLittleO {α β : ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (ho : f =o[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (-α) * Real.log ‖1 - z‖⁻¹ ^ β) :
    a =o[atTop] fun n ↦ (n : ℝ) ^ (α - 1) * Real.log n ^ β :=
  (coeff_isLittleO_of_isRegularlyVarying hφ hR (isRegularlyVarying_rpow_mul_log_rpow α β)
    (by fun_prop) hf ha (by simpa only [inv_norm_rpow_eq] using ho)).trans_eventuallyEq
    (rpow_mul_div_eventuallyEq α fun x ↦ Real.log x ^ β)

/-! ### Algebraic singularities -/

/-- If `∑ zⁿ • aₙ` vanishes on the points of the unit disc near `1`, then all `aₙ` vanish, by the
identity theorem on the disc. -/
private theorem coeff_eq_zero_of_eventuallyEq_zero
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hf : f =ᶠ[𝓝[ball 0 1] 1] 0) : a = 0 := by
  let ι := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  have h : HasFPowerSeriesOnBall (ι ∘ f) (mkPiRingSeries ℂ (ι ∘ a)) 0 1 :=
    hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum one_pos fun w hw ↦ by
      simpa only [Function.comp_def, map_smul, zero_add] using
        (ha w (by rwa [← eball_ofReal, ENNReal.ofReal_one])).map ι ι.continuous
  have hball : eball (0 : ℂ) 1 = ball 0 1 := by rw [← ENNReal.ofReal_one, eball_ofReal]
  have : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
    simp
  obtain ⟨z₀, hz₀, hz₀f⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_eventually_nhdsWithin.2 hf)).exists
  rw [isOpen_ball.nhdsWithin_eq hz₀] at hz₀f
  have hzero : EqOn (ι ∘ f) 0 (ball 0 1) :=
    (hball ▸ h.analyticOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ <| by
        filter_upwards [hz₀f] with z hz
        simp only [Function.comp_apply, hz, Pi.zero_apply, map_zero]
  have hp := (h.hasFPowerSeriesAt.congr
    (hzero.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos))).eq_zero
  ext n
  have hn := congrArg (fun p ↦ p.coeff n) hp
  simp only [coeff_mkPiRingSeries, Function.comp_apply] at hn
  exact ι.injective (hn.trans (map_zero ι).symm)

/-- The binomial series: `(1 - z) ^ (-α)` has coefficients `Ring.choose (α + n - 1) n`. -/
private theorem hasSum_ringChoose_smul (α : ℂ) (C : E) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • Ring.choose (α + n - 1) n • C) ((1 - z) ^ (-α) • C) := by
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α).hasSum
    (by rwa [← ENNReal.ofReal_one, eball_ofReal])
  rw [zero_add, FormalMultilinearSeries.ofScalars_apply_eq', one_div, ← cpow_neg] at h
  simpa only [smul_eq_mul, mul_smul, smul_comm (z ^ _)] using h.smul_const C

/-- `n ^ (Re α - 1)` is of the order of `(n ^ (α - 1) / Γ(α)) • C`, for `C ≠ 0` and `α` not a
nonpositive integer. -/
private theorem rpow_isBigO_cpow_mul_inv_Gamma_smul {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m) {C : E}
    (hC : C ≠ 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ (α.re - 1)) =O[atTop]
      fun n ↦ ((n : ℂ) ^ (α - 1) * (Gamma α)⁻¹) • C := by
  have hc : ‖(Gamma α)⁻¹‖ * ‖C‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 (inv_ne_zero (Gamma_ne_zero hα))) (norm_ne_zero_iff.2 hC)
  refine IsBigO.of_bound (‖(Gamma α)⁻¹‖ * ‖C‖)⁻¹ ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_smul, norm_mul, norm_natCast_cpow_of_pos hn, sub_re, one_re,
    Real.norm_of_nonneg (by positivity), mul_assoc, mul_comm (_ ^ _), inv_mul_cancel_left₀ hc]

/-- `TauCeti.coeff_isEquivalent_of_isEquivalent` for a singularity at `1`. -/
private theorem coeff_isEquivalent_of_isEquivalent_one {α : ℂ} {C : E} (hφ : φ < π / 2)
    (hR : 1 < R) (hα : ∀ m : ℕ, α ≠ -m) (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hfe : f ~[𝓝[deltaDomain φ R] 1] fun z ↦ (1 - z) ^ (-α) • C) :
    a ~[atTop] fun n ↦ ((n : ℂ) ^ (α - 1) * (Gamma α)⁻¹) • C := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp only [smul_zero] at hfe ⊢
    rw [coeff_eq_zero_of_eventuallyEq_zero ha
      ((isEquivalent_zero_iff_eventually_zero.1 hfe).filter_mono
        (nhdsWithin_mono _ (ball_subset_deltaDomain hφ.le hR.le)))]
    exact IsEquivalent.refl
  -- On `Δ(max φ 0, R)` the function `(1 - z) ^ (-α)` is holomorphic.
  have hsub : deltaDomain (max φ 0) R ⊆ deltaDomain φ R :=
    deltaDomain_subset_deltaDomain (le_max_left _ _) le_rfl
  have hdiff : DifferentiableOn ℂ (fun z ↦ (1 - z) ^ (-α) • C) (deltaDomain (max φ 0) R) :=
    ((differentiableOn_id.const_sub 1).cpow_const fun z hz ↦
      one_sub_mem_slitPlane_of_mem_deltaDomain (le_max_right _ _) hz).smul_const C
  have hO : (fun z : ℂ ↦ (1 - z) ^ (-α) • C) =O[𝓝[deltaDomain (max φ 0) R] 1]
      fun z ↦ ‖1 - z‖⁻¹ ^ α.re := by
    have h := (isBigO_cpow_rpow (f := fun z : ℂ ↦ 1 - z) (g := fun _ ↦ -α)
      (l := 𝓝[deltaDomain (max φ 0) R] 1) isBoundedUnder_const).smul
      (isBigO_refl (fun _ : ℂ ↦ C) _)
    simp only [neg_re, ← inv_norm_rpow_eq] at h
    exact h.trans (IsBigO.of_bound ‖C‖ (.of_forall fun z ↦ by rw [norm_smul, mul_comm]))
  have ho := coeff_isLittleO_of_isRegularlyVarying
    (a := fun n ↦ a n - Ring.choose (α + n - 1) n • C)
    (max_lt hφ Real.pi_div_two_pos) hR (isRegularlyVarying_rpow α.re) (by fun_prop)
    ((hf.mono hsub).sub hdiff)
    (fun z hz ↦ by
      simpa only [smul_sub, Pi.sub_apply] using (ha z hz).sub (hasSum_ringChoose_smul α C hz))
    ((hfe.isLittleO.mono (nhdsWithin_mono _ hsub)).trans_isBigO hO)
  have hpow := rpow_mul_div_eventuallyEq α.re fun _ ↦ 1
  simp only [mul_one] at hpow
  have h₁ := (ho.trans_eventuallyEq hpow).trans_isBigO (rpow_isBigO_cpow_mul_inv_Gamma_smul hα hC)
  have h₂ := ((isEquivalent_ringChoose_add_sub_one α).smul
    (IsEquivalent.refl (u := fun _ : ℕ ↦ C))).isLittleO
  refine (h₁.add h₂).congr_left fun n ↦ ?_
  simp only [Pi.sub_apply, sub_add_sub_cancel]

/-- **Transfer of an algebraic singularity** (Flajolet–Sedgewick, Corollary VI.1 and Theorem VI.4):
let `ρ ≠ 0`, let `α` be a complex number other than `0, -1, -2, …`, and let `f` be holomorphic on
the Δ-domain at `ρ` with angle `φ < π / 2` and ratio `1 < R`, with coefficients `aₙ` on the disc
`‖z‖ < ‖ρ‖`. If `f z ∼ (1 - z / ρ) ^ (-α) • C` as `z → ρ` in that domain, then
`aₙ ∼ (ρ ^ (-n) * n ^ (α - 1) / Γ(α)) • C`.

The constant `C` may be `0`; then `f` vanishes near `ρ`, and all `aₙ` are `0`. The
exponents `α = 0, -1, -2, …` are excluded because `(1 - z) ^ (-α)` is then a polynomial: the
coefficients of `(1 - z) + (1 - z) ^ (3 / 2)`, which is equivalent to `1 - z`, do not vanish
eventually. -/
theorem coeff_isEquivalent_of_isEquivalent {ρ α : ℂ} {C : E} (hφ : φ < π / 2) (hR : 1 < R)
    (hρ : ρ ≠ 0) (hα : ∀ m : ℕ, α ≠ -m) (hf : DifferentiableOn ℂ f (deltaDomainAt ρ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ρ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hfe : f ~[𝓝[deltaDomainAt ρ φ R] ρ] fun z ↦ (1 - z / ρ) ^ (-α) • C) :
    a ~[atTop] fun n ↦ (ρ⁻¹ ^ n * (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹) • C := by
  have hmaps : MapsTo (ρ * ·) (deltaDomain φ R) (deltaDomainAt ρ φ R) :=
    fun w hw ↦ (mul_mem_deltaDomainAt_iff hρ).2 hw
  have hlim : Tendsto (ρ * ·) (𝓝[deltaDomain φ R] 1) (𝓝[deltaDomainAt ρ φ R] ρ) := by
    have h := ((continuous_const_mul ρ).continuousWithinAt (x := 1)).tendsto_nhdsWithin hmaps
    rwa [mul_one] at h
  have hg := coeff_isEquivalent_of_isEquivalent_one (f := fun w ↦ f (ρ * w))
    (a := fun n ↦ ρ ^ n • a n) hφ hR hα (hf.comp (by fun_prop) hmaps)
    (fun w hw ↦ by
      have hw' : ρ * w ∈ ball (0 : ℂ) ‖ρ‖ := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul]
        exact mul_lt_of_lt_one_right (norm_pos_iff.2 hρ) hw
      simpa only [mul_pow, mul_comm (ρ ^ _), mul_smul] using ha _ hw')
    (by simpa only [Function.comp_def, mul_div_cancel_left₀ _ hρ] using hfe.comp_tendsto hlim)
  convert (IsEquivalent.refl (u := fun n : ℕ ↦ ρ⁻¹ ^ n)).smul hg using 1
  · ext n
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hρ, one_pow, one_smul]
  · ext n
    rw [smul_smul, mul_assoc]

end TauCeti
