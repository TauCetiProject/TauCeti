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
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Calculus.Deriv.Second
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

We specialize the finite-set estimates to the single point `1` with zero analytic part.
For the general argument, differentiate enough times for the index of the resulting scale to
exceed `1`. The higher-order Cauchy estimate controls the derivative on narrower Δ-domains.
The derivative of the analytic part is bounded near each vertex and can be absorbed into the
new scale. The finite-set disc estimate then bounds the coefficients of the derivative.
The constants are independent of `f`, so both the `O` and `o` statements follow.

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

/-! ### Differentiation of the error term -/

/-- A regularly varying scale is eventually positive at `1 / |1 - z/ζ|` as `z → ζ` in the
Δ-domains. -/
private theorem eventually_pos_iInter_deltaDomainAt {α : ℝ} {U : ℝ → ℝ}
    (hU : IsRegularlyVarying α U) {Z : Finset ℂ} {ζ : ℂ} (hζ : ζ ∈ Z) (hζ0 : ζ ≠ 0) :
    ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, 0 < U ‖1 - z / ζ‖⁻¹ :=
  have h := ((tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop φ R).comp
    (tendsto_div_nhdsWithin_deltaDomainAt φ R hζ0)).eventually hU.eventually_pos
  h.filter_mono (nhdsWithin_mono _ (iInter₂_subset ζ hζ))

/-- If `f - w` is bounded by the scale `U` near `ζ`, with `w` analytic at `ζ`, then the `m`-th
derivative of `f` is bounded by the scale `x ^ m * U x`, provided that this has positive index. -/
private theorem eventually_norm_iteratedDeriv_le [CompleteSpace E] {α B K φ' : ℝ} {U : ℝ → ℝ}
    {ζ : ℂ} {w : ℂ → E} {m : ℕ} (hφφ' : φ ≤ φ')
    (hU : IsRegularlyVarying (m + α) fun x ↦ x ^ m * U x) (hUm : Measurable U) (hα : 0 < m + α)
    (hζ : ‖ζ‖ = 1) (hB : 0 < B)
    (hK : ∀ (g : ℂ → E) (B : ℝ), (∀ᶠ z in 𝓝[deltaDomain φ R] 1, DifferentiableAt ℂ g z) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖g z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ z in 𝓝[deltaDomain φ' R] 1,
        ‖iteratedDeriv m g z‖ ≤ K * B * (‖1 - z‖⁻¹ ^ m * U ‖1 - z‖⁻¹))
    (hf : ∀ᶠ z in 𝓝[deltaDomainAt ζ φ R] ζ, AnalyticAt ℂ f z) (hw : AnalyticAt ℂ w ζ)
    (hbound : ∀ᶠ z in 𝓝[deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∀ᶠ z in 𝓝[deltaDomainAt ζ φ' R] ζ,
      ‖iteratedDeriv m f z‖ ≤ (K + 1) * B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have hsub := deltaDomainAt_subset_deltaDomainAt (ζ := ζ) hφφ' (le_refl R)
  have hlim : Tendsto (ζ * ·) (𝓝[deltaDomain φ R] 1) (𝓝[deltaDomainAt ζ φ R] ζ) := by
    have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin
      fun z (hz : z ∈ deltaDomain φ R) ↦ (mul_mem_deltaDomainAt_iff hζ0).2 hz
    rwa [mul_one] at h
  have hlim' := tendsto_div_nhdsWithin_deltaDomainAt φ' R hζ0
  have hwan := nhdsWithin_le_nhds (s := deltaDomainAt ζ φ R) hw.eventually_analyticAt
  have h := hlim'.eventually (hK (fun u ↦ (f - w) (ζ * u)) B
    (by
      filter_upwards [hlim.eventually (hf.and hwan)] with u hu
      exact (hu.1.sub hu.2).differentiableAt.comp u (by fun_prop))
    (by simpa only [Pi.sub_apply, mul_div_cancel_left₀ _ hζ0] using hlim.eventually hbound))
  -- The derivative of `w` is bounded near `ζ`, and the scale tends to infinity.
  have hwb : ∀ᶠ z in 𝓝 ζ, ‖iteratedDeriv m w z‖ < ‖iteratedDeriv m w ζ‖ + 1 :=
    (AnalyticAt.continuousAt_iteratedDeriv hw m).norm.eventually_lt_const (lt_add_one _)
  have htop := ((hU.tendsto_atTop (by fun_prop) hα).comp
    ((tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop φ' R).comp hlim')).eventually_ge_atTop
    ((‖iteratedDeriv m w ζ‖ + 1) / B)
  filter_upwards [h, nhdsWithin_le_nhds hwb, htop,
    nhdsWithin_mono _ hsub (hf.and hwan)] with z hz hzw hzU hzan
  simp only [iteratedDeriv_comp_mul_left, norm_smul, norm_pow, hζ, one_pow, one_mul,
    mul_div_cancel₀ _ hζ0, iteratedDeriv_sub hzan.1.contDiffAt hzan.2.contDiffAt] at hz
  simp only [Function.comp_apply] at hzU
  rw [div_le_iff₀' hB] at hzU
  calc ‖iteratedDeriv m f z‖
      ≤ ‖iteratedDeriv m f z - iteratedDeriv m w z‖ + ‖iteratedDeriv m w z‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ K * B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) +
          B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) := add_le_add hz (hzw.le.trans hzU)
    _ = _ := by ring

/-! ### The transfer theorem -/

/-- A bound for the coefficients `(n + m)! / n! • a (n + m)` of the `m`-th derivative in the scale
`x ^ m * U x` gives a bound for `a` in the scale `U`. -/
private theorem eventually_norm_le_of_descFactorial {α C D : ℝ} {U : ℝ → ℝ} {m : ℕ}
    (hU : IsRegularlyVarying α U)
    (hUD : ∀ᶠ x in atTop, ∀ y ∈ Icc (1 / 2 : ℝ) 1, U (x * y) ≤ D * U x)
    (h : ∀ᶠ n : ℕ in atTop,
      ‖((n + m).descFactorial m : ℂ) • a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n)) :
    ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * D * 2 * (U n / n) := by
  rw [← map_add_atTop_eq_nat m, eventually_map]
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat m)
  filter_upwards [h, hlim.eventually hUD, hlim.eventually hU.eventually_pos,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos, eventually_ge_atTop (m + 1)]
    with n hn hnD hU1 hU0 hnm
  simp only [Function.comp_apply] at hnD hU1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm' : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have hN : ((n + m : ℕ) : ℝ) = n + m := by push_cast; rfl
  have hUn : U n ≤ D * U (n + m : ℕ) := by
    have h := hnD (n / (n + m)) ⟨(div_le_div_iff₀ two_pos (by positivity)).2 (by linarith),
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
    rwa [hN, mul_div_cancel₀ _ (by positivity : (n : ℝ) + m ≠ 0), ← hN] at h
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hU0.le.trans hUn) hU1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (by positivity)
  have hfac : (n : ℝ) ^ m ≤ ‖((n + m).descFactorial m : ℂ)‖ := by
    rw [Complex.norm_natCast]
    have h := Nat.pow_sub_le_descFactorial (n + m) m
    exact_mod_cast (Nat.pow_le_pow_left (by omega) m).trans h
  have hp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [norm_smul] at hn
  refine le_of_mul_le_mul_left ?_ hp
  calc (n : ℝ) ^ m * ‖a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n) := by
        refine le_trans ?_ hn
        gcongr
    _ = (n : ℝ) ^ m * (C * (U n * (1 / n))) := by ring
    _ ≤ (n : ℝ) ^ m * (C * (D * U (n + m : ℕ) * (2 / (n + m : ℕ)))) := by
        have h2 : 1 / (n : ℝ) ≤ 2 / (n + m : ℕ) := by
          rw [hN, div_le_div_iff₀ hn0 (by positivity)]
          linarith
        gcongr
    _ = (n : ℝ) ^ m * (C * D * 2 * (U (n + m : ℕ) / (n + m : ℕ))) := by ring

/-- The transfer theorem for a nonempty set of points on the unit circle and values in a complete
space. -/
private theorem exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty [CompleteSpace E] {α : ℝ}
    {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hZ0 : Z.Nonempty) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - α)
  have hφ₁ : φ < (φ + π / 2) / 2 := by linarith
  have hV : IsRegularlyVarying (m + α) fun x ↦ x ^ m * U x := by
    simpa only [Real.rpow_natCast] using (isRegularlyVarying_rpow (m : ℝ)).mul hU
  obtain ⟨K, hK, hKd⟩ :=
    exists_pos_eventually_norm_iteratedDeriv_le_deltaDomain_of_isRegularlyVarying (E := E)
      hU hUm hφ₁ hR m
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset
    (E := E) (by linarith) hV (by fun_prop) hZ hZ0
  obtain ⟨D, hD, hUD⟩ :=
    hU.exists_pos_eventually_forall_mem_Icc_le_mul hUm (b := 1) (half_pos one_pos)
  refine ⟨C * (K + 1) * D * 2, by positivity, fun f a B hB hf ha hbound ↦ ?_⟩
  set O : Set ℂ := ⋂ ζ ∈ Z, deltaDomainAt ζ φ R with hO
  have hOo : IsOpen O := Z.finite_toSet.isOpen_biInter fun ζ _ ↦ isOpen_deltaDomainAt ζ φ R
  have hfan : AnalyticOnNhd ℂ f O := hf.analyticOnNhd hOo
  have hb := h (iteratedDeriv m f) _ ((K + 1) * B)
    (fun z hz ↦ by
      rw [← eball_ofReal] at ha hz
      simpa only [zero_add] using hasSum_iteratedDeriv_of_hasSum_pow_smul (x := 0)
        (f := f) (by simpa only [zero_add] using ha) m hz)
    (fun η hη ↦ ?_) (fun ζ hζ ↦ ?_)
  · refine (eventually_norm_le_of_descFactorial (C := C * ((K + 1) * B)) hU hUD
      hb).mono fun n hn ↦ hn.trans_eq (by ring)
  · -- Away from `Z` the derivative is bounded by compactness.
    have hcl : IsClosed {z : ℂ | ∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖} := by
      simp only [ofPred_forall]
      exact isClosed_biInter fun ζ _ ↦ isClosed_le continuous_const (by fun_prop)
    obtain ⟨K', hK'⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
      hcl).exists_bound_of_continuousOn (f := iteratedDeriv m f) fun z hz ↦ by
        refine (AnalyticAt.continuousAt_iteratedDeriv (hfan z (mem_iInter₂.2 fun ζ hζ ↦ ?_))
          m).continuousWithinAt
        refine mem_deltaDomainAt.2
          (closedBall_sdiff_singleton_subset_deltaDomain hφ.le hR ⟨?_, fun h1 ↦ ?_⟩)
        · rw [mem_closedBall_zero_iff, norm_div, hZ ζ hζ, div_one]
          exact mem_closedBall_zero_iff.1 hz.1
        · have := hz.2 ζ hζ
          rw [mem_singleton_iff.1 h1, sub_self, norm_zero] at this
          exact this.not_gt hη
    exact ⟨K', fun z hz hzη ↦ hK' z ⟨ball_subset_closedBall hz, hzη⟩⟩
  · obtain ⟨w, hw, hfw⟩ := hbound ζ hζ
    have hnhds := nhdsWithin_iInter_deltaDomainAt (R := R) hφ.le hZ hζ
    rw [hO, hnhds] at hfw
    refine (eventually_norm_iteratedDeriv_le hφ₁.le hV hUm (by linarith) (hZ ζ hζ) hB hKd ?_ hw
      hfw).filter_mono (nhdsWithin_mono _ ?_)
    · rw [← hnhds]
      exact eventually_mem_nhdsWithin.mono hfan
    · simpa only [hZ ζ hζ] using
        ball_subset_deltaDomainAt (ζ := ζ) (by linarith : (φ + π / 2) / 2 ≤ π / 2) hR.le

/-- The transfer theorem for points on the unit circle and values in a complete space. -/
private theorem exists_pos_eventually_norm_coeff_le_unitCircle [CompleteSpace E] {α : ℝ}
    {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ0
  · -- Without singular points `f` is entire, and any point of the circle can be used.
    obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty (E := E)
      (Z := {1}) hφ hR hU hUm (by simp) (Finset.singleton_nonempty _)
    refine ⟨C, hC, fun f a B hB hf ha _ ↦ ?_⟩
    have hf' : Differentiable ℂ f := by simpa [differentiableOn_univ] using hf
    refine h f a B hB hf'.differentiableOn ha fun ζ hζ ↦ ⟨f, hf'.analyticAt ζ, ?_⟩
    have hζ0 : ζ ≠ 0 := by simp [Finset.mem_singleton.1 hζ]
    filter_upwards [eventually_pos_iInter_deltaDomainAt hU hζ hζ0] with z hz
    rw [sub_self, norm_zero]
    positivity
  · exact exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty hφ hR hU hUm hZ hZ0

/-- **The transfer theorem at finitely many points**, quantitatively and for a regularly varying
scale. Let `φ < π / 2`, `1 < R`, let `U` be measurable and regularly varying at `∞`, of any index,
and let `Z` be a finite set of points of the circle `‖z‖ = ρ`. There is `C > 0` such that, if `f` is
holomorphic on the intersection of the Δ-domains at the points of `Z`, `f z = ∑ zⁿ • aₙ` for
`‖z‖ < ρ`, and for every `ζ ∈ Z` there is a function `w` analytic at `ζ` with
`‖f z - w z‖ ≤ B U(1/|1 - z/ζ|)` as `z → ζ` in the domain, for some `B > 0`, then
`‖aₙ‖ ≤ C B ρ ^ (-n) U(n) / n` for all large `n`. The constant does not depend on `f` or `B`. -/
theorem exists_pos_eventually_norm_coeff_le_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ}
    (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (ρ⁻¹ ^ n * (U n / n)) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  -- Rescale to the unit circle, and pass to the completion of `E`.
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_unitCircle
    (E := UniformSpace.Completion E) (Z := Z.image (· / (ρ : ℂ))) hφ hR hU hUm
    (by
      simp only [Finset.forall_mem_image]
      intro ζ hζ
      rw [norm_div, hZ ζ hζ, Complex.norm_of_nonneg hρ.le, div_self hρ.ne'])
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine ⟨C, hC, fun f a B hB hf ha hbound ↦ ?_⟩
  have hdiv (z ζ : ℂ) : z / (ζ / ρ) = ρ * z / ζ := by rw [div_div_eq_mul_div, mul_comm]
  have hmaps : MapsTo ((ρ : ℂ) * ·) (⋂ ζ ∈ Z.image (· / (ρ : ℂ)), deltaDomainAt ζ φ R)
      (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) := fun z hz ↦ by
    simp only [Finset.mem_image, iInter_exists, biInter_and', iInter_iInter_eq_right, mem_iInter,
      mem_deltaDomainAt, hdiv] at hz ⊢
    exact hz
  have hb := h (fun z ↦ J (f (ρ * z))) (fun n ↦ (ρ : ℂ) ^ n • J (a n)) B hB
    (J.toContinuousLinearMap.differentiable.comp_differentiableOn (hf.comp (by fun_prop) hmaps))
    (fun z hz ↦ by
      have hz' : ρ * z ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_of_nonneg hρ.le]
        exact mul_lt_of_lt_one_right hρ hz
      simpa only [Function.comp_def, map_smul, mul_pow, mul_comm ((ρ : ℂ) ^ _), mul_smul] using
        (ha _ hz').map J J.continuous)
    (by
      simp only [Finset.forall_mem_image]
      intro ζ hζ
      obtain ⟨w, hw, hfw⟩ := hbound ζ hζ
      have hζρ : (ρ : ℂ) * (ζ / ρ) = ζ := mul_div_cancel₀ _ hρ0
      have hlim := ((continuous_const_mul (ρ : ℂ)).continuousWithinAt
        (x := ζ / ρ)).tendsto_nhdsWithin hmaps
      rw [hζρ] at hlim
      refine ⟨fun z ↦ J (w (ρ * z)), ?_, ?_⟩
      · refine (J.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp ?_ (by fun_prop))
        rwa [hζρ]
      · filter_upwards [hlim.eventually hfw] with z hz
        rwa [← map_sub, J.norm_map, hdiv])
  filter_upwards [hb] with n hn
  rw [norm_smul, J.norm_map, norm_pow, Complex.norm_of_nonneg hρ.le] at hn
  rwa [inv_pow, mul_left_comm (C * B), le_inv_mul_iff₀ (by positivity)]

/-- **Big-O transfer at finitely many points**. Let `U` be measurable and regularly varying
at infinity. Let `f` be
holomorphic on the intersection of the Δ-domains at finitely many points `ζ` with `‖ζ‖ = ρ`, with
coefficients `aₙ` on the disc `‖z‖ < ρ`. If `f` differs near each `ζ` by `O(U(1/|1 - z/ζ|))` from a
function analytic at `ζ`, then `aₙ = O(ρ ^ (-n) U(n) / n)`. -/
theorem coeff_isBigO_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) (hf : DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hO : ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      (fun z ↦ f z - w z) =O[𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ] fun z ↦ U ‖1 - z / ζ‖⁻¹) :
    a =O[atTop] fun n ↦ ρ⁻¹ ^ n * (U n / n) := by
  obtain ⟨C, -, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_forall_mem_finset (E := E) hφ hR hU hUm hρ hZ
  have hB : ∀ᶠ B : ℝ in atTop, ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹ := by
    refine (Finset.eventually_all Z).2 fun ζ hζ ↦ ?_
    obtain ⟨w, hw, hfw⟩ := hO ζ hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hZ ζ hζ]; exact hρ.ne')
    obtain ⟨K, hK⟩ := hfw.bound
    filter_upwards [eventually_ge_atTop K] with B hB
    refine ⟨w, hw, ?_⟩
    filter_upwards [hK, eventually_pos_iInter_deltaDomainAt hU hζ hζ0] with z hz hzU
    rw [Real.norm_of_nonneg hzU.le] at hz
    exact hz.trans (by gcongr)
  obtain ⟨B, hBf, hB0⟩ := (hB.and (eventually_gt_atTop 0)).exists
  refine IsBigO.of_bound (C * B) ?_
  filter_upwards [h f a B hB0 hf ha hBf,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [Real.norm_of_nonneg (by positivity)]

/-- **Little-o transfer at finitely many points**. Let `U` be measurable and regularly varying
at infinity. Let `f` be
holomorphic on the intersection of the Δ-domains at finitely many points `ζ` with `‖ζ‖ = ρ`, with
coefficients `aₙ` on the disc `‖z‖ < ρ`. If `f` differs near each `ζ` by `o(U(1/|1 - z/ζ|))` from a
function analytic at `ζ`, then `aₙ = o(ρ ^ (-n) U(n) / n)`. -/
theorem coeff_isLittleO_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) (hf : DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (ho : ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      (fun z ↦ f z - w z) =o[𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ] fun z ↦ U ‖1 - z / ζ‖⁻¹) :
    a =o[atTop] fun n ↦ ρ⁻¹ ^ n * (U n / n) := by
  obtain ⟨C, hC, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_forall_mem_finset (E := E) hφ hR hU hUm hρ hZ
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [h f a (ε / C) (by positivity) hf ha fun ζ hζ ↦ by
      obtain ⟨w, hw, hfw⟩ := ho ζ hζ
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hZ ζ hζ]; exact hρ.ne')
      refine ⟨w, hw, ?_⟩
      filter_upwards [hfw.bound (div_pos hε hC), eventually_pos_iInter_deltaDomainAt hU hζ hζ0]
        with z hz hzU
      rwa [Real.norm_of_nonneg hzU.le] at hz,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [mul_div_cancel₀ _ hC.ne', ← Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ n * (U n / n))]
    at hn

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
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_of_forall_mem_finset
    (E := E) (Z := {1}) hφ hR hU hUm one_pos (by simp)
  refine ⟨C, hC, fun f a B hB hf ha hbound ↦ ?_⟩
  simpa using h f a B hB (by simpa [deltaDomainAt_one] using hf) ha (by
    simp only [Finset.mem_singleton, forall_eq, iInter_iInter_eq_left, deltaDomainAt_one]
    exact ⟨fun _ ↦ 0, analyticAt_const, by simpa using hbound⟩)

/-- **Big-O transfer** for a regularly varying scale: let `U` be measurable and regularly varying
at `∞`, and let `f` be holomorphic on `Δ(φ, R)`, `φ < π / 2`, `1 < R`, with coefficients `aₙ` on
the unit disc. If `f z = O(U(1/|1 - z|))` as `z → 1` in `Δ(φ, R)`, then `aₙ = O(U(n) / n)`. -/
theorem coeff_isBigO_of_isRegularlyVarying {α : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hO : f =O[𝓝[deltaDomain φ R] 1] fun z ↦ U ‖1 - z‖⁻¹) :
    a =O[atTop] fun n ↦ U n / n := by
  simpa using coeff_isBigO_of_forall_mem_finset (Z := {1}) hφ hR hU hUm one_pos
    (by simp) (f := f) (by simpa [deltaDomainAt_one] using hf) ha (by
      simp only [Finset.mem_singleton, forall_eq, iInter_iInter_eq_left, deltaDomainAt_one]
      exact ⟨fun _ ↦ 0, analyticAt_const, by simpa using hO⟩)

/-- **Little-o transfer** for a regularly varying scale: let `U` be measurable and regularly varying
at `∞`, and let `f` be holomorphic on `Δ(φ, R)`, `φ < π / 2`, `1 < R`, with coefficients `aₙ` on
the unit disc. If `f z = o(U(1/|1 - z|))` as `z → 1` in `Δ(φ, R)`, then `aₙ = o(U(n) / n)`. -/
theorem coeff_isLittleO_of_isRegularlyVarying {α : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (ho : f =o[𝓝[deltaDomain φ R] 1] fun z ↦ U ‖1 - z‖⁻¹) :
    a =o[atTop] fun n ↦ U n / n := by
  simpa using coeff_isLittleO_of_forall_mem_finset (Z := {1}) hφ hR hU hUm one_pos
    (by simp) (f := f) (by simpa [deltaDomainAt_one] using hf) ha (by
      simp only [Finset.mem_singleton, forall_eq, iInter_iInter_eq_left, deltaDomainAt_one]
      exact ⟨fun _ ↦ 0, analyticAt_const, by simpa using ho⟩)

/-! ### Powers and logarithms -/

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
    (by fun_prop) hf ha (by simpa only [← Real.rpow_neg_eq_inv_rpow] using hO)).trans_eventuallyEq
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
    (by fun_prop) hf ha (by simpa only [← Real.rpow_neg_eq_inv_rpow] using ho)).trans_eventuallyEq
    (rpow_mul_div_eventuallyEq α fun x ↦ Real.log x ^ β)

/-! ### Algebraic singularities -/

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
    have h1 : (1 : ℂ) ∈ closure (ball 0 1) := by simp [closure_ball]
    have hf0 : f =ᶠ[𝓝[ball 0 1] 1] 0 := (isEquivalent_zero_iff_eventually_zero.1 hfe).filter_mono
      (nhdsWithin_mono _ (ball_subset_deltaDomain hφ.le hR.le))
    rw [← eball_ofReal] at ha h1 hf0
    have ha0 : a = 0 := eq_zero_of_hasSum_pow_smul_of_eventuallyEq_zero (f := f)
      (by simpa only [zero_add] using ha) h1 hf0
    rw [ha0]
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
    simp only [neg_re, Real.rpow_neg_eq_inv_rpow] at h
    exact h.trans (IsBigO.of_bound ‖C‖ (.of_forall fun z ↦ by rw [norm_smul, mul_comm]))
  have ho := coeff_isLittleO_of_isRegularlyVarying
    (a := fun n ↦ a n - Ring.choose (α + n - 1) n • C)
    (max_lt hφ Real.pi_div_two_pos) hR (isRegularlyVarying_rpow α.re) (by fun_prop)
    ((hf.mono hsub).sub hdiff)
    (fun z hz ↦ by
      simpa only [smul_sub, Pi.sub_apply, smul_smul, mul_comm (z ^ _), Ring.multichoose_eq] using
        (ha z hz).sub ((hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := α)
          (mem_ball_zero_iff.1 hz)).smul_const C))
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
