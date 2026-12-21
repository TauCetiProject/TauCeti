/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Cutoff
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Almost-Orthogonality Estimates for the `T(1)` Theorem

Given a Schwartz bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` with standard kernel `K`
(exponent `δ > 0`), weak boundedness property of order `N`, and cancellation `T(1) = 0` and
`T^*(1) = 0`, this file proves the David–Journé almost-orthogonality decay estimate for the
wavelet matrix entries `B (dyadicWaveletAt k y) (dyadicWaveletAt j x)`:
`‖B (ψ_k^y) (ψ_j^x)‖ ≤ C * (C_K + C_W) * 2 ^ (-|j - k| * δ') * r ^ δ' / (r + dist x y) ^ (n + δ')`
where `r = 2 ^ (-min j k)` and `δ' = min δ (1 / 2)`.

## Main results

* `TauCeti.exists_norm_apply_dyadicWaveletAt_far`: far off-diagonal decay
  (`4 * 2 ^ (-j) ≤ dist x y`).
* `TauCeti.exists_norm_apply_dyadicWaveletAt_near`: near-diagonal decay
  (`dist x y < 4 * 2 ^ (-j)`).
* `TauCeti.exists_norm_apply_dyadicWaveletAt_le`: unified almost-orthogonality bound for all
  `j, k : ℤ` and `x, y : V`.
-/

@[expose] public section

open MeasureTheory Metric SchwartzMap Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Case 1: Far off-diagonal decay estimate -/

/-- For `j ≤ k` and `4 * 2 ^ (-j) ≤ dist x y`, subtracting `K u y` inside the `v`-integral
leaves `∫ v, K u v * ψ_k^y(v) * ψ_j^x(u)` unchanged because `∫ ψ_k^y = 0`. -/
private theorem integral_kernel_dyadicWaveletAt_sub_center
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K C_K δ)
    {j k : ℤ} (hjk : j ≤ k) {x y : V} (hfar : 4 * (2 : ℝ) ^ (-j) ≤ dist x y) (u : V) :
    (∫ v, K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u) =
      ∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u := by
  set r : ℝ := (2 : ℝ) ^ (-j)
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hsr : s ≤ r := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hjk)
  by_cases hu : u ∈ tsupport (dyadicWaveletAt j x)
  · have hint1 : Integrable (fun v ↦ K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u) := by
      have hku : ContinuousOn (fun v ↦ K u v) (closedBall y s) :=
        hK.continuousOn_uncurry.comp (continuous_const.prodMk continuous_id).continuousOn
          fun v hv hEq ↦ by
            dsimp only [id_eq] at hEq
            have h1 : dist u y ≤ s := hEq ▸ hv
            have h2 : dist u x ≤ r := tsupport_dyadicWaveletAt_subset_closedBall j x hu
            linarith [dist_triangle_left x y u]
      have hint_ind : Integrable ((closedBall y s).indicator
          (fun v ↦ K u v * dyadicWaveletAt k y v * dyadicWaveletAt j x u)) volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).2
          (((hku.mul (dyadicWaveletAt k y).continuous.continuousOn).mul
            continuousOn_const).integrableOn_compact (isCompact_closedBall y s))
      refine hint_ind.congr (ae_of_all _ fun v ↦ ?_)
      by_cases hv : v ∈ closedBall y s
      · exact Set.indicator_of_mem hv _
      · rw [Set.indicator_of_notMem hv]
        have hnot : v ∉ tsupport (dyadicWaveletAt k y) := fun hmem ↦
          hv (tsupport_dyadicWaveletAt_subset_closedBall k y hmem)
        simp [(notMem_tsupport_iff_eventuallyEq.1 hnot).self_of_nhds]
    have hint2 : Integrable (fun v ↦ K u y * dyadicWaveletAt k y v * dyadicWaveletAt j x u) := by
      simpa [mul_assoc] using
        (((dyadicWaveletAt k y).integrable (μ := volume)).const_mul (K u y)).mul_const
          (dyadicWaveletAt j x u)
    have hzero : ∫ v, K u y * dyadicWaveletAt k y v * dyadicWaveletAt j x u = 0 := by
      simp_rw [mul_assoc, integral_const_mul, mul_comm (dyadicWaveletAt k y _),
        integral_const_mul, integral_dyadicWaveletAt, mul_zero]
    rw [← sub_zero (∫ v, _), ← hzero, ← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; ring)
  · have h0 : dyadicWaveletAt j x u = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hu).self_of_nhds
    simp [h0]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise kernel difference bound in the far off-diagonal regime. -/
private theorem norm_kernel_sub_far_le
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hK : IsStandardKernel K C_K δ)
    {r s : ℝ} {x y u v : V} (hr : 0 < r) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y)
    (hux : dist u x ≤ r) (hvy : dist v y ≤ s) :
    ‖K u v - K u y‖ ≤ (5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
      (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) := by
  have huy : 3 / 4 * dist x y ≤ dist u y := by linarith [dist_triangle_left x y u]
  have hden : r + dist x y ≤ 5 / 3 * dist u y := by linarith
  have huy_pos : 0 < dist u y := by linarith
  have h2 : 2 * dist y v < dist u y := by rw [dist_comm y v]; linarith
  have hKv := hK.norm_sub_right_le h2
  rw [norm_sub_rev, dist_comm y v] at hKv
  have hs0 : 0 ≤ s := dist_nonneg.trans hvy
  have h1 : dist v y ^ δ ≤ s ^ δ := Real.rpow_le_rpow dist_nonneg hvy hδ.le
  have h3 : (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) ≤
      (5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) *
        dist u y ^ ((Module.finrank ℝ V : ℝ) + δ) := by
    rw [← Real.mul_rpow (by positivity) huy_pos.le]
    exact Real.rpow_le_rpow (by positivity) hden (by positivity)
  refine hKv.trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos huy_pos _) (Real.rpow_pos_of_pos (by positivity) _)]
  calc (C_K : ℝ) * dist v y ^ δ * (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ)
      ≤ (C_K : ℝ) * s ^ δ * ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) *
          dist u y ^ ((Module.finrank ℝ V : ℝ) + δ)) := by gcongr
    _ = _ := by ring

/-- Pointwise inner `v`-integral bound in the far off-diagonal regime. -/
private theorem norm_integral_kernel_sub_dyadicWaveletAt_far
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hK : IsStandardKernel K C_K δ)
    {j k : ℤ} (hjk : j ≤ k) {x y : V} (hfar : 4 * (2 : ℝ) ^ (-j) ≤ dist x y) (u : V) :
    let r : ℝ := (2 : ℝ) ^ (-j)
    let s : ℝ := (2 : ℝ) ^ (-k)
    ‖∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u‖ ≤
      ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
        (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) * (∫ z : V, ‖dyadicWavelet V z‖)) *
        ‖dyadicWaveletAt j x u‖ := by
  dsimp only
  set r : ℝ := (2 : ℝ) ^ (-j)
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hsr : s ≤ r := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hjk)
  by_cases hu : u ∈ tsupport (dyadicWaveletAt j x)
  · have hux : dist u x ≤ r := tsupport_dyadicWaveletAt_subset_closedBall j x hu
    calc ‖∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u‖
        ≤ ∫ v, ‖(K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
            (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) * ‖dyadicWaveletAt j x u‖) *
            ‖dyadicWaveletAt k y v‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((dyadicWaveletAt k y).integrable.norm.const_mul _) (ae_of_all _ fun v ↦ ?_)
          by_cases hv : v ∈ tsupport (dyadicWaveletAt k y)
          · have hKbound := norm_kernel_sub_far_le hδ hK hr hsr hfar hux
              (tsupport_dyadicWaveletAt_subset_closedBall k y hv)
            dsimp only; rw [norm_mul, norm_mul]
            calc ‖K u v - K u y‖ * ‖dyadicWaveletAt k y v‖ * ‖dyadicWaveletAt j x u‖
                ≤ ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
                    (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ)) *
                    ‖dyadicWaveletAt k y v‖ * ‖dyadicWaveletAt j x u‖ := by gcongr
              _ = _ := by ring
          · have h0 : dyadicWaveletAt k y v = 0 :=
              (notMem_tsupport_iff_eventuallyEq.1 hv).self_of_nhds
            simp [h0]
      _ = _ := by rw [integral_const_mul, integral_norm_dyadicWaveletAt]; ring
  · have h0 : dyadicWaveletAt j x u = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hu).self_of_nhds
    simp [h0]

/-- **Far off-diagonal decay** (`j ≤ k`, `4 * 2 ^ (-j) ≤ dist x y`): using only the standard
kernel representation and cancellation `∫ ψ_k^y = 0`,
`‖B (ψ_k^y) (ψ_j^x)‖ ≤ C * C_K * 2 ^ (-(k - j) * δ) * r ^ δ / (r + dist x y) ^ (n + δ)`. -/
theorem exists_norm_apply_dyadicWaveletAt_far {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0}
      {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K C_K δ → HasOffDiagKernel B K →
      ∀ (j k : ℤ), j ≤ k → ∀ (x y : V), 4 * (2 : ℝ) ^ (-j) ≤ dist x y →
        ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ ≤
          C * (C_K : ℝ) * (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ) *
            ((2 : ℝ) ^ (-j)) ^ δ /
            ((2 : ℝ) ^ (-j) + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) := by
  let I₁ : ℝ := ∫ z : V, ‖dyadicWavelet V z‖
  refine ⟨((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ)) * I₁ ^ 2, by positivity,
    fun {K C_K B} hK hBK j k hjk x y hfar ↦ ?_⟩
  set r : ℝ := (2 : ℝ) ^ (-j)
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hsr : s ≤ r := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hjk)
  have hdisj : Disjoint (tsupport (dyadicWaveletAt k y)) (tsupport (dyadicWaveletAt j x)) := by
    rw [Set.disjoint_left]
    intro u huk huj
    have h1 : dist u y ≤ s := tsupport_dyadicWaveletAt_subset_closedBall k y huk
    have h2 : dist u x ≤ r := tsupport_dyadicWaveletAt_subset_closedBall j x huj
    linarith [dist_triangle_left x y u]
  rw [hBK _ _ (hasCompactSupport_dyadicWaveletAt k y) (hasCompactSupport_dyadicWaveletAt j x) hdisj]
  simp_rw [integral_kernel_dyadicWaveletAt_sub_center hK hjk hfar]
  have hs_eq : s ^ δ = (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ) * r ^ δ := by
    simp only [s, r]
    rw [← Real.rpow_intCast 2 (-k), ← Real.rpow_intCast 2 (-j),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  calc ‖∫ u, ∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u‖
      ≤ ∫ u, ‖∫ v, (K u v - K u y) * dyadicWaveletAt k y v * dyadicWaveletAt j x u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, ((5 / 3 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ) * (C_K : ℝ) * s ^ δ /
          (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ) * I₁) * ‖dyadicWaveletAt j x u‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((dyadicWaveletAt j x).integrable.norm.const_mul _)
          (ae_of_all _ fun u ↦ norm_integral_kernel_sub_dyadicWaveletAt_far hδ hK hjk hfar u)
    _ = _ := by rw [integral_const_mul, integral_norm_dyadicWaveletAt, hs_eq]; dsimp only [I₁]; ring


/-! ### Case 2: Near-diagonal decay estimate -/

/-- Exact radial integral of `u ↦ dist u y ^ (-(n + δ))` outside `closedBall y r`. -/
private theorem integral_compl_closedBall_dist_rpow_neg {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r)
    (y : V) :
    ∫ u in (closedBall y r)ᶜ, dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ)) =
      (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1) * (r ^ (-δ) / δ) := by
  have hpres := measurePreserving_add_right (volume : Measure V) y
  have hemb := (MeasurableEquiv.addRight y : V ≃ᵐ V).measurableEmbedding
  have hpre : (fun z : V ↦ z + y) ⁻¹' (closedBall y r)ᶜ = (closedBall (0 : V) r)ᶜ := by
    ext z; simp [mem_closedBall, dist_eq_norm]
  rw [← hpres.setIntegral_preimage_emb hemb, hpre]
  have hfun : (fun z : V ↦ dist (z + y) y ^ (-((Module.finrank ℝ V : ℝ) + δ))) =
      fun z ↦ ‖z‖ ^ (-((Module.finrank ℝ V : ℝ) + δ)) := by
    ext z; simp [dist_eq_norm]
  rw [hfun, integral_norm_rpow_compl_closedBall (by linarith) hr]
  congr 1
  have h1 : (Module.finrank ℝ V : ℝ) + -((Module.finrank ℝ V : ℝ) + δ) = -δ := by ring
  rw [h1, neg_neg]

/-- Integrability of `u ↦ dist u y ^ (-(n + δ))` on `(closedBall y r)ᶜ`. -/
private theorem integrableOn_compl_closedBall_dist_rpow_neg {δ : ℝ} (hδ : 0 < δ) {r : ℝ}
    (hr : 0 < r) (y : V) :
    IntegrableOn (fun u : V ↦ dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ)))
      (closedBall y r)ᶜ volume := by
  have hint : Integrable ((ball y (2 * (r / 2)))ᶜ.indicator
      fun u : V ↦ dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ))) volume :=
    IsStandardKernel.integrable_indicator_dist_rpow_neg (half_pos hr) hδ
  rw [show 2 * (r / 2) = r by ring, integrable_indicator_iff measurableSet_ball.compl] at hint
  exact hint.mono_set (compl_subset_compl.2 ball_subset_closedBall)


/-- The sphere `sphere y r` has measure zero for `0 < r` in every finite-dimensional space
(including subsingletons). -/
private theorem ae_notMem_sphere (y : V) {r : ℝ} (hr : 0 < r) :
    (sphere y r)ᶜ ∈ ae (volume : Measure V) := by
  by_cases hnt : Nontrivial V
  · rw [mem_ae_iff, compl_compl]; exact Measure.addHaar_sphere volume y r
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : (sphere y r)ᶜ = Set.univ := by ext z; simp [Subsingleton.elim z y, hr.ne]
    rw [this]; exact Filter.univ_mem

/-- Outer-region (`u ∉ closedBall y r`) pointwise bound on the near-diagonal tail integrand. -/
private theorem norm_tail_integrand_outer_le
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ' M₀ : ℝ} (_hM₀0 : 0 ≤ M₀)
    (hM₀ : ∀ (j : ℤ) (x u : V), ‖iteratedFDeriv ℝ 0 (dyadicWaveletAt j x) u‖ ≤
      M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V + (0 : ℕ) : ℤ)))
    {j k : ℤ} {x y u v : V}
    (hK' : ‖K u v - K u y‖ ≤ (C_K : ℝ) * ((2 : ℝ) ^ (-k)) ^ δ' /
      dist u y ^ ((Module.finrank ℝ V : ℝ) + δ'))
    (huy_pos : 0 < dist u y) (hcomp : u ∈ (closedBall y ((2 : ℝ) ^ (-j)))ᶜ) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    ‖(K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
      (dyadicWaveletAt j x u - dyadicWaveletAt j x y)‖ ≤
      (closedBall y ((2 : ℝ) ^ (-j)))ᶜ.indicator (fun u ↦ (C_K : ℝ) * s ^ δ' *
        (2 * M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) *
        dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ'))) u := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  have hη := norm_one_sub_dyadicCutoffAt_le y s hs u
  have hdiff : ‖dyadicWaveletAt j x u - dyadicWaveletAt j x y‖ ≤
      2 * M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
    have h1 := hM₀ j x u; rw [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at h1
    have h2' := hM₀ j x y; rw [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at h2'
    linarith [norm_sub_le (dyadicWaveletAt j x u) (dyadicWaveletAt j x y)]
  rw [norm_mul, norm_mul]
  calc _ ≤ ((C_K : ℝ) * s ^ δ' / dist u y ^ ((Module.finrank ℝ V : ℝ) + δ')) * 1 *
          (2 * M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) := by gcongr
    _ = _ := by
        rw [Set.indicator_of_mem hcomp, mul_one, div_eq_mul_inv,
          ← Real.rpow_neg huy_pos.le]; ring

/-- Pointwise a.e. domination of the near-diagonal tail integrand by the `ball y r` and
`(closedBall y r)ᶜ` radial pieces. -/
private theorem ae_norm_tail_integrand_le
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ' L M₀ : ℝ} (hδ'0 : 0 < δ') (hK : IsStandardKernel K C_K δ')
    (hL : ∀ (j : ℤ) (x u y : V), ‖dyadicWaveletAt j x u - dyadicWaveletAt j x y‖ ≤
      L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * dist u y)
    (hM₀ : ∀ (j : ℤ) (x u : V), ‖iteratedFDeriv ℝ 0 (dyadicWaveletAt j x) u‖ ≤
      M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V + (0 : ℕ) : ℤ)))
    (hL0 : 0 ≤ L) (hM₀0 : 0 ≤ M₀)
    {j k : ℤ} {x y v : V} (hvy : dist v y ≤ (2 : ℝ) ^ (-k)) :
    let r : ℝ := (2 : ℝ) ^ (-j)
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    ∀ᵐ u ∂(volume : Measure V),
      ‖(K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
        (dyadicWaveletAt j x u - dyadicWaveletAt j x y)‖ ≤
        (ball y r).indicator (fun u ↦ (C_K : ℝ) * s ^ δ' *
            (L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ))) *
            ‖y - u‖ ^ (1 - (Module.finrank ℝ V : ℝ) - δ')) u +
          (closedBall y r)ᶜ.indicator (fun u ↦ (C_K : ℝ) * s ^ δ' *
            (2 * M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) *
            dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ'))) u := by
  dsimp only
  set r : ℝ := (2 : ℝ) ^ (-j)
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hs : 0 < s := zpow_pos (by norm_num) _
  set η := dyadicCutoffAt y s hs
  filter_upwards [ae_notMem_sphere y hr] with u hu
  by_cases hu4 : u ∈ ball y (4 * s)
  · rw [dyadicCutoffAt_eq_one_of_mem_ball hs hu4, sub_self, mul_zero, zero_mul, norm_zero]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
  · have huy_ge : 4 * s ≤ dist u y := not_lt.1 (by simpa [mem_ball] using hu4)
    have hKv := hK.norm_sub_right_le (by rw [dist_comm y v]; linarith : 2 * dist y v < dist u y)
    rw [norm_sub_rev, dist_comm y v] at hKv
    have hK' : ‖K u v - K u y‖ ≤ (C_K : ℝ) * s ^ δ' / dist u y ^ ((Module.finrank ℝ V : ℝ) + δ') :=
      hKv.trans (by have := Real.rpow_le_rpow dist_nonneg hvy hδ'0.le; gcongr)
    have hη := norm_one_sub_dyadicCutoffAt_le y s hs u
    have huy_pos : 0 < dist u y := by linarith
    by_cases hur : u ∈ ball y r
    · have hdiff := hL j x u y; rw [norm_mul, norm_mul]
      refine (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ by positivity) u)).trans' ?_
      calc _ ≤ ((C_K : ℝ) * s ^ δ' / dist u y ^ ((Module.finrank ℝ V : ℝ) + δ')) * 1 *
              (L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * dist u y) := by gcongr
        _ = _ := by
            rw [Set.indicator_of_mem hur, ← dist_eq_norm, dist_comm y u, mul_one, div_eq_mul_inv,
              ← Real.rpow_neg huy_pos.le,
              ← show dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ')) * dist u y =
                dist u y ^ (1 - (Module.finrank ℝ V : ℝ) - δ') by
                rw [← Real.rpow_add_one huy_pos.ne']; congr 1; ring]
            ring
    · have hcomp : u ∈ (closedBall y r)ᶜ := fun hcb ↦
        hu (mem_sphere.2 (le_antisymm hcb (not_lt.1 (by simpa [mem_ball] using hur))))
      exact le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
        (norm_tail_integrand_outer_le hM₀0 hM₀ hK' huy_pos hcomp)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
/-- Scale identity `(2 ^ (-k)) ^ δ' * (2 ^ (-j)) ^ (-δ') = 2 ^ (-(k - j) * δ')`. -/
private theorem two_zpow_rpow_mul_neg (j k : ℤ) (δ' : ℝ) :
    ((2 : ℝ) ^ (-k)) ^ δ' * ((2 : ℝ) ^ (-j)) ^ (-δ') = (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') := by
  rw [← Real.rpow_intCast 2 (-k), ← Real.rpow_intCast 2 (-j),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; push_cast; ring

/-- Inner `u`-integral bound for the near-diagonal tail when `dist v y ≤ 2 ^ (-k)`. -/
private theorem norm_tail_inner_integral_le
    {K : V → V → ℂ} {C_K : ℝ≥0} {δ' L M₀ : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hK : IsStandardKernel K C_K δ')
    (hL : ∀ (j : ℤ) (x u y : V), ‖dyadicWaveletAt j x u - dyadicWaveletAt j x y‖ ≤
      L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * dist u y)
    (hM₀ : ∀ (j : ℤ) (x u : V), ‖iteratedFDeriv ℝ 0 (dyadicWaveletAt j x) u‖ ≤
      M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V + (0 : ℕ) : ℤ)))
    (hL0 : 0 ≤ L) (hM₀0 : 0 ≤ M₀)
    {j k : ℤ} {x y v : V} (hvy : dist v y ≤ (2 : ℝ) ^ (-k)) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    ‖∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
        (dyadicWaveletAt j x u - dyadicWaveletAt j x y)‖ ≤
      ((Module.finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) *
        (L / (1 - δ') + 2 * M₀ / δ') * (C_K : ℝ) *
        (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
  dsimp only
  set r : ℝ := (2 : ℝ) ^ (-j); set s : ℝ := (2 : ℝ) ^ (-k)
  have hr : 0 < r := zpow_pos (by norm_num) _; have hs : 0 < s := zpow_pos (by norm_num) _
  set cVol : ℝ := (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)
  have hsr_pow : s ^ δ' * r ^ (-δ') = (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') :=
    two_zpow_rpow_mul_neg j k δ'
  -- Factor `r⁻¹` out of `2 ^ (j * (n + 1))` to combine with `r ^ (1 - δ')`.
  have hrinv : (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * r ^ (1 - δ') =
      (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * r ^ (-δ') := by
    rw [show (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) =
        (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * r⁻¹ by
        simp only [r, ← zpow_neg, neg_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring,
      mul_assoc, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, inv_mul_cancel_left₀ hr.ne']
  let f₁ : V → ℝ := (ball y r).indicator fun u ↦ (C_K : ℝ) * s ^ δ' *
    (L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ))) *
    ‖y - u‖ ^ (1 - (Module.finrank ℝ V : ℝ) - δ')
  let f₂ : V → ℝ := (closedBall y r)ᶜ.indicator fun u ↦ (C_K : ℝ) * s ^ δ' *
    (2 * M₀ * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) *
    dist u y ^ (-((Module.finrank ℝ V : ℝ) + δ'))
  have hf₁ : Integrable f₁ volume :=
    (integrable_indicator_iff measurableSet_ball).2
      ((integrableOn_norm_sub_rpow_ball (by linarith) y).const_mul _)
  have hf₂ : Integrable f₂ volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).2
      ((integrableOn_compl_closedBall_dist_rpow_neg hδ'0 hr y).const_mul _)
  have hint1 : ∫ u, f₁ u = cVol * (L / (1 - δ')) * (C_K : ℝ) *
      (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
    rw [integral_indicator measurableSet_ball, integral_const_mul,
      integral_norm_sub_rpow_ball (by linarith) hr.le y,
      show (Module.finrank ℝ V : ℝ) + (1 - (Module.finrank ℝ V : ℝ) - δ') = 1 - δ' by ring,
      ← hsr_pow]; linear_combination cVol * (L / (1 - δ')) * (C_K : ℝ) * s ^ δ' * hrinv
  have hint2 : ∫ u, f₂ u = cVol * (2 * M₀ / δ') * (C_K : ℝ) *
      (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
    rw [integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul,
      integral_compl_closedBall_dist_rpow_neg hδ'0 hr y, ← hsr_pow]; ring
  calc ‖∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
        (dyadicWaveletAt j x u - dyadicWaveletAt j x y)‖
      ≤ ∫ u, ‖(K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
          (dyadicWaveletAt j x u - dyadicWaveletAt j x y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, (f₁ u + f₂ u) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hf₁.add hf₂) (ae_norm_tail_integrand_le hδ'0 hK hL hM₀ hL0 hM₀0 hvy)
    _ = (∫ u, f₁ u) + ∫ u, f₂ u := integral_add hf₁ hf₂
    _ = _ := by rw [hint1, hint2]; ring

/-- Bound on the combined tail integral (Term A + Term C) for `j ≤ k`, `0 < δ' < 1`. -/
private theorem exists_norm_tail_integral_dyadicWaveletAt_le {δ' : ℝ} (hδ'0 : 0 < δ')
    (hδ'1 : δ' < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0},
      IsStandardKernel K C_K δ' →
      ∀ (j k : ℤ), j ≤ k → ∀ (x y : V),
        let s : ℝ := (2 : ℝ) ^ (-k)
        let hs : 0 < s := zpow_pos (by norm_num) _
        let η := dyadicCutoffAt y s hs
        ‖∫ v, (∫ u, (K u v - K u y) * (1 - η u) *
            (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v‖ ≤
          C * (C_K : ℝ) * (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
            (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sub_dyadicWaveletAt_le (V := V)
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_norm_iteratedFDeriv_dyadicWaveletAt_le (V := V) 0
  let I₁ : ℝ := ∫ z : V, ‖dyadicWavelet V z‖
  let cVol : ℝ := (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)
  let C : ℝ := I₁ * cVol * (L / (1 - δ') + 2 * M₀ / δ')
  have : 0 < 1 - δ' := sub_pos.2 hδ'1
  refine ⟨C, by positivity, fun {K C_K} hK j k _ x y ↦ ?_⟩
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  have hinner : ∀ v, ‖(∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
        (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v‖ ≤
      (cVol * (L / (1 - δ') + 2 * M₀ / δ') * (C_K : ℝ) *
        (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
        (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) * ‖dyadicWaveletAt k y v‖ := fun v ↦ by
    by_cases hv : v ∈ tsupport (dyadicWaveletAt k y)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_tail_inner_integral_le hδ'0 hδ'1 hK hL hM₀ hL0 hM₀0
          (tsupport_dyadicWaveletAt_subset_closedBall k y hv)) (norm_nonneg _)
    · simp [(notMem_tsupport_iff_eventuallyEq.1 hv).self_of_nhds]
  calc ‖∫ v, (∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
          (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v‖
      ≤ ∫ v, ‖(∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) *
          (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v, (cVol * (L / (1 - δ') + 2 * M₀ / δ') * (C_K : ℝ) *
          (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
          (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) * ‖dyadicWaveletAt k y v‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((dyadicWaveletAt k y).integrable.norm.const_mul _) (ae_of_all _ hinner)
    _ = _ := by rw [integral_const_mul, integral_norm_dyadicWaveletAt]; simp only [C]; ring

/-- Off-diagonal kernel representation for the remainder `rem = (1 - η) * ψ_j^x`, rewritten
with `K u v - K u y` using `∫ ψ_k^y = 0` and Fubini. -/
private theorem apply_dyadicWaveletAt_rem_eq_integral {K : V → V → ℂ} {C_K : ℝ≥0} {δ' : ℝ}
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    (hK : IsStandardKernel K C_K δ') (hBK : HasOffDiagKernel B K)
    {j k : ℤ} {x y : V} {rem : 𝓢(V, ℂ)}
    (hrem_apply : ∀ u,
      rem u = (1 - dyadicCutoffAt y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) u) *
      dyadicWaveletAt j x u)
    (hrem_c : HasCompactSupport (⇑rem))
    (hrem_disj : Disjoint (tsupport (⇑(dyadicWaveletAt k y))) (tsupport (⇑rem)))
    (hint_KC : Integrable (fun p : V × V ↦
      (K p.2 p.1 - K p.2 y) *
        ((1 - dyadicCutoffAt y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) p.2) *
          dyadicWaveletAt j x p.2) * dyadicWaveletAt k y p.1) (volume.prod volume)) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    B (dyadicWaveletAt k y) rem =
      ∫ v, (∫ u, (K u v - K u y) * (1 - dyadicCutoffAt y s hs u) * dyadicWaveletAt j x u) *
        dyadicWaveletAt k y v := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set η := dyadicCutoffAt y s hs; set ψk := dyadicWaveletAt k y; set ψj := dyadicWaveletAt j x
  rw [hBK _ _ (hasCompactSupport_dyadicWaveletAt k y) hrem_c hrem_disj]
  simp_rw [hrem_apply]
  have hswap : ∫ v, (∫ u, (K u v - K u y) * (1 - η u) * ψj u) * ψk v =
      ∫ u, ∫ v, (K u v - K u y) * ((1 - η u) * ψj u) * ψk v := by
    rw [← integral_integral_swap hint_KC]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ ball y (4 * s)
  · simp [η, dyadicCutoffAt_eq_one_of_mem_ball hs hu]
  · have hint_Kuv : Integrable (fun v ↦ K u v * ψk v * ((1 - η u) * ψj u)) := by
      have hku : ContinuousOn (fun v ↦ K u v) (closedBall y s) :=
        hK.continuousOn_uncurry.comp (continuous_const.prodMk continuous_id).continuousOn
          fun v hv hEq ↦ by
            dsimp only [id_eq] at hEq
            have h1 : dist u y ≤ s := hEq ▸ hv
            have h2 : 4 * s ≤ dist u y := not_lt.1 (by simpa [mem_ball] using hu)
            linarith
      have hint_ind : Integrable ((closedBall y s).indicator
          (fun v ↦ K u v * ψk v * ((1 - η u) * ψj u))) volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).2
          (((hku.mul ψk.continuous.continuousOn).mul
            continuousOn_const).integrableOn_compact (isCompact_closedBall y s))
      refine hint_ind.congr (ae_of_all _ fun v ↦ ?_)
      by_cases hv : v ∈ closedBall y s
      · exact Set.indicator_of_mem hv _
      · rw [Set.indicator_of_notMem hv]
        have hnot : v ∉ tsupport (⇑ψk) := fun hmem ↦
          hv (tsupport_dyadicWaveletAt_subset_closedBall k y hmem)
        simp [(notMem_tsupport_iff_eventuallyEq.1 hnot).self_of_nhds]
    have hint_Kuy : Integrable (fun v ↦ K u y * ψk v * ((1 - η u) * ψj u)) := by
      simpa [mul_assoc] using (ψk.integrable.const_mul (K u y)).mul_const ((1 - η u) * ψj u)
    rw [show (∫ v, K u v * ψk v * ((1 - η u) * ψj u)) =
        (∫ v, K u v * ψk v * ((1 - η u) * ψj u)) - ∫ v, K u y * ψk v * ((1 - η u) * ψj u) by
        simp_rw [mul_assoc, integral_const_mul, mul_comm (ψk _), integral_const_mul]
        rw [show (∫ a, ψk a) = 0 from integral_dyadicWaveletAt k y, mul_zero, mul_zero, sub_zero],
      ← integral_sub hint_Kuv hint_Kuy]
    refine integral_congr_ae (ae_of_all _ fun v ↦ by ring)

/-- Combine Term C and Term A integrals into the single subtracted tail integral. -/
private theorem apply_dyadicWaveletAt_tail_combine {K : V → V → ℂ} {C_K : ℝ≥0} {δ' : ℝ}
    (hK : IsStandardKernel K C_K δ') {j k : ℤ} {x y : V}
    {M : ℝ} (hM : ∀ u, ‖dyadicWaveletAt j x u‖ ≤ M)
    (hint_KC : Integrable (fun p : V × V ↦
      (K p.2 p.1 - K p.2 y) *
        ((1 - dyadicCutoffAt y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) p.2) *
          dyadicWaveletAt j x p.2) * dyadicWaveletAt k y p.1) (volume.prod volume))
    (hint_KA : Integrable (fun p : V × V ↦
      (K p.2 p.1 - K p.2 y) *
        (1 - dyadicCutoffAt y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) p.2) *
        dyadicWaveletAt k y p.1) (volume.prod volume)) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    let η := dyadicCutoffAt y s hs
    (∫ v, (∫ u, (K u v - K u y) * (1 - η u) * dyadicWaveletAt j x u) * dyadicWaveletAt k y v) -
      (∫ v, (∫ u, (K u v - K u y) * (1 - η u) * dyadicWaveletAt j x y) * dyadicWaveletAt k y v) =
      ∫ v, (∫ u, (K u v - K u y) * (1 - η u) *
        (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set η := dyadicCutoffAt y s hs; set ψk := dyadicWaveletAt k y; set ψj := dyadicWaveletAt j x
  have hψk_sub : tsupport (⇑ψk) ⊆ ball y (2 * s) :=
    (tsupport_dyadicWaveletAt_subset_closedBall k y).trans
      (closedBall_subset_ball (by linarith : s < 2 * s))
  have hη_eq1 : ∀ u ∈ ball y (2 * (2 * s)), η u = 1 := fun u hu ↦
    dyadicCutoffAt_eq_one_of_mem_ball hs (by rwa [show 2 * (2 * s) = 4 * s by ring] at hu)
  have h1 : Integrable (fun v ↦ (∫ u, (K u v - K u y) * (1 - η u) * ψj u) * ψk v) := by
    refine hint_KC.integral_prod_left.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  have h2 : Integrable (fun v ↦ (∫ u, (K u v - K u y) * (1 - η u) * ψj y) * ψk v) := by
    refine (hint_KA.integral_prod_left.const_mul (ψj y)).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  by_cases hv : v ∈ tsupport (⇑ψk)
  · have hsub1 : Integrable (fun u ↦ (K u v - K u y) * (1 - η u) * ψj u) := by
      simpa [mul_assoc] using hK.swap.integrable_sub_mul_of_eqOn_zero (hψk_sub hv)
        (((continuous_const.sub η.continuous).mul ψj.continuous).aestronglyMeasurable)
        (M := M) (fun u ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [norm_mul]; exact (mul_le_mul (norm_one_sub_dyadicCutoffAt_le y s hs u)
            (hM u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (fun u hu ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [hη_eq1 u hu, sub_self, zero_mul])
    have hsub2 : Integrable (fun u ↦ (K u v - K u y) * (1 - η u) * ψj y) :=
      (hK.swap.integrable_sub_mul_of_eqOn_zero (hψk_sub hv)
        (continuous_const.sub η.continuous).aestronglyMeasurable (M := 1)
        (norm_one_sub_dyadicCutoffAt_le y s hs)
        (fun u hu ↦ by dsimp only [Pi.sub_apply]; rw [hη_eq1 u hu, sub_self])).mul_const (ψj y)
    rw [← sub_mul, ← integral_sub hsub1 hsub2]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  · simp [(notMem_tsupport_iff_eventuallyEq.1 hv).self_of_nhds]

/-- Term A identity from `T^*(1) = 0` applied to `η = dyadicCutoffAt y (2 ^ (-k))` and
`ψ_k^y`. -/
private theorem apply_dyadicWaveletAt_cutoff_eq_neg_integral {K : V → V → ℂ}
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    (hT1s : HasOneEqZero B.flip (Function.swap K)) (j k : ℤ) (x y : V) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    let η := dyadicCutoffAt y s hs
    B (dyadicWaveletAt k y) (dyadicWaveletAt j x y • η) =
      -∫ v, (∫ u, (K u v - K u y) * (1 - η u) * dyadicWaveletAt j x y) *
        dyadicWaveletAt k y v := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set η := dyadicCutoffAt y s hs; set ψk := dyadicWaveletAt k y
  have hψk_sub : tsupport (⇑ψk) ⊆ ball y (2 * s) :=
    (tsupport_dyadicWaveletAt_subset_closedBall k y).trans
      (closedBall_subset_ball (by linarith : s < 2 * s))
  have hη_eq1 : ∀ u ∈ ball y (2 * (2 * s)), η u = 1 := fun u hu ↦
    dyadicCutoffAt_eq_one_of_mem_ball hs (by rwa [show 2 * (2 * s) = 4 * s by ring] at hu)
  have hT1s_eq := (hasOneEqZero_iff.1 hT1s) y (2 * s) η ψk
    (hasCompactSupport_dyadicCutoffAt y s hs) hη_eq1
    (hasCompactSupport_dyadicWaveletAt k y) hψk_sub (integral_dyadicWaveletAt k y)
  simp only [pairingOne, LinearMap.flip_apply, Function.swap] at hT1s_eq
  rw [map_smul, eq_neg_of_add_eq_zero_left hT1s_eq, smul_eq_mul, mul_neg, ← integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [← mul_assoc, ← integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)

/-- Algebraic identity for the near-diagonal splitting: under `T^*(1) = 0` and `HasOffDiagKernel`,
`B (ψ_k^y) (ψ_j^x)` equals the localized WBP term `B (ψ_k^y) ((ψ_j^x - ψ_j^x(y)) * η)` plus the
combined tail integral. -/
private theorem apply_dyadicWaveletAt_eq_wbp_add_tail {K : V → V → ℂ} {C_K : ℝ≥0} {δ' : ℝ}
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    (hK : IsStandardKernel K C_K δ') (hBK : HasOffDiagKernel B K)
    (hT1s : HasOneEqZero B.flip (Function.swap K)) (j k : ℤ) (x y : V) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    let η := dyadicCutoffAt y s hs
    B (dyadicWaveletAt k y) (dyadicWaveletAt j x) =
      B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs) +
        ∫ v, (∫ u, (K u v - K u y) * (1 - η u) *
          (dyadicWaveletAt j x u - dyadicWaveletAt j x y)) * dyadicWaveletAt k y v := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set η := dyadicCutoffAt y s hs; set ψk := dyadicWaveletAt k y; set ψj := dyadicWaveletAt j x
  set gB := subMulDyadicCutoffAt j x y s hs
  set rem : 𝓢(V, ℂ) := ψj - ψj y • η - gB
  have hrem_apply : ∀ u, rem u = (1 - η u) * ψj u := fun u ↦ by
    simp only [rem, sub_apply, smul_apply, smul_eq_mul, gB, subMulDyadicCutoffAt_apply]; ring
  have hrem_c : HasCompactSupport (⇑rem) := by
    rw [show (⇑rem : V → ℂ) = fun u ↦ (1 - η u) * ψj u from funext hrem_apply]
    exact (hasCompactSupport_dyadicWaveletAt j x).mul_left
  -- `rem = (1 - η) * ψ_j^x` vanishes on `ball y (4 * s) ⊇ tsupport ψ_k^y`.
  have hrem_disj : Disjoint (tsupport (⇑ψk)) (tsupport (⇑rem)) :=
    Set.disjoint_left.2 fun u huk hurem ↦ (notMem_tsupport_iff_eventuallyEq.2
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds
        ((closedBall_subset_ball (by linarith : s < 4 * s))
          (tsupport_dyadicWaveletAt_subset_closedBall k y huk))) fun z hz ↦ by
        rw [hrem_apply, dyadicCutoffAt_eq_one_of_mem_ball hs hz, sub_self, zero_mul]; rfl)) hurem
  have hψk_sub : tsupport (⇑ψk) ⊆ ball y (2 * s) :=
    (tsupport_dyadicWaveletAt_subset_closedBall k y).trans
      (closedBall_subset_ball (by linarith : s < 2 * s))
  have hη_eq1 : ∀ u ∈ ball y (2 * (2 * s)), η u = 1 := fun u hu ↦
    dyadicCutoffAt_eq_one_of_mem_ball hs (by rwa [show 2 * (2 * s) = 4 * s by ring] at hu)
  have hTermA := apply_dyadicWaveletAt_cutoff_eq_neg_integral hT1s j k x y; dsimp only at hTermA
  obtain ⟨Mj, hMj⟩ := ψj.decay' 0 0
  have hMj' : ∀ u, ‖ψj u‖ ≤ max Mj 0 := fun u ↦ by
    have := hMj u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hint_KC := hK.swap.integrable_uncurry_sub_mul (x₀ := y) (r := 2 * s) (by positivity)
    (((continuous_const.sub η.continuous).mul ψj.continuous).aestronglyMeasurable)
    (M := max Mj 0) (fun u ↦ by
      dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [norm_mul]
      exact (mul_le_mul (norm_one_sub_dyadicCutoffAt_le y s hs u)
        (hMj' u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun u hu ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [hη_eq1 u hu, sub_self, zero_mul])
    hψk_sub
  have hint_KA := hK.swap.integrable_uncurry_sub_mul_one_sub (x₀ := y) (r := 2 * s)
    (by positivity) hη_eq1 hψk_sub
  have hTermC := apply_dyadicWaveletAt_rem_eq_integral hK hBK hrem_apply hrem_c hrem_disj hint_KC
  dsimp only at hTermC
  calc B ψk ψj = B ψk (ψj y • η + gB + rem) := by simp [rem]
    _ = B ψk gB + (B ψk (ψj y • η) + B ψk rem) := by simp only [map_add]; ring
    _ = _ := by
      rw [hTermA, hTermC, ← sub_eq_neg_add,
        apply_dyadicWaveletAt_tail_combine hK hMj' hint_KC hint_KA]

/-- Enlarging the normalized-bump scale of `dyadicWaveletAt k y` from `2 * 2 ^ (-k)` to
`8 * 2 ^ (-k)` costs a factor of `4 ^ N`. -/
private theorem isNormalizedBump_dyadicWaveletAt_eight_scale
    {N : ℕ} {C_ψ : ℝ} (hC_ψ0 : 0 < C_ψ)
    (hb : ∀ (k : ℤ) (y : V), IsNormalizedBump
      ((((C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) • dyadicWaveletAt k y)
      N y (2 * (2 : ℝ) ^ (-k))) (k : ℤ) (y : V) :
    IsNormalizedBump
      (((((4 : ℝ) ^ N * C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
        dyadicWaveletAt k y) N y (8 * (2 : ℝ) ^ (-k)) := by
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  have h4N : 0 < (4 : ℝ) ^ N := by positivity
  have hCkn : 0 < C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) := by positivity
  have heq : ((((4 : ℝ) ^ N * C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
      dyadicWaveletAt k y = ((((4 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) •
        (((((C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ)) •
          dyadicWaveletAt k y) := by
    rw [smul_smul]; congr 1; norm_cast; field_simp [h4N.ne', hCkn.ne']
  rw [heq]
  set φ₀ := (((C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) • dyadicWaveletAt k y
  have hsupp : tsupport (⇑(((((4 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) • φ₀)) ⊆ ball y (8 * s) :=
    (tsupport_smul_subset_right (f := fun _ : V ↦ ((((4 : ℝ) ^ N)⁻¹ : ℝ) : ℂ)) (g := ⇑φ₀)).trans
      ((hb k y).tsupport_subset.trans (ball_subset_ball (by dsimp only [s]; linarith)))
  refine ⟨by positivity, hsupp, fun m hm u ↦ ?_⟩
  have hcd : ContDiff ℝ m (⇑φ₀) := (φ₀.smooth ⊤).of_le (by exact_mod_cast le_top)
  have hcoe : (⇑(((((4 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) • φ₀) : V → ℂ) =
      ((4 : ℝ) ^ N)⁻¹ • (⇑φ₀ : V → ℂ) := by ext z; simp [Complex.real_smul]
  rw [hcoe, iteratedFDeriv_const_smul_apply hcd.contDiffAt, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h4N.le)]
  have h4m : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm
  have h8s : (8 * s) ^ (-(m : ℤ)) = ((4 : ℝ) ^ m)⁻¹ * (2 * s) ^ (-(m : ℤ)) := by
    rw [show (8 * s : ℝ) = 4 * (2 * s) by ring, zpow_neg, zpow_natCast, mul_pow, mul_inv,
      zpow_neg, zpow_natCast]
  rw [h8s]
  exact mul_le_mul (inv_anti₀ (by positivity) h4m) ((hb k y).norm_iteratedFDeriv_le m hm u)
    (norm_nonneg _) (by positivity)

/-- WBP bound on `B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y (2 ^ (-k)))` at scale
`8 * 2 ^ (-k)`. -/
private theorem norm_apply_subMulDyadicCutoffAt_le
    {N : ℕ} {C_ψ C_g C_W δ' : ℝ} (hC_ψ0 : 0 < C_ψ) (hC_g0 : 0 < C_g) (hδ'1 : δ' < 1)
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} (hW : HasWeakBoundedness B N C_W)
    (hψ_bump : ∀ (k : ℤ) (y : V), IsNormalizedBump
      ((((C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) • dyadicWaveletAt k y)
      N y (2 * (2 : ℝ) ^ (-k)))
    (hg_bump : ∀ (j k : ℤ), j ≤ k → ∀ (x y : V), IsNormalizedBump
      ((((C_g * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
        subMulDyadicCutoffAt j x y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _))
      N y (8 * (2 : ℝ) ^ (-k)))
    {j k : ℤ} (hjk : j ≤ k) (x y : V) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    ‖B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs)‖ ≤
      ((4 : ℝ) ^ N * ((8 : ℝ) ^ Module.finrank ℝ V * C_ψ * C_g)) * C_W *
        (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set α₁ : ℝ := (4 : ℝ) ^ N * C_ψ * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ))
  set α₂ : ℝ := C_g * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hB_scale := hW.2 y (8 * s) _ _
    (isNormalizedBump_dyadicWaveletAt_eight_scale hC_ψ0 hψ_bump k y) (hg_bump j k hjk x y)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hα₁.le),
    Real.norm_of_nonneg (inv_nonneg.2 hα₂.le)] at hB_scale
  have hB_unscale : ‖B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs)‖ ≤
      C_W * (8 * s) ^ Module.finrank ℝ V * α₁ * α₂ := by
    calc ‖B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs)‖
        = α₁ * α₂ * (α₂⁻¹ * (α₁⁻¹ *
            ‖B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs)‖)) := by
          field_simp [hα₁.ne', hα₂.ne']
      _ ≤ α₁ * α₂ * (C_W * (8 * s) ^ Module.finrank ℝ V) :=
          mul_le_mul_of_nonneg_left hB_scale (mul_nonneg hα₁.le hα₂.le)
      _ = _ := by ring
  have hs_cancel : s ^ Module.finrank ℝ V * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) = 1 := by
    simp only [s, ← zpow_natCast ((2 : ℝ) ^ (-k)), ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show -k * (Module.finrank ℝ V : ℤ) + k * (Module.finrank ℝ V : ℤ) = 0 by ring, zpow_zero]
  have h2jk : (2 : ℝ) ^ (j - k) ≤ (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') := by
    rw [← Real.rpow_intCast 2 (j - k)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hkj : (0 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hjk
    rw [show ((j - k : ℤ) : ℝ) = -((k - j : ℤ) : ℝ) by push_cast; ring]; nlinarith
  calc ‖B (dyadicWaveletAt k y) (subMulDyadicCutoffAt j x y s hs)‖
      ≤ C_W * (8 * s) ^ Module.finrank ℝ V * α₁ * α₂ := hB_unscale
    _ = ((4 : ℝ) ^ N * ((8 : ℝ) ^ Module.finrank ℝ V * C_ψ * C_g)) * C_W * (2 : ℝ) ^ (j - k) *
          (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
          (s ^ Module.finrank ℝ V * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ))) := by
        simp only [α₁, α₂, mul_pow]; ring
    _ = ((4 : ℝ) ^ N * ((8 : ℝ) ^ Module.finrank ℝ V * C_ψ * C_g)) * C_W * (2 : ℝ) ^ (j - k) *
          (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by rw [hs_cancel, mul_one]
    _ ≤ _ := by have := hW.1; gcongr

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Near-diagonal comparison converting `2 ^ (j * n)` to
`5 ^ (n + δ') * r ^ δ' / (r + dist x y) ^ (n + δ')`. -/
private theorem two_zpow_finrank_le_near {δ' : ℝ} (hδ'0 : 0 < δ') {j : ℤ} {x y : V}
    (hnear : dist x y < 4 * (2 : ℝ) ^ (-j)) :
    (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) ≤
      (5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') * ((2 : ℝ) ^ (-j)) ^ δ' /
        ((2 : ℝ) ^ (-j) + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ') := by
  set r : ℝ := (2 : ℝ) ^ (-j); have hr : 0 < r := zpow_pos (by norm_num) _
  have h5r : (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ') ≤
      (5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') * r ^ ((Module.finrank ℝ V : ℝ) + δ') := by
    rw [← Real.mul_rpow (by positivity) hr.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hrn : (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * r ^ ((Module.finrank ℝ V : ℝ) + δ') =
      r ^ δ' := by
    have h1 : (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * r ^ (Module.finrank ℝ V : ℝ) = 1 := by
      simp only [r, Real.rpow_natCast, ← zpow_natCast ((2 : ℝ) ^ (-j)), ← zpow_mul,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show j * (Module.finrank ℝ V : ℤ) + -j * (Module.finrank ℝ V : ℤ) = 0 by ring, zpow_zero]
    rw [Real.rpow_add hr, ← mul_assoc, h1, one_mul]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  calc (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
        (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ')
      ≤ (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
        ((5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') * r ^ ((Module.finrank ℝ V : ℝ) + δ')) := by
          gcongr
    _ = (5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') *
        ((2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * r ^ ((Module.finrank ℝ V : ℝ) + δ')) := by ring
    _ = _ := by rw [hrn]

/-- **Near-diagonal decay** (`j ≤ k`, `dist x y < 4 * 2 ^ (-j)`): combining `T^*(1) = 0`,
the weak boundedness property at scale `8 * 2 ^ (-k)`, and the radial tail integrals,
`‖B (ψ_k^y) (ψ_j^x)‖ ≤ C * (C_K + C_W) * 2 ^ (-(k - j) * δ') * r ^ δ' / (r + dist x y) ^ (n + δ')`
for `δ' = min δ (1 / 2)`. -/
theorem exists_norm_apply_dyadicWaveletAt_near {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K C_K δ → HasOffDiagKernel B K →
      HasWeakBoundedness B N C_W → HasOneEqZero B.flip (Function.swap K) →
      ∀ (j k : ℤ), j ≤ k → ∀ (x y : V), dist x y < 4 * (2 : ℝ) ^ (-j) →
        let δ' : ℝ := min δ (1 / 2)
        ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ ≤
          C * ((C_K : ℝ) + C_W) * (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
            ((2 : ℝ) ^ (-j)) ^ δ' /
            ((2 : ℝ) ^ (-j) + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ') := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C_tail, _, htail⟩ :=
    exists_norm_tail_integral_dyadicWaveletAt_le (V := V) hδ'0 hδ'1
  obtain ⟨C_ψ, hC_ψ0, hψ_bump⟩ := exists_isNormalizedBump_dyadicWaveletAt (V := V) N
  obtain ⟨C_g, hC_g0, hg_bump⟩ := exists_isNormalizedBump_subMulDyadicCutoffAt (V := V) N
  let C_wbp : ℝ := (8 : ℝ) ^ Module.finrank ℝ V * C_ψ * C_g
  let C : ℝ := (5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') * max C_tail ((4 : ℝ) ^ N * C_wbp)
  refine ⟨C, by positivity, fun {K C_K C_W B} hK hBK hW hT1s j k hjk x y hnear ↦ ?_⟩
  dsimp only
  have hK' : IsStandardKernel K C_K δ' := hK.mono_exponent hδ'0 (min_le_left _ _)
  have hwbp_b := norm_apply_subMulDyadicCutoffAt_le hC_ψ0 hC_g0 hδ'1 hW hψ_bump hg_bump hjk x y
  have htail_b := htail hK' j k hjk x y
  have hsplit := apply_dyadicWaveletAt_eq_wbp_add_tail hK' hBK hT1s j k x y
  dsimp only at hwbp_b htail_b hsplit
  have hsum_le : ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ ≤
      max C_tail ((4 : ℝ) ^ N * C_wbp) * ((C_K : ℝ) + C_W) *
        (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
    rw [hsplit]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add hwbp_b htail_b
      _ ≤ max C_tail ((4 : ℝ) ^ N * C_wbp) * C_W * (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
            (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) +
          max C_tail ((4 : ℝ) ^ N * C_wbp) * (C_K : ℝ) * (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
            (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
          have := hW.1; gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = _ := by ring
  calc ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖
      ≤ max C_tail ((4 : ℝ) ^ N * C_wbp) * ((C_K : ℝ) + C_W) *
          (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := hsum_le
    _ ≤ max C_tail ((4 : ℝ) ^ N * C_wbp) * ((C_K : ℝ) + C_W) *
          (2 : ℝ) ^ (-((k - j : ℤ) : ℝ) * δ') *
          ((5 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + δ') * ((2 : ℝ) ^ (-j)) ^ δ' /
            ((2 : ℝ) ^ (-j) + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ')) := by
        have := hW.1; gcongr; exact two_zpow_finrank_le_near hδ'0 hnear
    _ = _ := by simp only [C]; ring

/-! ### Full symmetric David–Journé almost-orthogonality estimate -/

/-- **David–Journé almost-orthogonality theorem**: for any bilinear form `B` with a standard
kernel `K` (exponent `δ > 0`, constant `C_K`), weak boundedness property of order `N` and
constant `C_W`, and reduced cancellation `T(1) = 0` and `T^*(1) = 0`, the wavelet matrix
entries satisfy

`‖B (ψ_k^y) (ψ_j^x)‖ ≤ C * (C_K + C_W) * 2 ^ (-|k - j| * δ') * r ^ δ' / (r + dist x y) ^ (n + δ')`

for all scales `j, k : ℤ` and all `x, y : V`, where `δ' = min δ (1 / 2)` and
`r = 2 ^ (-min j k)`. -/
theorem exists_norm_apply_dyadicWaveletAt_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K C_K δ → HasOffDiagKernel B K →
      HasWeakBoundedness B N C_W → HasOneEqZero B K → HasOneEqZero B.flip (Function.swap K) →
      ∀ (j k : ℤ) (x y : V),
        let δ' : ℝ := min δ (1 / 2)
        let r : ℝ := (2 : ℝ) ^ (-min j k)
        ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ ≤
          C * ((C_K : ℝ) + C_W) * (2 : ℝ) ^ (-((|k - j| : ℤ) : ℝ) * δ') * r ^ δ' /
            (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ') := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C_far, hC_far0, hfar⟩ := exists_norm_apply_dyadicWaveletAt_far (V := V) hδ'0
  obtain ⟨C_near, _, hnear⟩ := exists_norm_apply_dyadicWaveletAt_near (V := V) hδ N
  refine ⟨max C_far C_near, le_max_of_le_left hC_far0,
    fun {K C_K C_W B} hK hBK hW hT1 hT1s j k x y ↦ ?_⟩
  dsimp only
  have hle_side : ∀ {K' : V → V → ℂ} {B' : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K' C_K δ → HasOffDiagKernel B' K' →
      HasWeakBoundedness B' N C_W → HasOneEqZero B'.flip (Function.swap K') →
      ∀ (j' k' : ℤ), j' ≤ k' → ∀ (x' y' : V),
        ‖B' (dyadicWaveletAt k' y') (dyadicWaveletAt j' x')‖ ≤
          max C_far C_near * ((C_K : ℝ) + C_W) * (2 : ℝ) ^ (-((k' - j' : ℤ) : ℝ) * δ') *
            ((2 : ℝ) ^ (-j')) ^ δ' /
            ((2 : ℝ) ^ (-j') + dist x' y') ^ ((Module.finrank ℝ V : ℝ) + δ') := by
    intro K' B' hK' hBK' hW' hT1s' j' k' hjk' x' y'
    by_cases hd : 4 * (2 : ℝ) ^ (-j') ≤ dist x' y'
    · have hf := hfar (hK'.mono_exponent hδ'0 (min_le_left _ _)) hBK' j' k' hjk' x' y' hd
      refine hf.trans ?_
      have hCW : 0 ≤ C_W := hW'.1
      gcongr
      · exact le_max_left _ _
      · linarith
    · have hn := hnear hK' hBK' hW' hT1s' j' k' hjk' x' y' (not_le.1 hd)
      dsimp only at hn
      refine hn.trans ?_
      gcongr
      · exact add_nonneg C_K.coe_nonneg hW'.1
      · exact le_max_right _ _
  rcases le_total j k with hjk | hkj
  · rw [min_eq_left hjk, abs_of_nonneg (sub_nonneg.2 hjk)]
    exact hle_side hK hBK hW hT1s j k hjk x y
  · rw [min_eq_right hkj, abs_of_nonpos (sub_nonpos.2 hkj), neg_sub, dist_comm x y]
    have hflip := hle_side hK.swap (hBK.flip hK) hW.flip hT1
      k j hkj y x
    simpa only [LinearMap.flip_apply] using hflip

end TauCeti

