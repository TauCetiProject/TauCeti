/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.AlmostOrthogonality
public import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Schur test for the David–Journé wavelet matrix

This file applies the continuous and discrete Schur tests (`TauCeti.lintegral_lintegral_mul_mul_le`
and `TauCeti.tsum_tsum_mul_mul_le` from `TauCeti.MeasureTheory.Integral.SchurTest`) to the
David–Journé almost-orthogonality kernel estimate
(`TauCeti.exists_norm_apply_dyadicWaveletAt_le`):

1. The spatial decay kernel `κ(x, y) = r ^ δ' / (r + dist x y) ^ (n + δ')` has uniformly bounded
   row and column integrals `≤ |B(0, 1)| * (1 + n / δ')` independent of `r > 0` and `x, y ∈ V`.
2. Consequently, for any scale pair `(j, k)` and nonnegative measurable functions `f, g : V → ℝ≥0∞`,
   `∫⁻ x, ∫⁻ y, g x * (‖B (ψ_k^y) (ψ_j^x)‖ₑ * f y) ≤`
   `C * (C_K + C_W) * 2 ^ (-|k - j| * δ') * ‖g‖₂ * ‖f‖₂`.
3. Summing over all scales `j, k : ℤ` via the discrete Schur test gives the full bilinear `L²`
   frame bound:
   `∑' j, ∑' k, ∫⁻ x, ∫⁻ y, g j x * (‖B (ψ_k^y) (ψ_j^x)‖ₑ * f k y) ≤`
   `C' * (C_K + C_W) * (∑' j, ‖g j‖₂²) ^ (1/2) * (∑' k, ‖f k‖₂²) ^ (1/2)`.

## Main declarations

* `TauCeti.lintegral_scaleKernel_le`: uniform row/column integral bound for
  `r ^ δ' / (r + dist x y) ^ (n + δ')`.
* `TauCeti.exists_lintegral_norm_apply_dyadicWaveletAt_le`: single-scale `L²` Schur bound for the
  David–Journé wavelet matrix at scales `(j, k)`.
* `TauCeti.exists_tsum_lintegral_norm_apply_dyadicWaveletAt_le`: full multi-scale `L²` Schur
  bound summed over `j, k : ℤ`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
-/

public section

noncomputable section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Pointwise a.e. domination of the scale-`r` kernel by its `ball x r` and
`(closedBall x r)ᶜ` pieces. -/
private theorem ae_scaleKernel_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (x : V) :
    let n : ℝ := (Module.finrank ℝ V : ℝ)
    ∀ᵐ y ∂(volume : Measure V),
      r ^ δ / (r + dist x y) ^ (n + δ) ≤
        (ball x r).indicator (fun _ ↦ r ^ (-n)) y +
          (closedBall x r)ᶜ.indicator (fun y ↦ r ^ δ * dist y x ^ (-(n + δ))) y := by
  dsimp only
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hnull : (sphere x r)ᶜ ∈ ae (volume : Measure V) := by
    by_cases hnt : Nontrivial V
    · rw [mem_ae_iff, compl_compl]; exact Measure.addHaar_sphere volume x r
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : (sphere x r)ᶜ = Set.univ := by ext z; simp [Subsingleton.elim z x, hr.ne]
      rw [this]; exact Filter.univ_mem
  filter_upwards [hnull] with y hy
  by_cases hball : y ∈ ball x r
  · have hpow : r ^ (n + δ) ≤ (r + dist x y) ^ (n + δ) :=
      Real.rpow_le_rpow hr.le (le_add_of_nonneg_right dist_nonneg) (by positivity)
    have h1 : r ^ δ / (r + dist x y) ^ (n + δ) ≤ r ^ (-n) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr _) hpow).trans_eq <| by
        rw [Real.rpow_add hr, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hr.le, mul_comm (r ^ (-n)),
          ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul]
    rw [Set.indicator_of_mem hball]
    exact le_add_of_le_of_nonneg h1 (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
  · have hcomp : y ∈ (closedBall x r)ᶜ := fun hcb ↦
      hy (mem_sphere.2 (le_antisymm hcb (not_lt.1 (by simpa [mem_ball] using hball))))
    have hdy_pos : 0 < dist y x := by
      have : r ≤ dist y x := not_lt.1 (by simpa [mem_ball] using hball); linarith
    have hpow : dist y x ^ (n + δ) ≤ (r + dist x y) ^ (n + δ) :=
      Real.rpow_le_rpow hdy_pos.le (by rw [dist_comm x y]; linarith) (by positivity)
    have h2 : r ^ δ / (r + dist x y) ^ (n + δ) ≤ r ^ δ * dist y x ^ (-(n + δ)) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hdy_pos _) hpow).trans_eq <|
        by rw [Real.rpow_neg hdy_pos.le, div_eq_mul_inv]
    rw [Set.indicator_of_mem hcomp]
    exact le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ ↦ by positivity) y) h2

/-- Uniform row/column `lintegral` bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + dist x y) ^ (n + δ)`: its integral over `V` is at most
`|B(0, 1)| * (1 + n / δ)`, independent of `r > 0` and `x ∈ V`. -/
theorem lintegral_scaleKernel_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (x : V) :
    ∫⁻ y : V, ENNReal.ofReal (r ^ δ / (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ)) ≤
      ENNReal.ofReal ((volume : Measure V).real (ball (0 : V) 1) *
        (1 + (Module.finrank ℝ V : ℝ) / δ)) := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  let f : V → ℝ := fun y ↦ r ^ δ / (r + dist x y) ^ (n + δ)
  let g₁ : V → ℝ := (ball x r).indicator fun _ ↦ r ^ (-n)
  let g₂ : V → ℝ := (closedBall x r)ᶜ.indicator fun y ↦ r ^ δ * dist y x ^ (-(n + δ))
  have hg₁ : Integrable g₁ volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  have hg₂ : Integrable g₂ volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    have hint : Integrable ((ball x (2 * (r / 2)))ᶜ.indicator
        fun y : V ↦ dist y x ^ (-(n + δ))) volume :=
      IsStandardKernel.integrable_indicator_dist_rpow_neg (half_pos hr) hδ
    rw [show 2 * (r / 2) = r by ring, integrable_indicator_iff measurableSet_ball.compl] at hint
    exact (hint.mono_set (compl_subset_compl.2 ball_subset_closedBall)).const_mul _
  have hdom : ∀ᵐ y ∂volume, f y ≤ g₁ y + g₂ y := ae_scaleKernel_le hδ hr x
  have hI₁ : ∫ y, g₁ y = (volume : Measure V).real (ball (0 : V) 1) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real_def,
      Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← Real.rpow_natCast r (Module.finrank ℝ V),
      ← Measure.real_def]
    calc r ^ n * (volume : Measure V).real (ball (0 : V) 1) * r ^ (-n)
        = (volume : Measure V).real (ball (0 : V) 1) * (r ^ n * r ^ (-n)) := by ring
      _ = (volume : Measure V).real (ball (0 : V) 1) := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  have hI₂ : ∫ y, g₂ y = (volume : Measure V).real (ball (0 : V) 1) * (n / δ) := by
    rw [integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul]
    have hpres := measurePreserving_add_right (volume : Measure V) x
    have hemb := (MeasurableEquiv.addRight x : V ≃ᵐ V).measurableEmbedding
    have hpre : (fun z : V ↦ z + x) ⁻¹' (closedBall x r)ᶜ = (closedBall (0 : V) r)ᶜ := by
      ext z; simp [mem_closedBall, dist_eq_norm]
    rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    have hfun : (fun z : V ↦ dist (z + x) x ^ (-(n + δ))) = fun z ↦ ‖z‖ ^ (-(n + δ)) := by
      ext z; simp [dist_eq_norm]
    rw [hfun, integral_norm_rpow_compl_closedBall (by linarith) hr]
    have h1 : n + -(n + δ) = -δ := by ring
    rw [h1, neg_neg]
    calc r ^ δ * (n * (volume : Measure V).real (ball (0 : V) 1) * (r ^ (-δ) / δ))
        = (volume : Measure V).real (ball (0 : V) 1) * (n / δ) * (r ^ δ * r ^ (-δ)) := by ring
      _ = (volume : Measure V).real (ball (0 : V) 1) * (n / δ) := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  have hle_int : ∫⁻ y, ENNReal.ofReal (f y) ≤ ∫⁻ y, ENNReal.ofReal (g₁ y + g₂ y) :=
    lintegral_mono_ae (hdom.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy)
  refine hle_int.trans ?_
  have hadd : Integrable (fun y ↦ g₁ y + g₂ y) volume := hg₁.add hg₂
  rw [← ofReal_integral_eq_lintegral_ofReal hadd
    (ae_of_all _ fun y ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)),
    integral_add hg₁ hg₂, hI₁, hI₂]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_add, mul_one])

/-- The scaled decay kernel `(x, y) ↦ α * r^δ' / (r + dist x y)^(n + δ')` is
`AEMeasurable` on `V × V`. -/
private theorem aemeasurable_scaleKernel {α r δ' : ℝ} (hr : 0 < r) :
    AEMeasurable
      (Function.uncurry fun x y : V ↦
        ENNReal.ofReal (α * (r ^ δ' / (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ'))))
      (volume.prod volume) := by
  have hcont : Continuous (fun p : V × V ↦
      α * (r ^ δ' / (r + dist p.1 p.2) ^ ((Module.finrank ℝ V : ℝ) + δ'))) := by
    refine continuous_const.mul (continuous_const.div ?_ fun p ↦ ?_)
    · exact (continuous_const.add continuous_dist).rpow_const fun p ↦
        Or.inl ((by linarith [dist_nonneg (x := p.1) (y := p.2)] : 0 < r + dist p.1 p.2).ne')
    · exact (Real.rpow_pos_of_pos (by linarith [dist_nonneg (x := p.1) (y := p.2)]) _).ne'
  exact (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable

/-- **Single-scale Schur bound** for the David–Journé wavelet matrix at scales `(j, k)`:
for any nonnegative measurable `f, g : V → ℝ≥0∞`,
`∫⁻ x, ∫⁻ y, g x * (‖B (ψ_k^y) (ψ_j^x)‖ₑ * f y) ≤`
`C * (C_K + C_W) * 2 ^ (-|k - j| * δ') * ‖g‖₂ * ‖f‖₂`. -/
theorem exists_lintegral_norm_apply_dyadicWaveletAt_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K C_K δ → HasOffDiagKernel B K →
      HasWeakBoundedness B N C_W → HasOneEqZero B K → HasOneEqZero B.flip (Function.swap K) →
      ∀ (j k : ℤ) {f g : V → ℝ≥0∞}, AEMeasurable f volume → AEMeasurable g volume →
        ∫⁻ x, ∫⁻ y, g x * (‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ₑ * f y) ≤
          ENNReal.ofReal (C * ((C_K : ℝ) + C_W) *
            (2 : ℝ) ^ (-((|k - j| : ℤ) : ℝ) * min δ (1 / 2))) *
            eLpNorm g 2 volume * eLpNorm f 2 volume := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C₀, hC₀0, hAO⟩ := exists_norm_apply_dyadicWaveletAt_le (V := V) hδ N
  let S : ℝ := (volume : Measure V).real (ball (0 : V) 1) * (1 + (Module.finrank ℝ V : ℝ) / δ')
  have : 0 ≤ S := by positivity
  refine ⟨C₀ * S, by positivity, fun {K C_K C_W B} hK hBK hW hT1 hT1s j k f g hf hg ↦ ?_⟩
  set r : ℝ := (2 : ℝ) ^ (-min j k)
  have hr : 0 < r := zpow_pos (by norm_num) _
  set α : ℝ := C₀ * ((C_K : ℝ) + C_W) * (2 : ℝ) ^ (-((|k - j| : ℤ) : ℝ) * δ')
  have hα0 : 0 ≤ α := mul_nonneg (mul_nonneg hC₀0 (add_nonneg C_K.coe_nonneg hW.1)) (by positivity)
  let κ : V → V → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (α * (r ^ δ' / (r + dist x y) ^ ((Module.finrank ℝ V : ℝ) + δ')))
  have hκ_meas : AEMeasurable (Function.uncurry κ) (volume.prod volume) :=
    aemeasurable_scaleKernel hr
  have hpt : ∀ x y, ‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ₑ ≤ κ x y := fun x y ↦ by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hAO hK hBK hW hT1 hT1s j k x y
    dsimp only at this
    simpa only [α, mul_div_assoc] using this
  have hrow : ∀ᵐ x ∂volume, ∫⁻ y, κ x y ≤ ENNReal.ofReal (α * S) := ae_of_all _ fun x ↦ by
    simp_rw [κ, ENNReal.ofReal_mul hα0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact lintegral_scaleKernel_le hδ'0 hr x
  have hcol : ∀ᵐ y ∂volume, ∫⁻ x, κ x y ≤ ENNReal.ofReal (α * S) := ae_of_all _ fun y ↦ by
    simp_rw [κ, dist_comm _ y, ENNReal.ofReal_mul hα0,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact lintegral_scaleKernel_le hδ'0 hr y
  calc ∫⁻ x, ∫⁻ y, g x * (‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ₑ * f y)
      ≤ ∫⁻ x, ∫⁻ y, g x * (κ x y * f y) := by
        refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
        have := hpt x y; gcongr
    _ ≤ ENNReal.ofReal (α * S) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) *
          ENNReal.ofReal (α * S) ^ (2 : ℝ≥0∞).toReal⁻¹ *
          eLpNorm g 2 volume * eLpNorm f 2 volume :=
        lintegral_lintegral_mul_mul_le hκ_meas hg hf hrow hcol
    _ = ENNReal.ofReal (C₀ * S * ((C_K : ℝ) + C_W) * (2 : ℝ) ^ (-((|k - j| : ℤ) : ℝ) * δ')) *
          eLpNorm g 2 volume * eLpNorm f 2 volume := by
        have h2 : (2 : ℝ≥0∞).toReal⁻¹ = 2⁻¹ := by norm_num
        have h2' : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
        rw [h2, h2', ← ENNReal.rpow_add_of_nonneg 2⁻¹ 2⁻¹ (by norm_num) (by norm_num),
          show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
        congr 2; simp only [α]; ring_nf

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
/-- Geometric series bound `∑' m : ℤ, 2 ^ (-|m| * δ') ≤ 2 / (1 - 2 ^ (-δ'))` in `ℝ≥0∞`. -/
private theorem tsum_two_rpow_neg_abs_le {δ' : ℝ} (hδ'0 : 0 < δ') :
    ∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-((|m| : ℤ) : ℝ) * δ')) ≤
      ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-δ'))) := by
  let q : ℝ := (2 : ℝ) ^ (-δ')
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let w : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (-((|m| : ℤ) : ℝ) * δ'))
  have hnat : ∀ n : ℕ, (2 : ℝ) ^ (-((n : ℤ) : ℝ) * δ') = q ^ n := fun n ↦ by
    simp only [q, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ')) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hsplit : ∑' m : ℤ, w m ≤ (∑' n : ℕ, ENNReal.ofReal (q ^ n)) +
      ∑' n : ℕ, ENNReal.ofReal (q ^ n) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    let M : ℕ := s.sup Int.natAbs + 1
    let s₁ : Finset ℤ := (Finset.range M).image (fun n : ℕ ↦ (n : ℤ))
    let s₂ : Finset ℤ := (Finset.range M).image (fun n : ℕ ↦ -(n : ℤ))
    have hsub : s ⊆ s₁ ∪ (s₂ \ s₁) := by
      rw [Finset.union_sdiff_self_eq_union]; intro m hm
      have hlt : m.natAbs < M := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hm)
      rcases Int.natAbs_eq m with hpos | hneg
      · exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨m.natAbs, Finset.mem_range.2 hlt, hpos.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨m.natAbs, Finset.mem_range.2 hlt, by omega⟩)
    calc ∑ m ∈ s, w m
        ≤ ∑ m ∈ s₁ ∪ (s₂ \ s₁), w m := Finset.sum_le_sum_of_subset hsub
      _ = (∑ m ∈ s₁, w m) + ∑ m ∈ s₂ \ s₁, w m := Finset.sum_union disjoint_sdiff_self_right
      _ ≤ (∑ m ∈ s₁, w m) + ∑ m ∈ s₂, w m :=
          add_le_add_right (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
      _ = (∑ n ∈ Finset.range M, ENNReal.ofReal (q ^ n)) +
            ∑ n ∈ Finset.range M, ENNReal.ofReal (q ^ n) := by
          rw [Finset.sum_image (f := w) (g := fun n : ℕ ↦ (n : ℤ))
              (fun _ _ _ _ h ↦ Nat.cast_injective h),
            Finset.sum_image (f := w) (g := fun n : ℕ ↦ -(n : ℤ))
              (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.1 h))]
          congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_
          · simp only [w, abs_of_nonneg (Int.natCast_nonneg n), hnat n]
          · simp only [w, abs_neg, abs_of_nonneg (Int.natCast_nonneg n), hnat n]
      _ ≤ _ := add_le_add (sum_le_tsum _) (sum_le_tsum _)
  have hgeo : ∑' n : ℕ, ENNReal.ofReal (q ^ n) = ENNReal.ofReal (1 - q)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hq0 n)
      (summable_geometric_of_lt_one hq0 hq1), tsum_geometric_of_lt_one hq0 hq1]
  calc ∑' m : ℤ, w m ≤ ENNReal.ofReal (1 - q)⁻¹ + ENNReal.ofReal (1 - q)⁻¹ := by
        rwa [hgeo] at hsplit
    _ = ENNReal.ofReal (2 / (1 - q)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Multi-scale `L²` Schur bound** for the David–Journé wavelet matrix summed over all scales
`j, k : ℤ`: for any families `f, g : ℤ → V → ℝ≥0∞` of measurable functions,
`∑' j, ∑' k, ∫⁻ x, ∫⁻ y, g j x * (‖B (ψ_k^y) (ψ_j^x)‖ₑ * f k y) ≤`
`C * (C_K + C_W) * (∑' j, ‖g j‖₂²) ^ (1/2) * (∑' k, ‖f k‖₂²) ^ (1/2)`. -/
theorem exists_tsum_lintegral_norm_apply_dyadicWaveletAt_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ},
      IsStandardKernel K C_K δ → HasOffDiagKernel B K →
      HasWeakBoundedness B N C_W → HasOneEqZero B K → HasOneEqZero B.flip (Function.swap K) →
      ∀ {f g : ℤ → V → ℝ≥0∞}, (∀ k, AEMeasurable (f k) volume) →
        (∀ j, AEMeasurable (g j) volume) →
        ∑' j : ℤ, ∑' k : ℤ,
            ∫⁻ x, ∫⁻ y, g j x * (‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ₑ * f k y) ≤
          ENNReal.ofReal (C * ((C_K : ℝ) + C_W)) *
            (∑' j : ℤ, eLpNorm (g j) 2 volume ^ 2) ^ (2⁻¹ : ℝ) *
            (∑' k : ℤ, eLpNorm (f k) 2 volume ^ 2) ^ (2⁻¹ : ℝ) := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C₁, hC₁0, hsingle⟩ := exists_lintegral_norm_apply_dyadicWaveletAt_le (V := V) hδ N
  let q : ℝ := (2 : ℝ) ^ (-δ')
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let W : ℝ := 2 / (1 - q)
  have : 0 < 1 - q := sub_pos.2 hq1
  have : 0 ≤ W := by positivity
  refine ⟨C₁ * W, by positivity, fun {K C_K C_W B} hK hBK hW hT1 hT1s f g hf hg ↦ ?_⟩
  let w : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (-((|m| : ℤ) : ℝ) * δ'))
  have hw_sum : ∑' m : ℤ, w m ≤ ENNReal.ofReal W := tsum_two_rpow_neg_abs_le hδ'0
  have htsum_bound := tsum_tsum_mul_mul_le w (fun j ↦ eLpNorm (g j) 2 volume)
    (fun k ↦ eLpNorm (f k) 2 volume)
  calc ∑' j : ℤ, ∑' k : ℤ,
        ∫⁻ x, ∫⁻ y, g j x * (‖B (dyadicWaveletAt k y) (dyadicWaveletAt j x)‖ₑ * f k y)
      ≤ ∑' j : ℤ, ∑' k : ℤ, ENNReal.ofReal (C₁ * ((C_K : ℝ) + C_W)) *
          (w (j - k) * (eLpNorm (g j) 2 volume * eLpNorm (f k) 2 volume)) := by
        refine tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦ ?_
        have h1 := hsingle hK hBK hW hT1 hT1s j k (hf k) (hg j)
        refine h1.trans_eq ?_
        have habs : |j - k| = |k - j| := abs_sub_comm j k
        simp only [w, habs]
        rw [ENNReal.ofReal_mul (mul_nonneg hC₁0 (add_nonneg C_K.coe_nonneg hW.1))]
        ring
    _ = ENNReal.ofReal (C₁ * ((C_K : ℝ) + C_W)) *
          ∑' j : ℤ, ∑' k : ℤ, w (j - k) * (eLpNorm (g j) 2 volume * eLpNorm (f k) 2 volume) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C₁ * ((C_K : ℝ) + C_W)) *
          ((∑' m : ℤ, w m) * (∑' j : ℤ, eLpNorm (g j) 2 volume ^ 2) ^ (2⁻¹ : ℝ) *
            (∑' k : ℤ, eLpNorm (f k) 2 volume ^ 2) ^ (2⁻¹ : ℝ)) := by
        gcongr
    _ ≤ ENNReal.ofReal (C₁ * ((C_K : ℝ) + C_W)) *
          (ENNReal.ofReal W * (∑' j : ℤ, eLpNorm (g j) 2 volume ^ 2) ^ (2⁻¹ : ℝ) *
            (∑' k : ℤ, eLpNorm (f k) 2 volume ^ 2) ^ (2⁻¹ : ℝ)) := by gcongr
    _ = ENNReal.ofReal (C₁ * W * ((C_K : ℝ) + C_W)) *
          (∑' j : ℤ, eLpNorm (g j) 2 volume ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' k : ℤ, eLpNorm (f k) 2 volume ^ 2) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hC₁0 (add_nonneg C_K.coe_nonneg hW.1))]
        congr 3; ring

end TauCeti
