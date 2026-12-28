/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Dilate
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Integral
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Support

/-!
# The pairing with `T1` as a limit

Let the bilinear form `B` have an off-diagonal kernel that is a standard kernel, let
`μ (closedBall x ρ) ≤ A ρⁿ` for all `x` and `ρ > 0`, and let `g` have support in a ball and
`∫ g = 0`. The pairing `⟨T1, g⟩` is the limit of `B (F a) g` for uniformly bounded cutoffs `F a`
with compact support that are eventually `1` on every ball
(`TauCeti.HasOffDiagKernel.tendsto_apply_pairingOne`).

For a form `B f g = ∑' j, ∫ b_j (φ_j ⋆ f) (κ_j ⋆ g)` given by a sum over the scales `2 ^ j`, where
`h_j x = |2 ^ (j n)| h (2 ^ j x)` and the `b_j` are uniformly bounded, this gives
`⟨T1, g⟩ = ∑' j, (∫ φ) ∫ b_j (κ_j ⋆ g)` (`TauCeti.HasOffDiagKernel.hasSum_pairingOne`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap Set
open scoped Convolution NNReal Topology

namespace TauCeti

/-- **The pairing with `T1` is a limit.** Let `B` have the off-diagonal kernel `K`, a standard
kernel, and let `μ (closedBall x ρ) ≤ A ρⁿ` for all `x` and `ρ > 0`. Let `tsupport g ⊆ ball x₀ r`
and `∫ g = 0`, and let `η` have compact support and be `1` on `ball x₀ (2 * r)`. If the `F a` have
compact support, are at most `M` in norm, and are `1` on every given ball eventually along `l`, then
`B (F a) g` tends to `pairingOne B K μ x₀ η g` along `l`. -/
theorem HasOffDiagKernel.tendsto_apply_pairingOne {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {μ : Measure V} {n δ r M : ℝ} {C A : ℝ≥0}
    {x₀ : V} {η g : 𝓢(V, ℂ)} (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K n C δ)
    (hμ : ∀ x ρ, 0 < ρ → μ (closedBall x ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x ∂μ = 0) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {F : α → 𝓢(V, ℂ)} (hFc : ∀ᶠ a in l, HasCompactSupport (F a))
    (hFM : ∀ᶠ a in l, ∀ y, ‖F a y‖ ≤ M) (hF1 : ∀ R, ∀ᶠ a in l, ∀ y ∈ ball (0 : V) R, F a y = 1) :
    Tendsto (fun a ↦ B (F a) g) l (𝓝 (pairingOne B K μ x₀ η g)) := by
  obtain rfl | hV :=
    SchwartzMap.eq_zero_or_finiteDimensional_of_tsupport_subset_ball hηc hη hg
  · simpa only [map_zero, pairingOne_zero_right] using tendsto_const_nhds
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ x₀ ρ hρ).trans_lt (by finiteness)
  have hgi := g.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_tsupport_subset_ball hg)
  -- The tail of the pairing, with the cutoff replaced by the indicator of a ball.
  set w : V → ℂ := (ball x₀ (2 * r))ᶜ.indicator fun _ ↦ 1
  set G : V × V → ℂ := fun p ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1
  have hG : Integrable G (μ.prod μ) := hK.integrable_prod_sub_left_mul_mul (M := 1) (hμ x₀)
    (aestronglyMeasurable_const.indicator measurableSet_ball.compl)
    (.of_forall fun y ↦ (norm_indicator_le_norm_self _ _).trans norm_one.le)
    (.of_forall fun y hy ↦ indicator_of_notMem (notMem_compl_iff.2 hy) _) hgi
    (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h))
  have hm (a : α) : AEStronglyMeasurable (fun p : V × V ↦ (1 - F a p.2) * G p) (μ.prod μ) :=
    (continuous_const.sub ((F a).continuous.comp continuous_snd)).aestronglyMeasurable.mul
      hG.aestronglyMeasurable
  have hb (a : α) (ha : ∀ y, ‖F a y‖ ≤ M) (p : V × V) :
      ‖(1 - F a p.2) * G p‖ ≤ (1 + M) * ‖G p‖ := by
    rw [norm_mul]
    gcongr
    exact norm_sub_le_of_le norm_one.le (ha _)
  have hlim : Tendsto (fun a ↦ ∫ p, (1 - F a p.2) * G p ∂μ.prod μ) l (𝓝 0) := by
    rw [← integral_zero (V × V) ℂ (μ := μ.prod μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ (1 + M) * ‖G p‖)
      (.of_forall hm) (hFM.mono fun a ha ↦ .of_forall (hb a ha)) (hG.norm.const_mul _)
      (.of_forall fun p ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [hF1 (‖p.2‖ + 1)] with a ha
    rw [ha p.2 (mem_ball_zero_iff.2 (lt_add_one _)), sub_self, zero_mul]
  have h := (tendsto_const_nhds (x := pairingOne B K μ x₀ η g)).sub hlim
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hFc, hFM, hF1 (‖x₀‖ + 2 * r)] with a hc hM h1
  have h1' (y : V) (hy : y ∈ ball x₀ (2 * r)) : F a y = 1 := h1 y <| mem_ball_zero_iff.2 <| by
    linarith [mem_ball_iff_norm.1 hy, norm_sub_norm_le y x₀]
  have he (p : V × V) : (1 - F a p.2) * G p = (K p.1 p.2 - K x₀ p.2) * (1 - F a p.2) * g p.1 := by
    by_cases hp : p.2 ∈ ball x₀ (2 * r)
    · simp [h1' _ hp]
    · simp only [G, w, indicator_of_mem (mem_compl hp)]
      ring
  have hi := (hG.norm.const_mul (1 + M)).mono' (hm a) (.of_forall (hb a hM))
  simp only [he] at hi ⊢
  rw [hB.pairingOne_eq_pairingOne hK hμ hηc hη hg hc h1' hg hg0, pairingOne_def,
    ← integral_prod _ hi, add_sub_cancel_right]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Let `∫ g = 0`, and let `κ` and `g` have compact support. A term
`∫ b (φ_t ⋆ f) (κ_t ⋆ g)` of large scale, `t ≤ 1`, with `‖b‖ ≤ A` and `‖f‖ ≤ 1`, is `O(t)`. -/
private theorem exists_norm_integral_mul_convolution_mul_convolution_le (φ : 𝓢(V, ℂ))
    {κ g : 𝓢(V, ℂ)} (hκ : tsupport κ ⊆ ball 0 1) (hg : HasCompactSupport g) (hg0 : ∫ x, g x = 0)
    (A : ℝ) : ∃ D : ℝ, ∀ {b : V → ℂ} {f : 𝓢(V, ℂ)} {t : ℝ} (ht : 0 < t), t ≤ 1 →
      (∀ᵐ x, ‖b x‖ ≤ A) → (∀ y, ‖f y‖ ≤ 1) →
      ‖∫ x, b x * convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • φ.dilate ht.ne') f x *
        convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • κ.dilate ht.ne') g x‖ ≤ D * t := by
  set n := finrank ℝ V
  obtain ⟨ρ, hρ, hgρ⟩ := hg.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨C, hC0, hC⟩ :=
    κ.exists_norm_schwartzMap_convolution_abs_pow_finrank_smul_dilate_le_mul_pow hg0
  set Φ₁ := ∫ y, ‖φ y‖
  set β := volume.real (ball (0 : V) 1)
  refine ⟨A * Φ₁ * C * β * (ρ + 1) ^ n, fun {b f t} ht ht1 hb hf ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := hb.exists
  have hA : 0 ≤ A := (norm_nonneg _).trans hx₁
  have : 0 ≤ Φ₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsupp := tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hκ hgρ ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (t⁻¹ * 1 + ρ))
    fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), mul_zero]]
  have hle (x : V) (hx : ‖b x‖ ≤ A) :
      ‖b x * convolution (lsmul ℂ ℂ) (|t ^ n| • φ.dilate ht.ne') f x *
        convolution (lsmul ℂ ℂ) (|t ^ n| • κ.dilate ht.ne') g x‖ ≤
        A * (Φ₁ * 1) * (C * t ^ (n + 1)) := by
    rw [norm_mul, norm_mul]
    gcongr
    · rw [coe_convolution]
      exact φ.norm_convolution_abs_pow_finrank_smul_dilate_le ht.ne' (.of_forall hf) x
    · exact (hC ht.ne' x).trans_eq (by rw [abs_of_pos ht])
  have key : t ^ (n + 1) * (t⁻¹ * 1 + ρ) ^ n ≤ t * (ρ + 1) ^ n := by
    calc t ^ (n + 1) * (t⁻¹ * 1 + ρ) ^ n = t * (t * (t⁻¹ * 1 + ρ)) ^ n := by
          rw [mul_pow, pow_succ']; ring
      _ ≤ _ := by
          rw [mul_one, mul_add, mul_inv_cancel₀ ht.ne', add_comm]
          gcongr
          exact mul_le_of_le_one_left hρ.le ht1
  calc _ ≤ A * (Φ₁ * 1) * (C * t ^ (n + 1)) * volume.real (closedBall (0 : V) (t⁻¹ * 1 + ρ)) :=
        norm_setIntegral_le_of_norm_le_const_ae' measure_closedBall_lt_top
          (hb.mono fun x hx _ ↦ hle x hx)
    _ = A * Φ₁ * C * β * (t ^ (n + 1) * (t⁻¹ * 1 + ρ) ^ n) := by
        rw [volume.addHaar_real_closedBall 0 (by positivity)]; ring
    _ ≤ A * Φ₁ * C * β * (t * (ρ + 1) ^ n) := by gcongr
    _ = _ := by ring

/-- If `f = 1` on a ball that contains the relevant supports, `φ_t ⋆ f` is `∫ φ` on the support of
`κ_t ⋆ g`. -/
private theorem integral_mul_convolution_mul_convolution_eq {φ κ f g : 𝓢(V, ℂ)} {b : V → ℂ}
    (hφ : tsupport φ ⊆ ball 0 1) (hκ : tsupport κ ⊆ ball 0 1) {ρ R t : ℝ}
    (hg : tsupport g ⊆ ball 0 ρ) (ht : 0 < t) (hR : ρ + 2 * t⁻¹ ≤ R)
    (hf : ∀ y ∈ ball (0 : V) R, f y = 1) :
    ∫ x, b x * convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • φ.dilate ht.ne') f x *
        convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • κ.dilate ht.ne') g x =
      (∫ x, φ x) *
        ∫ x, b x * convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • κ.dilate ht.ne') g x := by
  have hsupp := tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hκ hg ht
  rw [coe_convolution] at hsupp
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [coe_convolution]
  by_cases hx : x ∈ closedBall (0 : V) (t⁻¹ * 1 + ρ)
  · have hf1 (y : V) (hy : y ∈ ball x (|t|⁻¹ * 1)) : f y = 1 := hf y <| by
      rw [abs_of_pos ht] at hy
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_ball_zero_iff]
      linarith [mem_ball_iff_norm.1 hy, norm_sub_norm_le y x]
    rw [convolution_abs_pow_finrank_smul_dilate_apply_of_eq ((subset_tsupport φ).trans hφ) ht.ne'
      hf1, smul_eq_mul]
    ring
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), mul_zero, mul_zero, mul_zero]

/-- **The pairing with `T1` for a sum over scales.** Let `φ` and `κ` have topological support in
`ball 0 1`, let `‖b j‖ ≤ A` almost everywhere for all `j`, and write
`h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`. Let the bilinear form `B` be
`B f g = ∑' j, ∫ b_j (φ_j ⋆ f) (κ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `K`, a standard kernel. Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact
support and be `1` on `ball x₀ (2 * r)`. Then `pairingOne B K volume x₀ η g` is the sum of the
`(∫ φ) * ∫ b_j (κ_j ⋆ g)`. -/
theorem HasOffDiagKernel.hasSum_pairingOne {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}
    {C : ℝ≥0} {δ A r : ℝ} {φ κ η g : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {x₀ : V}
    (hB : HasOffDiagKernel B K volume) (hK : IsStandardKernel K (finrank ℝ V) C δ)
    (hφ : tsupport φ ⊆ ball 0 1) (hκ : tsupport κ ⊆ ball 0 1) (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A)
    (hsum : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • κ.dilate (zpow_ne_zero j two_ne_zero)) g x) (B f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    HasSum (fun j : ℤ ↦ (∫ x, φ x) * ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • κ.dilate (zpow_ne_zero j two_ne_zero)) g x)
      (pairingOne B K volume x₀ η g) := by
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg
  obtain ⟨ρ, -, hgρ⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  -- `T N j` is the term `j` of `B (F N) g`, `a j` the term `j` of the claim.
  choose F hFc hFM hF1 using fun N : ℕ ↦
    SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball (0 : V) (N + 1)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℤ → ℂ, ∀ N j, T N j = ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • φ.dilate (zpow_ne_zero j two_ne_zero)) (F N) x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • κ.dilate (zpow_ne_zero j two_ne_zero)) g x :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℂ, ∀ j, a j = (∫ x, φ x) * ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • κ.dilate (zpow_ne_zero j two_ne_zero)) g x :=
    ⟨_, fun _ ↦ rfl⟩
  have hTs (N : ℕ) : HasSum (T N) (B (F N) g) := by rw [funext (hT N)]; exact hsum _ _
  have hval {N : ℕ} {j : ℤ} (h : ρ + 2 * ((2 : ℝ) ^ j)⁻¹ ≤ N + 1) : T N j = a j := by
    rw [hT, ha]
    exact integral_mul_convolution_mul_convolution_eq hφ hκ hgρ (h2 j) h (hF1 N)
  -- For large `N`, the terms with `j ≥ 0` are equal to `a j`.
  have hpos : ∀ᶠ N in atTop, EqOn (T N) a (Ici 0) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ρ + 1)] with N hN j hj
    have h := inv_le_one_of_one_le₀ (one_le_zpow₀ (one_le_two (α := ℝ)) (mem_Ici.1 hj))
    exact hval (by linarith)
  -- Every single term tends to `a j`, and those with `j < 0` are `O(2 ^ j)` uniformly in `N`.
  have hlim (j : ℤ) : Tendsto (fun N ↦ T N j) atTop (𝓝 (a j)) := tendsto_const_nhds.congr' <| by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ρ + 2 * ((2 : ℝ) ^ j)⁻¹)]
      with N hN using (hval (by linarith)).symm
  obtain ⟨D, hD⟩ := exists_norm_integral_mul_convolution_mul_convolution_le φ hκ hgc hg0 A
  have hneg (N : ℕ) (j : ℤ) (hj : j ∉ Ici 0) : ‖T N j‖ ≤ D * (2 : ℝ) ^ (-|j|) := by
    have hj0 : j ≤ 0 := (notMem_Ici.1 hj).le
    rw [hT, abs_of_nonpos hj0, neg_neg]
    exact hD (h2 j) (zpow_le_one_of_nonpos₀ one_le_two hj0) (hb j) (hFM N)
  have hgeo : Summable fun j : ℤ ↦ (2 : ℝ) ^ (-|j|) :=
    .of_nat_of_neg (summable_geometric_two.congr fun n ↦ by simp)
      (summable_geometric_two.congr fun n ↦ by simp)
  -- So `B (F N) g` tends to the sum of the `a j`; it also tends to the pairing with `T1`.
  obtain ⟨hsa, hta⟩ := summable_norm_and_tendsto_tsum_of_eventually_eqOn (f := T) (a := a)
    (.of_forall fun N ↦ (hTs N).summable.norm) hpos (fun j _ ↦ hlim j) (hgeo.mul_left D)
    (.of_forall hneg)
  have hB1 := hB.tendsto_apply_pairingOne (A := (volume (ball (0 : V) 1)).toNNReal) (M := 1) hK
    volume.addHaar_closedBall_le_mul_ofReal_rpow hηc hη hg hg0 (.of_forall hFc) (.of_forall hFM)
    fun R ↦ by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with N hN y hy
      exact hF1 N y (ball_subset_ball (by linarith) hy)
  simp only [← ha]
  rw [tendsto_nhds_unique hB1 (hta.congr fun N ↦ (hTs N).tsum_eq)]
  exact hsa.of_norm.hasSum

end TauCeti
