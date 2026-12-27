/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.L2Bound
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Support

/-!
# Necessity in the `T(1)` theorem

Let `B f g = ⟨T f, g⟩` be a bilinear form on Schwartz functions with an off-diagonal kernel that is
a standard kernel. This file proves the converse of the theorem of David and Journé: if `B` is
bounded on `L²`, then `T1` and `T*1` are in `BMO`. The weak boundedness property of such a form is
`TauCeti.HasWeakBoundedness.of_norm_le_mul_eLpNorm_two`.

* `TauCeti.HasOffDiagKernel.hasPairingOneBMO_of_norm_le_mul_eLpNorm_two`: the condition `T1 ∈ BMO`
  in the form `TauCeti.HasPairingOneBMO`, with an explicit constant, for every measure with
  `μ (closedBall x r) ≤ A rⁿ`. For `T*1`, apply it to `B.flip`.
* `TauCeti.exists_norm_apply_le_mul_eLpNorm_two_iff`: the `T(1)` theorem as an equivalence. A
  separately continuous form is bounded on `L²` if and only if it is weakly bounded and `T1` and
  `T*1` are in `BMO`.
* `TauCeti.HasStandardKernel.pairingOne_eq_integral`: for a bounded operator `T` on `L²` with a
  standard kernel, `⟨T1, g⟩` is `∫ b g`, where `b` is any function that represents `T1` modulo
  constants (`TauCeti.IsApplyModConst`). So the `T1` of the `T(1)` theorem is the `T1` of the
  `L^∞ → BMO` theorem.
* `TauCeti.HasStandardKernel.exists_memBMO_pairingOne_eq_integral`: such a `b` exists, and its `BMO`
  seminorm has an explicit bound.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open MeasureTheory Metric Module SchwartzMap Set
open scoped ENNReal NNReal

namespace TauCeti

section Growth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [OpensMeasurableSpace V] {μ : Measure V}

omit [NormedSpace ℝ V] [OpensMeasurableSpace V] in
/-- If `μ (closedBall x r) ≤ A * r ^ n`, then `μ (closedBall x r) ^ (1 / 2) ≤ √A * √r ^ n`. -/
private theorem toReal_measure_closedBall_rpow_le {A : ℝ≥0} {n : ℕ} {x : V} {r : ℝ} (hr : 0 ≤ r)
    (hμ : μ (closedBall x r) ≤ A * ENNReal.ofReal (r ^ (n : ℝ))) :
    (μ (closedBall x r) ^ (2⁻¹ : ℝ)).toReal ≤ √A * √r ^ n := by
  rw [← ENNReal.toReal_rpow, ← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_pow hr,
    ← Real.sqrt_mul A.coe_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have h := ENNReal.toReal_mono (by finiteness) hμ
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity),
    Real.rpow_natCast] at h

omit [NormedSpace ℝ V] [OpensMeasurableSpace V] in
/-- If `μ (closedBall x r) ≤ A * r ^ n` and `g ∈ L²` vanishes outside `ball x r`, then
`∫ ‖g‖ ≤ √A * √r ^ n * ‖g‖₂`. -/
private theorem integral_norm_le_sqrt_mul {A : ℝ≥0} {n : ℕ} {x : V} {r : ℝ} (hr : 0 ≤ r)
    (hμ : μ (closedBall x r) ≤ A * ENNReal.ofReal (r ^ (n : ℝ))) {g : V → ℂ} (hg : MemLp g 2 μ)
    (hg0 : ∀ y ∉ ball x r, g y = 0) :
    ∫ y, ‖g y‖ ∂μ ≤ √A * √r ^ n * (eLpNorm g 2 μ).toReal := by
  have hμr : μ (closedBall x r) ≠ ∞ := (hμ.trans_lt (by finiteness)).ne
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero (s := closedBall x r)
    one_le_two hg.aestronglyMeasurable
    (.of_forall fun y hy ↦ hg0 y fun hy' ↦ hy (ball_subset_closedBall hy'))
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 2⁻¹ := by norm_num
  rw [hexp] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμr)) h
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  refine h'.trans ?_
  rw [ENNReal.toReal_mul, mul_comm]
  gcongr
  exact toReal_measure_closedBall_rpow_le hr hμ

/-- If `μ (closedBall x (3 * r)) ≤ A * (3 * r) ^ n`, there is a Schwartz function `θ` with compact
support, `θ = 1` on `ball x (2 * r)`, `‖1 - θ‖ ≤ 1` and `‖θ‖₂ ≤ √A * √(3 * r) ^ n`. -/
private theorem exists_cutoff_eLpNorm_two_le [FiniteDimensional ℝ V] {A : ℝ≥0} {n : ℕ} {x : V}
    {r : ℝ} (hr : 0 < r)
    (hμ : μ (closedBall x (3 * r)) ≤ A * ENNReal.ofReal ((3 * r) ^ (n : ℝ))) :
    ∃ θ : 𝓢(V, ℂ), HasCompactSupport θ ∧ (∀ y ∈ ball x (2 * r), θ y = 1) ∧
      (∀ y, ‖1 - θ y‖ ≤ 1) ∧ (eLpNorm θ 2 μ).toReal ≤ √A * √(3 * r) ^ n := by
  let b : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  refine ⟨b.cutoffAt x hr.ne', b.hasCompactSupport_cutoffAt x hr.ne', fun y hy ↦
    b.cutoffAt_eq_one_of_mem_closedBall hr (by rw [mul_comm]; exact ball_subset_closedBall hy),
    b.norm_one_sub_cutoffAt_le_one x hr.ne', ?_⟩
  have h : eLpNorm (b.cutoffAt x hr.ne') 2 μ ≤ μ (closedBall x (3 * r)) ^ (2⁻¹ : ℝ) := by
    simpa using eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (μ := μ) (p := 2) (C := 1)
      (s := closedBall x (3 * r)) (b.cutoffAt x hr.ne').continuous.aestronglyMeasurable
      (.of_forall fun y hy ↦ b.cutoffAt_eq_zero_of_notMem_closedBall hr
        (by rw [mul_comm]; exact hy)) (.of_forall (b.norm_cutoffAt_le_one x hr.ne'))
  exact (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (hμ.trans_lt (by finiteness)).ne) h).trans
      (toReal_measure_closedBall_rpow_le (by positivity) hμ)

/-- **Necessity of `T1 ∈ BMO`.** Let `n = dim V` and let `μ (closedBall x r) ≤ A * r ^ n` for all
`x` and `r > 0`. Let the bilinear form `B f g = ⟨T f, g⟩` on Schwartz functions have the
off-diagonal kernel `K`, a standard kernel with constant `C` and exponent `δ`, and let
`‖B f g‖ ≤ M * ‖f‖₂ * ‖g‖₂` for all `f` and `g`. Then `T1 ∈ BMO`, with the constant
`√A * (√3 ^ n * M + C * A * (2 ^ n / (2 ^ δ - 1)))`. The same holds for `T*1`, since the hypotheses
pass to the transpose `B.flip`. -/
theorem HasOffDiagKernel.hasPairingOneBMO_of_norm_le_mul_eLpNorm_two
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C A M : ℝ≥0} {δ : ℝ}
    (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K (finrank ℝ V) C δ)
    (hμ : ∀ x r, 0 < r → μ (closedBall x r) ≤ A * ENNReal.ofReal (r ^ (finrank ℝ V : ℝ)))
    (hM : ∀ f g : 𝓢(V, ℂ), ‖B f g‖ ≤ M * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal) :
    HasPairingOneBMO B K μ
      (√A * (√3 ^ finrank ℝ V * M + C * A * (2 ^ (finrank ℝ V : ℝ) / (2 ^ δ - 1)))) := by
  refine hasPairingOneBMO_iff.2 fun {x r η g} hηc hη hg hg0 ↦ ?_
  obtain rfl | hgne := eq_or_ne g 0
  · simp
  obtain ⟨u, hu⟩ : ∃ u, g u ≠ 0 := by
    by_contra! h
    exact hgne (SchwartzMap.ext fun u ↦ by simpa using h u)
  have hur : u ∈ ball x r := hg (subset_tsupport g hu)
  have hr : 0 < r := pos_of_mem_ball hur
  have hV : FiniteDimensional ℝ V :=
    (hηc.eq_zero_or_finiteDimensional ℝ η.continuous).resolve_left fun h0 ↦ by
      simpa [h0] using hη u (ball_subset_ball (by linarith) hur)
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ x ρ hρ).trans_lt (by finiteness)
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg
  have hg0' (y : V) (hy : y ∉ ball x r) : g y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg h)
  -- The pairing does not depend on the cutoff. Take one with a bound for its `L²` seminorm.
  obtain ⟨θ, hθc, hθ1, hθ2, hθ⟩ := exists_cutoff_eLpNorm_two_le hr (hμ x (3 * r) (by positivity))
  have hg1 := integral_norm_le_sqrt_mul hr.le (hμ x r hr)
    (g.continuous.memLp_of_hasCompactSupport (p := 2) hgc) hg0'
  have htail := hK.norm_integral_integral_sub_left_mul_mul_le (w := fun y ↦ 1 - θ y) (g := g)
    (H := 1) (ν := μ) le_rfl hK.exponent_pos (hμ x)
    (.of_forall fun y ↦ by simpa using hθ2 y)
    (.of_forall fun y hy ↦ by simp [hθ1 y hy])
    (g.continuous.integrable_of_hasCompactSupport hgc) (.of_forall hg0')
  simp only [sub_zero, Real.rpow_zero, mul_one, NNReal.coe_one] at htail
  have hq : 0 ≤ (2 : ℝ) ^ (finrank ℝ V : ℝ) / (2 ^ δ - 1) := div_nonneg (by positivity)
    (sub_nonneg.2 (Real.one_le_rpow one_le_two hK.exponent_pos.le))
  rw [hB.pairingOne_eq_pairingOne hK hμ hηc hη hg hθc hθ1 hg hg0, pairingOne_def]
  calc _ ≤ M * (√A * √(3 * r) ^ finrank ℝ V) * (eLpNorm g 2 μ).toReal +
        C * A * (2 ^ (finrank ℝ V : ℝ) / (2 ^ δ - 1)) *
          (√A * √r ^ finrank ℝ V * (eLpNorm g 2 μ).toReal) :=
        norm_add_le_of_le ((hM θ g).trans (by gcongr))
          (htail.trans (mul_le_mul_of_nonneg_left hg1 (mul_nonneg (by positivity) hq)))
    _ = _ := by rw [Real.sqrt_mul zero_le_three, mul_pow]; ring

end Growth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C : ℝ≥0}
  {δ : ℝ}

/-- **The `T(1)` theorem.** Let `B f g = ⟨T f, g⟩` be a bilinear form on the Schwartz functions of a
real inner product space of finite dimension. Let it be continuous in each variable and have the
off-diagonal kernel `K`, a standard kernel. Then `B` is bounded on `L²` if and only if it has the
weak boundedness property of order `N` and `T1` and `T*1` are in `BMO`
(`TauCeti.HasPairingOneBMO`). The order `N` is arbitrary. The bounds are explicit or uniform in
`TauCeti.exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO`,
`TauCeti.HasWeakBoundedness.of_norm_le_mul_eLpNorm_two` and
`TauCeti.HasOffDiagKernel.hasPairingOneBMO_of_norm_le_mul_eLpNorm_two`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two_iff (hc₁ : ∀ g, Continuous fun f ↦ B f g)
    (hc₂ : ∀ f, Continuous (B f)) (hB : HasOffDiagKernel B K volume)
    (hK : IsStandardKernel K (finrank ℝ V) C δ) (N : ℕ) :
    (∃ M : ℝ, ∀ f g : 𝓢(V, ℂ),
      ‖B f g‖ ≤ M * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal) ↔
    (∃ C_W, HasWeakBoundedness B N C_W) ∧ (∃ A, HasPairingOneBMO B K volume A) ∧
      ∃ A, HasPairingOneBMO B.flip (fun x y ↦ K y x) volume A := by
  constructor
  · rintro ⟨M, hM⟩
    have hM' (f g : 𝓢(V, ℂ)) : ‖B f g‖ ≤
        M.toNNReal * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal :=
      (hM f g).trans (by gcongr; exact M.le_coe_toNNReal)
    have hμ := Measure.addHaar_closedBall_le_mul_ofReal_rpow (volume : Measure V)
    exact ⟨⟨_, .of_norm_le_mul_eLpNorm_two volume hM N⟩,
      ⟨_, hB.hasPairingOneBMO_of_norm_le_mul_eLpNorm_two hK hμ hM'⟩,
      ⟨_, (hB.flip hK.continuousOn_uncurry).hasPairingOneBMO_of_norm_le_mul_eLpNorm_two hK.swap hμ
        fun f g ↦ (hM' g f).trans_eq (by ring)⟩⟩
  · rintro ⟨⟨C_W, hW⟩, ⟨A, hA⟩, A', hA'⟩
    obtain ⟨D, hD⟩ := exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO (V := V) δ N
    exact ⟨_, hD hc₁ hc₂ hB hK hW (hA.mono_const A.le_coe_toNNReal)
      (hA'.mono_const A'.le_coe_toNNReal)⟩

variable {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}

/-- If a bounded operator `T` on `L²` has the standard kernel `K` in the sense of
`TauCeti.HasStandardKernel`, then the form `B f g = ∫ x, T f x * g x` on Schwartz functions has the
off-diagonal kernel `K`. This form is `ContinuousLinearMap.toSchwartzBilinear`, by
`ContinuousLinearMap.toSchwartzBilinear_apply`. -/
theorem HasStandardKernel.hasOffDiagKernel (h : HasStandardKernel T K C δ)
    (hB : ∀ f g : 𝓢(V, ℂ), B f g = ∫ x, T (f.toLp 2 volume) x * g x) :
    HasOffDiagKernel B K volume := by
  refine ⟨fun f g hf _ hdisj ↦ (hB f g).trans (integral_congr_ae ?_)⟩
  have hf0 : ∀ᵐ y, y ∉ tsupport f → f.toLp 2 volume y = 0 :=
    (f.coeFn_toLp two_ne_zero volume).mono fun y hy hyf ↦ by
      rw [hy, image_eq_zero_of_notMem_tsupport hyf]
  filter_upwards [h.ae_apply_eq_integral (f.toLp 2 volume) (tsupport f) hf hf0] with x hx
  by_cases hxf : x ∈ tsupport f
  · simp [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hdisj hxf)]
  · rw [hx hxf, ← integral_mul_const]
    exact integral_congr_ae ((f.coeFn_toLp two_ne_zero volume).mono fun y hy ↦ by
      simp only [hy, smul_eq_mul])

/-- Let `b` represent `T1` modulo constants, and let the Schwartz function `η` be `1` on
`ball x₀ (2 * r)`. Then `T η x + ∫ y, (K x y - K x₀ y) * (1 - η y)` differs from `b x` by a constant
on `ball x₀ r`, at almost every point `x` for which the integral converges. -/
private theorem exists_ae_apply_add_integral_eq (h : HasStandardKernel T K C δ) {b : V → ℂ}
    (hb : IsApplyModConst T K (fun _ ↦ 1) b) {x₀ : V} {r : ℝ} {η : 𝓢(V, ℂ)}
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) :
    ∃ c : ℂ, ∀ᵐ x, x ∈ ball x₀ r → Integrable (fun y ↦ (K x y - K x₀ y) * (1 - η y)) →
      T (η.toLp 2 volume) x + ∫ y, (K x y - K x₀ y) * (1 - η y) = b x + c := by
  have hind : MemLp ((ball x₀ (2 * r)).indicator fun _ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1 (.inr measure_ball_lt_top.ne)
  -- The difference `w` of `η` and the indicator vanishes on the ball, so `T w` is given by `K`.
  set w : Lp ℂ 2 (volume : Measure V) := η.toLp 2 volume - hind.toLp _
  have hw : ∀ᵐ y, w y = η y - (ball x₀ (2 * r)).indicator (fun _ ↦ (1 : ℂ)) y := by
    filter_upwards [Lp.coeFn_sub (η.toLp 2 volume) (hind.toLp _),
      η.coeFn_toLp two_ne_zero volume, hind.coeFn_toLp] with y h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
  have hw0 : ∀ᵐ y, y ∈ ball x₀ (2 * r) → w y = 0 := hw.mono fun y hy hy' ↦ by
    rw [hy, indicator_of_mem hy', hη y hy', sub_self]
  have hTw : T w =ᵐ[volume] T (η.toLp 2 volume) - T (hind.toLp _) := by
    simpa only [w, map_sub] using Lp.coeFn_sub (T (η.toLp 2 volume)) (T (hind.toLp _))
  obtain ⟨a, ha⟩ := isApplyModConst_iff.1 hb x₀ (2 * r) (hind.toLp _) hind.coeFn_toLp
  rw [mul_div_cancel_left₀ r two_ne_zero, ae_restrict_iff' measurableSet_ball] at ha
  refine ⟨(∫ y, K x₀ y • w y) - a, ?_⟩
  filter_upwards [ha, hTw, h.ae_apply_eq_integral_of_isOpen w isOpen_ball hw0]
    with x hbx hTx hwx hx hF
  have hr : r ≤ 2 * r := by linarith [pos_of_mem_ball hx]
  have hx2 : x ∈ ball x₀ (2 * r) := ball_subset_ball hr hx
  have hi := h.integrable_smul_of_isOpen isOpen_ball hw0 hx2
  have hi₀ := h.integrable_smul_of_isOpen isOpen_ball hw0
    (mem_ball_self ((pos_of_mem_ball hx).trans_le hr))
  have key : ∫ y in (ball x₀ (2 * r))ᶜ, (K x y - K x₀ y) • (1 : ℂ) =
      (∫ y, (K x y - K x₀ y) * (1 - η y)) + (∫ y, K x y • w y) - ∫ y, K x₀ y • w y := by
    rw [← integral_indicator measurableSet_ball.compl]
    refine (integral_congr_ae (hw.mono fun y hy ↦ ?_)).trans
      ((integral_sub (hF.add hi) hi₀).trans
        (congrArg (· - ∫ y, K x₀ y • w y) (integral_add hF hi)))
    by_cases hy2 : y ∈ ball x₀ (2 * r)
    · simp [hy, hy2, hη y hy2]
    · simp only [indicator_of_mem (mem_compl hy2), indicator_of_notMem hy2, hy,
        Pi.add_apply, smul_eq_mul, mul_one, sub_zero]
      ring
  rw [hbx hx, key, ← hwx hx2, hTx, Pi.sub_apply]
  ring

/-- **`⟨T1, g⟩` for a bounded operator.** Let the bounded operator `T` on `L²` have the standard
kernel `K`, let `B f g = ∫ x, T f x * g x` on Schwartz functions, and let `b` represent `T1` modulo
constants (`TauCeti.IsApplyModConst`). If `∫ g = 0`, `tsupport g ⊆ ball x₀ r` and `η = 1` on
`ball x₀ (2 * r)`, then `TauCeti.pairingOne`, computed with the centre `x₀` and the cutoff `η`, is
`∫ x, b x * g x`. The cutoff need not have compact support. -/
theorem HasStandardKernel.pairingOne_eq_integral (h : HasStandardKernel T K C δ)
    (hB : ∀ f g : 𝓢(V, ℂ), B f g = ∫ x, T (f.toLp 2 volume) x * g x) {b : V → ℂ}
    (hb : IsApplyModConst T K (fun _ ↦ 1) b) {x₀ : V} {r : ℝ} {η g : 𝓢(V, ℂ)}
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne B K volume x₀ η g = ∫ x, b x * g x := by
  have hF := h.toIsStandardKernel.integrable_pairingOne_tail
    (Measure.addHaar_closedBall_le_mul_ofReal_rpow (volume : Measure V) x₀) hη hg
  obtain ⟨c, hc⟩ := exists_ae_apply_add_integral_eq h hb hη
  have hbg : Integrable fun x ↦ b x * g x :=
    (hb.memBMO h (memLp_top_const 1)).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      g.continuous (.of_tsupport_subset_ball hg)
  have hTg : Integrable fun x ↦ T (η.toLp 2 volume) x * g x :=
    (Lp.memLp (T (η.toLp 2 volume))).integrable_mul (g.memLp 2 two_ne_zero volume)
  rw [pairingOne_def, hB]
  calc _ = ∫ x, (T (η.toLp 2 volume) x * g x +
        ∫ y, (K x y - K x₀ y) * (1 - η y) * g x) := (integral_add hTg hF.integral_prod_left).symm
    _ = ∫ x, (b x * g x + c * g x) := by
        refine integral_congr_ae ?_
        filter_upwards [hc, hF.prod_right_ae] with x hx hFx
        obtain h0 | h0 := eq_or_ne (g x) 0
        · simp [h0]
        have hFx' := (integrable_mul_const_iff (isUnit_iff_ne_zero.2 h0) _).1 hFx
        rw [integral_mul_const, ← add_mul, hx (hg (subset_tsupport g h0)) hFx', add_mul]
    _ = ∫ x, b x * g x := by
        rw [integral_add hbg (g.integrable.const_mul c), integral_const_mul, hg0, mul_zero,
          add_zero]

/-- **`T1` is a function in `BMO`.** Let the bounded operator `T` on `L²` have the standard kernel
`K` with constant `C` and exponent `δ`, and let `B f g = ∫ x, T f x * g x` on Schwartz functions.
Then there is a function `b` of bounded mean oscillation with `⟨T1, g⟩ = ∫ x, b x * g x` for every
`g` with `∫ g = 0` and compact support, and

`‖b‖_{BMO} ≤ 2 (2^{n/2} ‖T‖ + C |B(0, 1)| 2ⁿ / (2^δ - 1))`, where `n = dim V`. -/
theorem HasStandardKernel.exists_memBMO_pairingOne_eq_integral (h : HasStandardKernel T K C δ)
    (hB : ∀ f g : 𝓢(V, ℂ), B f g = ∫ x, T (f.toLp 2 volume) x * g x) :
    ∃ b : V → ℂ, MemBMO b volume ∧
      bmoSeminorm b volume ≤ 2 * ((2 ^ finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ +
        C * volume (ball (0 : V) 1) * ENNReal.ofReal (2 ^ (finrank ℝ V : ℝ) / (2 ^ δ - 1))) ∧
      ∀ {x₀ : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, (∀ y ∈ ball x₀ (2 * r), η y = 1) →
        tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
          pairingOne B K volume x₀ η g = ∫ x, b x * g x := by
  have h1 : MemLp (fun _ : V ↦ (1 : ℂ)) ∞ volume := memLp_top_const 1
  have he : eLpNorm (fun _ : V ↦ (1 : ℂ)) ∞ (volume : Measure V) ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, ← ENNReal.ofReal_one]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun _ ↦ by simp)
  obtain ⟨b, hb⟩ := h.exists_isApplyModConst h1
  exact ⟨b, hb.memBMO h h1, (hb.bmoSeminorm_le h h1).trans (mul_le_of_le_one_right' he),
    h.pairingOne_eq_integral hB hb⟩

end TauCeti
