/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Holder
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.FiniteMeasure

/-!
# The real-trace Sobolev Cauchy–Riemann operator on the disc

The real and imaginary parts of a section are represented by scalar Sobolev jets. The imaginary
part is in the closure of the compactly supported test functions, so the boundary condition is
real trace. The conjugate Wirtinger derivative is a bounded real-linear map into complex
`L²` of the open disc.

The real and imaginary weak gradients are orthogonal after rotating the imaginary gradient by
`I`. Testing against compactly supported smooth functions proves the cancellation by commutation
of mixed partial derivatives, and density extends it to all zero-trace imaginary parts. The
resulting energy identity and Poincaré inequalities give closed range on taking the real part
with zero mean. The Hölder disc problem supplies solutions for a dense class of right-hand sides.
The full operator is surjective, its kernel is the real constants, and its real Fredholm index
is one.

## Main declarations

* `TauCeti.UnitDisc.sobolevConjWirtingerL`: the real-trace operator and its weak derivative
  interpretation in `TauCeti.UnitDisc.sobolevConjWirtingerL_hasWeakConjWirtingerDerivOn`.
* `TauCeti.UnitDisc.sobolevConjWirtingerL_energy`: the exact `L²` energy identity.
* `TauCeti.UnitDisc.sobolevConjWirtingerL_surjective`,
  `TauCeti.UnitDisc.sobolevConjWirtingerKerEquiv` and
  `TauCeti.UnitDisc.sobolevConjWirtingerL_index`: solvability, kernel and index.
-/

public section

noncomputable section

open Complex Module MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.UnitDisc

local notation "D" => unitBallOpens ℂ
local notation "μ" => volume.restrict (D : Set ℂ)
local notation "H" => W1p volume D 2

local notation "X" => (H × W1p0 volume D 2)

private def rotate : ℂ →L[ℝ] ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ ℂ

private def imaginaryL : X →L[ℝ] H :=
  (w1p0Submodule volume D 2).toSubmodule.subtypeL.comp
    (ContinuousLinearMap.snd ℝ H (W1p0 volume D 2))

/-- The conjugate Wirtinger derivative of a real-trace Sobolev section, with the standard
factor `1 / 2`. -/
def sobolevConjWirtingerL : X →L[ℝ] Lp ℂ 2 μ :=
  (2 : ℝ)⁻¹ • (W1p.gradientL.comp (ContinuousLinearMap.fst ℝ H (W1p0 volume D 2)) +
    (rotate.compLpL 2 μ).comp (W1p.gradientL.comp imaginaryL))

private theorem rotate_apply (z : ℂ) : rotate z = Complex.I * z := rfl

private theorem real_inner_rotate (z w : ℂ) :
    ⟪z, rotate w⟫_ℝ =
      ⟪z, Complex.I⟫_ℝ * ⟪w, 1⟫_ℝ - ⟪z, 1⟫_ℝ * ⟪w, Complex.I⟫_ℝ := by
  rw [rotate_apply, ← Complex.inner_one_smul_I_sub_inner_I_smul_one, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem gradient_inner_rotate_test (u : H) (φ : 𝓓(D, ℝ)) :
    ⟪W1p.gradient u, rotate.compLpL 2 μ (W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ))⟫_ℝ =
      0 := by
  let v := W1p.ofTestFunctionₗ volume D 2 φ
  have hpair (a b : ℂ) : Integrable
      (fun z ↦ ⟪W1p.gradient u z, a⟫_ℝ * ⟪W1p.gradient v z, b⟫_ℝ) μ := by
    have h := ((innerSL ℝ a).comp_memLp (W1p.gradient u)).integrable_mul
      ((innerSL ℝ b).comp_memLp (W1p.gradient v))
    convert h using 1
    funext z
    -- Unbundle the pointwise product of the two composed scalar functions.
    change _ = ⟪a, W1p.gradient u z⟫_ℝ * ⟪b, W1p.gradient v z⟫_ℝ
    rw [real_inner_comm a, real_inner_comm b]
  have htest (a b : ℂ) :
      ∫ z, ⟪W1p.gradient u z, a⟫_ℝ * ⟪W1p.gradient v z, b⟫_ℝ ∂μ =
        -(∫ z, lineDeriv ℝ (TestFunction.lineDerivCLM ℝ (k := ⊤) b φ) z a * W1p.value u z ∂μ) := by
    let ψ : 𝓓(D, ℝ) := TestFunction.lineDerivCLM ℝ (k := ⊤) b φ
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp) : ContDiff ℝ 1 ψ) one_ne_zero
    have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤) u
      hK ψ.hasCompactSupport ψ.tsupport_subset a
    rw [hibp, neg_neg]
    apply integral_congr_ae
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with z hz
    have hgrad : W1p.gradient v z = ∇ (φ : ℂ → ℝ) z := by
      simpa only [v, W1p.gradient_ofTestFunctionₗ] using hz
    rw [hgrad, TestFunction.lineDerivCLM_apply_of_le le_top, TestFunction.lineDeriv_eq_fderiv,
      ← inner_gradient_left, mul_comm]
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z, ⟪W1p.gradient u z, rotate (W1p.gradient v z)⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [rotate.coeFn_compLpL (W1p.gradient v)] with z hz
      rw [hz]
    _ = (∫ z, ⟪W1p.gradient u z, Complex.I⟫_ℝ * ⟪W1p.gradient v z, 1⟫_ℝ ∂μ) -
        ∫ z, ⟪W1p.gradient u z, 1⟫_ℝ * ⟪W1p.gradient v z, Complex.I⟫_ℝ ∂μ := by
      simp_rw [real_inner_rotate]
      exact integral_sub (hpair Complex.I 1) (hpair 1 Complex.I)
    _ = 0 := by
      rw [htest, htest]
      exact sub_eq_zero.mpr (congrArg (fun g : ℂ → ℝ ↦ - ∫ z, g z * W1p.value u z ∂μ)
        (funext fun z ↦ by
          simpa only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
            TestFunction.lineDeriv_lineDerivOp_comm φ (1 : ℂ) Complex.I z))

private theorem gradient_inner_rotate (u : H) (v : W1p0 volume D 2) :
    ⟪W1p.gradient u, rotate.compLpL 2 μ (W1p.gradient (v : H))⟫_ℝ = 0 := by
  have hgrad : Continuous (W1p.gradient : H → Lp ℂ 2 μ) := by
    have h : (W1p.gradientL : H → Lp ℂ 2 μ) = W1p.gradient :=
      funext W1p.gradientL_apply
    rw [← h]
    exact (W1p.gradientL : H →L[ℝ] Lp ℂ 2 μ).continuous
  have hcont : Continuous (fun w : H ↦
      ⟪W1p.gradient u, rotate.compLpL 2 μ (W1p.gradient w)⟫_ℝ) :=
    continuous_const.inner ((rotate.compLpL 2 μ).continuous.comp hgrad)
  have hclosed : IsClosed {w : H |
      ⟪W1p.gradient u, rotate.compLpL 2 μ (W1p.gradient w)⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  exact w1p0Submodule_subset_of_isClosed hclosed (gradient_inner_rotate_test u) v.property

private theorem norm_rotateLp (g : Lp ℂ 2 μ) : ‖rotate.compLpL 2 μ g‖ = ‖g‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [rotate.coeFn_compLpL g] with z hz
  rw [hz, rotate_apply, norm_mul, Complex.norm_I, one_mul]

/-- The `L²` energy of the disc operator is one quarter of the sum of the energies of the
real and imaginary weak gradients. -/
theorem sobolevConjWirtingerL_energy (u : X) :
    4 * ‖sobolevConjWirtingerL u‖ ^ 2 =
      ‖W1p.gradient u.1‖ ^ 2 + ‖W1p.gradient (u.2 : H)‖ ^ 2 := by
  have h :
      sobolevConjWirtingerL u =
        (2 : ℝ)⁻¹ • (W1p.gradient u.1 + rotate.compLpL 2 μ (W1p.gradient (u.2 : H))) := by
    simp [sobolevConjWirtingerL, imaginaryL]
  rw [h, norm_smul, mul_pow, norm_add_sq_real, gradient_inner_rotate, norm_rotateLp]
  norm_num
  ring

private theorem sobolevConjWirtingerL_apply (u : X) :
    sobolevConjWirtingerL u =
      (2 : ℝ)⁻¹ • (W1p.gradient u.1 + rotate.compLpL 2 μ (W1p.gradient (u.2 : H))) := by
  simp [sobolevConjWirtingerL, imaginaryL]

/-- A representative of the disc operator is the indicated combination of the weak gradients. -/
theorem sobolevConjWirtingerL_apply_ae (u : X) :
    sobolevConjWirtingerL u =ᵐ[μ]
      fun z ↦ (2 : ℝ)⁻¹ • (W1p.gradient u.1 z + Complex.I * W1p.gradient (u.2 : H) z) := by
  let g := W1p.gradient u.1
  let h := W1p.gradient (u.2 : H)
  let j := rotate.compLpL 2 μ h
  rw [sobolevConjWirtingerL_apply]
  filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (g + j), Lp.coeFn_add g j, rotate.coeFn_compLpL h]
    with z h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, rotate_apply]

/-- The bundled operator represents the distributional conjugate Wirtinger derivative of the
complex section obtained from the two value components. -/
theorem sobolevConjWirtingerL_hasWeakConjWirtingerDerivOn (u : X) :
    HasWeakConjWirtingerDerivOn volume D
      (fun z ↦ (W1p.value u.1 z : ℂ) + (W1p.value (u.2 : H) z : ℂ) * Complex.I)
      (sobolevConjWirtingerL u) := by
  let d : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    Complex.ofRealCLM.comp (innerSL ℝ (W1p.gradient u.1 z)) +
      (Complex.I • Complex.ofRealCLM).comp (innerSL ℝ (W1p.gradient (u.2 : H) z))
  have hRe := (W1p.hasWeakFDerivOn u.1).clm_comp Complex.ofRealCLM
  have hIm := (W1p.hasWeakFDerivOn (u.2 : H)).clm_comp (Complex.I • Complex.ofRealCLM)
  have h : HasWeakFDerivOn volume D
      (fun z ↦ (W1p.value u.1 z : ℂ) + (W1p.value (u.2 : H) z : ℂ) * Complex.I) d := by
    simpa only [d, Pi.add_def, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul, mul_comm Complex.I]
      using hRe.add hIm
  apply h.hasWeakConjWirtingerDerivOn.congr_ae_deriv
  filter_upwards [sobolevConjWirtingerL_apply_ae u] with z hz
  rw [hz]
  apply Complex.ext <;>
    simp [d, innerSL_apply_apply, Complex.mul_re, Complex.mul_im,
      smul_eq_mul, Complex.inv_re, Complex.inv_im] <;> ring

private theorem norm_zeroTrace_le (v : W1p0 volume D 2) :
    ‖(v : H)‖ ≤ 2 * ‖W1p.gradient (v : H)‖ := by
  have h := W1p.norm_value_le_mul_norm_gradient_of_eq_ball
    one_pos (coe_unitBallOpens ℂ) v.property
  linarith [W1p.norm_le_norm_value_add_norm_gradient (v : H)]

private theorem disc_bounded : Bornology.IsBounded (D : Set ℂ) := by
  simp only [coe_unitBallOpens, isBounded_ball]

local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 disc_bounded.measure_lt_top.ne

private theorem disc_volume_ne_zero : volume (D : Set ℂ) ≠ 0 :=
  (unitBallOpens ℂ).isOpen.measure_ne_zero volume ⟨0, by simp⟩

private theorem disc_realVolume_ne_zero : volume.real (D : Set ℂ) ≠ 0 :=
  (measureReal_ne_zero_iff disc_bounded.measure_lt_top.ne).2 disc_volume_ne_zero

private theorem exists_norm_meanZero_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H, W1p.integralL u = 0 → ‖u‖ ≤ C * ‖W1p.gradient u‖ := by
  let C := volume.real (D : Set ℂ) * diam (D : Set ℂ) ^ (finrank ℝ ℂ + 1) /
    volume.real (D : Set ℂ)
  have hC : 0 ≤ C := by positivity
  refine ⟨C + 1, by positivity, fun u hu ↦ ?_⟩
  have hp := W1p.eLpNorm_value_sub_setAverage_le_of_convex (convex_unitBallOpens ℂ)
    disc_bounded subset_rfl disc_volume_ne_zero u
  rw [W1p.integralL_apply] at hu
  simp only [setAverage_eq, hu, smul_zero, sub_zero] at hp
  have hv : ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
    rw [Lp.norm_def, ← toReal_eNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) ?_
    simpa only [C, coe_unitBallOpens] using hp
  linarith [W1p.norm_le_norm_value_add_norm_gradient u]

private theorem exists_norm_sobolevConjWirtingerL_le_of_meanZero :
    ∃ K : ℝ≥0, ∀ w : X, W1p.integralL w.1 = 0 →
      ‖w‖ ≤ K * ‖sobolevConjWirtingerL w‖ := by
  obtain ⟨C, hC, hp⟩ := exists_norm_meanZero_le
  let K : ℝ≥0 := ⟨2 * max C 2, by positivity⟩
  have hK : (K : ℝ) = 2 * max C 2 := rfl
  refine ⟨K, fun w hmean ↦ ?_⟩
  rw [hK]
  have he := sobolevConjWirtingerL_energy w
  have h₁ : ‖W1p.gradient w.1‖ ≤ 2 * ‖sobolevConjWirtingerL w‖ := by
    nlinarith [sq_nonneg ‖W1p.gradient (w.2 : H)‖, norm_nonneg (sobolevConjWirtingerL w)]
  have h₂ : ‖W1p.gradient (w.2 : H)‖ ≤ 2 * ‖sobolevConjWirtingerL w‖ := by
    nlinarith [sq_nonneg ‖W1p.gradient w.1‖, norm_nonneg (sobolevConjWirtingerL w)]
  rw [Prod.norm_def, max_le_iff]
  constructor
  · calc
      ‖w.1‖ ≤ C * ‖W1p.gradient w.1‖ := hp _ hmean
      _ ≤ max C 2 * (2 * ‖sobolevConjWirtingerL w‖) :=
        mul_le_mul (le_max_left _ _) h₁ (norm_nonneg _) (hC.trans (le_max_left _ _))
      _ = _ := by ring
  · calc
      ‖w.2‖ ≤ 2 * ‖W1p.gradient (w.2 : H)‖ := norm_zeroTrace_le w.2
      _ ≤ max C 2 * (2 * ‖sobolevConjWirtingerL w‖) :=
        mul_le_mul (le_max_right _ _) h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem isClosed_range_sobolevConjWirtingerL :
    IsClosed (Set.range sobolevConjWirtingerL) := by
  obtain ⟨K, hK⟩ := exists_norm_sobolevConjWirtingerL_le_of_meanZero
  let mean : X →L[ℝ] ℝ :=
    W1p.integralL.comp (ContinuousLinearMap.fst ℝ H (W1p0 volume D 2))
  have : CompleteSpace mean.ker := mean.isClosed_ker.completeSpace_coe
  let T := sobolevConjWirtingerL.comp mean.ker.subtypeL
  have hT : UniformContinuous (fun u : mean.ker ↦ sobolevConjWirtingerL (u : X)) :=
    sobolevConjWirtingerL.uniformContinuous.comp uniformContinuous_subtypeVal
  have hanti : AntilipschitzWith K
      (fun u : mean.ker ↦ sobolevConjWirtingerL (u : X)) :=
    AntilipschitzWith.of_le_mul_dist fun u v ↦ by
      -- The kernel has the distance inherited from the product, and `T` is its restriction.
      change dist (u : X) (v : X) ≤ K * dist (T u) (T v)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hK _ (LinearMap.mem_ker.mp (u - v).property)
  have hclosed := hanti.isClosed_range hT
  convert hclosed using 1
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    let c := W1p.integralL u.1 / volume.real (D : Set ℂ)
    have hc : mean (u.1 - W1p.const c, u.2) = 0 := by
      simp only [mean, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_sub,
        W1p.integralL_const, c, mul_div_cancel₀ _ disc_realVolume_ne_zero, sub_self]
    refine ⟨⟨_, LinearMap.mem_ker.mpr hc⟩, ?_⟩
    simp [sobolevConjWirtingerL_apply, W1p.gradient_sub]
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

/-- The kernel consists of the real constants. -/
theorem sobolevConjWirtingerL_eq_zero_iff (u : X) :
    sobolevConjWirtingerL u = 0 ↔ ∃ c : ℝ, u = (W1p.const c, 0) := by
  constructor
  · intro hu
    have he := sobolevConjWirtingerL_energy u
    have h₁ : W1p.gradient u.1 = 0 := by
      rw [← norm_eq_zero]
      simp [hu] at he
      nlinarith [sq_nonneg ‖W1p.gradient (u.2 : H)‖]
    have h₂ : W1p.gradient (u.2 : H) = 0 := by
      rw [← norm_eq_zero]
      simp [hu, h₁] at he
      simpa using he.symm
    obtain ⟨c, hc⟩ := W1p.exists_eq_const_of_gradient_eq_zero
      (convex_unitBallOpens ℂ).isPreconnected h₁
    have hv := norm_zeroTrace_le u.2
    rw [h₂, norm_zero, mul_zero, norm_le_zero_iff] at hv
    exact ⟨c, Prod.ext hc (Subtype.ext hv)⟩
  · rintro ⟨c, hc⟩
    rw [hc]
    simp [sobolevConjWirtingerL_apply]

private theorem exists_sobolev_of_continuous_derivative {g : ℂ → ℝ}
    {dg : ℂ → ℂ →L[ℝ] ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hdg : ContinuousOn dg (closedBall 0 1))
    (hder : ∀ z ∈ D, HasFDerivAt g (dg z) z) :
    ∃ w : H, W1p.value w =ᵐ[μ] g ∧ W1p.gradient w =ᵐ[μ] ∇ g := by
  have hsubset : (D : Set ℂ) ⊆ closedBall 0 1 := by
    simpa only [coe_unitBallOpens] using (ball_subset_closedBall : ball (0 : ℂ) 1 ⊆ closedBall 0 1)
  have hC : ContDiffOn ℝ 1 g D := by
    rw [← zero_add (1 : WithTop ℕ∞),
      contDiffOn_succ_iff_fderiv_of_isOpen (unitBallOpens ℂ).isOpen]
    refine ⟨fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hdg.mono hsubset).congr fun z hz ↦ (hder z hz).fderiv
  let G : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (dg z)
  have hG : ContinuousOn G (closedBall 0 1) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn hdg
  have hG' : MemLp G 2 μ :=
    hG.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      (unitBallOpens ℂ).isOpen.measurableSet hsubset 2
  have hgrad : MemLp (∇ g) 2 μ := by
    refine hG'.ae_eq ?_
    filter_upwards [ae_restrict_mem (unitBallOpens ℂ).isOpen.measurableSet] with z hz
    apply (InnerProductSpace.toDual ℝ ℂ).injective
    rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply]
    exact (hder z hz).fderiv.symm
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn hC
    (hg.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      (unitBallOpens ℂ).isOpen.measurableSet hsubset 2) hgrad

private theorem exists_sobolevConjWirtingerL_eq_of_holderOnWith
    {C : ℝ≥0} {f : ℂ → ℂ} (hf : HolderOnWith C (1 / 2) f (closedBall 0 1)) :
    ∃ w : X, sobolevConjWirtingerL w =ᵐ[μ] f := by
  obtain ⟨u, ⟨K, huH⟩, hud, ⟨u', K', hu'H, hu'⟩, hubar, hub⟩ :=
    exists_conjWirtingerDeriv_eq_and_eq_zpow_mul_conj_of_holderOnWith (k := 0)
      (by omega) (by norm_num) (by norm_num) hf
  have hu := huH.continuousOn (by norm_num)
  have hDu := hu'H.continuousOn (by norm_num)
  have hder (z : ℂ) (hz : z ∈ D) : HasFDerivAt u (u' z) z := by
    have hz' := mem_unitBallOpens_iff_mem_ball.mp hz
    rw [← hu' z hz']
    exact ((hud z hz').differentiableAt (isOpen_ball.mem_nhds hz')).hasFDerivAt
  have hre (z : ℂ) (hz : z ∈ D) :
      HasFDerivAt (fun a ↦ (u a).re) (Complex.reCLM.comp (u' z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hder z hz)
  have him (z : ℂ) (hz : z ∈ D) :
      HasFDerivAt (fun a ↦ (u a).im) (Complex.imCLM.comp (u' z)) z :=
    Complex.imCLM.hasFDerivAt.comp z (hder z hz)
  have hRe : ContinuousOn (fun z ↦ (u z).re) (closedBall 0 1) :=
    Complex.continuous_re.comp_continuousOn hu
  have hIm : ContinuousOn (fun z ↦ (u z).im) (closedBall 0 1) :=
    Complex.continuous_im.comp_continuousOn hu
  obtain ⟨a, -, hga⟩ := exists_sobolev_of_continuous_derivative hRe
    (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) Complex.reCLM).continuous.comp_continuousOn hDu) hre
  obtain ⟨b, hb, hgb⟩ := exists_sobolev_of_continuous_derivative hIm
    (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) Complex.imCLM).continuous.comp_continuousOn hDu) him
  have hb₀ : b ∈ w1p0Submodule volume D 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) disc_bounded
      (by simpa only [closure_unitBallOpens] using hIm) ?_ hb
    intro z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := by
      simpa only [coe_unitBallOpens, frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hz
    have h := congrArg Complex.im (hub z hz')
    simp at h
    linarith
  let w : X := ⟨a, ⟨b, hb₀⟩⟩
  refine ⟨w, ?_⟩
  filter_upwards [sobolevConjWirtingerL_apply_ae w, hga, hgb,
    ae_restrict_mem (unitBallOpens ℂ).isOpen.measurableSet] with z he hza hzb hz
  rw [he]
  dsimp only [w]
  rw [hza, hzb, ← hubar z (mem_unitBallOpens_iff_mem_ball.mp hz), conjWirtingerDeriv_apply,
    (hder z hz).fderiv]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, smul_eq_mul, re_gradient_eq_fderiv_apply_one,
      im_gradient_eq_fderiv_apply_I,
      (hre z hz).fderiv, (him z hz).fderiv, Complex.inv_re, Complex.inv_im] <;> ring

private theorem denseRange_discTestFunction :
    DenseRange (TestFunction.ambientToLp ℝ 2 μ : 𝓓(D, ℂ) →L[ℝ] Lp ℂ 2 μ) := by
  let ν := volume.comap ((↑) : (D : Set ℂ) → ℂ)
  have : ν.Regular := Measure.Regular.comap' volume
    (unitBallOpens ℂ).isOpen.isOpenEmbedding_subtypeVal
  let e : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 ν :=
    Lp.comapSubtypeEquivₗᵢ ℝ volume (unitBallOpens ℂ).isOpen.measurableSet
  have he (φ : 𝓓(D, ℂ)) :
      e (TestFunction.ambientToLp ℝ 2 μ φ) = TestFunction.toLp 2 ν φ := by
    apply Lp.ext
    exact (Lp.coeFn_comapSubtypeEquivₗᵢ (unitBallOpens ℂ).isOpen.measurableSet _).trans
      (((measurePreserving_subtypeVal (μa := volume)
        (unitBallOpens ℂ).isOpen.measurableSet).quasiMeasurePreserving.ae_eq_comp
        (TestFunction.coeFn_ambientToLp φ)).trans (TestFunction.coeFn_toLp φ).symm)
  have hd : DenseRange (TestFunction.toLp 2 ν : 𝓓(D, ℂ) →L[ℝ] Lp ℂ 2 ν) :=
    TestFunction.denseRange_toLp (by simp)
  have h := e.symm.surjective.denseRange.comp hd e.symm.continuous
  convert h using 1
  ext φ
  rw [Function.comp_apply, ← he, e.symm_apply_apply]

/-- The real-trace Sobolev disc operator is onto complex `L²`. -/
theorem sobolevConjWirtingerL_surjective : Function.Surjective sobolevConjWirtingerL := by
  have hh : Set.range (TestFunction.ambientToLp ℝ 2 μ : 𝓓(D, ℂ) →L[ℝ] Lp ℂ 2 μ) ⊆
      Set.range sobolevConjWirtingerL := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨C, hφ⟩ := (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.exists_holderOnWith
      (convex_closedBall 0 1) (isCompact_closedBall 0 1) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    obtain ⟨u, hu⟩ := exists_sobolevConjWirtingerL_eq_of_holderOnWith hφ
    exact ⟨u, Lp.ext (hu.trans (TestFunction.coeFn_ambientToLp φ).symm)⟩
  have hd' : Dense (Set.range sobolevConjWirtingerL) := Dense.mono hh denseRange_discTestFunction
  have hd := hd'.closure_eq
  rw [isClosed_range_sobolevConjWirtingerL.closure_eq] at hd
  exact Set.range_eq_univ.mp hd

/-- The real constants give a one-dimensional kernel. The equivalence reads the mean of the real
part of a section. -/
def sobolevConjWirtingerKerEquiv : sobolevConjWirtingerL.ker ≃ₗ[ℝ] ℝ := by
  let K := sobolevConjWirtingerL.ker
  let f : K →ₗ[ℝ] ℝ := (volume.real (D : Set ℂ))⁻¹ •
    (W1p.integralL.toLinearMap.comp
      ((ContinuousLinearMap.fst ℝ H (W1p0 volume D 2)).toLinearMap.comp K.subtype))
  have hconst (u : K) (c : ℝ) (hu : (u : X) = (W1p.const c, 0)) :
      f u = c := by
    simp only [f, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_fst', hu, W1p.integralL_const,
      ← mul_assoc, inv_mul_cancel₀ disc_realVolume_ne_zero, one_mul]
  have hnormalize (u : K) : ∃ c : ℝ, (u : X) = (W1p.const c, 0) :=
    (sobolevConjWirtingerL_eq_zero_iff _).mp (LinearMap.mem_ker.mp u.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w hvw
    obtain ⟨c, hc⟩ := hnormalize v
    obtain ⟨d, hd⟩ := hnormalize w
    rw [hconst v c hc, hconst w d hd] at hvw
    exact Subtype.ext (hc.trans (hvw ▸ hd.symm))
  · intro c
    let u : K := ⟨(W1p.const c, 0),
      LinearMap.mem_ker.mpr ((sobolevConjWirtingerL_eq_zero_iff _).mpr ⟨c, rfl⟩)⟩
    exact ⟨u, hconst u c rfl⟩

/-- The kernel equivalence reads the normalized integral of the real component. -/
theorem sobolevConjWirtingerKerEquiv_apply (u : sobolevConjWirtingerL.ker) :
    sobolevConjWirtingerKerEquiv u =
      (volume.real (D : Set ℂ))⁻¹ * ∫ z in D, W1p.value (u : X).1 z := by
  rw [← W1p.integralL_apply]
  rfl

/-- The inverse kernel equivalence gives the constant section with the chosen real value. -/
@[simp]
theorem coe_sobolevConjWirtingerKerEquiv_symm_apply (c : ℝ) :
    ((sobolevConjWirtingerKerEquiv.symm c : sobolevConjWirtingerL.ker) : X) = (W1p.const c, 0) := by
  let v : sobolevConjWirtingerL.ker := ⟨(W1p.const c, 0),
    LinearMap.mem_ker.mpr ((sobolevConjWirtingerL_eq_zero_iff _).mpr ⟨c, rfl⟩)⟩
  have hv : sobolevConjWirtingerKerEquiv v = c := by
    rw [sobolevConjWirtingerKerEquiv_apply, ← W1p.integralL_apply]
    simp only [v, W1p.integralL_const, ← mul_assoc,
      inv_mul_cancel₀ disc_realVolume_ne_zero, one_mul]
  have he : sobolevConjWirtingerKerEquiv.symm c = v :=
    sobolevConjWirtingerKerEquiv.injective (by rw [LinearEquiv.apply_symm_apply, hv])
  exact congrArg Subtype.val he

/-- The real-trace Sobolev disc operator is Fredholm. -/
theorem isFredholm_sobolevConjWirtingerL : sobolevConjWirtingerL.IsFredholm := by
  have : FiniteDimensional ℝ sobolevConjWirtingerL.ker :=
    sobolevConjWirtingerKerEquiv.symm.finiteDimensional
  exact ContinuousLinearMap.IsFredholm.of_surjective (K := ℝ) (E := X)
    (F := Lp ℂ 2 μ) (T := sobolevConjWirtingerL) sobolevConjWirtingerL_surjective

/-- The real Fredholm index of the real-trace Sobolev disc operator is `1`. -/
theorem sobolevConjWirtingerL_index : sobolevConjWirtingerL.index = 1 := by
  rw [sobolevConjWirtingerL.index_of_surjective sobolevConjWirtingerL_surjective,
    sobolevConjWirtingerKerEquiv.finrank_eq, finrank_self]
  rfl

end TauCeti.UnitDisc
