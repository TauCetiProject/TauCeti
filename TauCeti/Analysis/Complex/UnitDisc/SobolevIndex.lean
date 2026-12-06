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
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Holder
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.RotatedGradient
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
`I` (`TauCeti.W1p.inner_gradient_compLpL_I_smul_gradient_eq_zero`). The
resulting energy identity and Poincaré inequalities give closed range on taking the real part
with zero mean. The Hölder disc problem supplies solutions for a dense class of right-hand sides.
The full operator is surjective, its kernel is the real constants, and its real Fredholm index
is one.

## Main declarations

* `TauCeti.sobolevConjWirtingerDerivL`: the real-trace operator and its weak derivative
  interpretation in `TauCeti.hasWeakConjWirtingerDerivOn_sobolevConjWirtingerDerivL`.
* `TauCeti.four_mul_norm_sobolevConjWirtingerDerivL_sq`: the `L²` energy identity.
* `TauCeti.sobolevConjWirtingerDerivL_surjective`,
  `TauCeti.sobolevConjWirtingerDerivKerEquiv` and
  `TauCeti.index_sobolevConjWirtingerDerivL`: solvability, kernel and index.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS,
  Theorem C.1.10 (i) and (ii), proved as Theorem C.2.3: this file is the disc model with real
  boundary condition.
-/

public section

noncomputable section

open Complex Module MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

local notation "D" => unitBallOpens ℂ
local notation "μ" => volume.restrict (D : Set ℂ)
local notation "H" => W1p volume D 2

local notation "X" => (H × W1p0 volume D 2)

/-- Multiplication by `I`, as a real-linear map. -/
private abbrev rotate : ℂ →L[ℝ] ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ ℂ

private def imaginaryL : X →L[ℝ] H :=
  (w1p0Submodule volume D 2).toSubmodule.subtypeL.comp
    (ContinuousLinearMap.snd ℝ H (W1p0 volume D 2))

/-- The conjugate Wirtinger derivative of a real-trace Sobolev section, with the standard
factor `1 / 2`. -/
def sobolevConjWirtingerDerivL : X →L[ℝ] Lp ℂ 2 μ :=
  (2 : ℝ)⁻¹ • (W1p.gradientL.comp (ContinuousLinearMap.fst ℝ H (W1p0 volume D 2)) +
    (rotate.compLpL 2 μ).comp (W1p.gradientL.comp imaginaryL))

private theorem rotate_apply (z : ℂ) : rotate z = Complex.I * z := by
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

private theorem isometry_rotate : Isometry rotate :=
  AddMonoidHomClass.isometry_of_norm rotate fun z ↦ by
    rw [rotate_apply, norm_mul, Complex.norm_I, one_mul]

private theorem sobolevConjWirtingerDerivL_apply (u : X) :
    sobolevConjWirtingerDerivL u =
      (2 : ℝ)⁻¹ • (W1p.gradient u.1 + rotate.compLpL 2 μ (W1p.gradient (u.2 : H))) := by
  simp [sobolevConjWirtingerDerivL, imaginaryL]

/-- The coordinates of `(1 / 2) (a + I b)`. -/
private theorem re_two_inv_smul_add_I_mul (a b : ℂ) :
    ((2 : ℝ)⁻¹ • (a + Complex.I * b)).re = (a.re - b.im) / 2 := by
  simp [Complex.real_smul]
  ring

private theorem im_two_inv_smul_add_I_mul (a b : ℂ) :
    ((2 : ℝ)⁻¹ • (a + Complex.I * b)).im = (a.im + b.re) / 2 := by
  simp [Complex.real_smul]
  ring

/-- The `L²` energy of the disc operator is one quarter of the sum of the energies of the
real and imaginary weak gradients. -/
theorem four_mul_norm_sobolevConjWirtingerDerivL_sq (u : X) :
    4 * ‖sobolevConjWirtingerDerivL u‖ ^ 2 =
      ‖W1p.gradient u.1‖ ^ 2 + ‖W1p.gradient (u.2 : H)‖ ^ 2 := by
  have hrot : ‖rotate.compLpL 2 μ (W1p.gradient (u.2 : H))‖ = ‖W1p.gradient (u.2 : H)‖ :=
    rotate.norm_compLp_of_isometry isometry_rotate _
  have hinner : ⟪W1p.gradient u.1, rotate.compLpL 2 μ (W1p.gradient (u.2 : H))⟫_ℝ = 0 :=
    W1p.inner_gradient_compLpL_I_smul_gradient_eq_zero u.1 u.2
  rw [sobolevConjWirtingerDerivL_apply, norm_smul, mul_pow, norm_add_sq_real, hinner,
    hrot, Real.norm_of_nonneg (by norm_num)]
  ring

/-- A representative of the disc operator is the indicated combination of the weak gradients. -/
theorem sobolevConjWirtingerDerivL_apply_ae (u : X) :
    sobolevConjWirtingerDerivL u =ᵐ[μ]
      fun z ↦ (2 : ℝ)⁻¹ • (W1p.gradient u.1 z + Complex.I * W1p.gradient (u.2 : H) z) := by
  let g := W1p.gradient u.1
  let h := W1p.gradient (u.2 : H)
  let j := rotate.compLpL 2 μ h
  rw [sobolevConjWirtingerDerivL_apply]
  filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (g + j), Lp.coeFn_add g j, rotate.coeFn_compLpL h]
    with z h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, rotate_apply]

/-- The bundled operator represents the distributional conjugate Wirtinger derivative of the
complex section obtained from the two value components. -/
theorem hasWeakConjWirtingerDerivOn_sobolevConjWirtingerDerivL (u : X) :
    HasWeakConjWirtingerDerivOn volume D
      (fun z ↦ (W1p.value u.1 z : ℂ) + (W1p.value (u.2 : H) z : ℂ) * Complex.I)
      (sobolevConjWirtingerDerivL u) := by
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
  filter_upwards [sobolevConjWirtingerDerivL_apply_ae u] with z hz
  rw [hz]
  apply Complex.ext <;>
    simp only [re_two_inv_smul_add_I_mul, im_two_inv_smul_add_I_mul] <;>
    simp [d, Complex.inner] <;> ring

private theorem norm_zeroTrace_le (v : W1p0 volume D 2) :
    ‖(v : H)‖ ≤ 2 * ‖W1p.gradient (v : H)‖ := by
  have h := W1p.norm_value_le_mul_norm_gradient_of_eq_ball
    one_pos (coe_unitBallOpens ℂ) v.property
  linarith [W1p.norm_le_norm_value_add_norm_gradient (v : H)]

local instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.2 (isBounded_unitBallOpens ℂ).measure_lt_top.ne

private theorem disc_realVolume_ne_zero : volume.real (D : Set ℂ) ≠ 0 :=
  (measureReal_ne_zero_iff (isBounded_unitBallOpens ℂ).measure_lt_top.ne).2
    (measure_unitBallOpens_ne_zero ℂ volume)

private theorem exists_norm_sobolevConjWirtingerDerivL_le_of_meanZero :
    ∃ K : ℝ≥0, ∀ w : X, W1p.integralL w.1 = 0 →
      ‖w‖ ≤ K * ‖sobolevConjWirtingerDerivL w‖ := by
  obtain ⟨C, hC, hp⟩ := W1p.exists_norm_le_mul_norm_gradient_of_integralL_eq_zero_of_convex
    (mu := volume) (p := 2) (convex_unitBallOpens ℂ) (isBounded_unitBallOpens ℂ)
  let K : ℝ≥0 := ⟨2 * max C 2, by positivity⟩
  have hK : (K : ℝ) = 2 * max C 2 := rfl
  refine ⟨K, fun w hmean ↦ ?_⟩
  rw [hK]
  have he := four_mul_norm_sobolevConjWirtingerDerivL_sq w
  have h₁ : ‖W1p.gradient w.1‖ ≤ 2 * ‖sobolevConjWirtingerDerivL w‖ := by
    nlinarith [sq_nonneg ‖W1p.gradient (w.2 : H)‖, norm_nonneg (sobolevConjWirtingerDerivL w)]
  have h₂ : ‖W1p.gradient (w.2 : H)‖ ≤ 2 * ‖sobolevConjWirtingerDerivL w‖ := by
    nlinarith [sq_nonneg ‖W1p.gradient w.1‖, norm_nonneg (sobolevConjWirtingerDerivL w)]
  rw [Prod.norm_def, max_le_iff]
  constructor
  · calc
      ‖w.1‖ ≤ C * ‖W1p.gradient w.1‖ := hp _ hmean
      _ ≤ max C 2 * (2 * ‖sobolevConjWirtingerDerivL w‖) :=
        mul_le_mul (le_max_left _ _) h₁ (norm_nonneg _) (hC.trans (le_max_left _ _))
      _ = _ := by ring
  · calc
      ‖w.2‖ ≤ 2 * ‖W1p.gradient (w.2 : H)‖ := norm_zeroTrace_le w.2
      _ ≤ max C 2 * (2 * ‖sobolevConjWirtingerDerivL w‖) :=
        mul_le_mul (le_max_right _ _) h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem isClosed_range_sobolevConjWirtingerDerivL :
    IsClosed (Set.range sobolevConjWirtingerDerivL) := by
  obtain ⟨K, hK⟩ := exists_norm_sobolevConjWirtingerDerivL_le_of_meanZero
  let mean : X →L[ℝ] ℝ :=
    W1p.integralL.comp (ContinuousLinearMap.fst ℝ H (W1p0 volume D 2))
  have : CompleteSpace mean.ker := mean.isClosed_ker.completeSpace_coe
  let T := sobolevConjWirtingerDerivL.comp mean.ker.subtypeL
  have hT : UniformContinuous (fun u : mean.ker ↦ sobolevConjWirtingerDerivL (u : X)) :=
    sobolevConjWirtingerDerivL.uniformContinuous.comp uniformContinuous_subtypeVal
  have hanti : AntilipschitzWith K
      (fun u : mean.ker ↦ sobolevConjWirtingerDerivL (u : X)) :=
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
    simp [sobolevConjWirtingerDerivL_apply, W1p.gradient_sub]
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

/-- The kernel consists of the real constants. -/
theorem sobolevConjWirtingerDerivL_eq_zero_iff (u : X) :
    sobolevConjWirtingerDerivL u = 0 ↔ ∃ c : ℝ, u = (W1p.const c, 0) := by
  constructor
  · intro hu
    have he := four_mul_norm_sobolevConjWirtingerDerivL_sq u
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
    simp [sobolevConjWirtingerDerivL_apply]

/-- A real-linear reading `ℓ ∘ u` of a map `u` that is `C¹` on the disc, with value and
derivative continuous up to the circle, is in `W^{1,2}` of the disc with its classical
gradient. -/
private theorem exists_w1p_clm_comp (ℓ : ℂ →L[ℝ] ℝ) {u : ℂ → ℂ} {u' : ℂ → ℂ →L[ℝ] ℂ}
    (hu : ContinuousOn u (closedBall 0 1)) (hDu : ContinuousOn u' (closedBall 0 1))
    (hder : ∀ z ∈ D, HasFDerivAt u (u' z) z) :
    ∃ a : H, W1p.value a =ᵐ[μ] (fun z ↦ ℓ (u z)) ∧
      W1p.gradient a =ᵐ[μ] ∇ (fun z ↦ ℓ (u z)) := by
  have hDc : IsCompact (closure (D : Set ℂ)) := by
    simpa only [closure_unitBallOpens] using isCompact_closedBall (0 : ℂ) 1
  exact W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure hDc
    (by rw [closure_unitBallOpens]; exact ℓ.continuous.comp_continuousOn hu)
    (by rw [closure_unitBallOpens]
        exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) ℓ).continuous.comp_continuousOn hDu)
    fun z hz ↦ ℓ.hasFDerivAt.comp z (hder z hz)

private theorem exists_sobolevConjWirtingerDerivL_eq_of_holderOnWith
    {C : ℝ≥0} {f : ℂ → ℂ} (hf : HolderOnWith C (1 / 2) f (closedBall 0 1)) :
    ∃ w : X, sobolevConjWirtingerDerivL w =ᵐ[μ] f := by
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
  obtain ⟨a, -, hga⟩ := exists_w1p_clm_comp Complex.reCLM hu hDu hder
  obtain ⟨b, hb, hgb⟩ := exists_w1p_clm_comp Complex.imCLM hu hDu hder
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hga hb hgb
  have hIm : ContinuousOn (fun z ↦ (u z).im) (closedBall 0 1) :=
    Complex.continuous_im.comp_continuousOn hu
  have hb₀ : b ∈ w1p0Submodule volume D 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) (isBounded_unitBallOpens ℂ)
      (by simpa only [closure_unitBallOpens] using hIm) ?_ hb
    intro z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := by rwa [frontier_unitBallOpens] at hz
    have h := congrArg Complex.im (hub z hz')
    simp only [zpow_ofNat, pow_zero, one_mul, conj_im] at h
    linarith
  let w : X := ⟨a, ⟨b, hb₀⟩⟩
  refine ⟨w, ?_⟩
  filter_upwards [sobolevConjWirtingerDerivL_apply_ae w, hga, hgb,
    ae_restrict_mem (unitBallOpens ℂ).isOpen.measurableSet] with z he hza hzb hz
  rw [he]
  dsimp only [w]
  rw [hza, hzb, ← hubar z (mem_unitBallOpens_iff_mem_ball.mp hz), conjWirtingerDeriv_apply,
    (hder z hz).fderiv]
  apply Complex.ext <;>
    simp only [re_two_inv_smul_add_I_mul, im_two_inv_smul_add_I_mul] <;>
    simp [re_gradient_eq_fderiv_apply_one, im_gradient_eq_fderiv_apply_I, (hre z hz).fderiv,
      (him z hz).fderiv] <;> ring

/-- The real-trace Sobolev disc operator is onto complex `L²`. -/
theorem sobolevConjWirtingerDerivL_surjective : Function.Surjective sobolevConjWirtingerDerivL := by
  have hh : Set.range (TestFunction.ambientToLp ℝ 2 μ : 𝓓(D, ℂ) →L[ℝ] Lp ℂ 2 μ) ⊆
      Set.range sobolevConjWirtingerDerivL := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨C, hφ⟩ := (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.exists_holderOnWith
      (convex_closedBall 0 1) (isCompact_closedBall 0 1) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    obtain ⟨u, hu⟩ := exists_sobolevConjWirtingerDerivL_eq_of_holderOnWith hφ
    exact ⟨u, Lp.ext (hu.trans (TestFunction.coeFn_ambientToLp φ).symm)⟩
  have hd' : Dense (Set.range sobolevConjWirtingerDerivL) := Dense.mono hh
    (TestFunction.denseRange_ambientToLp_restrict (by simp))
  have hd := hd'.closure_eq
  rw [isClosed_range_sobolevConjWirtingerDerivL.closure_eq] at hd
  exact Set.range_eq_univ.mp hd

/-- The normalized integral of the real component on the kernel. -/
private def kerMean : sobolevConjWirtingerDerivL.ker →ₗ[ℝ] ℝ :=
  (volume.real (D : Set ℂ))⁻¹ •
    (W1p.integralL.toLinearMap.comp
      ((ContinuousLinearMap.fst ℝ H (W1p0 volume D 2)).toLinearMap.comp
        sobolevConjWirtingerDerivL.ker.subtype))

private theorem kerMean_apply (u : sobolevConjWirtingerDerivL.ker) :
    kerMean u = (volume.real (D : Set ℂ))⁻¹ * W1p.integralL (u : X).1 := by
  simp only [kerMean, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_fst', smul_eq_mul]

/-- The constant section with real value `c` as an element of the kernel. -/
private def constKer (c : ℝ) : sobolevConjWirtingerDerivL.ker :=
  ⟨(W1p.const c, 0),
    LinearMap.mem_ker.mpr ((sobolevConjWirtingerDerivL_eq_zero_iff _).mpr ⟨c, rfl⟩)⟩

private theorem kerMean_of_eq_const {u : sobolevConjWirtingerDerivL.ker} {c : ℝ}
    (hu : (u : X) = (W1p.const c, 0)) : kerMean u = c := by
  rw [kerMean_apply, hu, W1p.integralL_const, ← mul_assoc,
    inv_mul_cancel₀ disc_realVolume_ne_zero, one_mul]

private theorem bijective_kerMean : Function.Bijective kerMean := by
  have hnormalize (u : sobolevConjWirtingerDerivL.ker) : ∃ c : ℝ, (u : X) = (W1p.const c, 0) :=
    (sobolevConjWirtingerDerivL_eq_zero_iff _).mp (LinearMap.mem_ker.mp u.property)
  refine ⟨fun v w hvw ↦ ?_, fun c ↦ ⟨constKer c, kerMean_of_eq_const rfl⟩⟩
  obtain ⟨c, hc⟩ := hnormalize v
  obtain ⟨d, hd⟩ := hnormalize w
  rw [kerMean_of_eq_const hc, kerMean_of_eq_const hd] at hvw
  exact Subtype.ext (hc.trans (hvw ▸ hd.symm))

/-- The real constants give a one-dimensional kernel. The equivalence reads the mean of the real
part of a section. -/
def sobolevConjWirtingerDerivKerEquiv : sobolevConjWirtingerDerivL.ker ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective kerMean bijective_kerMean

/-- The kernel equivalence reads the normalized integral of the real component. -/
theorem sobolevConjWirtingerDerivKerEquiv_apply (u : sobolevConjWirtingerDerivL.ker) :
    sobolevConjWirtingerDerivKerEquiv u =
      (volume.real (D : Set ℂ))⁻¹ * ∫ z in D, W1p.value (u : X).1 z := by
  rw [sobolevConjWirtingerDerivKerEquiv, LinearEquiv.ofBijective_apply, kerMean_apply,
    W1p.integralL_apply]

/-- The inverse kernel equivalence gives the constant section with the chosen real value. -/
@[simp]
theorem coe_sobolevConjWirtingerDerivKerEquiv_symm_apply (c : ℝ) :
    ((sobolevConjWirtingerDerivKerEquiv.symm c : sobolevConjWirtingerDerivL.ker) : X) =
      (W1p.const c, 0) := by
  have he : sobolevConjWirtingerDerivKerEquiv.symm c = constKer c :=
    sobolevConjWirtingerDerivKerEquiv.symm_apply_eq.mpr (kerMean_of_eq_const rfl).symm
  rw [he, constKer]

/-- The real-trace Sobolev disc operator is Fredholm. -/
theorem isFredholm_sobolevConjWirtingerDerivL : sobolevConjWirtingerDerivL.IsFredholm := by
  have : FiniteDimensional ℝ sobolevConjWirtingerDerivL.ker :=
    sobolevConjWirtingerDerivKerEquiv.symm.finiteDimensional
  exact ContinuousLinearMap.IsFredholm.of_surjective (K := ℝ) (E := X)
    (F := Lp ℂ 2 μ) (T := sobolevConjWirtingerDerivL) sobolevConjWirtingerDerivL_surjective

/-- The real Fredholm index of the real-trace Sobolev disc operator is `1`. -/
theorem index_sobolevConjWirtingerDerivL : sobolevConjWirtingerDerivL.index = 1 := by
  rw [sobolevConjWirtingerDerivL.index_of_surjective sobolevConjWirtingerDerivL_surjective,
    sobolevConjWirtingerDerivKerEquiv.finrank_eq, finrank_self, Nat.cast_one]

end TauCeti
