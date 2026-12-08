/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Real and imaginary parts in `Lp` over an `RCLike` field

Every `f : Lp 𝕜 p μ` over a real or complex field `𝕜` decomposes into its real and imaginary parts
in `Lp ℝ p μ` via `RCLike.reCLM.compLp`, `RCLike.imCLM.compLp`, and `RCLike.ofRealCLM.compLp`
(`MeasureTheory.Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM`), and the parts of
`c • f` are computed by `MeasureTheory.Lp.reCLM_compLp_smul` and
`MeasureTheory.Lp.imCLM_compLp_smul`. The maps
`RCLike.reCLM.compLp` and `RCLike.imCLM.compLp` are norm-nonincreasing and
`RCLike.ofRealCLM.compLp` is isometric. Consequently, any `𝕜`-linear map
`T : Lp 𝕜 p μ → Lp 𝕜 q ν` (`1 ≤ q`) that intertwines an operator `T₀ : Lp ℝ p μ → Lp ℝ q ν` of
norm at most `C` along `RCLike.ofRealCLM.compLp` satisfies `‖T f‖ ≤ 2 * C * ‖f‖`
(`TauCeti.norm_apply_le_two_mul_of_compLp_ofRealCLM`).

In `L²` the cast preserves inner products, `⟪f, g⟫_𝕜 = ⟪f, g⟫_ℝ` for real `f` and `g`
(`MeasureTheory.Lp.inner_ofRealCLM_compLp`), and the real and imaginary parts of the inner product
of a cast real `f` with `w : L² 𝕜` are the inner products of `f` with the real and imaginary parts
of `w` (`MeasureTheory.Lp.re_inner_ofRealCLM_compLp`, `MeasureTheory.Lp.im_inner_ofRealCLM_compLp`).
Over `ℂ`, the real part of the inner product of `f + i g` and `f' + i g'` is `⟪f, f'⟫ + ⟪g, g'⟫`
(`MeasureTheory.Lp.re_inner_ofRealCLM_compLp_add_I_smul`).

Over `ℂ`, taking the real part of a real number read as a complex one is the identity
(`Complex.reCLM_comp_ofRealCLM`). The complex classes of `Lᵖ` that come from real ones under
`Complex.ofRealCLM` are exactly those whose imaginary part vanishes almost everywhere
(`MeasureTheory.Lp.mem_range_ofRealCLM_compLp_iff`); such a class is its real part read as a
complex one (`MeasureTheory.Lp.ofRealCLM_compLp_reCLM_compLp`).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} {_ : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞}

/-- Real and imaginary part decomposition in `Lp 𝕜 p μ`: casting the real and imaginary parts of
`f` back from `Lp ℝ p μ` recovers `f`. -/
theorem ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM (f : Lp 𝕜 p μ) :
    (RCLike.ofRealCLM (K := 𝕜)).compLp ((RCLike.reCLM (K := 𝕜)).compLp f) +
      (RCLike.I : 𝕜) •
        (RCLike.ofRealCLM (K := 𝕜)).compLp ((RCLike.imCLM (K := 𝕜)).compLp f) = f := by
  let ofRealLp : Lp ℝ p μ → Lp 𝕜 p μ := (RCLike.ofRealCLM (K := 𝕜)).compLp
  let reLp := (RCLike.reCLM (K := 𝕜)).compLp f
  let imLp := (RCLike.imCLM (K := 𝕜)).compLp f
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealLp reLp) ((RCLike.I : 𝕜) • ofRealLp imLp),
    Lp.coeFn_smul (RCLike.I : 𝕜) (ofRealLp imLp),
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp reLp, (RCLike.reCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp imLp, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x hadd hsmul hu hre hv him
  dsimp only [ofRealLp, reLp, imLp] at hadd hsmul hu hv ⊢
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hre, hv, him]
  simp only [RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]
  rw [mul_comm, RCLike.re_add_im]

/-- The real part of `c • f` in `Lp 𝕜 p μ` is `re c` times the real part of `f` minus `im c` times
its imaginary part. -/
theorem reCLM_compLp_smul (c : 𝕜) (f : Lp 𝕜 p μ) :
    (RCLike.reCLM (K := 𝕜)).compLp (c • f) =
      RCLike.re c • (RCLike.reCLM (K := 𝕜)).compLp f -
        RCLike.im c • (RCLike.imCLM (K := 𝕜)).compLp f := by
  refine Lp.ext ?_
  filter_upwards [(RCLike.reCLM (K := 𝕜)).coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_sub (RCLike.re c • (RCLike.reCLM (K := 𝕜)).compLp f)
      (RCLike.im c • (RCLike.imCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.re c) ((RCLike.reCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.im c) ((RCLike.imCLM (K := 𝕜)).compLp f),
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp f, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [*, Pi.sub_apply, Pi.smul_apply]
  simp [RCLike.mul_re]

/-- The imaginary part of `c • f` in `Lp 𝕜 p μ` is `re c` times the imaginary part of `f` plus
`im c` times its real part. -/
theorem imCLM_compLp_smul (c : 𝕜) (f : Lp 𝕜 p μ) :
    (RCLike.imCLM (K := 𝕜)).compLp (c • f) =
      RCLike.re c • (RCLike.imCLM (K := 𝕜)).compLp f +
        RCLike.im c • (RCLike.reCLM (K := 𝕜)).compLp f := by
  refine Lp.ext ?_
  filter_upwards [(RCLike.imCLM (K := 𝕜)).coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_add (RCLike.re c • (RCLike.imCLM (K := 𝕜)).compLp f)
      (RCLike.im c • (RCLike.reCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.re c) ((RCLike.imCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.im c) ((RCLike.reCLM (K := 𝕜)).compLp f),
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp f, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [*, Pi.add_apply, Pi.smul_apply]
  simp [RCLike.mul_im]

/-- Taking the real part in `Lp 𝕜 p μ` does not increase the norm. -/
theorem norm_reCLM_compLp_le (f : Lp 𝕜 p μ) : ‖(RCLike.reCLM (K := 𝕜)).compLp f‖ ≤ ‖f‖ := by
  simpa using (RCLike.reCLM (K := 𝕜)).norm_compLp_le f

/-- Taking the imaginary part in `Lp 𝕜 p μ` does not increase the norm. -/
theorem norm_imCLM_compLp_le (f : Lp 𝕜 p μ) : ‖(RCLike.imCLM (K := 𝕜)).compLp f‖ ≤ ‖f‖ := by
  have him : ‖(RCLike.imCLM : StrongDual ℝ 𝕜)‖ ≤ 1 :=
    (RCLike.imCLM (K := 𝕜)).opNorm_le_bound zero_le_one fun z ↦ by
      simpa using RCLike.abs_im_le_norm z
  have hf0 : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  exact ((RCLike.imCLM (K := 𝕜)).norm_compLp_le f).trans (mul_le_of_le_one_left hf0 him)

/-- Embedding `Lp ℝ p μ` into `Lp 𝕜 p μ` via `RCLike.ofRealCLM` preserves the norm. -/
@[simp]
theorem norm_ofRealCLM_compLp (g : Lp ℝ p μ) : ‖(RCLike.ofRealCLM (K := 𝕜)).compLp g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp g] with x hx
  simp [hx]

/-- Casting real functions into `L² 𝕜` preserves their inner product. -/
@[simp]
theorem inner_ofRealCLM_compLp (f g : Lp ℝ 2 μ) :
    ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, (RCLike.ofRealCLM (K := 𝕜)).compLp g⟫_𝕜 =
      (⟪f, g⟫_ℝ : 𝕜) := by
  rw [L2.inner_def, L2.inner_def, ← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp g] with x hf hg
  simp [hf, hg, mul_comm]

/-- The real part of the inner product in `L² 𝕜` of a cast real function `f` with `w` is the inner
product in `L² ℝ` of `f` with the real part of `w`. -/
theorem re_inner_ofRealCLM_compLp (f : Lp ℝ 2 μ) (w : Lp 𝕜 2 μ) :
    RCLike.re ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, w⟫_𝕜 =
      ⟪f, (RCLike.reCLM (K := 𝕜)).compLp w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp w] with x hf hw
  simp [hf, hw, mul_comm]

/-- The imaginary part of the inner product in `L² 𝕜` of a cast real function `f` with `w` is the
inner product in `L² ℝ` of `f` with the imaginary part of `w`. -/
theorem im_inner_ofRealCLM_compLp (f : Lp ℝ 2 μ) (w : Lp 𝕜 2 μ) :
    RCLike.im ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, w⟫_𝕜 =
      ⟪f, (RCLike.imCLM (K := 𝕜)).compLp w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_im (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.imCLM (K := 𝕜)).coeFn_compLp w] with x hf hw
  simp [hf, hw, mul_comm]

/-- The real part of the inner product in complex `L²` of `f + i g` and `f' + i g'`, for real
`f, g, f', g'`, is `⟪f, f'⟫ + ⟪g, g'⟫`. -/
theorem re_inner_ofRealCLM_compLp_add_I_smul (f g f' g' : Lp ℝ 2 μ) :
    RCLike.re ⟪(RCLike.ofRealCLM (K := ℂ)).compLp f +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp g,
      (RCLike.ofRealCLM (K := ℂ)).compLp f' +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp g'⟫_ℂ =
      ⟪f, f'⟫_ℝ + ⟪g, g'⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ofRealCLM_compLp]
  simp

end MeasureTheory.Lp

namespace Complex

/-- Taking the real part of a real number read as a complex one gives it back, as continuous
`ℝ`-linear maps. With `ContinuousLinearMap.compLp_comp_linear` and
`ContinuousLinearMap.id_compLp`, `simp` reads off the real part of a real function read as a
complex one. -/
@[simp]
theorem reCLM_comp_ofRealCLM : reCLM.comp ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp

end Complex

namespace MeasureTheory.Lp

/-! ### Real-valued classes of complex `Lᵖ` -/

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- Taking the real part of a real function read as a complex one gives back the function. -/
theorem reCLM_compLp_ofRealCLM_compLp (g : Lp ℝ p μ) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp g) = g := by
  simp

/-- A complex class of `Lᵖ` whose imaginary part vanishes almost everywhere is its real part read
as a complex class. -/
theorem ofRealCLM_compLp_reCLM_compLp {f : Lp ℂ p μ} (hf : ∀ᵐ x ∂μ, (f x).im = 0) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp f) = f := by
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f),
    Complex.reCLM.coeFn_compLp f, hf] with x h₁ h₂ h₃
  rw [h₁, Complex.ofRealCLM_apply, h₂, Complex.reCLM_apply]
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h₃])

/-- The complex classes of `Lᵖ` that come from real ones are those whose imaginary part vanishes
almost everywhere. -/
theorem mem_range_ofRealCLM_compLp_iff {f : Lp ℂ p μ} :
    f ∈ Set.range (Complex.ofRealCLM.compLp (p := p) (μ := μ)) ↔ ∀ᵐ x ∂μ, (f x).im = 0 := by
  refine ⟨?_, fun hf => ⟨_, ofRealCLM_compLp_reCLM_compLp hf⟩⟩
  rintro ⟨g, rfl⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
  rw [hx, Complex.ofRealCLM_apply, Complex.ofReal_im]

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

/-- If a `𝕜`-linear map `T : Lp 𝕜 p μ → Lp 𝕜 q ν` (`1 ≤ q`) intertwines `T₀ : Lp ℝ p μ → Lp ℝ q ν`
along `RCLike.ofRealCLM.compLp` and `‖T₀ g‖ ≤ C * ‖g‖` (`0 ≤ C`), then `‖T f‖ ≤ 2 * C * ‖f‖`. -/
theorem norm_apply_le_two_mul_of_compLp_ofRealCLM
    {α β 𝕜 : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    {M : Type*} [FunLike M (Lp 𝕜 p μ) (Lp 𝕜 q ν)] [LinearMapClass M 𝕜 (Lp 𝕜 p μ) (Lp 𝕜 q ν)]
    (T : M) (T₀ : Lp ℝ p μ → Lp ℝ q ν)
    (hcomm : ∀ g : Lp ℝ p μ,
      T ((RCLike.ofRealCLM (K := 𝕜)).compLp g) = (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ g))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ g : Lp ℝ p μ, ‖T₀ g‖ ≤ C * ‖g‖) (f : Lp 𝕜 p μ) :
    ‖T f‖ ≤ 2 * C * ‖f‖ := by
  let reLp := (RCLike.reCLM (K := 𝕜)).compLp f
  let imLp := (RCLike.imCLM (K := 𝕜)).compLp f
  conv_lhs => rw [← Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM f]
  rw [map_add, map_smul, hcomm, hcomm]
  calc ‖(RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ reLp) +
          (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ imLp)‖
      ≤ ‖(RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ reLp)‖ +
          ‖(RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ imLp)‖ := norm_add_le _ _
    _ ≤ ‖T₀ reLp‖ + 1 * ‖T₀ imLp‖ := by
        rw [Lp.norm_ofRealCLM_compLp, norm_smul, Lp.norm_ofRealCLM_compLp]
        gcongr
        exact RCLike.norm_I_le_one
    _ ≤ C * ‖reLp‖ + 1 * (C * ‖imLp‖) := by gcongr <;> exact hC _
    _ ≤ C * ‖f‖ + 1 * (C * ‖f‖) := by
        gcongr
        · exact Lp.norm_reCLM_compLp_le f
        · exact Lp.norm_imCLM_compLp_le f
    _ = 2 * C * ‖f‖ := by ring

end TauCeti
