/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Normed

/-!
# Kernel averages and normalized bump averages

This file defines the average of a strongly continuous family `T` of `𝕜`-linear isometries of a
normed space against a real kernel `φ`, indexed by a finite-dimensional real normed space: the
`𝕜`-linear operator `f ↦ ∫ φ(t) • T t f dμ`. For an integrable kernel its norm is at most
`∫ |φ|`; it commutes with continuous linear maps that intertwine the isometry families; when the
family is rescaled to `T (c • ·)` it converges strongly to `(∫ φ) • T 0` as `c → 0`; and for a
family whose adjoints are `T t† = T (-t)` its adjoint is the average against the reflected kernel
`φ(-·)`, so it is symmetric when `φ` is even. The family may be given in any type of bundled linear
isometries, such as linear isometry equivalences.

Averaging against a normalized smooth bump is the special case `φ = phi.normed μ` and
`T (-·)`: it is a contraction and converges strongly to the value of the family at zero as the bump
radius shrinks to zero.

## Main declarations

* `TauCeti.kernelAverageL`: the average of a strongly continuous family of linear isometries
  against a real kernel, `0` when the kernel is not integrable.
* `TauCeti.integrable_kernelAverageL_integrand`: the integrand of a kernel average is Bochner
  integrable for an integrable kernel.
* `TauCeti.kernelAverageL_add`, `TauCeti.kernelAverageL_smul_apply`: kernel averages are linear in
  the integrable kernel.
* `TauCeti.norm_kernelAverageL_le`: its norm is at most the `L¹` norm of the kernel.
* `TauCeti.kernelAverageL_comm`: an intertwining continuous linear map commutes with kernel
  averages.
* `TauCeti.tendsto_kernelAverageL_comp_smul`: kernel averages of the rescaled families
  `T (c • ·)` converge strongly to `(∫ φ) • T 0` as `c → 0`.
* `TauCeti.inner_kernelAverageL_left`: for families with `T t† = T (-t)`, the adjoint of a kernel
  average is the average against the reflected kernel `φ(-·)`.
* `TauCeti.normedBumpAverageL`: normalized-bump averaging for a strongly continuous family of
  linear isometries on a normed space, the kernel average against the normalized bump
  (`TauCeti.normedBumpAverageL_eq_kernelAverageL`).
* `TauCeti.normedBumpAverageL_comm`: an intertwining continuous linear map commutes with
  normalized-bump averaging.
* `TauCeti.norm_normedBumpAverageL_le_one`: normalized-bump averaging is a contraction.
* `TauCeti.tendsto_normedBumpAverageL`: normalized-bump averages converge strongly as their radii
  shrink to zero.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1; H. Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 4.21.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Convolution InnerProductSpace Topology

variable {𝕜 E F 𝓕 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [FunLike 𝓕 F F] [LinearIsometryClass 𝓕 𝕜 F F]

namespace TauCeti

section KernelAverage

variable (𝕜) in
include 𝕜 in
omit [SMulCommClass ℝ 𝕜 F] in
/-- The integrand `t ↦ φ t • T t f` of the kernel average `TauCeti.kernelAverageL` is Bochner
integrable for an integrable kernel `φ` and a strongly continuous family `T` of linear isometries:
its norm is `|φ t| * ‖f‖`. -/
theorem integrable_kernelAverageL_integrand {μ : Measure E} {φ : E → ℝ} (hφ : Integrable φ μ)
    (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) (f : F) :
    Integrable (fun t ↦ φ t • T t f) μ :=
  hφ.smul_bdd ‖f‖ (hT f).aestronglyMeasurable (.of_forall fun t ↦ (norm_map (T t) f).le)

open scoped Classical in
/-- The **average of a strongly continuous family of linear isometries against a real kernel**
`φ`, as a continuous linear operator: for integrable `φ` it sends `f` to the Bochner integral
`∫ φ(t) • T t f dμ` (`TauCeti.kernelAverageL_apply`), and it is `0` when `φ` is not integrable.
The continuity hypothesis makes the integrand Bochner integrable. As with
`MeasureTheory.integral`, completeness of `F` is not part of the definition. Its norm is at most
`∫ |φ|` (`TauCeti.norm_kernelAverageL_le`). -/
def kernelAverageL (φ : E → ℝ) (μ : Measure E) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun t ↦ T t f) : F →L[𝕜] F :=
  if hφ : Integrable φ μ then
    LinearMap.mkContinuous
      { toFun f := ∫ t, φ t • T t f ∂μ
        map_add' f g := by
          simp only [map_add, smul_add]
          exact integral_add (integrable_kernelAverageL_integrand 𝕜 hφ T hT f)
            (integrable_kernelAverageL_integrand 𝕜 hφ T hT g)
        map_smul' c f := by simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
      (∫ t, |φ t| ∂μ) fun f ↦ (norm_integral_le_integral_norm _).trans_eq <| by
        simp only [norm_smul, Real.norm_eq_abs, norm_map, integral_mul_const]
  else 0

/-- The defining Bochner-integral formula for a kernel average with an integrable kernel. -/
theorem kernelAverageL_apply {φ : E → ℝ} {μ : Measure E} (hφ : Integrable φ μ) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun t ↦ T t f) (f : F) :
    kernelAverageL φ μ T hT f = ∫ t, φ t • T t f ∂μ := by
  simp only [kernelAverageL, hφ, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The kernel average with a kernel that is not integrable is `0` by convention. -/
theorem kernelAverageL_of_not_integrable {φ : E → ℝ} {μ : Measure E} (hφ : ¬Integrable φ μ)
    (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) : kernelAverageL φ μ T hT = 0 := by
  simp only [kernelAverageL, hφ, ↓reduceDIte]

/-- The kernel average against the zero kernel is the zero operator. -/
@[simp]
theorem kernelAverageL_zero (μ : Measure E) (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) :
    kernelAverageL (0 : E → ℝ) μ T hT = 0 := by
  ext1 f
  simp [kernelAverageL_apply (integrable_zero E ℝ μ)]

/-- Kernel averages are additive in the integrable kernel. -/
theorem kernelAverageL_add {φ₁ φ₂ : E → ℝ} {μ : Measure E} (hφ₁ : Integrable φ₁ μ)
    (hφ₂ : Integrable φ₂ μ) (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) :
    kernelAverageL (φ₁ + φ₂) μ T hT = kernelAverageL φ₁ μ T hT + kernelAverageL φ₂ μ T hT := by
  ext1 f
  rw [add_apply, kernelAverageL_apply (hφ₁.add hφ₂),
    kernelAverageL_apply hφ₁, kernelAverageL_apply hφ₂,
    ← integral_add (integrable_kernelAverageL_integrand 𝕜 hφ₁ T hT f)
      (integrable_kernelAverageL_integrand 𝕜 hφ₂ T hT f)]
  simp only [Pi.add_apply, add_smul]

/-- Kernel averages are homogeneous in the kernel. The statement is pointwise because the
operators are `𝕜`-linear while the scalar is real. -/
@[simp]
theorem kernelAverageL_smul_apply (c : ℝ) (φ : E → ℝ) (μ : Measure E) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun t ↦ T t f) (f : F) :
    kernelAverageL (c • φ) μ T hT f = c • kernelAverageL φ μ T hT f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hφ : Integrable φ μ
  · rw [kernelAverageL_apply (hφ.smul c), kernelAverageL_apply hφ, ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  · rw [kernelAverageL_of_not_integrable hφ,
      kernelAverageL_of_not_integrable (by rwa [integrable_smul_iff hc]), zero_apply, smul_zero]

/-- The kernel average against the negated kernel is the negated kernel average. -/
@[simp]
theorem kernelAverageL_neg (φ : E → ℝ) (μ : Measure E) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun t ↦ T t f) :
    kernelAverageL (-φ) μ T hT = -kernelAverageL φ μ T hT := by
  ext1 f
  rw [← neg_one_smul ℝ φ, kernelAverageL_smul_apply, neg_one_smul, neg_apply]

/-- Kernel averages turn differences of integrable kernels into differences of operators. -/
theorem kernelAverageL_sub {φ₁ φ₂ : E → ℝ} {μ : Measure E} (hφ₁ : Integrable φ₁ μ)
    (hφ₂ : Integrable φ₂ μ) (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) :
    kernelAverageL (φ₁ - φ₂) μ T hT = kernelAverageL φ₁ μ T hT - kernelAverageL φ₂ μ T hT := by
  rw [sub_eq_add_neg, kernelAverageL_add hφ₁ hφ₂.neg, kernelAverageL_neg, ← sub_eq_add_neg]

/-- The norm of a kernel average is at most the `L¹` norm of the kernel. -/
theorem norm_kernelAverageL_le (φ : E → ℝ) (μ : Measure E) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun t ↦ T t f) : ‖kernelAverageL φ μ T hT‖ ≤ ∫ t, |φ t| ∂μ := by
  by_cases hφ : Integrable φ μ
  · simp only [kernelAverageL, hφ, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _
  · rw [kernelAverageL_of_not_integrable hφ, norm_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _

/-- A continuous linear map between complete spaces that intertwines two strongly continuous
families of linear isometries also intertwines their kernel averages. -/
theorem kernelAverageL_comm {𝕜' G 𝓖 : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜' G] [SMulCommClass ℝ 𝕜' G]
    [FunLike 𝓖 G G] [LinearIsometryClass 𝓖 𝕜' G G] [CompleteSpace F] [CompleteSpace G]
    (A : F →L[ℝ] G) (φ : E → ℝ) (μ : Measure E) (T : E → 𝓕) (T' : E → 𝓖)
    (hT : ∀ f, Continuous fun t ↦ T t f) (hT' : ∀ g, Continuous fun t ↦ T' t g)
    (hA : ∀ t f, A (T t f) = T' t (A f)) (f : F) :
    A (kernelAverageL φ μ T hT f) = kernelAverageL φ μ T' hT' (A f) := by
  by_cases hφ : Integrable φ μ
  · rw [kernelAverageL_apply hφ, kernelAverageL_apply hφ,
      ← A.integral_comp_comm (integrable_kernelAverageL_integrand 𝕜 hφ T hT f)]
    simp only [map_smul, hA]
  · simp only [kernelAverageL_of_not_integrable hφ, zero_apply, map_zero]

/-- Kernel averages of the rescaled families `T (c • ·)` converge strongly to `(∫ φ) • T 0` as
`c → 0`. -/
theorem tendsto_kernelAverageL_comp_smul [CompleteSpace F] (φ : E → ℝ) (μ : Measure E)
    (T : E → 𝓕) (hT : ∀ f, Continuous fun t ↦ T t f) (f : F) :
    Tendsto (fun c : ℝ ↦ kernelAverageL φ μ (fun t ↦ T (c • t))
        (fun f ↦ (hT f).comp (continuous_const_smul c)) f) (𝓝 0)
      (𝓝 ((∫ t, φ t ∂μ) • T 0 f)) := by
  by_cases hφ : Integrable φ μ
  · simp only [kernelAverageL_apply hφ, ← integral_smul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |φ t| * ‖f‖)
      (.of_forall fun c ↦ (integrable_kernelAverageL_integrand 𝕜 hφ _
        (fun f ↦ (hT f).comp (continuous_const_smul c)) f).aestronglyMeasurable)
      (.of_forall fun c ↦ .of_forall fun t ↦ by rw [norm_smul, Real.norm_eq_abs, norm_map])
      (hφ.abs.mul_const ‖f‖) (.of_forall fun t ↦ ?_)
    have h := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const t
    rw [zero_smul] at h
    exact (((hT f).tendsto 0).comp h).const_smul (φ t)
  · simp only [kernelAverageL_of_not_integrable hφ, integral_undef hφ,
      zero_apply, zero_smul, tendsto_const_nhds]

/-- **The adjoint of a kernel average**: for a reflection-invariant measure and a family of linear
isometries of a real inner product space whose adjoints are `T t† = T (-t)`, the kernel averages
`K` against `φ` and `K'` against the reflected kernel `φ(-·)` satisfy `⟪K f, g⟫ = ⟪f, K' g⟫`. In
particular, the kernel average against an even kernel is symmetric. -/
theorem inner_kernelAverageL_left {H 𝓗 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike 𝓗 H H] [LinearIsometryClass 𝓗 ℝ H H]
    (φ : E → ℝ) (μ : Measure E) [μ.IsNegInvariant] (T : E → 𝓗)
    (hT : ∀ f, Continuous fun t ↦ T t f) (hTadj : ∀ t f g, ⟪T t f, g⟫_ℝ = ⟪f, T (-t) g⟫_ℝ)
    (f g : H) :
    ⟪kernelAverageL φ μ T hT f, g⟫_ℝ = ⟪f, kernelAverageL (fun t ↦ φ (-t)) μ T hT g⟫_ℝ := by
  by_cases hi : Integrable φ μ
  swap
  · rw [kernelAverageL_of_not_integrable hi,
      kernelAverageL_of_not_integrable fun h ↦ hi (by simpa using h.comp_neg), zero_apply,
      zero_apply, inner_zero_left, inner_zero_right]
  -- Over an incomplete space both Bochner integrals vanish.
  by_cases hH : CompleteSpace H
  swap
  · simp only [kernelAverageL_apply hi, kernelAverageL_apply hi.comp_neg,
      integral_of_not_completeSpace hH, inner_zero_left, inner_zero_right]
  rw [real_inner_comm, kernelAverageL_apply hi, kernelAverageL_apply hi.comp_neg,
    ← integral_inner (integrable_kernelAverageL_integrand ℝ hi T hT f),
    ← integral_inner (integrable_kernelAverageL_integrand ℝ hi.comp_neg T hT g),
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm, hTadj, neg_neg]

end KernelAverage

section NormedBump

/-- Averaging a strongly continuous family of linear isometries against the normalized form of a
smooth bump centred at zero, as a continuous linear operator: the kernel average
`TauCeti.kernelAverageL` of the reflected family `T (-·)` against `phi.normed mu`. The continuity
hypothesis makes the compactly supported integrand Bochner integrable when `mu` is locally finite,
which the integral formula `TauCeti.normedBumpAverageL_apply` assumes. Positivity of `mu` on open
sets enters only through `∫ phi.normed mu = 1`, for the contraction bound and the convergence
theorem. As with `MeasureTheory.average`, completeness is needed only for the integral to have its
usual value, and is therefore assumed by the convergence theorem rather than this definition. -/
def normedBumpAverageL (phi : ContDiffBump (0 : E)) (mu : Measure E) (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) : F →L[𝕜] F :=
  kernelAverageL (phi.normed mu) mu (fun t ↦ T (-t)) fun f ↦ (hT f).comp continuous_neg

/-- Normalized-bump averaging is the kernel average of the reflected family `T (-·)` against
`phi.normed mu`. -/
theorem normedBumpAverageL_eq_kernelAverageL (phi : ContDiffBump (0 : E)) (mu : Measure E)
    (T : E → 𝓕) (hT : ∀ f, Continuous fun h ↦ T h f) :
    (normedBumpAverageL phi mu T hT : F →L[𝕜] F) =
      kernelAverageL (phi.normed mu) mu (fun t ↦ T (-t)) fun f ↦ (hT f).comp continuous_neg :=
  (rfl)

/-- The defining Bochner-integral formula for `normedBumpAverageL`. -/
theorem normedBumpAverageL_apply (phi : ContDiffBump (0 : E))
    (mu : Measure E) [IsLocallyFiniteMeasure mu] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    normedBumpAverageL phi mu T hT f = ∫ t, phi.normed mu t • T (-t) f ∂mu :=
  kernelAverageL_apply phi.integrable_normed _ _ f

/-- A continuous linear map between complete spaces can be moved inside a normalized-bump
average. -/
theorem map_normedBumpAverageL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] [CompleteSpace G]
    (A : F →L[ℝ] G) (phi : ContDiffBump (0 : E))
    (mu : Measure E) [IsLocallyFiniteMeasure mu] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    A (normedBumpAverageL phi mu T hT f) =
      ∫ t, phi.normed mu t • A (T (-t) f) ∂mu := by
  simp only [normedBumpAverageL_apply, ← A.integral_comp_comm (integrable_kernelAverageL_integrand 𝕜
    phi.integrable_normed (fun t ↦ T (-t)) (fun f ↦ (hT f).comp continuous_neg) f), map_smul]

/-- A continuous linear map between complete spaces that intertwines two strongly continuous
families of linear isometries also intertwines their normalized-bump averages. -/
theorem normedBumpAverageL_comm {𝕜' G 𝓖 : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜' G] [SMulCommClass ℝ 𝕜' G]
    [FunLike 𝓖 G G] [LinearIsometryClass 𝓖 𝕜' G G] [CompleteSpace F] [CompleteSpace G]
    (A : F →L[ℝ] G) (phi : ContDiffBump (0 : E))
    (mu : Measure E) (T : E → 𝓕) (T' : E → 𝓖)
    (hT : ∀ f, Continuous fun h ↦ T h f) (hT' : ∀ g, Continuous fun h ↦ T' h g)
    (hA : ∀ h f, A (T h f) = T' h (A f)) (f : F) :
    A (normedBumpAverageL phi mu T hT f) = normedBumpAverageL phi mu T' hT' (A f) :=
  kernelAverageL_comm A _ mu _ _ _ _ (fun t ↦ hA (-t)) f

/-- A normalized-bump average of linear isometries has operator norm at most one. -/
theorem norm_normedBumpAverageL_le_one (phi : ContDiffBump (0 : E))
    (mu : Measure E) [IsLocallyFiniteMeasure mu] [mu.IsOpenPosMeasure] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) :
    ‖normedBumpAverageL phi mu T hT‖ ≤ 1 :=
  (norm_kernelAverageL_le _ _ _ _).trans_eq <| by
    simp only [abs_of_nonneg (phi.nonneg_normed _), phi.integral_normed]

/-- Normalized-bump averages of a strongly continuous family of linear isometries converge to
the value of the family at zero as the bump radii tend to zero. -/
theorem tendsto_normedBumpAverageL [CompleteSpace F] {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0))
    (mu : Measure E) [mu.IsAddHaarMeasure] (T : E → 𝓕)
    (hT : ∀ f, Continuous fun h ↦ T h f) (f : F) :
    Tendsto (fun i ↦ normedBumpAverageL (phi i) mu T hT f) l (nhds (T 0 f)) := by
  simpa only [normedBumpAverageL_apply, convolution_lsmul, zero_sub] using
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := mu) hphi (hT f) (0 : E)

end NormedBump

end TauCeti
