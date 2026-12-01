/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Index
public import TauCeti.Analysis.PDE.Vortex.Kernel.Projection
public import TauCeti.Analysis.PDE.Vortex.RightInverse
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The splitting of the realization at a vortex

At a smooth plane vortex `x` with the degree-`m` end framing and `L∞` class `a`, the realization
`L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the gauge-fixed operator is Fredholm and onto
(`TauCeti.Vortex.isFredholm_and_surjective_sobolevGaugeFixedOperator`). Along a family of
coefficients `a(p)` differentiable, respectively `C²`, at `p₀` the realizations are differentiable,
respectively `C²`, at `p₀`, and the orthogonal kernel projection at `p₀` is a kernel projection
(`TauCeti.Vortex.isFredholm_and_differentiableAt_sobolevGaugeFixedOperator`,
`TauCeti.Vortex.isFredholm_and_contDiffAt_sobolevGaugeFixedOperator`).

The kernel and a right inverse `Q` orthogonal to it are compared with the weak `L²` theory of
`L_x`: a weak `L²` solution of `L_x w = 0` is the value of a kernel element
(`TauCeti.Vortex.exists_mem_ker_sobolevFieldValues_eq`), and the values of `Q f` solve
`L_x y = f` weakly and are orthogonal to the weak kernel
(`TauCeti.Vortex.integral_inner_gaugeFixedAdjoint_eq_and_integral_inner_eq_zero`). Every
`g ∈ L²` projects `L²`-orthogonally onto the values of a kernel element
(`TauCeti.Vortex.exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner`).
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-- A weak `L²` solution `w` of `L_x w = 0` is the value of an element of the kernel of the
realization at the `L∞` class of `x`. -/
theorem exists_mem_ker_sobolevFieldValues_eq {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x)
    {w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hw : ∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = 0) :
    ∃ y ∈ (sobolevGaugeFixedOperator a).ker, sobolevFieldValues y = w := by
  obtain ⟨y, hyw, hy0⟩ :=
    exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hax
      ((Lp.memLp w).mono_measure (Measure.restrict_coe_opens_top _).ge) (f := 0)
      fun η hη hηc ↦ by
        rw [← integral_restrict_coe_opens_top (volume : Measure ℂ), hw η (hη.of_le (by simp)) hηc,
          ← integral_restrict_coe_opens_top (volume : Measure ℂ),
          Lp.integral_inner_coeFn_zero_left]
  refine ⟨y, LinearMap.mem_ker.2 hy0, Lp.ext ?_⟩
  filter_upwards [sobolevFieldValues_ae_eq y,
    (ae_all_iff.2 hyw).filter_mono (ae_mono (Measure.restrict_coe_opens_top _).le)] with z h₁ h₂
  rw [h₁]
  ext j
  exact h₂ j

/-- **The weak equations of a right inverse orthogonal to the kernel.** At a continuous field `x`
with `L∞` class `a`, let `Q` be a right inverse of the realization `L_a` with values
`L²`-orthogonal to its kernel. In the volume restricted to the whole plane, the values of `Q f`
solve `L_x y = f` weakly and are orthogonal to every weak `L²` solution `w` of `L_x w = 0`. -/
theorem integral_inner_gaugeFixedAdjoint_eq_and_integral_inner_eq_zero
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}
    (hax : a =ᵐ[μ⊤] x)
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hQ : IsOrthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) Q) :
    (∀ f η, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z, ⟪sobolevFieldValues (Q f) z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = ∫ z, ⟪f z, η z⟫ ∂μ⊤) ∧
    ∀ f w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = 0) →
      ∫ z, ⟪sobolevFieldValues (Q f) z, w z⟫ ∂μ⊤ = 0 := by
  refine ⟨fun f η hη hηc ↦ ?_, fun f w hw ↦ ?_⟩
  · -- Integration by parts.
    rw [integral_restrict_coe_opens_top, integral_restrict_coe_opens_top,
      integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx hax (Q f) hη hηc, hQ.rightInverse f]
  · -- `w` is the value of a kernel element, orthogonal to `Q f`.
    obtain ⟨y, hy, rfl⟩ := exists_mem_ker_sobolevFieldValues_eq hx hax hw
    rw [← L2.inner_def]
    exact hQ.inner_eq_zero f y hy

/-- At a smooth plane vortex with the degree-`m` end framing, the realization at its `L∞` class is
Fredholm and onto. -/
theorem isFredholm_and_surjective_sobolevGaugeFixedOperator {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).IsFredholm ∧
      Function.Surjective (sobolevGaugeFixedOperator a) := by
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hx1 : ContDiff ℝ 1 x := hx.of_le (by simp)
  exact ⟨isFredholm_sobolevGaugeFixedOperator hx1 hsol hlim
    (tendsto_covariantDerivative_cocompact (contDiff_euclidean.1 hx 0).continuous
      ((contDiff_euclidean.1 hx 2).of_le (by simp)) ((contDiff_euclidean.1 hx 3).of_le (by simp))
      hsol hlim 1) hax, sobolevGaugeFixedOperator_surjective hx1 hsol hlim hax⟩

/-- **The projection onto the values of the kernel.** Let `x` be a smooth plane vortex with the
degree-`m` end framing and `a` its `L∞` class. Every `g ∈ L²` has a kernel element `y₀` of the
realization `L_a` whose values are the `L²`-orthogonal projection of `g` onto the values of the
kernel, so that `g - y₀` is orthogonal to them and `‖y₀‖₂² ≤ |⟪y₀, g⟫|`. -/
theorem exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x)
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
      (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
        ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
      ‖sobolevFieldValues y₀‖ ^ 2 ≤ |⟪sobolevFieldValues y₀, g⟫| := by
  have := (isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax).1.finite_ker
  -- The values of the kernel form a finite-dimensional subspace, onto which `g` projects.
  set V := (sobolevGaugeFixedOperator a).ker.map
    (sobolevFieldValues : _ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
  obtain ⟨y₀, hy₀, he⟩ := Submodule.mem_map.1 (V.starProjection_apply_mem g)
  have horth (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
      (hy : y ∈ (sobolevGaugeFixedOperator a).ker) :
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0 := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := V) g
    rw [Submodule.mem_orthogonal'] at h
    simp only [coe_coe] at he
    rw [he]
    exact h _ (Submodule.mem_map_of_mem hy)
  refine ⟨y₀, hy₀, horth, ?_⟩
  have h := horth y₀ hy₀
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_comm] at h
  rw [h]
  exact le_abs_self _

/-- Along a family of coefficients differentiable at `p₀`, whose value at `p₀` is the class of a
smooth plane vortex with the degree-`m` end framing, the realizations are differentiable at `p₀`,
and at `p₀` the realization is Fredholm and onto, with its orthogonal kernel projection. -/
theorem isFredholm_and_differentiableAt_sobolevGaugeFixedOperator {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : DifferentiableAt ℝ a p₀) :
    (sobolevGaugeFixedOperator (a p₀)).IsFredholm ∧
      Function.Surjective (sobolevGaugeFixedOperator (a p₀)) ∧
      DifferentiableAt ℝ (fun p ↦ sobolevGaugeFixedOperator (a p)) p₀ ∧
      IsOrthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
        (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have := hT.finite_ker
  exact ⟨hT, hsurj,
    differentiableAt_sobolevGaugeFixedOperator_comp ha,
    isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective _⟩

/-- Along a family of coefficients `C²` at `p₀`, whose value at `p₀` is the class of a smooth plane
vortex with the degree-`m` end framing, the realizations are `C²` at `p₀`, and at `p₀` the
realization is Fredholm and onto, with its orthogonal kernel projection. -/
theorem isFredholm_and_contDiffAt_sobolevGaugeFixedOperator {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) :
    (sobolevGaugeFixedOperator (a p₀)).IsFredholm ∧
      Function.Surjective (sobolevGaugeFixedOperator (a p₀)) ∧ DifferentiableAt ℝ a p₀ ∧
      ContDiffAt ℝ 2 (fun p ↦ sobolevGaugeFixedOperator (a p)) p₀ ∧
      IsOrthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
        (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) := by
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  obtain ⟨hT, hsurj, -, hπ⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax hd
  exact ⟨hT, hsurj, hd, contDiff_sobolevGaugeFixedOperator.contDiffAt.comp p₀ ha, hπ⟩

end TauCeti.Vortex
