/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The `L²` norm of a weak Hessian is the `L²` norm of the Laplacian

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `F` be a finite-dimensional real inner product space. Let `u : E → F` have a weak derivative
`U ∈ L²(E; E →L[ℝ] F)` on the whole space, which in turn has a weak derivative
`V ∈ L²(E; E →L[ℝ] E →L[ℝ] F)`. In an orthonormal basis `(bᵢ)` of `E`, write
`Δu = ∑ᵢ V (bᵢ) (bᵢ)` for the Laplacian. Then

`∫ ∑ᵢ ∑ⱼ ‖V (bᵢ) (bⱼ)‖² dμ = ∫ ‖Δu‖² dμ`,

so the full Hessian of a field in `H²(E; F)` is controlled in `L²` by its Laplacian alone. The
left side is the squared `L²` norm of the Hessian with its pointwise Hilbert–Schmidt norm. The
pointwise operator norm of `V` is at most that Hilbert–Schmidt norm, so `‖V‖_{L²} ≤ ‖Δu‖_{L²}`.

This is the weak form of the classical identity
`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq` for compactly
supported `C²` functions. It is the step of the `H¹` energy estimate for the Navier–Stokes
equations that replaces the second derivatives of the velocity by its Laplacian.

## The argument

For a unit vector `c ∈ F`, the gradient of the component `⟪c, u⟫` is the field `gᶜ : E → E`
with `⟪gᶜ, h⟫ = ⟪c, U h⟫`. Its weak derivative `Gᶜ`, with `⟪Gᶜ h, k⟫ = ⟪c, V h k⟫`, is
symmetric almost everywhere, because second weak derivatives commute
(`TauCeti.HasWeakFDerivOn.ae_flip_eq`). So `gᶜ` carries no vorticity, and its gradient energy is
the energy of its divergence,
`∫ ‖Gᶜ‖_HS² = ∫ (tr Gᶜ)²`
(`TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_integral_trace_sq_of_ae_adjoint_eq`),
with `tr Gᶜ = ⟪c, Δu⟫`. Summing over an orthonormal basis of `F` gives the identity.

## Main statements

* `TauCeti.HasWeakFDerivOn.integral_sum_sum_norm_sq_eq_integral_norm_sum_sq`: the identity
  `∫ ∑ᵢ ∑ⱼ ‖V (bᵢ) (bⱼ)‖² dμ = ∫ ‖∑ᵢ V (bᵢ) (bᵢ)‖² dμ`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply`: the bound
  `‖V‖_{L²(μ)} ≤ ‖Δu‖_{L²(μ)}` with the pointwise operator norm of `V`.
* `MeasureTheory.MemLp.sum_apply_apply`: the Laplacian `∑ᵢ V (bᵢ) (bᵢ)` of a Hessian `V ∈ Lᵖ`
  lies in `Lᵖ`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Fintype ι] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F}
  {U : E → E →L[ℝ] F} {V : E → E →L[ℝ] E →L[ℝ] F}

/-- **The `L²` norm of a weak Hessian is the `L²` norm of the Laplacian.** Let `μ` be an additive
Haar measure, and let `u : E → F` have a weak derivative `U ∈ L²` on `E` with a weak derivative
`V ∈ L²`. For every orthonormal basis `(bᵢ)` of `E`,
`∫ ∑ᵢ ∑ⱼ ‖V (bᵢ) (bⱼ)‖² dμ = ∫ ‖∑ᵢ V (bᵢ) (bᵢ)‖² dμ`: the squared `L²` norm of the Hessian, with
its pointwise Hilbert–Schmidt norm, is that of the Laplacian `Δu = ∑ᵢ V (bᵢ) (bᵢ)`. -/
theorem HasWeakFDerivOn.integral_sum_sum_norm_sq_eq_integral_norm_sum_sq
    (hu : HasWeakFDerivOn μ ⊤ u U) (hU : HasWeakFDerivOn μ ⊤ U V) (hU₂ : MemLp U 2 μ)
    (hV₂ : MemLp V 2 μ) (b : OrthonormalBasis ι ℝ E) :
    ∫ x, ∑ i, ∑ j, ‖V x (b i) (b j)‖ ^ 2 ∂μ = ∫ x, ‖∑ i, V x (b i) (b i)‖ ^ 2 ∂μ := by
  let c := stdOrthonormalBasis ℝ F
  -- `Φ j A` is the vector `g` with `⟪g, k⟫ = ⟪c j, A k⟫`, the gradient of `⟪c j, A ·⟫`, so that
  -- `x ↦ Φ j (U x)` is the gradient of the component `⟪c j, u⟫`.
  have hex (c' : F) : ∃ Φ : (E →L[ℝ] F) →L[ℝ] E, ∀ A k, ⟪Φ A, k⟫_ℝ = ⟪c', A k⟫_ℝ := by
    refine ⟨∑ i, ((innerSL ℝ c').comp (apply ℝ F (b i))).smulRight (b i), fun A k ↦ ?_⟩
    conv_rhs => rw [← b.sum_repr' k]
    simp [sum_apply, sum_inner, inner_smul_left, inner_sum, inner_smul_right, mul_comm]
  choose Φ hΦ using fun j ↦ hex (c j)
  have hsymm : ∀ᵐ x ∂μ, (V x).flip = V x := by
    simpa using hu.ae_flip_eq hU
  -- Pointwise, the Hilbert–Schmidt norms and traces of the components assemble the two sides.
  have hHS (x : E) : ∑ i, ∑ j, ‖V x (b i) (b j)‖ ^ 2 =
      ∑ k, ((Φ k).comp (V x)).hilbertSchmidtNorm ^ 2 := by
    simp_rw [← c.sum_sq_inner_right]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq_hilbertSchmidtNorm_eq_sum _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [comp_apply, ← b.sum_sq_inner_left]
    simp_rw [hΦ]
  have htr (x : E) : ‖∑ i, V x (b i) (b i)‖ ^ 2 =
      ∑ k, LinearMap.trace ℝ E ((Φ k).comp (V x)).toLinearMap ^ 2 := by
    rw [← c.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.trace_eq_sum_inner _ b, _root_.inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_coe, comp_apply, ← real_inner_comm (b i), hΦ]
  have hG₂ (j) : MemLp (fun x ↦ (Φ j).comp (V x)) 2 μ :=
    hV₂.of_le_mul (g := V) (f := fun x ↦ (Φ j).comp (V x)) (c := ‖Φ j‖)
      ((compL ℝ E (E →L[ℝ] F) E (Φ j)).continuous.comp_aestronglyMeasurable
        hV₂.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (Φ j).opNorm_comp_le (V x))
  have hint₁ (j) : Integrable (fun x ↦ ((Φ j).comp (V x)).hilbertSchmidtNorm ^ 2) μ :=
    (hG₂ j).hilbertSchmidtNorm.integrable_sq
  have hint₂ (j) : Integrable
      (fun x ↦ LinearMap.trace ℝ E ((Φ j).comp (V x)).toLinearMap ^ 2) μ := by
    have h := (traceCLM ℝ E).comp_memLp' (hG₂ j)
    simp only [Function.comp_def, traceCLM_apply] at h
    exact h.integrable_sq
  simp_rw [hHS, htr]
  rw [integral_finsetSum _ fun j _ ↦ hint₁ j, integral_finsetSum _ fun j _ ↦ hint₂ j]
  -- Each component gradient has the symmetric derivative `Φ j ∘ V`, so it carries no vorticity.
  refine Finset.sum_congr rfl fun j _ ↦
    (hU.clm_comp (Φ j)).integral_sq_hilbertSchmidtNorm_eq_integral_trace_sq_of_ae_adjoint_eq
      ((Φ j).comp_memLp' hU₂) (hG₂ j) (hsymm.mono fun x hx ↦ ?_)
  refine ((eq_adjoint_iff _ _).2 fun h k ↦ ?_).symm
  rw [comp_apply, comp_apply, hΦ, real_inner_comm (Φ j _) h, hΦ]
  exact congrArg _ ((congrArg (fun T ↦ T h k) hx).symm.trans (flip_apply _ _ _))

/-- The values `x ↦ V x a a'` of a field `V ∈ Lᵖ` of bilinear maps at fixed vectors `a, a'` lie
in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.apply_apply {α 𝕜 G H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {p : ℝ≥0∞} {V : α → G →L[𝕜] G →L[𝕜] H}
    (hV : MemLp V p ν) (a a' : G) : MemLp (fun x ↦ V x a a') p ν :=
  hV.of_le_mul (g := V) (f := fun x ↦ V x a a') (c := ‖a‖ * ‖a'‖)
    (((apply 𝕜 H a').continuous.comp (apply 𝕜 (G →L[𝕜] H) a).continuous).comp_aestronglyMeasurable
      hV.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ((V x).le_opNorm₂ a a').trans_eq (by ring))

/-- The trace `x ↦ ∑ᵢ V x (bᵢ) (bᵢ)` of a field `V ∈ Lᵖ` of bilinear maps along a finite family of
vectors `(bᵢ)` lies in `Lᵖ`. When `V` is the weak Hessian of a field `u` and `(bᵢ)` is an
orthonormal basis, this is the Laplacian `Δu`. -/
theorem _root_.MeasureTheory.MemLp.sum_apply_apply {α 𝕜 G H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {p : ℝ≥0∞} {V : α → G →L[𝕜] G →L[𝕜] H}
    (hV : MemLp V p ν) (b : ι → G) : MemLp (fun x ↦ ∑ i, V x (b i) (b i)) p ν :=
  memLp_finsetSum _ fun i _ ↦ hV.apply_apply (b i) (b i)

/-- **A weak Hessian is bounded in `L²` by the Laplacian.** Let `μ` be an additive Haar measure,
and let `u : E → F` have a weak derivative `U ∈ L²` on `E` with a weak derivative `V ∈ L²`. For
every orthonormal basis `(bᵢ)` of `E`, `‖V‖_{L²(μ)} ≤ ‖∑ᵢ V (bᵢ) (bᵢ)‖_{L²(μ)}`, with the pointwise
operator norm of `V`. -/
theorem HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply (hu : HasWeakFDerivOn μ ⊤ u U)
    (hU : HasWeakFDerivOn μ ⊤ U V) (hU₂ : MemLp U 2 μ) (hV₂ : MemLp V 2 μ)
    (b : OrthonormalBasis ι ℝ E) :
    eLpNorm V 2 μ ≤ eLpNorm (fun x ↦ ∑ i, V x (b i) (b i)) 2 μ := by
  have hΔ : MemLp (fun x ↦ ∑ i, V x (b i) (b i)) 2 μ := hV₂.sum_apply_apply b
  have hle (x : E) : ‖V x‖ ^ 2 ≤ ∑ i, ∑ j, ‖V x (b i) (b j)‖ ^ 2 :=
    ((V x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b).trans
      (Finset.sum_le_sum fun i _ ↦ (V x (b i)).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b)
  have hint : Integrable (fun x ↦ ∑ i, ∑ j, ‖V x (b i) (b j)‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hV₂.apply_apply (b i) (b j)).integrable_norm_pow two_ne_zero
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (f := V) two_ne_zero ENNReal.ofNat_ne_top hV₂,
    hΔ.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun x ↦ sq_nonneg _) ?_ (by norm_num))
  rw [← hu.integral_sum_sum_norm_sq_eq_integral_norm_sum_sq hU hU₂ hV₂ b]
  exact integral_mono (hV₂.integrable_norm_pow two_ne_zero) hint hle

end TauCeti
