/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Patching semi-Fredholm estimates on punctured domains

The semi-Fredholm estimate of the linearized Floer operator `D_u` on a punctured domain `S` with
cylindrical ends is patched together from estimates on the ends and an `L²` estimate on a compact
truncation of `S`, by cutting a section off with functions that are smooth on `S`. This file
records the steps of the patching that do not depend on the domain.

* `TauCeti.Floer.setIntegral_sobolevDensity_le_setIntegral_sobolevDensity_smul`: where a cutoff
  `f` is `1` to first order, a section `ξ` and its cut-off `f ξ` have the same energy density.
* `TauCeti.SymplecticForm.integral_norm_floerLinearization_fun_smul_sq_le`: for a function `f`
  smooth on an open set `S` with `|f| ≤ 1` there, whose derivative is supported in a compact set
  `K` and bounded by `M` there, and for `‖J‖ ≤ B` along `u` on `K`, a `C²` section `ξ` with compact
  support in `S` satisfies `∫ ‖D_u (f ξ)‖² ≤ 2 ∫ ‖D_u ξ‖² + 2 (M (1 + B))² ∫_K ‖ξ‖²`.
* `TauCeti.Floer.exists_forall_sum_setIntegral_add_setIntegral_le_of_forall_le`: for a monotone
  family of compact truncations `K T`, an estimate at every height `R₀` of the energy on the ends
  beyond `R₀ + 1` plus the energy on `K R₀`, by `C' (X ξ + ∫_{K (R₀ + 1)} ‖ξ‖²)`, gives the estimate
  at a single height `T` of the energy on the ends beyond `T` plus the energy on `K T`.
* `TauCeti.SymplecticForm.setIntegral_sobolevDensity_le_mul_integral_floerLinearization_smul_add`:
  the core estimate. If `D_u` satisfies an `L²` estimate on sections supported in a compact set
  `K`, and the cutoff `f` is `1` to first order on `K₀ ⊆ K` with `f ξ` supported in `K`, the
  energy of `ξ` on `K₀` is at most `C₀ (∫ ‖D_u (f ξ)‖² + ∫_K ‖ξ‖²) + ∫_K ‖ξ‖²`.
* `TauCeti.Floer.sum_add_le_mul_add`: the arithmetic that sums the end and core estimates into
  one constant times `∫ ‖D_u ξ‖² + ∫_K ‖ξ‖²`.

The semi-Fredholm estimate of the formal adjoint `D_u^*`, whose kernel is the cokernel of `D_u`, is
patched in the same way, for covector fields `η` read on the ends as `(0, 1)`-forms
(`TauCeti.Floer.covectorPullback`) and with the `L²` norm of `D_u^* η` weighted by a weight `w`
that is positive on `S`.

* `TauCeti.Floer.continuous_sobolevDensity_covectorPullback`: the energy density of a `C¹` covector
  field supported in `S`, read in a `C²` chart, is continuous.
* `TauCeti.SymplecticForm.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le`: with `K`,
  `M` and `B` as above, a `C¹` cutoff `f` and `w ≤ Λ` on `K`, a `C¹` covector field `η` with
  compact support in `S` satisfies
  `∫ w ‖D_u^* (f η)‖² ≤ 2 ∫ w ‖D_u^* η‖² + 2 (M (1 + B))² Λ ∫_K ‖η‖²`.
* `TauCeti.SymplecticForm.norm_floerLinearizationAdjoint_fun_smul_le_add_of_mem_Icc`: for
  `0 ≤ f ≤ 1` and `g = f` or `g = 1 - f`, pointwise `‖D_u^* (g η)‖ ≤ ‖D_u^* η‖ + ‖e‖` for the error
  `e = D_u^* (f η) - f D_u^* η` of the cutoff.
* `TauCeti.Floer.fderiv_apply_of_comp_eq_smoothTransition` and
  `TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul_sub_of_comp_eq_smoothTransition`: for
  a chart `φ` with complex-linear derivative `a' + i b'` and a cutoff `f` with
  `f ∘ φ = ψ((s - a) / (b - a))`, the derivative of `f` at `φ ζ` is `β' (a', b') / (a'² + b'²)`, so
  the error of the cutoff at `φ ζ` is `-(β' / det dφ) η'(ζ)` for `η` read in the chart.
* `TauCeti.SymplecticForm.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le`: for such
  a chart `φ`, injective on the neck `[a, b] × [0, 1)` with `0 < ρ ≤ det dφ` there, and a cutoff `f`
  whose derivative vanishes off the image of the neck, the lintegral of `ρ ‖e‖²` for the error `e`
  is at most `(M / (b - a))²` times the `L²` norm of `η` read in `φ` over the neck.
* `integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le_of_lintegral_le`, in the namespace
  `TauCeti.SymplecticForm`: for a `C¹` cutoff `0 ≤ f ≤ 1` on `S`, `g = f` or `g = 1 - f`, and a
  bound `E` on the lintegral of `ρ ‖e‖²` for the error `e`,
  `∫ ρ ‖D_u^* (g η)‖² ≤ 2 ∫ ρ ‖D_u^* η‖² + 2 E`.
* `TauCeti.SymplecticForm.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le_of_le`: if
  `0 ≤ g ≤ w` on the support of `η`, then `C ∫ g ‖D_u^* η‖² ≤ max C 0 ∫ w ‖D_u^* η‖²`; this
  replaces the weights of the end estimates by `w`.
* `TauCeti.SymplecticForm.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le`: more generally,
  if `0 ≤ w₁ ≤ k w₂` on the support of `η`, then
  `C ∫ w₁ ‖D_u^* η‖² ≤ max C 0 k ∫ w₂ ‖D_u^* η‖²`.
* `setIntegral_sobolevDensity_le_mul_integral_mul_norm_floerLinearizationAdjoint_smul_add`, in the
  namespace `TauCeti.SymplecticForm`: the core estimate of the adjoint. If `D_u^*` satisfies an
  `L²` estimate on covector fields supported in `K`, `1 ≤ Λ w` on `K`, and the cutoff `f` is `1` to
  first order on `K₀ ⊆ K` with `f η` supported in `K`, the energy of `η` on `K₀` is at most
  `C₀ (Λ ∫ w ‖D_u^* (f η)‖² + ∫_K ‖η‖²)`.
* `TauCeti.Floer.sum_add_le_mul_add_of_weight`: the arithmetic that sums the end and core
  estimates of the adjoint into one constant times `∫ w ‖D_u^* η‖² + ∫_K ‖η‖²`.
* `TauCeti.Floer.le_mul_of_le_two_mul_add_two_mul`: the arithmetic that closes the patching of
  the adjoint at a long neck, absorbing the neck term of the cut pieces into the energy.

The injectivity estimate of the adjoint along a pre-glued map is patched at a long neck for the
energy `TauCeti.SymplecticForm.adjointEnergy` of a covector field, read in a finite family `φ` of
end charts beyond a height `T` plus its energy on a core `K`:

* `TauCeti.SymplecticForm.adjointEnergy_le_add`: the energy splits along a cutoff, given
  integrability of the energy densities read in the end charts.
* `TauCeti.SymplecticForm.setIntegral_norm_covectorPullback_sq_le_adjointEnergy`: the neck
  `[a, b] × [0, 1)` read in an end chart is part of the energy.
* `TauCeti.SymplecticForm.setIntegral_norm_sq_le_adjointEnergy`: the `L²` norm on the core is part
  of the energy.
* `adjointEnergy_eq_setIntegral_of_forall_notMem_tsupport`, in the namespace
  `TauCeti.SymplecticForm`: a covector field away from the core and from the other ends has the
  energy of its pullback to one end.
* `adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`, in the namespace
  `TauCeti.SymplecticForm`: an estimate along `u` is the same estimate along a map `w` that agrees
  with `u` near the support.
* `adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff`, in the namespace
  `TauCeti.SymplecticForm`: for a cutoff that rises along the neck of a holomorphic chart `ψ` with
  `ρ ≤ det dψ`, estimates for the two cut pieces with constants `C₁` and `C₀` and a long neck give
  the estimate with constant `8 (C₀ + C₁)`.

These are shared by the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm`), the spheres with moving input ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Patching`) and the pair of pants
capped at `0` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Patching`); the
bounds of the cut pieces and of the error of a neck cutoff, the absorption of the neck term and
the energy are shared by the patching of the adjoint estimate along a pair of pants, the
input-exchange family, the capped input-exchange family and a PSS plane pre-glued at an end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Adjoint`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Adjoint`,
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Patching`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical
  ends.
-/

public section

open Set MeasureTheory

namespace TauCeti.Floer

/-- **The core piece.** Let `f` be `1` to first order on a measurable set `K₀` contained in a
compact set `K`. A section `ξ` agrees to first order with its cut-off `f ξ` on `K₀`, so its energy
on `K₀` is at most the energy of `f ξ` on `K`. -/
theorem setIntegral_sobolevDensity_le_setIntegral_sobolevDensity_smul {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K₀ K : Set (ℝ × ℝ)} (hK₀ : MeasurableSet K₀)
    (hK : IsCompact K) (hK₀K : K₀ ⊆ K) {f : ℝ × ℝ → ℝ} (hf : ∀ z ∈ K₀, DifferentiableAt ℝ f z)
    (hf₀ : ∀ z ∈ K₀, f z = 1 ∧ fderiv ℝ f z = 0) {ξ : ℝ × ℝ → W} (hξ : Differentiable ℝ ξ)
    (hfξ : ContDiff ℝ 1 fun z ↦ f z • ξ z) :
    ∫ z in K₀, sobolevDensity ξ z ≤ ∫ z in K, sobolevDensity (fun w ↦ f w • ξ w) z := by
  calc _ = ∫ z in K₀, sobolevDensity (fun w ↦ f w • ξ w) z := by
        refine setIntegral_congr_fun hK₀ fun z hz ↦ ?_
        obtain ⟨h₁, h₀⟩ := hf₀ z hz
        rw [sobolevDensity_apply, sobolevDensity_apply, fderiv_fun_smul (hf z hz) (hξ z), h₁, h₀]
        simp
    _ ≤ _ := setIntegral_mono_set
        ((continuous_sobolevDensity hfξ).continuousOn.integrableOn_compact hK)
        (ae_of_all _ fun z ↦ sobolevDensity_nonneg _ z) (.of_forall fun _ hz ↦ hK₀K hz)

/-- **Continuity of the energy density of a pulled-back covector field.** Let `φ` be `C²`, and let
`J` be `C¹` along `u` and `u` be `C¹` at the points of a set `S`. Then the `W^{1,2}` energy density
of the pulled-back form `covectorPullback φ J u η` of a `C¹` covector field `η` supported in `S` is
continuous, since the pulled-back form is `C¹` (`TauCeti.Floer.contDiff_covectorPullback`). -/
theorem continuous_sobolevDensity_covectorPullback {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 2 φ) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {u : ℝ × ℝ → V} {S : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηS : tsupport η ⊆ S) :
    Continuous (sobolevDensity (covectorPullback φ J u η)) :=
  continuous_sobolevDensity (contDiff_covectorPullback (n := 1) hφ hJ hu hη hηS)

/-- **The derivative of a neck cutoff in a holomorphic chart.** Let `φ` be differentiable at `ζ`
with complex-linear derivative of nonzero Jacobian there, multiplication by `a' + i b'` for
`(a', b') = dφ (1, 0)`, and let `f` be differentiable at `φ ζ` with `f ∘ φ = ψ((s - a) / (b - a))`
for the smooth transition function `ψ`. Then at `φ ζ` the derivative of `f` is
`β' (a', b') / (a'² + b'²)`, for the derivative `β'` of `f ∘ φ` in `s`. -/
theorem fderiv_apply_of_comp_eq_smoothTransition {φ : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {ζ : ℝ × ℝ} {a b : ℝ} (hφ : DifferentiableAt ℝ φ ζ) (hf : DifferentiableAt ℝ f (φ ζ))
    (hfφ : f ∘ φ = fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
    (hJφ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ φ ζ).det ≠ 0) :
    fderiv ℝ f (φ ζ) (1, 0) =
        ((fderiv ℝ φ ζ).det)⁻¹ * ((fderiv ℝ φ ζ (1, 0)).1 *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) ∧
      fderiv ℝ f (φ ζ) (0, 1) =
        ((fderiv ℝ φ ζ).det)⁻¹ * ((fderiv ℝ φ ζ (1, 0)).2 *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) := by
  set L := fderiv ℝ f (φ ζ)
  set β' := deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹
  -- The chain rule for `f ∘ φ = ψ((s - a) / (b - a))`.
  have hg : HasFDerivAt (fun ζ : ℝ × ℝ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
      (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) •
        (b - a)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) ζ := by
    simpa only [div_eq_mul_inv] using
      (((hasFDerivAt_fst (p := ζ)).sub_const a).mul_const (b - a)⁻¹).smoothTransition
  have hc := hf.hasFDerivAt.comp ζ hφ.hasFDerivAt
  rw [hfφ] at hc
  have hL (v : ℝ × ℝ) : L (fderiv ℝ φ ζ v) = β' * v.1 := by
    have := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T v) (hc.unique hg)
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul] at this
    rw [this]
    ring
  -- `dφ` is multiplication by `a' + i b'`: `dφ (0, 1) = (-b', a')` and `det dφ = a'² + b'²`.
  set a' := (fderiv ℝ φ ζ (1, 0)).1
  set b' := (fderiv ℝ φ ζ (1, 0)).2
  have hdet' : (fderiv ℝ φ ζ).det = a' ^ 2 + b' ^ 2 := by
    rw [ContinuousLinearMap.det, hJφ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe,
      stdComplexLineReal_eq]
  have himag : fderiv ℝ φ ζ (0, 1) = (-b', a') := by
    have h := hJφ.apply_stdComplexLineImag_eq
    rwa [ContinuousLinearMap.coe_coe, stdComplexLineImag_eq, stdComplexLineReal_eq] at h
  have hD : a' ^ 2 + b' ^ 2 ≠ 0 := hdet' ▸ hdet
  have hlin (c d : ℝ) : L (c, d) = c * L (1, 0) + d * L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  have h₁ : a' * L (1, 0) + b' * L (0, 1) = β' := by
    have := hL (1, 0)
    rwa [show fderiv ℝ φ ζ (1, 0) = (a', b') from Prod.mk.eta.symm, hlin, mul_one] at this
  have h₂ : -b' * L (1, 0) + a' * L (0, 1) = 0 := by
    have := hL (0, 1)
    rwa [himag, hlin, mul_zero] at this
  rw [hdet']
  constructor
  · field_simp
    linear_combination a' * h₁ - b' * h₂
  · field_simp
    linear_combination b' * h₁ + a' * h₂

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The `L²` norm of the operator on a cut-off section.** Let `f` be `C²` on an open set `S`
with `|f| ≤ 1` there, with derivative supported in a compact set `K` and bounded by `M` there, and
let `‖J‖ ≤ B` along `u` on `K`. Then for a `C²` section `ξ` with compact support in `S`,
`∫ ‖D (f ξ)‖² ≤ 2 ∫ ‖D ξ‖² + 2 (M (1 + B))² ∫_K ‖ξ‖²`. -/
theorem integral_norm_floerLinearization_fun_smul_sq_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (hf₁ : ∀ z ∈ S, |f z| ≤ 1)
    (hfK : ∀ z ∈ S, fderiv ℝ f z ≠ 0 → z ∈ K) {M B : ℝ}
    (hM : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ M) (hB : ∀ z ∈ K, ‖J z (u z)‖ ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) (hξS : tsupport ξ ⊆ S) :
    ∫ z, ‖ω.floerLinearization J Ks Kt u (fun w ↦ f w • ξ w) z‖ ^ 2 ≤
      2 * (∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
        2 * (M * (1 + B)) ^ 2 * ∫ z in K, ‖ξ z‖ ^ 2 := by
  have hint {η : ℝ × ℝ → V} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
      (hηS : tsupport η ⊆ S) :
      Integrable fun z ↦ 1 * ‖ω.floerLinearization J Ks Kt u η z‖ ^ 2 := by
    simpa only [one_mul] using ω.integrable_norm_floerLinearization_sq
      (ω.continuous_floerLinearization_of_tsupport_subset hJ hKs hKt hu (hη.of_le one_le_two)
        hηS) hηc
  have hfξ : ContDiff ℝ 2 fun z ↦ f z • ξ z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (fun z hz ↦ (hf z hz).contDiffWithinAt) hξ.contDiffOn hS hξS
  simpa only [one_mul, mul_one] using integral_mul_norm_fun_smul_sq_le
    (D := ω.floerLinearization J Ks Kt u) (w := fun _ ↦ 1) (b := fun z ↦ ‖J z (u z)‖)
    (S := S) (fun _ ↦ zero_le_one) hK hfK hM hB (fun _ _ ↦ le_rfl) hξ.continuous
    (fun z hzS _ _ hM' hB' ↦ ω.norm_floerLinearization_fun_smul_sq_le J Ks Kt u ξ
      ((hf z hzS).differentiableAt two_ne_zero) (hξ.differentiable two_ne_zero z) (hf₁ z hzS)
      hM' hB')
    (fun z hzS ↦ ω.floerLinearization_of_notMem_tsupport J Ks Kt u fun h ↦
      hzS (hξS (tsupport_smul_subset_right _ _ h)))
    (hint hξ hξc hξS)
    (hint hfξ (hξc.smul_left (f := f)) ((tsupport_smul_subset_right _ _).trans hξS))

/-- **The core estimate.** Let `f` be `C²` on an open set `S`, `1` to first order on a measurable
set `K₀`, and `|f| ≤ 1` on a compact set `K ⊆ S` containing `K₀`. If `D_u` satisfies the `L²`
estimate `hint` on sections supported in `K`, then a `C²` section `ξ` with compact support in `S`,
whose cut-off `f ξ` is supported in `K`, satisfies
`∫_{K₀} (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C₀ (∫ ‖D_u (f ξ)‖² + ∫_K ‖ξ‖²) + ∫_K ‖ξ‖²`. -/
theorem setIntegral_sobolevDensity_le_mul_integral_floerLinearization_smul_add
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {K₀ K : Set (ℝ × ℝ)} (hK₀ : MeasurableSet K₀)
    (hK : IsCompact K) (hK₀K : K₀ ⊆ K) (hKS : K ⊆ S) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (hf₁ : ∀ z ∈ K, |f z| ≤ 1)
    (hf₀ : ∀ z ∈ K₀, f z = 1 ∧ fderiv ℝ f z = 0) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hint : ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η → tsupport η ⊆ K →
      ∫ z in K, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2) ≤
        C₀ * ∫ z in K, (‖ω.floerLinearization J Ks Kt u η z‖ ^ 2 + ‖η z‖ ^ 2))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) (hξS : tsupport ξ ⊆ S)
    (hfξK : tsupport (fun z ↦ f z • ξ z) ⊆ K) :
    ∫ z in K₀, sobolevDensity ξ z ≤
      C₀ * ((∫ z, ‖ω.floerLinearization J Ks Kt u (fun w ↦ f w • ξ w) z‖ ^ 2) +
        ∫ z in K, ‖ξ z‖ ^ 2) + ∫ z in K, ‖ξ z‖ ^ 2 := by
  set ξc : ℝ × ℝ → V := fun w ↦ f w • ξ w
  have hξc' : ContDiff ℝ 2 ξc :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (fun z hz ↦ (hf z hz).contDiffWithinAt) hξ.contDiffOn hS hξS
  have hcont := hξc'.continuous
  have hdcont := hξc'.continuous_fderiv two_ne_zero
  have hDcont := ω.continuous_floerLinearization_of_tsupport_subset hJ hKs hKt hu
    (hξc'.of_le one_le_two) ((tsupport_smul_subset_right _ _).trans hξS)
  have hI {g : ℝ × ℝ → ℝ} (hg : Continuous g) : IntegrableOn g K :=
    hg.continuousOn.integrableOn_compact hK
  have hξcY : ∫ z in K, ‖ξc z‖ ^ 2 ≤ ∫ z in K, ‖ξ z‖ ^ 2 :=
    integral_norm_smul_sq_le ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hf₁))
      (hI (by have := hξ.continuous; fun_prop))
  have hDK : ∫ z in K, ‖ω.floerLinearization J Ks Kt u ξc z‖ ^ 2 ≤
      ∫ z, ‖ω.floerLinearization J Ks Kt u ξc z‖ ^ 2 :=
    setIntegral_le_integral (ω.integrable_norm_floerLinearization_sq hDcont hξc.smul_left)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hsplit : ∫ z in K, (‖ω.floerLinearization J Ks Kt u ξc z‖ ^ 2 + ‖ξc z‖ ^ 2) =
      (∫ z in K, ‖ω.floerLinearization J Ks Kt u ξc z‖ ^ 2) + ∫ z in K, ‖ξc z‖ ^ 2 :=
    integral_add (hI (by fun_prop)) (hI (by fun_prop))
  calc _ ≤ ∫ z in K, sobolevDensity ξc z :=
        setIntegral_sobolevDensity_le_setIntegral_sobolevDensity_smul hK₀ hK hK₀K
          (fun z hz ↦ (hf z (hKS (hK₀K hz))).differentiableAt two_ne_zero) hf₀
          (hξ.differentiable two_ne_zero) (hξc'.of_le one_le_two)
    _ = (∫ z in K, (‖fderiv ℝ ξc z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ ξc z stdComplexLineImag‖ ^ 2)) + ∫ z in K, ‖ξc z‖ ^ 2 := by
        simp only [sobolevDensity_apply]
        exact integral_add (hI (by fun_prop)) (hI (by fun_prop))
    _ ≤ _ := by
        gcongr
        refine (hint hξc' hfξK).trans ?_
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add hDK hξcY) hC₀

/-- **The weighted `L²` norm of the formal adjoint on a cut-off covector field.** Let the data be
regular along `u` on an open set `S`, let `f` be `C¹` on `S` with `|f| ≤ 1`, with derivative
supported, on `S`, in a compact set `K` and bounded by `M` there, let `‖J‖ ≤ B` along `u` on `K`
and let the weight `w ≥ 0`, continuous on `S`, satisfy `w ≤ Λ` on `K`. Then for a `C¹` covector
field `η` with compact support in `S`,
`∫ w ‖D^* (f η)‖² ≤ 2 ∫ w ‖D^* η‖² + 2 (M (1 + B))² Λ ∫_K ‖η‖²`. This is the adjoint counterpart of
`integral_norm_floerLinearization_fun_smul_sq_le`, the cost of a cutoff in the patching of a
weighted semi-Fredholm estimate of `D_u^*`. -/
theorem integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) (hf₁ : ∀ z ∈ S, |f z| ≤ 1)
    (hfK : ∀ z ∈ S, fderiv ℝ f z ≠ 0 → z ∈ K) {M B Λ : ℝ}
    (hM : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ M) (hB : ∀ z ∈ K, ‖J z (u z)‖ ≤ B) {w : ℝ × ℝ → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hwc : ContinuousOn w S) (hΛ : ∀ z ∈ K, w z ≤ Λ)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ S) :
    ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z‖ ^ 2 ≤
      2 * (∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) +
        2 * (M * (1 + B)) ^ 2 * Λ * ∫ z in K, ‖η z‖ ^ 2 := by
  have hfη : ContDiff ℝ 1 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (fun z hz ↦ (hf z hz).contDiffWithinAt) hη.contDiffOn hS hηS
  refine integral_mul_norm_fun_smul_sq_le (D := ω.floerLinearizationAdjoint J Ks Kt u)
    (b := fun z ↦ ‖J z (u z)‖) hw hK hfK hM hB hΛ hη.continuous
    (fun z hzS _ _ hM' hB' ↦ ?_)
    (fun z hzS ↦ floerLinearizationAdjoint_of_notMem_tsupport fun h ↦
      hzS (hηS (tsupport_smul_subset_right _ _ h)))
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq hS hJ hKs hKt hu hwc hη subset_rfl hηc
      hηS)
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq hS hJ hKs hKt hu hwc hfη
      (tsupport_smul_subset_right _ _) hηc hηS)
  exact ω.norm_floerLinearizationAdjoint_fun_smul_sq_le (Ks := Ks) (Kt := Kt)
    ((hf z hzS).differentiableAt one_ne_zero) (hη.differentiable one_ne_zero z)
    (((hJ z hzS).differentiableAt one_ne_zero).comp (f := fun w ↦ (w, u w)) z
      (differentiableAt_id.prodMk ((hu z hzS).differentiableAt one_ne_zero)))
    (hf₁ z hzS) hM' hB'

/-- **The formal adjoint on a cut piece, pointwise.** Let `0 ≤ f z ≤ 1`, and let `g = f` or
`g = 1 - f`. At a point `z` where `η`, `f η` and `w ↦ J(w, u w)` are differentiable, the formal
adjoint on `g η` is at most that on `η` plus the error `D^* (f η) - f D^* η` of the cutoff. -/
theorem norm_floerLinearizationAdjoint_fun_smul_le_add_of_mem_Icc (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hη : DifferentiableAt ℝ η z)
    (hfη : DifferentiableAt ℝ (fun w ↦ f w • η w) z)
    (hJu : DifferentiableAt ℝ (fun w ↦ J w (u w)) z) (hf : f z ∈ Icc 0 1)
    (hg : g = f ∨ g = fun w ↦ 1 - f w) :
    ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ g w • η w) z‖ ≤
      ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ +
        ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z -
          f z • ω.floerLinearizationAdjoint J Ks Kt u η z‖ := by
  set err := ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z -
    f z • ω.floerLinearizationAdjoint J Ks Kt u η z
  have hsmul {c : ℝ} (hc : |c| ≤ 1) (θ : V →L[ℝ] ℝ) : ‖c • θ‖ ≤ ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  -- `D^* (g η) = g D^* η ± err` with `|g| ≤ 1`.
  rcases hg with rfl | rfl
  · rw [show ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ g w • η w) z =
        g z • ω.floerLinearizationAdjoint J Ks Kt u η z + err by simp [err]]
    exact (norm_add_le _ _).trans
      (add_le_add_left (hsmul (abs_le.2 ⟨by linarith [hf.1], hf.2⟩) _) _)
  · have h1f : (fun w ↦ (1 - f w) • η w) = η - fun w ↦ f w • η w :=
      funext fun w ↦ by rw [Pi.sub_apply]; module
    rw [h1f, floerLinearizationAdjoint_sub hη hfη hJu,
      show ω.floerLinearizationAdjoint J Ks Kt u η z -
          ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z =
        (1 - f z) • ω.floerLinearizationAdjoint J Ks Kt u η z + -err by
        simp only [err]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add_left (hsmul (abs_le.2 ⟨by linarith [hf.2], by linarith [hf.1]⟩) _) _

/-- **The error of a neck cutoff in a holomorphic chart.** For `φ` and `f` as in
`TauCeti.Floer.fderiv_apply_of_comp_eq_smoothTransition`, multiplying `η` by `f` changes the formal
adjoint at `φ ζ` by `-(β' / det dφ) η'(ζ)`, where `η' = η (φ ·) ∘ (a' + b' J)` is `η` read in the
chart (`TauCeti.Floer.covectorPullback`) and `β'` is the derivative of `f ∘ φ` in `s`. -/
theorem floerLinearizationAdjoint_fun_smul_sub_of_comp_eq_smoothTransition (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {φ : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} {a b : ℝ}
    (hφ : DifferentiableAt ℝ φ ζ) (hf : DifferentiableAt ℝ f (φ ζ))
    (hfφ : f ∘ φ = fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
    (hJφ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ φ ζ).det ≠ 0) (hη : DifferentiableAt ℝ η (φ ζ))
    (hJu : DifferentiableAt ℝ (fun z ↦ J z (u z)) (φ ζ)) :
    ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ f z • η z) (φ ζ) -
        f (φ ζ) • ω.floerLinearizationAdjoint J Ks Kt u η (φ ζ) =
      -(((fderiv ℝ φ ζ).det)⁻¹ *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) •
        covectorPullback φ J u η ζ := by
  obtain ⟨h₁, h₂⟩ := fderiv_apply_of_comp_eq_smoothTransition hφ hf hfφ hJφ hdet
  rw [floerLinearizationAdjoint_fun_smul hf hη hJu, stdComplexLineReal_eq, stdComplexLineImag_eq,
    h₁, h₂, covectorPullback_eq_add, stdComplexLineReal_eq]
  module

/-- **The error of a cutoff along the neck of a chart, integrated.** Let `ψ` be a `C²` chart which
is injective on the neck `[a, b] × [0, 1)` and maps it into a set `S`, holomorphic there with
Jacobian `det dψ` at least `ρ ∘ ψ > 0` for a weight `ρ`. Let `f` be differentiable on `S`, equal
to `β((s - a) / (b - a))` read in `ψ` for the smooth transition function `β`, and with derivative
zero on `S` off the image of the neck. Then for a `C¹` covector field `η` with support in `S`, the
`ρ`-weighted square norm of `D^*(f η) - f D^* η` is at most `(M / (b - a))²` times the `L²` norm
of `η` read in `ψ` (`TauCeti.Floer.covectorPullback`) over the neck, for the supremum `M` of the
derivative of the smooth transition function.

The error only lives on the image of the neck, where it is the derivative of the cutoff times `η`
read in `ψ` (`floerLinearizationAdjoint_fun_smul_sub_of_comp_eq_smoothTransition`); one Jacobian of
`ψ` goes into the change of variables, and `ρ ≤ det dψ` absorbs the other. -/
theorem lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {S : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, w z))
    (hw : ∀ z ∈ S, ContDiffAt ℝ 1 w z) {ρ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a < b) (hψ : ContDiff ℝ 2 ψ) (hψi : InjOn ψ (Icc a b ×ˢ Ico 0 1))
    (hψS : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ψ ζ ∈ S)
    (hψJ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hρ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, 0 < ρ (ψ ζ))
    (hψρ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ρ (ψ ζ) ≤ (fderiv ℝ ψ ζ).det)
    {f : ℝ × ℝ → ℝ} (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hfψ : f ∘ ψ = fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
    (hf0 : ∀ z ∈ S, z ∉ ψ '' (Icc a b ×ˢ Ico 0 1) → fderiv ℝ f z = 0)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηS : tsupport η ⊆ S) :
    ∫⁻ z, ENNReal.ofReal (ρ z *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z -
          f z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2) ≤
      ENNReal.ofReal (((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 *
        ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback ψ J w η ζ‖ ^ 2) := by
  have hJw (z : ℝ × ℝ) (hz : z ∈ S) : DifferentiableAt ℝ (fun z ↦ J z (w z)) z :=
    ((hJ z hz).comp₂ contDiffAt_id (hw z hz)).differentiableAt one_ne_zero
  have hψ' : Differentiable ℝ ψ := (hψ.of_le one_le_two).differentiable one_ne_zero
  have hψd (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) : 0 < (fderiv ℝ ψ ζ).det :=
    (hρ ζ hζ).trans_le (hψρ ζ hζ)
  -- The error vanishes off the image of the neck `[a, b] × [0, 1)` under `ψ`.
  have hsupp : Function.support (fun z ↦ ENNReal.ofReal (ρ z *
      ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z -
        f z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)) ⊆ ψ '' (Icc a b ×ˢ Ico 0 1) := by
    intro z hz
    by_contra hz'
    refine hz ?_
    suffices h : ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z -
        f z • ω.floerLinearizationAdjoint J Ks Kt w η z = 0 by
      simp [h]
    by_cases hzη : z ∈ tsupport η
    · have hzS := hηS hzη
      rw [floerLinearizationAdjoint_fun_smul (hf z hzS) (hη.differentiable one_ne_zero z)
        (hJw z hzS), hf0 z hzS hz']
      simp
    · rw [floerLinearizationAdjoint_of_notMem_tsupport
        (fun h ↦ hzη (tsupport_smul_subset_right _ _ h)),
        floerLinearizationAdjoint_of_notMem_tsupport hzη, smul_zero, sub_zero]
  -- `η` read in `ψ` is continuous, so its square norm is integrable over the neck.
  have hη' : Continuous (covectorPullback ψ J w η) :=
    (contDiff_covectorPullback (n := 1) hψ hJ hw hη hηS).continuous
  have hint : IntegrableOn (fun ζ ↦ ‖covectorPullback ψ J w η ζ‖ ^ 2)
      (Icc a b ×ˢ Ico (0 : ℝ) 1) :=
    ((hη'.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [← setLIntegral_eq_of_support_subset hsupp,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_Icc.prod measurableSet_Ico)
      (fun ζ _ ↦ (hψ' ζ).hasFDerivAt.hasFDerivWithinAt) hψi,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity)]
  refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (hψd ζ hζ),
    floerLinearizationAdjoint_fun_smul_sub_of_comp_eq_smoothTransition ω
      (hψ' ζ) (hf _ (hψS ζ hζ)) hfψ (hψJ ζ hζ) (hψd ζ hζ).ne'
      (hη.differentiable one_ne_zero _) (hJw _ (hψS ζ hζ))]
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.smoothTransition.mul_mul_norm_neg_inv_mul_deriv_smul_sq_le hab (hψd ζ hζ) (hψρ ζ hζ)
    (covectorPullback ψ J w η ζ)

/-- **The weighted `L²` norm of the formal adjoint on a cut piece.** Let `f` be `C¹` on an open
set `S` with `0 ≤ f ≤ 1` there, let `g = f` or `g = 1 - f`, and let `ρ ≥ 0` be continuous on `S`.
If the lintegral of `ρ ‖e‖²` for the error `e = D^* (f η) - f D^* η` of the cutoff is at most
`E ≥ 0`, then a `C¹` covector field `η` with compact support in `S` satisfies
`∫ ρ ‖D^* (g η)‖² ≤ 2 ∫ ρ ‖D^* η‖² + 2 E`. -/
theorem integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le_of_lintegral_le
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ S)
    (hρ : ∀ z, 0 ≤ ρ z) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S)
    (hf01 : ∀ z ∈ S, f z ∈ Icc 0 1) (hg : g = f ∨ g = fun z ↦ 1 - f z)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ S) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (ρ z *
        ‖ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ f z • η z) z -
          f z • ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) ≤ ENNReal.ofReal E) :
    ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ g z • η z) z‖ ^ 2 ≤
      2 * (∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) + 2 * E := by
  have hg1 : ContDiffOn ℝ 1 g S := by
    rcases hg with rfl | rfl
    exacts [hf, contDiffOn_const.sub hf]
  have hθ : ContDiff ℝ 1 fun z ↦ g z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hg1 hη.contDiffOn hS hηS
  have hfη : ContDiff ℝ 1 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn hS hηS
  -- Pointwise, the adjoint on `g η` is at most that on `η` plus the error; off the support of
  -- `η` it vanishes.
  have hpt (z : ℝ × ℝ) :
      ‖ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ g z • η z) z‖ ≤
        ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ +
          ‖ω.floerLinearizationAdjoint J Ks Kt u (fun z ↦ f z • η z) z -
            f z • ω.floerLinearizationAdjoint J Ks Kt u η z‖ := by
    by_cases hz : z ∈ tsupport η
    · have hzS := hηS hz
      exact ω.norm_floerLinearizationAdjoint_fun_smul_le_add_of_mem_Icc
        (hη.differentiable one_ne_zero z) (hfη.differentiable one_ne_zero z)
        (((hJ z hzS).comp₂ contDiffAt_id (hu z hzS)).differentiableAt one_ne_zero) (hf01 z hzS)
        hg
    · rw [floerLinearizationAdjoint_of_notMem_tsupport
        (fun h ↦ hz (tsupport_smul_subset_right _ _ h)), norm_zero]
      positivity
  have hint (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ1 : ContDiff ℝ 1 θ) (hθη : tsupport θ ⊆ tsupport η) :=
    ω.integrable_mul_norm_floerLinearizationAdjoint_sq hS hJ hKs hKt hu hρc hθ1 hθη hηc hηS
  exact integral_le_mul_add_mul_of_lintegral_ofReal_le zero_le_two zero_le_two
    (hint _ hθ (tsupport_smul_subset_right _ _)) (hint _ hη subset_rfl)
    (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _)) (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _))
    (fun z ↦ (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2).trans add_sq_le) (hρ z)).trans_eq (by ring))
    hE0 hE

/-- **Comparing weights in a weighted norm of the formal adjoint.** If `0 ≤ g ≤ w` on the support
of `η` and `w ‖D^* η‖²` is integrable, then `C ∫ g ‖D^* η‖² ≤ max C 0 ∫ w ‖D^* η‖²`. -/
theorem mul_integral_mul_norm_floerLinearizationAdjoint_sq_le_of_le
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {g w : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hgw : ∀ z ∈ tsupport η, g z ≤ w z)
    (hwi : Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) (C : ℝ) :
    C * ∫ z, g z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 ≤
      max C 0 * ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (integral_nonneg fun z ↦ mul_nonneg (hg z) (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (.of_forall fun z ↦ mul_nonneg (hg z) (sq_nonneg _)) hwi (.of_forall fun z ↦ ?_))
      (le_max_right _ _))
  by_cases hz : z ∈ tsupport η
  · exact mul_le_mul_of_nonneg_right (hgw z hz) (sq_nonneg _)
  · simp [floerLinearizationAdjoint_of_notMem_tsupport hz]

/-- **Changing the weight of an estimate of the formal adjoint.** If `w₁ ≤ k w₂` on the support of
`η`, with `w₁ ≥ 0` and `w₂ ‖D^* η‖²` integrable, then
`C ∫ w₁ ‖D^* η‖² ≤ max C 0 k ∫ w₂ ‖D^* η‖²`. This turns an end estimate of `D_u^*` against the
weight `w₁` of the end into one against the weight `w₂` of the domain. -/
theorem mul_integral_mul_norm_floerLinearizationAdjoint_sq_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {w₁ w₂ : ℝ × ℝ → ℝ} {k : ℝ} (hw₁ : ∀ z, 0 ≤ w₁ z)
    (hw : ∀ z ∈ tsupport η, w₁ z ≤ k * w₂ z)
    (hint : Integrable fun z ↦ w₂ z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) (C : ℝ) :
    C * ∫ z, w₁ z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 ≤
      max C 0 * k * ∫ z, w₂ z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (integral_nonneg fun z ↦ by have := hw₁ z; positivity)).trans
    (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z ↦ by have := hw₁ z; positivity)
    (hint.const_mul k) (.of_forall fun z ↦ ?_)
  beta_reduce
  by_cases hz : z ∈ tsupport η
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw z hz) (sq_nonneg _)
  · simp [floerLinearizationAdjoint_of_notMem_tsupport hz]


/-- **The core estimate of the adjoint.** Let `f` be `C²` on an open set `S`, `1` to first order
on a measurable set `K₀`, and `|f| ≤ 1` on a compact set `K ⊆ S` containing `K₀`, and let the
weight `w ≥ 0`, continuous on `S`, satisfy `1 ≤ Λ w` on `K`. If `D_u^*` satisfies the `L²` estimate
`hint` on covector fields supported in `K`, then a `C²` covector field `η` supported in `S`, whose
cut-off `f η` is supported in `K`, satisfies
`∫_{K₀} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²) ≤ C₀ (Λ ∫ w ‖D_u^* (f η)‖² + ∫_K ‖η‖²)`. This is the adjoint
counterpart of `setIntegral_sobolevDensity_le_mul_integral_floerLinearization_smul_add`. -/
theorem setIntegral_sobolevDensity_le_mul_integral_mul_norm_floerLinearizationAdjoint_smul_add
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ 1 u z) {K₀ K : Set (ℝ × ℝ)} (hK₀ : MeasurableSet K₀)
    (hK : IsCompact K) (hK₀K : K₀ ⊆ K) (hKS : K ⊆ S) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (hf₁ : ∀ z ∈ K, |f z| ≤ 1)
    (hf₀ : ∀ z ∈ K₀, f z = 1 ∧ fderiv ℝ f z = 0) {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hwc : ContinuousOn w S) {Λ : ℝ} (hΛ₀ : 0 ≤ Λ) (hΛ : ∀ z ∈ K, 1 ≤ Λ * w z) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hint : ∀ ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 θ → tsupport θ ⊆ K →
      ∫ z in K, sobolevDensity θ z ≤
        C₀ * ∫ z in K, (‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2 + ‖θ z‖ ^ 2))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) (hηS : tsupport η ⊆ S)
    (hfηK : tsupport (fun z ↦ f z • η z) ⊆ K) :
    ∫ z in K₀, sobolevDensity η z ≤
      C₀ * (Λ * (∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u (fun w ↦ f w • η w) z‖ ^ 2) +
        ∫ z in K, ‖η z‖ ^ 2) := by
  set ηc : ℝ × ℝ → V →L[ℝ] ℝ := fun w ↦ f w • η w
  have hηc' : ContDiff ℝ 2 ηc :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (fun z hz ↦ (hf z hz).contDiffWithinAt) hη.contDiffOn hS hηS
  have hηcY : ∫ z in K, ‖ηc z‖ ^ 2 ≤ ∫ z in K, ‖η z‖ ^ 2 :=
    integral_norm_smul_sq_le ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hf₁))
      ((hη.continuous.norm.pow 2).continuousOn.integrableOn_compact hK)
  calc _ ≤ ∫ z in K, sobolevDensity ηc z :=
        setIntegral_sobolevDensity_le_setIntegral_sobolevDensity_smul hK₀ hK hK₀K
          (fun z hz ↦ (hf z (hKS (hK₀K hz))).differentiableAt two_ne_zero) hf₀
          (hη.differentiable two_ne_zero) (hηc'.of_le one_le_two)
    _ ≤ C₀ * (Λ * (∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u ηc z‖ ^ 2) +
          ∫ z in K, ‖ηc z‖ ^ 2) :=
        ω.setIntegral_sobolevDensity_le_mul_integral_mul_norm_floerLinearizationAdjoint_add hS hJ
          hKs hKt hu hw hwc hK hΛ₀ hΛ hC₀ hint hηc' ((tsupport_smul_subset_right _ _).trans hηS)
          hfηK
    _ ≤ _ := by gcongr

end TauCeti.SymplecticForm

namespace TauCeti.Floer

/-- **Patching at two heights.** Let `K T` be a monotone family of compact truncations of a
domain `S`, let `G q ξ` be a field `ξ` read on the end `q`, and let `r` be a lower bound for the
heights. Suppose that for every height `R₀ ≥ r` above the heights `R q`, the energy of `G q ξ`
beyond `R₀ + 1` on the ends plus the energy of `ξ` on `K R₀` is at most
`C' (X ξ + ∫_{K (R₀ + 1)} ‖ξ‖²)`. Then at a single height `T ≥ r` the ends beyond `T` and the
truncation `K T` are bounded by `C (X ξ + ∫_{K (T + 1)} ‖ξ‖²)`: the bound at `R₀` controls the
ends and the bound at `R₀ + 1` the truncation. -/
theorem exists_forall_sum_setIntegral_add_setIntegral_le_of_forall_le
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {S : Set (ℝ × ℝ)} {K : ℝ → Set (ℝ × ℝ)} (hK : ∀ T, IsCompact (K T)) (hKm : Monotone K)
    {r : ℝ} {R : ι → ℝ} {G : ι → (ℝ × ℝ → W) → ℝ × ℝ → W}
    {X : (ℝ × ℝ → W) → ℝ}
    (h : ∀ R₀, r ≤ R₀ → (∀ q, R q < R₀) → ∃ C', 0 ≤ C' ∧ ∀ ⦃ξ : ℝ × ℝ → W⦄, ContDiff ℝ 2 ξ →
      HasCompactSupport ξ → tsupport ξ ⊆ S →
      (∑ q, ∫ ζ in Ioi (R₀ + 1) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (G q ξ) ζ) +
          ∫ z in K R₀, sobolevDensity ξ z ≤
        C' * (X ξ + ∫ z in K (R₀ + 1), ‖ξ z‖ ^ 2)) :
    ∃ C', 0 ≤ C' ∧ ∃ T, r ≤ T ∧ ∀ ⦃ξ : ℝ × ℝ → W⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ S →
      (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (G q ξ) ζ) +
        ∫ z in K T, sobolevDensity ξ z ≤ C' * (X ξ + ∫ z in K (T + 1), ‖ξ z‖ ^ 2) := by
  -- Patch at the heights `R₀` and `R₀ + 1`: the first controls the ends beyond `R₀ + 1`, the
  -- second the truncation `K (R₀ + 1)`.
  set R₀ := |r| + ∑ q, |R q| + 1
  have hsum : 0 ≤ ∑ q, |R q| := Finset.sum_nonneg fun q _ ↦ abs_nonneg _
  have hr := le_abs_self r
  have hR (q : ι) : R q < R₀ := by
    have := (le_abs_self (R q)).trans
      (Finset.single_le_sum (fun r _ ↦ abs_nonneg (R r)) (Finset.mem_univ q))
    linarith [abs_nonneg r]
  obtain ⟨C₁, hC₁, h₁⟩ := h R₀ (by linarith) hR
  obtain ⟨C₂, hC₂, h₂⟩ := h (R₀ + 1) (by linarith) fun q ↦ (hR q).trans (lt_add_one _)
  refine ⟨C₁ + C₂, by positivity, R₀ + 1, by linarith, fun ξ hξ hξc hξS ↦ ?_⟩
  have e₁ := h₁ hξ hξc hξS
  have e₂ := h₂ hξ hξc hξS
  have hY : ∫ z in K (R₀ + 1), ‖ξ z‖ ^ 2 ≤ ∫ z in K (R₀ + 1 + 1), ‖ξ z‖ ^ 2 :=
    setIntegral_mono_set ((hξ.continuous.norm.pow 2).continuousOn.integrableOn_compact (hK _))
      (ae_of_all _ fun _ ↦ sq_nonneg _) (.of_forall fun _ hz ↦ hKm (by linarith) hz)
  have hcore₀ : 0 ≤ ∫ z in K R₀, sobolevDensity ξ z :=
    setIntegral_nonneg (hK _).measurableSet fun z _ ↦ sobolevDensity_nonneg ξ z
  have hends₀ : 0 ≤ ∑ q, ∫ ζ in Ioi (R₀ + 1 + 1) ×ˢ Icc (0 : ℝ) 1, sobolevDensity (G q ξ) ζ :=
    Finset.sum_nonneg fun q _ ↦ setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Icc)
      fun ζ _ ↦ sobolevDensity_nonneg _ ζ
  nlinarith [mul_le_mul_of_nonneg_left hY hC₁]

/-- **Summing the pieces of the patching.** If the energy `E e` on each end `e` is at most
`C e (2 X + 2 c² Y)` with `C e ≥ 0`, and the energy `E₀` on the core is at most
`C₀ (2 X + 2 c² Y + Y) + Y` with `C₀ ≥ 0`, where `X` and `Y` are the nonnegative `L²` norms of
`D_u ξ` and of `ξ` on a compact part of the domain, then the total energy is at most
`(∑_e C e (2 + 2 c²) + C₀ (3 + 2 c²) + 1) (X + Y)`. -/
theorem sum_add_le_mul_add {ι : Type*} [Fintype ι] {E C : ι → ℝ} {E₀ C₀ c X Y : ℝ}
    (hC : ∀ e, 0 ≤ C e) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hE : ∀ e, E e ≤ C e * (2 * X + 2 * c ^ 2 * Y))
    (hE₀ : E₀ ≤ C₀ * (2 * X + 2 * c ^ 2 * Y + Y) + Y) :
    ∑ e, E e + E₀ ≤ (∑ e, C e * (2 + 2 * c ^ 2) + C₀ * (3 + 2 * c ^ 2) + 1) * (X + Y) := by
  have hcX := mul_nonneg (sq_nonneg c) hX
  have h₁ : 2 * X + 2 * c ^ 2 * Y ≤ (2 + 2 * c ^ 2) * (X + Y) := by linarith
  have h₂ : 2 * X + 2 * c ^ 2 * Y + Y ≤ (3 + 2 * c ^ 2) * (X + Y) := by linarith
  calc ∑ e, E e + E₀ ≤ ∑ e, C e * (2 + 2 * c ^ 2) * (X + Y) +
        (C₀ * ((3 + 2 * c ^ 2) * (X + Y)) + (X + Y)) := by
        gcongr with e
        · rw [mul_assoc]
          exact (hE e).trans (mul_le_mul_of_nonneg_left h₁ (hC e))
        · exact hE₀.trans (by gcongr; linarith)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **Summing the pieces of the patching of the adjoint.** If the energy `E e` on each end `e` is
at most `C e (2 X + 2 c² Λ Y)` with `C e ≥ 0`, and the energy `E₀` on the core is at most
`C₀ (Λ (2 X + 2 c² Λ Y) + Y)` with `C₀ ≥ 0`, where `X` is the nonnegative weighted `L²` norm of
`D_u^* η`, `Y` the nonnegative `L²` norm of `η` on a compact part of the domain and `Λ ≥ 0` bounds
the weight and its inverse there, then the total energy is at most
`(∑_e C e (2 + 2 c² Λ) + C₀ Λ (2 + 2 c² Λ) + C₀) (X + Y)`. This is the counterpart of
`sum_add_le_mul_add` for the formal adjoint. -/
theorem sum_add_le_mul_add_of_weight {ι : Type*} [Fintype ι] {E C : ι → ℝ} {E₀ C₀ c Λ X Y : ℝ}
    (hC : ∀ e, 0 ≤ C e) (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hE : ∀ e, E e ≤ C e * (2 * X + 2 * c ^ 2 * Λ * Y))
    (hE₀ : E₀ ≤ C₀ * (Λ * (2 * X + 2 * c ^ 2 * Λ * Y) + Y)) :
    ∑ e, E e + E₀ ≤
      (∑ e, C e * (2 + 2 * c ^ 2 * Λ) + C₀ * Λ * (2 + 2 * c ^ 2 * Λ) + C₀) * (X + Y) := by
  have hcX := mul_nonneg (mul_nonneg (sq_nonneg c) hΛ) hX
  have h₁ : 2 * X + 2 * c ^ 2 * Λ * Y ≤ (2 + 2 * c ^ 2 * Λ) * (X + Y) := by linarith
  calc ∑ e, E e + E₀ ≤ ∑ e, C e * (2 + 2 * c ^ 2 * Λ) * (X + Y) +
        C₀ * (Λ * ((2 + 2 * c ^ 2 * Λ) * (X + Y)) + (X + Y)) := by
        gcongr with e
        · rw [mul_assoc]
          exact (hE e).trans (mul_le_mul_of_nonneg_left h₁ (hC e))
        · exact hE₀.trans (by gcongr; linarith)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **Absorbing the neck term.** If the energy `E` of a covector field is at most `2 F + 2 G` for
the energies `F` and `G` of its far and near pieces, which are at most `C₁ (2 X + 2 κ N)` and
`C₀ (2 X + 2 κ N)` with `C₀, C₁ ≥ 0` and `κ = (M / (b - a))²`, where the neck term `N` is part of
the energy, `N ≤ E`, and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²`, then
`E ≤ 8 (C₀ + C₁) X`: the long neck absorbs the neck term. -/
theorem le_mul_of_le_two_mul_add_two_mul {E F G N X C₀ C₁ M a b : ℝ} (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hneck : 8 * (C₀ + C₁) * M ^ 2 ≤ (b - a) ^ 2)
    (hE : E ≤ 2 * F + 2 * G) (hF : F ≤ C₁ * (2 * X + 2 * ((M / (b - a)) ^ 2 * N)))
    (hG : G ≤ C₀ * (2 * X + 2 * ((M / (b - a)) ^ 2 * N))) (hN : N ≤ E) (hE₀ : 0 ≤ E) :
    E ≤ 8 * (C₀ + C₁) * X := by
  have hκ : 4 * (C₀ + C₁) * (M / (b - a)) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (sub_pos.2 hab) 2)]
    linarith
  have e₁ := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 4 * (C₀ + C₁) * (M / (b - a)) ^ 2)
  have e₂ := mul_le_mul_of_nonneg_right hκ hE₀
  linarith

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]

/-! ### The energy of a covector field on a domain with cylindrical ends -/

/-- The energy of a covector field `η` along `w` on a domain with finitely many cylindrical ends,
read in a family `φ` of end charts: the `W^{1,2}` energy beyond the height `T` of `η` read in the
chart `φ i` of each end `i` (`TauCeti.Floer.covectorPullback`), plus that of `η` on a core `K`.
It is the left side of the semi-Fredholm estimate of the adjoint and of the injectivity estimates
patched at a long neck. -/
noncomputable def adjointEnergy (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) : ℝ :=
  (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ) +
    ∫ z in K, sobolevDensity η z

/-- The defining equation of `TauCeti.SymplecticForm.adjointEnergy`: the energies of `η` beyond
the height `T` in the end charts `φ i`, plus its energy on the core `K`. -/
theorem adjointEnergy_def (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    adjointEnergy φ K J w T η =
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ) +
        ∫ z in K, sobolevDensity η z :=
  (rfl)

theorem adjointEnergy_nonneg (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    0 ≤ adjointEnergy φ K J w T η :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
    (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

/-- **Splitting the energy.** Let `S` be open, `J` `C¹` along `w` and `w` `C¹` on `S`, let `φ` be
a family of `C²` end charts, and let the core `K` be compact. Suppose that, read in each chart, the
energy density beyond the height `T` of every `C¹` covector field with compact support in `S` is
integrable. Then for a `C¹` function `f` on `S`, the energy of a `C¹` covector field `η` with
compact support in `S` is at most twice the sum of the energies of `f η` and `(1 - f) η`. -/
theorem adjointEnergy_le_add {S : Set (ℝ × ℝ)} (hS : IsOpen S) {φ : ι → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, w z))
    (hw : ∀ z ∈ S, ContDiffAt ℝ 1 w z) {T : ℝ}
    (hI : ∀ i ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ S →
      IntegrableOn (sobolevDensity (covectorPullback (φ i) J w θ)) (Ioi T ×ˢ Icc (0 : ℝ) 1))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ S) :
    adjointEnergy φ K J w T η ≤ 2 * adjointEnergy φ K J w T (fun z ↦ f z • η z) +
      2 * adjointEnergy φ K J w T (fun z ↦ (1 - f z) • η z) := by
  have hpiece {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g S) :
      ContDiff ℝ 1 (fun z ↦ g z • η z) ∧ HasCompactSupport (fun z ↦ g z • η z) ∧
        tsupport (fun z ↦ g z • η z) ⊆ S :=
    ⟨(ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hg hη.contDiffOn hS hηS,
      hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _)),
      (tsupport_smul_subset_right _ _).trans hηS⟩
  obtain ⟨h₁, h₁c, h₁S⟩ := hpiece hf
  obtain ⟨h₂, h₂c, h₂S⟩ := hpiece (contDiffOn_const.sub hf)
  have hsum : η = (fun z ↦ f z • η z) + fun z ↦ (1 - f z) • η z :=
    funext fun z ↦ by rw [Pi.add_apply]; module
  have hpb (i : ι) : covectorPullback (φ i) J w η =
      covectorPullback (φ i) J w (fun z ↦ f z • η z) +
        covectorPullback (φ i) J w (fun z ↦ (1 - f z) • η z) :=
    funext fun ζ ↦ by
      rw [Pi.add_apply, covectorPullback_fun_smul, covectorPullback_fun_smul]; module
  have hKi (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) : IntegrableOn (sobolevDensity θ) K :=
    (continuous_sobolevDensity hθ).continuousOn.integrableOn_compact hK
  have hends : ∀ i ∈ Finset.univ, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (φ i) J w η) ζ ≤
      2 * (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (φ i) J w (fun z ↦ f z • η z)) ζ) +
      2 * ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (φ i) J w (fun z ↦ (1 - f z) • η z)) ζ :=
    fun i _ ↦ hpb i ▸ setIntegral_sobolevDensity_add_le (measurableSet_Ioi.prod measurableSet_Icc)
      (fun ζ _ ↦ (contDiff_covectorPullback (n := 1) (hφ i) hJ hw h₁ h₁S).differentiable
        one_ne_zero ζ)
      (hI i h₁ h₁c h₁S) (hI i h₂ h₂c h₂S)
  have hcore := setIntegral_sobolevDensity_add_le hK.isClosed.measurableSet
    (fun z _ ↦ h₁.differentiable one_ne_zero z) (hKi _ h₁) (hKi _ h₂)
  rw [← hsum] at hcore
  have := add_le_add (Finset.sum_le_sum hends) hcore
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  simp only [adjointEnergy_def]
  linarith

/-- **The neck is part of the energy.** If the energy density of `η` read in the chart `φ i` is
integrable beyond the height `T < a`, the square norm of `η` read in `φ i` over the neck
`[a, b] × [0, 1)` is at most the energy of `η`. -/
theorem setIntegral_norm_covectorPullback_sq_le_adjointEnergy {φ : ι → ℝ × ℝ → ℝ × ℝ} {i : ι}
    (K : Set (ℝ × ℝ)) {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} {T a : ℝ} (hTa : T < a)
    (b : ℝ) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hI : IntegrableOn (sobolevDensity (covectorPullback (φ i) J w η))
      (Ioi T ×ˢ Icc (0 : ℝ) 1)) :
    ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (φ i) J w η ζ‖ ^ 2 ≤
      adjointEnergy φ K J w T η := by
  have hsub : Icc a b ×ˢ Ico (0 : ℝ) 1 ⊆ Ioi T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun _ hx ↦ hTa.trans_le hx.1) Ico_subset_Icc_self
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hI.mono_set hsub)
          (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)
    _ ≤ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ :=
        setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
          (ae_of_all _ fun _ hx ↦ hsub hx)
    _ ≤ adjointEnergy φ K J w T η :=
        (Finset.single_le_sum (f := fun i ↦ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (φ i) J w η) ζ)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
          (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _))

/-- **The core is part of the energy.** If the energy density of `η` is integrable on the core
`K`, the square norm of `η` over `K` is at most the energy of `η`. -/
theorem setIntegral_norm_sq_le_adjointEnergy (φ : ι → ℝ × ℝ → ℝ × ℝ) {K : Set (ℝ × ℝ)}
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hI : IntegrableOn (sobolevDensity η) K) :
    ∫ z in K, ‖η z‖ ^ 2 ≤ adjointEnergy φ K J w T η :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hI
    (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _))

/-- **A field away from the core and the other ends only sees one end.** If a covector field `θ`
vanishes near every point of the core `K` and, for `T₀ ≤ T`, its support meets no point `φ i ζ`
with `ζ.1 > T₀` of a chart `φ i` other than `φ q`, then its energy is that of its pullback to the
chart `φ q` beyond the height `T`. -/
theorem adjointEnergy_eq_setIntegral_of_forall_notMem_tsupport {φ : ι → ℝ × ℝ → ℝ × ℝ}
    {K : Set (ℝ × ℝ)} (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) {T₀ T : ℝ} (hT : T₀ ≤ T)
    {θ : ℝ × ℝ → V →L[ℝ] ℝ} (q : ι) (hK : ∀ z ∈ K, z ∉ tsupport θ)
    (hφ : ∀ i ≠ q, ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → φ i ζ ∉ tsupport θ) :
    adjointEnergy φ K J w T θ =
      ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ q) J w θ) ζ := by
  -- On the core the field vanishes near every point.
  have hcore : ∫ z in K, sobolevDensity θ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [sobolevDensity_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 (hK z hz)),
      sobolevDensity_zero]
  -- On the other ends its pullback vanishes beyond the height `T₀`.
  have hend (i : ι) (hi : i ≠ q) : ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (φ i) J w θ) ζ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
    have h0 : covectorPullback (φ i) J w θ =ᶠ[nhds ζ] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (hT.trans_lt hζ.1)] with ζ' hζ'
      exact covectorPullback_eq_zero_of_apply_eq_zero _ _ _
        (image_eq_zero_of_notMem_tsupport (hφ i hi ζ' hζ'))
    rw [sobolevDensity_congr_of_eventuallyEq h0, sobolevDensity_zero]
  rw [adjointEnergy_def, hcore, add_zero,
    Finset.sum_eq_single q (fun i _ hi ↦ hend i hi) (by simp)]

variable [FiniteDimensional ℝ V]

/-- **Moving an estimate to a map that agrees near the support.** If `w = u` near every point of
the support of a covector field `θ`, an estimate of the energy of `θ` along `u` by
`∫ ρ ‖D^*_u θ‖²` is the same estimate along `w`. -/
theorem adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u w : ℝ × ℝ → V} (ρ : ℝ × ℝ → ℝ)
    (T C : ℝ) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hwu : ∀ z ∈ tsupport θ, w =ᶠ[nhds z] u)
    (hu : adjointEnergy φ K J u T θ ≤
      C * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2) :
    adjointEnergy φ K J w T θ ≤
      C * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w θ z‖ ^ 2 := by
  have hpb (i : ι) : covectorPullback (φ i) J w θ = covectorPullback (φ i) J u θ :=
    covectorPullback_congr_map_of_support _ J θ fun z hz ↦ (hwu z (subset_tsupport _ hz)).eq_of_nhds
  rw [ω.floerLinearizationAdjoint_congr_map_of_tsupport J Ks Kt θ hwu]
  simpa only [adjointEnergy_def, hpb] using hu

/-- **Patching the estimate of the formal adjoint along a cutoff at a long neck.** Let
`(J, K_s, K_t)` be data on an open set `S` with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that
is `C¹` on `S`, let `ρ ≥ 0` be continuous on `S`, let `φ` be a family of `C²` end charts in which
the energy density beyond `T` of every `C¹` covector field with compact support in `S` is
integrable, and let the core `K` be compact. Let the chart `ψ = φ q` of the end `q` satisfy the
hypotheses of `lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le` for the weight `ρ`
on the neck `[a, b] × [0, 1)`, together with a `C¹` cutoff `f` on `S` with values in `[0, 1]`. If
the neck is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the supremum `M` of the derivative of the smooth
transition function, `T < a`, and the energies of the pieces `f η` and `(1 - f) η` of a `C¹`
covector field `η` with compact support in `S` are at most `C₁` and `C₀` times
`∫ ρ ‖D^*_w ·‖²`, then `E(η) ≤ 8 (C₀ + C₁) ∫ ρ ‖D^*_w η‖²`. -/
theorem adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff (ω : SymplecticForm V)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry J) (z, w z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry Kt) (z, w z))
    (hw : ∀ z ∈ S, ContDiffAt ℝ 1 w z) {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ S)
    (hρ : ∀ z, 0 ≤ ρ z) {φ : ι → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {T : ℝ}
    (hI : ∀ i ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ S →
      IntegrableOn (sobolevDensity (covectorPullback (φ i) J w θ)) (Ioi T ×ˢ Icc (0 : ℝ) 1))
    {q : ι} {ψ : ℝ × ℝ → ℝ × ℝ} (hφψ : φ q = ψ) {a b C₀ C₁ : ℝ} (hTa : T < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hψi : InjOn ψ (Icc a b ×ˢ Ico 0 1)) (hψS : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ψ ζ ∈ S)
    (hψJ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψρ₀ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, 0 < ρ (ψ ζ))
    (hψρ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ρ (ψ ζ) ≤ (fderiv ℝ ψ ζ).det)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) (hf01 : ∀ z ∈ S, f z ∈ Icc 0 1)
    (hfψ : f ∘ ψ = fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
    (hf0 : ∀ z ∈ S, z ∉ ψ '' (Icc a b ×ˢ Ico 0 1) → fderiv ℝ f z = 0)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ S)
    (hfar : adjointEnergy φ K J w T (fun z ↦ f z • η z) ≤
      C₁ * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z‖ ^ 2)
    (hnear : adjointEnergy φ K J w T (fun z ↦ (1 - f z) • η z) ≤
      C₀ * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ (1 - f z) • η z) z‖ ^ 2) :
    adjointEnergy φ K J w T η ≤
      8 * (C₀ + C₁) * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  subst hφψ
  -- The adjoint on each cut piece, up to the error of the cutoff on the neck.
  have hX (g : ℝ × ℝ → ℝ) (hg : g = f ∨ g = fun z ↦ 1 - f z) :=
    ω.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le_of_lintegral_le hS hJ hKs hKt hw
      hρc hρ hf hf01 hg hη hηc hηS
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (ω.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le hJ hw hab (hφ q) hψi hψS
        hψJ hψρ₀ hψρ
        (fun z hz ↦ (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero) hfψ hf0 hη hηS)
  -- The neck term is part of the energy of `η`, and the long neck absorbs it.
  exact le_mul_of_le_two_mul_add_two_mul hab hC₀ hC₁ hneck
    (adjointEnergy_le_add hS hφ hK hJ hw hI hf hη hηc hηS)
    (hfar.trans (mul_le_mul_of_nonneg_left (hX f (Or.inl rfl)) hC₁))
    (hnear.trans (mul_le_mul_of_nonneg_left (hX _ (Or.inr rfl)) hC₀))
    (setIntegral_norm_covectorPullback_sq_le_adjointEnergy K hTa b (hI q hη hηc hηS))
    (adjointEnergy_nonneg φ K J w T η)

end TauCeti.SymplecticForm
