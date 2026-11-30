/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complexification

/-!
# The Helmholtz–Weyl decomposition and the Leray projection on the Fourier side

Let `E` be a finite-dimensional real inner product space with Lebesgue measure. The Fourier
transform `û` of a real field `u ∈ L²(E; E)` takes values in the Hilbert-space complexification
`E_ℂ = WithLp 2 (Complexification E)`: it is the `L²` Fourier transform of `u` followed by the
isometric inclusion `E → E_ℂ`. On the Fourier side the Helmholtz–Weyl decomposition is pointwise:

* `u` is solenoidal exactly when `û(ξ)` is orthogonal to `ξ` for almost every `ξ`;
* `u` is a gradient exactly when `û(ξ)` is a complex multiple of `ξ` for almost every `ξ`;
* the Leray projection `ℙ` acts at each frequency as the orthogonal projection onto the
  complement of `ξ`, `(ℙu)^(ξ) = û(ξ) - (⟪ξ, û(ξ)⟫ / ‖ξ‖²) ξ`.

So `ℙ` is the Fourier multiplier with the matrix symbol `1 - ξ ⊗ ξ / ‖ξ‖²`, whose entries are
products of symbols of Riesz transforms. In components along an orthonormal basis, with `Rⱼ` the
Riesz transform of symbol `-i ξⱼ / ‖ξ‖`, this is the **Riesz-transform formula**

`(ℙu)ⱼ = uⱼ + ∑ₖ Rⱼ Rₖ uₖ`.

Through this formula the `Lᵖ` bounds for the Riesz transforms, `1 < p < ∞`, give `Lᵖ` bounds for
`ℙ`. The Riesz transforms act on complex-valued functions, so a component `⟪v, u⟫` is regarded as a
complex function, `(Complex.ofRealCLM ∘L innerSL ℝ v).compLp u`. The Riesz transforms map real
functions to real functions (`TauCeti.star_rieszTransform_apply`), so every term of the formula is
real.

## The argument

If `u` is solenoidal, then `∑ⱼ ∂ⱼuⱼ = 0` as a tempered distribution, and its Fourier transform is
`2πi ⟪ξ, û(ξ)⟫`. If `u` is a gradient, then it is curl free, `∂ᵢuⱼ = ∂ⱼuᵢ`, so `ξᵢ ûⱼ = ξⱼ ûᵢ` and
`û(ξ)` is a multiple of `ξ`. Applied to the two terms of `u = ℙu + (u - ℙu)`, these give the
formula for `ℙ`, and the converses follow from the formula.

## Main declarations

* `TauCeti.coeFn_fourier_lerayProjection`: the symbol of the Leray projection, and
  `TauCeti.coeFn_fourier_compLp_lerayProjection`, its form for a single component.
* `TauCeti.mem_solenoidalLp_two_iff_ae_inner_fourier_eq_zero`: solenoidal fields on the Fourier
  side.
* `TauCeti.mem_wassersteinTangentSpace_iff_ae_fourier_mem_span`: gradients on the Fourier side.
* `TauCeti.compLp_lerayProjection_eq_add_sum_rieszTransform`: the Riesz-transform formula for the
  Leray projection.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018,
  Exercise 17.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, §2.1.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace WithLp
open scoped FourierTransform SchwartzMap LineDeriv Distributions InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pairing of a real vector `ξ` with a complex vector, expanded in a real orthonormal
basis. -/
private theorem inner_toLp_ofReal_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ξ : E) (z : WithLp 2 (Complexification E)) :
    ⟪toLp 2 (Complexification.ofReal ξ), z⟫_ℂ =
      ∑ i, (⟪ξ, b i⟫_ℝ : ℂ) * ⟪toLp 2 (Complexification.ofReal (b i)), z⟫_ℂ := by
  simp [← b.complexifyL2.sum_inner_mul_inner (toLp 2 (Complexification.ofReal ξ)) z]

/-- If the components of a complex vector `z` in a real orthonormal basis satisfy
`ξᵢ zⱼ = ξⱼ zᵢ`, then `‖ξ‖² z = ⟪ξ, z⟫ ξ`. -/
private theorem norm_sq_smul_eq_inner_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ξ : E} {z : WithLp 2 (Complexification E)}
    (h : ∀ i j, (⟪ξ, b i⟫_ℝ : ℂ) * ⟪toLp 2 (Complexification.ofReal (b j)), z⟫_ℂ =
      (⟪ξ, b j⟫_ℝ : ℂ) * ⟪toLp 2 (Complexification.ofReal (b i)), z⟫_ℂ) :
    ((‖ξ‖ : ℂ) ^ 2) • z = ⟪toLp 2 (Complexification.ofReal ξ), z⟫_ℂ •
      toLp 2 (Complexification.ofReal ξ) := by
  refine b.complexifyL2.repr.injective ?_
  ext j
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, inner_smul_right,
    inner_smul_right, OrthonormalBasis.complexifyL2_apply, complexification_inner_toLp_ofReal,
    inner_toLp_ofReal_eq_sum b ξ, ← Complex.ofReal_pow, ← b.sum_sq_inner_left,
    Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm ξ (b j)]
  push_cast
  linear_combination (⟪ξ, b i⟫_ℝ : ℂ) * h i j

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### Solenoidal fields and gradients on the Fourier side -/

/-- The derivative of a component of a real field as a tempered distribution, tested against a
real test function. -/
private theorem lineDerivOp_component_apply (u : Lp E 2 (volume : Measure E)) (v w : E)
    (φ : 𝓢(E, ℝ)) (hφ : HasCompactSupport φ) :
    (∂_{v} (((Complex.ofRealCLM ∘L innerSL ℝ w).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
      -((∫ x, (∂_{v} (φ.toTestFunction hφ (by simp) : 𝓓((⊤ : Opens E), ℝ))) x *
        ⟪w, u x⟫_ℝ : ℝ) : ℂ) := by
  rw [← ContinuousLinearMap.compLp_compLp,
    Lp.lineDerivOp_toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ w).coeFn_compLp u] with x hx
  rw [hx, innerSL_apply_apply, TestFunction.lineDerivOp_apply, SchwartzMap.coe_toTestFunction]

/-- The Fourier transform of a solenoidal field is orthogonal to the frequency. -/
private theorem ae_inner_fourier_eq_zero {u : Lp E 2 (volume : Measure E)}
    (hu : u ∈ solenoidalLp E 2 volume) :
    ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ),
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  -- `∑ᵢ ∂ᵢuᵢ = 0` as a tempered distribution.
  have hdiv : ∑ i, ∂_{b i} (((Complex.ofRealCLM ∘L innerSL ℝ (b i)).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∑ i, ∂_{b i} ((0 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
    set ψ : 𝓓((⊤ : Opens E), ℝ) := φ.toTestFunction hφ (by simp)
    have hψ : ∑ i, ∫ x, (∂_{b i} ψ) x * ⟪b i, u x⟫_ℝ = 0 := by
      rw [← integral_finsetSum _ fun i _ ↦
        (∂_{b i} ψ).integrable_mul_inner_of_memLp (Lp.memLp u) (b i),
        ← mem_solenoidalLp_iff_integral_inner_eq_zero.1 hu ψ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
        TestFunction.lineDerivCLM_apply_eq_inner]
      rw [← b.sum_inner_mul_inner (u x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u x) (b i), mul_comm]
    simp only [sum_apply, lineDerivOp_component_apply u _ _ φ hφ, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum]
    rw [hψ, Lp.toTemperedDistribution_zero]
    simp only [LineDeriv.lineDerivOp_zero, Finset.sum_const_zero, zero_apply, Complex.ofReal_zero,
      neg_zero]
  filter_upwards [Lp.sum_smul_coeFn_fourier_of_sum_lineDerivOp_eq hdiv,
    ae_all_iff.2 fun i ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b i) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h₁ h₂ h₃
  rw [inner_toLp_ofReal_eq_sum b]
  simpa only [h₂, h₃, FourierTransform.fourier_zero, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, smul_eq_mul, mul_zero] using h₁

/-- The Fourier transform of a square integrable gradient is a multiple of the frequency. -/
private theorem ae_norm_sq_smul_fourier_eq {u : Lp E 2 (volume : Measure E)}
    (hu : u ∈ wassersteinTangentSpace volume) :
    ∀ᵐ ξ, ((‖ξ‖ : ℂ) ^ 2) • 𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ =
      ⟪toLp 2 (Complexification.ofReal ξ),
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ •
          toLp 2 (Complexification.ofReal ξ) := by
  let b := stdOrthonormalBasis ℝ E
  rw [← orthogonal_solenoidalLp_two, orthogonal_solenoidalLp_two_eq_curlFreeLp,
    ClosedSubmodule.mem_toSubmodule_iff, mem_curlFreeLp_iff] at hu
  -- `∂ᵢuⱼ = ∂ⱼuᵢ` as tempered distributions.
  have hcurl (i j) : ∑ _ : Unit, ∂_{b i} (((Complex.ofRealCLM ∘L innerSL ℝ (b j)).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∑ _ : Unit, ∂_{b j} (((Complex.ofRealCLM ∘L innerSL ℝ (b i)).compLp u :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton,
      lineDerivOp_component_apply u _ _ φ hφ, hu]
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      Lp.sum_smul_coeFn_fourier_of_sum_lineDerivOp_eq (hcurl i j),
    ae_all_iff.2 fun i ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b i) u] with ξ h₁ h₂
  refine norm_sq_smul_eq_inner_smul b fun i j ↦ ?_
  simpa only [h₂, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul] using h₁ i j

/-- **The symbol of the Leray projection.** On the Fourier side, `ℙ` is the orthogonal projection
onto the complement of the frequency: `(ℙu)^(ξ) = û(ξ) - (⟪ξ, û(ξ)⟫ / ‖ξ‖²) ξ` for almost every
`ξ`. Here `û` is the Fourier transform of `u` regarded as a field with values in the
complexification of `E`, whose inner product is conjugate-linear in the first variable. -/
theorem coeFn_fourier_lerayProjection (u : Lp E 2 (volume : Measure E)) :
    (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)) :
      Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ -
          (⟪toLp 2 (Complexification.ofReal ξ),
            𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ / (‖ξ‖ : ℂ) ^ 2) •
              toLp 2 (Complexification.ofReal ξ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton (WithLp 2 (Complexification E)) :=
      ⟨fun _ _ ↦ ofLp_injective 2
        (Complexification.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    exact .of_forall fun _ ↦ Subsingleton.elim _ _
  -- Split `u` into its solenoidal part `ℙu` and its gradient part `u - ℙu`.
  have hsplit : 𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) =
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)) +
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u - lerayProjection volume u)) := by
    rw [← FourierTransform.fourier_add, ← map_add, add_sub_cancel]
  rw [hsplit]
  filter_upwards [ae_inner_fourier_eq_zero (lerayProjection_apply_mem u),
    ae_norm_sq_smul_fourier_eq (sub_lerayProjection_mem_wassersteinTangentSpace u),
    Lp.coeFn_add (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)))
      (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u - lerayProjection volume u))),
    Measure.ae_ne volume 0] with ξ h₁ h₂ h₃ hξ
  have hξ' : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ))
  rw [h₃, Pi.add_apply, inner_add_right, h₁, zero_add, div_eq_inv_mul, mul_smul, ← h₂,
    inv_smul_smul₀ hξ', add_sub_cancel_right]

/-- A real field is determined by the Fourier transform of its complexification. -/
private theorem coeFn_fourier_ae_eq_iff {u v : Lp E 2 (volume : Measure E)} :
    (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) :
      Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) =ᵐ[volume]
        (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v) :
          Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) ↔ u = v := by
  refine ⟨fun h ↦ ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume).injective ?_, fun h ↦ by rw [h]⟩
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ (Lp.ext h)

/-- **Solenoidal fields on the Fourier side.** A square integrable field `u` is solenoidal exactly
when `⟪ξ, û(ξ)⟫ = 0` for almost every `ξ`. -/
theorem mem_solenoidalLp_two_iff_ae_inner_fourier_eq_zero {u : Lp E 2 (volume : Measure E)} :
    u ∈ solenoidalLp E 2 volume ↔ ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ),
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ = 0 := by
  refine ⟨ae_inner_fourier_eq_zero, fun h ↦ ?_⟩
  rw [← lerayProjection_eq_self_iff, ← coeFn_fourier_ae_eq_iff]
  filter_upwards [coeFn_fourier_lerayProjection u, h] with ξ h₁ h₂
  rw [h₁, h₂, zero_div, zero_smul, sub_zero]

/-- **Gradients on the Fourier side.** A square integrable field `u` is a limit of gradients of
test functions (equivalently a weak gradient, see
`TauCeti.mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn`) exactly when `û(ξ)` is a complex
multiple of `ξ` for almost every `ξ`. -/
theorem mem_wassersteinTangentSpace_iff_ae_fourier_mem_span {u : Lp E 2 (volume : Measure E)} :
    u ∈ wassersteinTangentSpace volume ↔ ∀ᵐ ξ,
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ ∈
        ℂ ∙ toLp 2 (Complexification.ofReal ξ) := by
  rw [← lerayProjection_eq_zero_iff, ← coeFn_fourier_ae_eq_iff, map_zero,
    FourierTransform.fourier_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [coeFn_fourier_lerayProjection u,
    Lp.coeFn_zero (WithLp 2 (Complexification E)) 2 (volume : Measure E)] with ξ h₁ h₂
  rw [h₁, h₂, Pi.zero_apply, ← Submodule.starProjection_eq_self_iff,
    Submodule.starProjection_singleton, complexification_norm_toLp_ofReal, sub_eq_zero, eq_comm]
  norm_cast

/-! ### The Riesz-transform formula -/

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- **The symbol of the Leray projection, in components.** In every orthonormal basis `eₖ`, the
Fourier transform of the component of `ℙu` along `v` is
`(ℙu)ᵥ^(ξ) = ûᵥ(ξ) - ∑ₖ (⟪ξ, v⟫ ⟪ξ, eₖ⟫ / ‖ξ‖²) ûₖ(ξ)` for almost every `ξ`. -/
theorem coeFn_fourier_compLp_lerayProjection (v : E) (u : Lp E 2 (volume : Measure E)) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
        𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) ξ - ∑ k, hessianSymbol v (b k) ξ *
          𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) ξ := by
  filter_upwards [Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp v (lerayProjection volume u),
    coeFn_fourier_lerayProjection u, Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp v u,
    ae_all_iff.2 fun k ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b k) u]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, inner_sub_right, inner_smul_right, complexification_inner_toLp_ofReal,
    inner_toLp_ofReal_eq_sum b ξ, Finset.sum_div, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [h₄, hessianSymbol_apply, real_inner_comm ξ v]
  push_cast
  ring

/-- **The Riesz-transform formula for the Leray projection.** In every orthonormal basis `eₖ`, the
component of `ℙu` along `v` is `⟪v, ℙu⟫ = ⟪v, u⟫ + ∑ₖ R_v Rₖ ⟪eₖ, u⟫`; for `v = eⱼ` this reads
`(ℙu)ⱼ = uⱼ + ∑ₖ Rⱼ Rₖ uₖ`. The components are regarded as complex functions. -/
theorem compLp_lerayProjection_eq_add_sum_rieszTransform (v : E)
    (u : Lp E 2 (volume : Measure E)) :
    (Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u) =
      (Complex.ofRealCLM ∘L innerSL ℝ v).compLp u + ∑ k, rieszTransform ℂ v
        (rieszTransform ℂ (b k) ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u)) := by
  simp only [rieszTransform_rieszTransform_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  suffices h : 𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u)) =
      𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) - ∑ k,
        (hessianSymbolLp v (b k) • 𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) :
          Lp ℂ 2 (volume : Measure E)) by
    simp only [← Lp.fourier_fourierMultiplierCLM, ← FourierTransform.fourier_sum,
      ← FourierTransform.fourier_sub] at h
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h
  apply Lp.ext
  filter_upwards [coeFn_fourier_compLp_lerayProjection b v u, Lp.coeFn_sub
      (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u)) (∑ k, (hessianSymbolLp v (b k) •
        𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) : Lp ℂ 2 (volume : Measure E))),
    Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ (hessianSymbolLp v (b k) •
      𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) : Lp ℂ 2 (volume : Measure E)),
    ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v (b k))
      (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u)),
    ae_all_iff.2 fun k ↦ coeFn_hessianSymbolLp v (b k)] with ξ h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, Pi.sub_apply, h₃, h₄, Pi.smul_apply', h₅, smul_eq_mul]

end TauCeti
