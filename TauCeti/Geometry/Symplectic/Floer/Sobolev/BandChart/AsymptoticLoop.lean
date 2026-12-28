/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.ChangeEnd
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Changing the asymptotic loop of a Cauchy–Riemann operator at an end

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`Im ⟪·, ·⟫`, let `U` be a planar domain with a weight `ρ`, and let `φ` be a conformal band chart of
an end of `U` (`TauCeti.ConformalBandChart`). An operator `D ξ = ∂s ξ + i ∂t ξ + C(z) ξ` on `U`
has the coefficient field `(√ρ)⁻¹ C` on conformal jets. Since `φ` is holomorphic, `D` read along
`φ` is, up to the factor `conj φ'`, the operator `∂s + i (∂t - S)` for `S = i conj(φ') C(φ)`. This
file proves that if this field of maps converges to a nondegenerate loop `S(t)` far out on the end,
then changing the loop changes the index of `D` by the difference of the Conley–Zehnder indices
(`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub`):

`ind D = ind D₀ + CZ(Ψ) - CZ(Ψ₀)`,

for operators `D₀` and `D` whose zeroth-order terms come together off compact sets away from the
end, with the asymptotic loops `S₀` and `S` of propagators `Ψ₀` and `Ψ`. The loops need only be
continuous, and the operators need not be linearizations of a Floer equation along a map. This
reduces the index on a surface with cylindrical ends to that of a model operator, one end at a
time.

The proof reads the coefficient field along `φ`: it is the rotation `φ' / |φ'|` composed with the
coefficient field of `∂s + i (∂t - S)`
(`TauCeti.ConformalBandChart.firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp`). When the
rotation depends only on the angle `t`, as on the ends `exp (2π (s + i t))`, the cylinder operator
that interpolates between the two loops is Fredholm of index `CZ(Ψ) - CZ(Ψ₀)`
(`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`), and
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end` adds it to the index.

The loops of the model operators are constant. The loop `-2 a i` of the quadratic Hamiltonian
`a ‖y‖²` is nondegenerate when `k π < a < (k + 1) π`, of Conley–Zehnder index `-n (2 k + 1)`, for
`n` the complex dimension of `F` (`TauCeti.not_hasEigenvalue_dysonSeriesLeft_const_mul_I`,
`TauCeti.conleyZehnderIndex_propagatorPath_const_mul_I`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Chapter 10 and Appendix C, on the index of real
  Cauchy–Riemann operators and its additivity under gluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of Cauchy–Riemann operators on surfaces with cylindrical ends.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory
open Real (smoothTransition)
open scoped Topology ENNReal InnerProductSpace Real ComplexConjugate

namespace TauCeti

open Floer StripSobolev SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### The constant loops of the quadratic Hamiltonians -/

section ConstantLoop

/-- Multiplication by an imaginary number is infinitesimally symplectic for `Im ⟪·, ·⟫`. -/
theorem im_inner_mul_I_smul_id_add_eq_zero (r : ℝ) (v w : F) :
    (⟪(((r : ℂ) * I) • ContinuousLinearMap.id ℝ F) v, w⟫_ℂ).im +
      (⟪v, (((r : ℂ) * I) • ContinuousLinearMap.id ℝ F) w⟫_ℂ).im = 0 := by
  simp [inner_smul_left, inner_smul_right]

variable [FiniteDimensional ℂ F]

/-- The constant loop `-2 a i` is the linearization at the origin of the Hamiltonian vector field
of `a ‖y‖²`. -/
private theorem const_mul_I_eq_fderiv (a : ℝ) :
    (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F =
      fderiv ℝ ((imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ a * ‖y‖ ^ 2) 0 := by
  rw [fderiv_hamiltonianVectorField_mul_norm_sq]

/-- **The constant loop of `a ‖y‖²` is nondegenerate** for `a ∉ π ℤ`: the propagator of
`ζ' = -2 a i ζ` at time `1` has no eigenvalue `1`. -/
theorem not_hasEigenvalue_dysonSeriesLeft_const_mul_I {a : ℝ} (ha : ∀ k : ℤ, 2 * a ≠ 2 * π * k) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft
      (fun _ ↦ (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 := by
  have h := (imInnerSymplecticForm F).eigenspace_linearizedFlowPath_one_eq_bot
    (contDiff_uncurry_mul_norm_sq ℂ a)
    (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq a)
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) a)
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero _ _ (s := 0) (t := 1)
      fun k hk ↦ ha k (by linarith))
  rw [Module.End.hasEigenvalue_iff, not_not, const_mul_I_eq_fderiv]
  simpa only [Path.target] using h

/-- **The Conley–Zehnder index of the constant loop of `a ‖y‖²`** is `-n (2 k + 1)` for
`k π < a < (k + 1) π`, where `n` is the complex dimension. -/
theorem conleyZehnderIndex_propagatorPath_const_mul_I {a : ℝ} {k : ℤ}
    (ha : a ∈ Ioo (k * π) ((k + 1) * π)) :
    (imInnerSymplecticForm F).conleyZehnderIndex
        (propagatorPath (p := fun _ ↦ (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F)
          continuous_const)
        (imInnerSymplecticForm_propagatorPath_apply continuous_const
          fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero (-2 * a)) =
      -(Module.finrank ℂ F : ℝ) * (2 * k + 1) := by
  rw [← orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo ha (contDiff_uncurry_mul_norm_sq ℂ a),
    orbitConleyZehnderIndex_def]
  exact conleyZehnderIndex_congr _ _ _ _ fun t ↦ by
    rw [propagatorPath_apply, linearizedFlowPath_apply, const_mul_I_eq_fderiv]

end ConstantLoop

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

local notation "𝐢" => AlmostComplexStructure.ofComplexModule F
local notation "𝐢L" =>
  LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap (𝐢))

/-! ### The zeroth-order term read along the chart -/

/-- The derivative `∂s φ` of a conformal band chart, read in `ℂ`, has norm its conformal scale. -/
theorem norm_equivRealProdCLM_symm_fderiv_chart (ζ : ℝ × ℝ) :
    ‖equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0))‖ = Φ.scale ζ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Φ.scale_pos ζ).le, Φ.sq_scale, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
  ring

/-- **The coefficient field is bounded by the field read along the chart.** Where the weighted
conformal scale `r √ρ` is at least `1`, the zeroth-order term `(√ρ)⁻¹ x` on conformal jets is at
most the term `i conj(φ') x` read along the chart `φ`. -/
theorem norm_inv_sqrt_smul_le_norm_I_mul_conj_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (hρ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (x : E) :
    ‖(√(ρ (Φ.chart ζ)))⁻¹ • x‖ ≤
      ‖(I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0)))) • x‖ := by
  have hs : 0 < √(ρ (Φ.chart ζ)) := pos_of_mul_pos_right (one_pos.trans_le hρ) (Φ.scale_pos ζ).le
  rw [norm_smul, norm_smul, norm_mul, norm_I, one_mul, RCLike.norm_conj,
    Φ.norm_equivRealProdCLM_symm_fderiv_chart, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (inv_le_iff_one_le_mul₀ hs).2 hρ

variable [FiniteDimensional ℂ F]

/-- **A Cauchy–Riemann operator read along a conformal band chart.** The coefficient field at `φ(ζ)`
of `∂s + i ∂t + C`, composed with the jet coefficient of the transfer along `φ`, is the rotation of
the chart composed with the coefficient field of `∂s + i (∂t - S)`, for `S = i conj(φ') C`. -/
theorem firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hρ : 0 < ρ (Φ.chart ζ)) (C : F →L[ℝ] F) :
    (firstOrderJetCoeff 𝐢L ((√(ρ (Φ.chart ζ)))⁻¹ • C)).comp
        (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) =
      (Φ.rotation (fun _ ↦ 𝐢) ζ).comp (stationaryJetCoeff (fun _ ↦ 𝐢)
        (fun _ ↦ (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0)))) • C) ζ) := by
  have hd : conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0))) =
      ((fderiv ℝ Φ.chart ζ (1, 0)).1 : ℂ) - (fderiv ℝ Φ.chart ζ (1, 0)).2 * I := by
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply]
  rw [Φ.firstOrderJetCoeff_comp_transferCoeff hρ (fun _ ↦ 𝐢) C, hd,
    stationaryJetCoeff_eq_firstOrderJetCoeff]
  congr 2
  ext v
  simp only [← Complex.coe_smul (E := F), sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  -- The scalar identity `w = -(i (i w))`, for `w = a - b i` and `(a, b) = ∂s φ`, is `i² = -1`.
  linear_combination (((fderiv ℝ Φ.chart ζ (1, 0)).1 : ℂ) -
    (fderiv ℝ Φ.chart ζ (1, 0)).2 * I) * I_sq

/-! ### The interpolating cylinder -/

/-- The coefficient field, at the angle `t`, of the operator `∂s + i (∂t - S_t)` followed by the
rotation by `θ_t`: the limit, far out on an end whose chart has the unit tangent `θ`, of the
operators read along the chart. -/
private abbrev endModel (θ : ℝ → ℝ × ℝ) (S : ℝ → F →L[ℝ] F) (t : ℝ) : F × F × F →L[ℝ] F :=
  ((𝐢).rotation (θ t)).comp (stationaryJetCoeff (fun _ ↦ 𝐢) S (0, t))

omit [FiniteDimensional ℂ F] in
/-- A loop on the circle is infinitesimally symplectic when its lift to the line is. -/
private theorem im_inner_apply_add_im_inner_apply_eq_zero {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {S : ℝ → F →L[ℝ] F} (hT : ∀ t : ℝ, T t = S t)
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (⟪T θ v, w⟫_ℂ).im + (⟪v, T θ w⟫_ℂ).im = 0 := by
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  rw [hT]
  exact hS t v w

/-- For a continuous path `θ` of vectors of the plane, the rotations by `θ_t` for a fixed almost
complex structure are essentially bounded on the strip. -/
private theorem memLp_rotation_comp_snd (J : AlmostComplexStructure F) {θ : ℝ → ℝ × ℝ}
    (hθ : Continuous θ) : MemLp (fun ζ : ℝ × ℝ ↦ J.rotation (θ ζ.2)) ∞ stripMeasure := by
  refine CylinderSobolev.memLp_top_comp_snd (f := fun t ↦ J.rotation (θ t)) ?_
  simp only [AlmostComplexStructure.rotation_def]
  fun_prop

/-- **The interpolating cylinder operator.** For two nondegenerate loops `S₀` and `S` of
infinitesimally symplectic maps, the operator on the cylinder whose coefficient field interpolates
between the end models of `S₀` and `S` is bounded and Fredholm, of index `CZ(Ψ) - CZ(Ψ₀)`: up to the
rotation by the unit vectors `θ_t`, it is the operator of the path of loops
`S₀ + β(s) (S - S₀)`. -/
private theorem memLp_and_isFredholm_and_index_interpolation {θ : ℝ → ℝ × ℝ} (hθc : Continuous θ)
    (hθ : ∀ t, (θ t).1 ^ 2 + (θ t).2 ^ 2 = 1) {S₀ S : ℝ → F →L[ℝ] F}
    {B₀ B : F →L[ℝ] F} (hS₀c : Continuous S₀) (hSc : Continuous S) (hS₀p : Periodic S₀ 1)
    (hSp : Periodic S 1)
    (hS₀ω : ∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd₀ : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (Ψ₀ : Path 1 B₀) (Ψ : Path 1 B)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t) :
    MemLp (loopInterpolation (endModel θ S₀) (endModel θ S)) ∞ stripMeasure ∧
    ((jetOperator 2 stripMeasure (loopInterpolation (endModel θ S₀) (endModel θ S))).comp
      (CylinderSobolev.H1 F).subtypeL).IsFredholm ∧
    (((jetOperator 2 stripMeasure (loopInterpolation (endModel θ S₀) (endModel θ S))).comp
      (CylinderSobolev.H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  -- The loops descend to the circle, and the interpolating cylinder is a path of loops.
  let T₀ : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hS₀p.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hS₀c⟩
  let T₁ : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hSp.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hSc⟩
  have hT₀ (t : ℝ) : T₀ t = S₀ t := hS₀p.lift_coe t
  have hT₁ (t : ℝ) : T₁ t = S t := hSp.lift_coe t
  let 𝒮 := smoothSegmentPath T₀ T₁
  have h𝒮c : Continuous 𝒮 := continuous_smoothSegmentPath T₀ T₁
  have hbot : Tendsto 𝒮 atBot (𝓝 T₀) := tendsto_smoothSegmentPath_atBot T₀ T₁
  have htop : Tendsto 𝒮 atTop (𝓝 T₁) := tendsto_smoothSegmentPath_atTop T₀ T₁
  -- The coefficient field before the rotation.
  set N : ℝ × ℝ → F × F × F →L[ℝ] F := fun ζ ↦ stationaryJetCoeff (fun _ ↦ 𝐢)
    (fun t ↦ S₀ t + smoothTransition ζ.1 • (S t - S₀ t)) ζ
  have hNv : ∀ᵐ ζ ∂stripMeasure, ∀ v, N ζ v = v.2.1 + I • (v.2.2 - 𝒮 ζ.1 ζ.2 v.1) :=
    ae_of_all _ fun ζ v ↦ by
      simp only [N, 𝒮, smoothSegmentPath_def, stationaryJetCoeff_apply,
        AlmostComplexStructure.ofComplexModule_apply, add_apply, smul_apply, sub_apply, hT₀, hT₁]
  have heq : loopInterpolation (endModel θ S₀) (endModel θ S) =
      fun ζ ↦ ((𝐢).rotation (θ ζ.2)).comp (N ζ) := by
    funext ⟨s, t⟩
    rw [loopInterpolation_apply, smoothSegmentPath_def]
    unfold endModel
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_add]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [N, add_apply, smul_apply, sub_apply, stationaryJetCoeff_apply,
      AlmostComplexStructure.ofComplexModule_apply]
    module
  have hN : MemLp N ∞ stripMeasure := memLp_jetCoeff_of_tendsto h𝒮c hbot htop hNv
  have hω₀ := im_inner_apply_add_im_inner_apply_eq_zero hT₀ hS₀ω
  have hω₁ := im_inner_apply_add_im_inner_apply_eq_zero hT₁ hSω
  have hF := isFredholm_jetOperator_comp_subtypeL_of_tendsto h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv
  have hind := index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub h𝒮c hbot htop hω₀ hω₁
    (by simpa only [hT₀] using hnd₀) (by simpa only [hT₁] using hnd) hNv Ψ₀ Ψ hΨ₀ hΨ
    (by simpa only [hT₀] using hΨ₀f) (by simpa only [hT₁] using hΨf)
  -- The rotation is invertible, with inverse the rotation of `-i`.
  have hR := memLp_rotation_comp_snd (𝐢) hθc
  have hR' := memLp_rotation_comp_snd (-𝐢) hθc
  have h₁ : ∀ᵐ ζ : ℝ × ℝ ∂stripMeasure, ((𝐢).rotation (θ ζ.2)).comp ((-𝐢).rotation (θ ζ.2)) =
      ContinuousLinearMap.id ℝ F := .of_forall fun ζ ↦ (𝐢).rotation_comp_rotation_neg (hθ _)
  have h₂ : ∀ᵐ ζ : ℝ × ℝ ∂stripMeasure, ((-𝐢).rotation (θ ζ.2)).comp ((𝐢).rotation (θ ζ.2)) =
      ContinuousLinearMap.id ℝ F := .of_forall fun ζ ↦ (𝐢).rotation_neg_comp_rotation (hθ _)
  rw [heq]
  exact ⟨hR.clm_comp ∞ hN, isFredholm_jetOperator_comp_comp hR hR' hN h₁ h₂ hF,
    by rw [index_jetOperator_comp_comp hR hR' hN h₁ h₂, hind]⟩

/-! ### Changing the loop at an end -/

/-- **The end of the operator.** If `i conj(φ') C(φ)` converges to the loop `S` far out on the end,
then the coefficient field of `∂s + i ∂t + C`, read along `φ` through the jet coefficient of the
transfer, converges to the end model of `S`. -/
private theorem tendstoUniformlyOn_comp_transferCoeff {ρ : ℝ × ℝ → ℝ} {a : ℝ} {θ : ℝ → ℝ × ℝ}
    (hθ : ∀ t, (θ t).1 ^ 2 + (θ t).2 ^ 2 = 1)
    (hrot : ∀ ζ : ℝ × ℝ, (Φ.scale ζ)⁻¹ • fderiv ℝ Φ.chart ζ (1, 0) = θ ζ.2)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {C : ℝ × ℝ → F →L[ℝ] F} {S : ℝ → F →L[ℝ] F}
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C (Φ.chart (s, t)))
      S atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (firstOrderJetCoeff 𝐢L
        ((√(ρ (Φ.chart (s, t))))⁻¹ • C (Φ.chart (s, t)))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) (endModel θ S) atTop (Icc 0 1) := by
  refine TendstoUniformlyOn.of_norm_sub_le_mul_norm_sub (β := F × F × F →L[ℝ] F)
    (γ := F →L[ℝ] F) (K := 1 + ‖(𝐢L : F →L[ℝ] F)‖) hend ?_
  filter_upwards [eventually_ge_atTop a] with s hs t _
  have hpos : 0 < ρ (Φ.chart (s, t)) := Real.sqrt_pos.1 <|
    pos_of_mul_pos_right (one_pos.trans_le (hρ (s, t) hs)) (Φ.scale_pos _).le
  have hR : Φ.rotation (fun _ ↦ 𝐢) (s, t) = (𝐢).rotation (θ t) := by
    rw [← hrot (s, t), AlmostComplexStructure.rotation_def, rotation_def, smul_add, smul_smul,
      smul_smul]
    rfl
  rw [Φ.firstOrderJetCoeff_comp_transferCoeff_eq_rotation_comp hpos, hR, endModel,
    stationaryJetCoeff_eq_of_snd_eq (z := (0, t)) (z' := (s, t)) rfl,
    ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  · exact AlmostComplexStructure.norm_rotation_le _ (hθ t)
  · exact norm_stationaryJetCoeff_sub_le _ _ _

variable {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 F →L[ℝ] ConformalSobolev.H1 F U ρ} {τ a : ℝ}
  {θ : ℝ → ℝ × ℝ} {C₀ C : ℝ × ℝ → F →L[ℝ] F} {S₀ S : ℝ → F →L[ℝ] F} {B₀ B : F →L[ℝ] F}

/-- **Changing the asymptotic loop of a Cauchy–Riemann operator at an end.** Let the chart `φ` of
the end, the weight `ρ` and the far-end transfer `Tr` satisfy the hypotheses of
`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end`, and let the unit tangent
`φ' / |φ'|` of the chart be a function `θ` of the angle `t` alone. Let `D₀ = ∂s + i ∂t + C₀` and
`D = ∂s + i ∂t + C` be operators on `U` with essentially bounded zeroth-order terms on conformal
jets, which come together off compact sets away from the end: for all `ε > 0` and `T`, off some
compact subset of `U` they are within `ε` of each other where the height of the end is below `T`.
Suppose that `i conj(φ') C₀(φ)` and `i conj(φ') C(φ)` converge far out on the end, uniformly over
`t ∈ [0, 1]`, to one-periodic continuous loops `S₀` and `S` of infinitesimally symplectic maps for
`Im ⟪·, ·⟫`, whose propagators `Ψ₀` and `Ψ` have no eigenvalue `1` at time `1`. If `D₀` is
Fredholm, then so is `D`, and `ind D = ind D₀ + (CZ(Ψ) - CZ(Ψ₀))`. -/
theorem isFredholm_and_index_eq_add_conleyZehnderIndex_sub (hρw : ConformalSobolev.IsWeight U ρ)
    (hρm : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (F × F × F) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (F × F × F) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := F) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := F) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := F) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hrot : ∀ ζ : ℝ × ℝ, (Φ.scale ζ)⁻¹ • fderiv ℝ Φ.chart ζ (1, 0) = θ ζ.2)
    (hC₀ : MemLp (fun z ↦ (√(ρ z))⁻¹ • C₀ z) ∞ (volume.restrict U))
    (hC : MemLp (fun z ↦ (√(ρ z))⁻¹ • C z) ∞ (volume.restrict U))
    (hlim : ∀ ε > 0, ∀ T : ℝ, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᵐ z ∂volume.restrict U, z ∉ K →
      (Φ.bandCoord z).1 < T → ‖(√(ρ z))⁻¹ • (C₀ z - C z)‖ ≤ ε)
    (hS₀c : Continuous S₀) (hSc : Continuous S) (hS₀p : Periodic S₀ 1) (hSp : Periodic S 1)
    (hS₀ω : ∀ t v w, (⟪S₀ t v, w⟫_ℂ).im + (⟪v, S₀ t w⟫_ℂ).im = 0)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd₀ : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S₀ 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend₀ : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C₀ (Φ.chart (s, t)))
      S₀ atTop (Icc 0 1))
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ Φ.chart (s, t) (1, 0)))) • C (Φ.chart (s, t)))
      S atTop (Icc 0 1))
    (Ψ₀ : Path 1 B₀) (Ψ : Path 1 B)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft S₀ t)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t)
    (hD₀ : ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C₀ z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(ρ z))⁻¹ • C z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).index : ℝ) =
      ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff
        (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
        ((√(ρ z))⁻¹ • C₀ z)).comp (ConformalSobolev.H1 F U ρ).subtypeL).index +
      ((imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  -- The unit tangent is a continuous path of unit vectors.
  have hθt (t : ℝ) : θ t = (Φ.scale (0, t))⁻¹ • fderiv ℝ Φ.chart (0, t) (1, 0) := (hrot (0, t)).symm
  have hθc : Continuous θ := by
    rw [funext hθt]
    have hs : Continuous fun t : ℝ ↦ (Φ.scale (0, t))⁻¹ :=
      (Φ.continuous_scale.comp (by fun_prop)).inv₀ fun t ↦ (Φ.scale_pos _).ne'
    exact hs.smul (((Φ.contDiff_chart.continuous_fderiv one_ne_zero).comp
      (by fun_prop : Continuous fun t : ℝ ↦ ((0 : ℝ), t))).clm_apply continuous_const)
  have hθ (t : ℝ) : (θ t).1 ^ 2 + (θ t).2 ^ 2 = 1 := by
    have := (Φ.scale_pos (0, t)).ne'
    rw [hθt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow, ← mul_add,
      ← Φ.sq_scale]
    field_simp
  obtain ⟨hN, hFN, hindN⟩ := memLp_and_isFredholm_and_index_interpolation hθc hθ hS₀c hSc hS₀p hSp
    hS₀ω hSω hnd₀ hnd Ψ₀ Ψ hΨ₀ hΨ hΨ₀f hΨf
  have hi := memLp_top_const (μ := volume.restrict U) (𝐢L : F →L[ℝ] F)
  obtain ⟨hF, hind⟩ := Φ.isFredholm_and_index_eq_add_of_tendsto_end hρw hρm hφ hφK hTr hβN hτ hβ1
    hρ (memLp_top_firstOrderJetCoeff hi hC₀) (memLp_top_firstOrderJetCoeff hi hC)
    (ae_of_all _ fun z b c ↦ by simp [firstOrderJetCoeff_apply])
    (fun ε hε T ↦ (hlim ε hε T).imp fun K ⟨hK, hKU, h⟩ ↦ ⟨hK, hKU, h.mono fun z hz hzK hzT ↦
      (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans
        (by simpa only [← smul_sub] using hz hzK hzT)⟩)
    (Φ.tendstoUniformlyOn_comp_transferCoeff hθ hrot hρ hend₀)
    (Φ.tendstoUniformlyOn_comp_transferCoeff hθ hrot hρ hend) hN hD₀ hFN
  exact ⟨hF, by rw [hind, Int.cast_add, hindN]⟩

end ConformalBandChart

end TauCeti
