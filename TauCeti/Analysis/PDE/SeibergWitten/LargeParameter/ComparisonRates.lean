/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.CurvatureComparison
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DBarBound
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.EnergyBound
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Trivial
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The curvature comparison for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = α u₀ + β`, with `u₀` a unit section of the
canonical line and `β` orthogonal to `ℂ u₀`. His comparison of the cutoff current `Θ` of `α` with
the curvature current of the twisting line bounds `|∫ Θ ∧ ζ + ∫ f ∧ ζ|`, for a fixed test form `ζ`
and the real curvature form `f`, by the two integrals

`∫ |1 - |α|²|`  and  `∫ |∂bar_a α|`

(`CovariantDerivative.IsHermitianLine.abs_integralTopForm_cutoffCurrent_wedge_add_le` on a
Hermitian line). With `h = r^(-1/2)`, Taubes's coarse estimates make these `O(h²)` and `O(h)`.
This file derives the two rates from the coarse estimates for the solutions of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`, in the setting of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DBarBound`: the reference connection `∇` is
adapted to a smooth unit section `u` of the canonical line with `D_∇ u = 0`, `P` is the
projection onto `ℂ u`, `α = ⟪u, χ⟫ + i ⟪J u, χ⟫`, the solution's connection is `∇' = ∇ + θ ⊗ J`,
and `D = ∂bar_a α` is the complex-antilinear part of `L = dα + i θ α`. As in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound`, the frames read the field `Ω` of
the curvature equation from a coclosed two-form `ω₀` of `M`, such as the symplectic form of a
compatible metric.

Here `α` is a complex-valued function and `D` a complex-valued one-form. Viewed as a section of
the trivial line `M × ℂ` with the connection `d + i θ`, a Hermitian line whose curvature form is
`dθ` (`CovariantDerivative.isHermitianLine_trivial_addOneForm_smulRightOneForm`), `α` has
`∂bar α = D` for an almost complex structure with endomorphism field `JT`
(`TauCeti.SeibergWitten.covariantDBar_trivial_addOneForm_smulRightOneForm_mk_inner`). Feeding the
two rates into the comparison on this line gives

`|∫ Θ ∧ ζ + ∫ dθ ∧ ζ| ≤ (A₂ / (2 ε)) (2 C₀ + Vol(M)) / r + (2 A₁ / √ε) √B Vol(M) / √r`

(`TauCeti.SeibergWitten.abs_integralTopForm_cutoffCurrent_wedge_add_le_of_diracOperator_eq_zero`),
where `A₁` and `A₂` bound the derivatives of the test form `ζ` and the cutoff vanishes on
`[0, ε)`. The connection `d + i θ` of the solution has curvature `F_a = i dθ`, so its curvature
current is `i F_a / 2π = -dθ / 2π`. Hence the cutoff current `Θ / 2π` and this curvature current
have pairings with every fixed smooth test form that differ by `O(h)`, and the same weak limits as
`r → ∞`.

* **The vacuum defect of `α`.** Since `|α| = |P χ|` and `|χ|² = |P χ|² + |β|²`, the defect
  `1 - |α|²` is the defect `1 - |χ|²` of the whole spinor plus `|β|²`. Taubes's `L¹` defect bound
  `r ∫ |1 - |χ|²| ≤ C₀` and the `L²` bound `∫ |β|² = O(r⁻²)` give
  `r ∫ |1 - |α|²| ≤ 2 C₀ + Vol(M)`
  (`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_mk_sq_le_of_diracOperator_eq_zero`).
* **The antiholomorphic derivative of `α`.** The `L²` bound on `β` controls `∂bar_a α` by
  `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)` for `φ = P χ`
  (`TauCeti.SeibergWitten.integral_norm_sq_le_div_mul_of_diracOperator_eq_zero`), and the scaled
  energy bound makes `∫ |∇'φ|²` bounded independently of `r`
  (`TauCeti.SeibergWitten.integral_innerCovariantDerivative_le_of_diracOperator_eq_zero`). Hence
  `r ∫ |∂bar_a α|² ≤ 8 C² A Vol(M)` with `A` depending only on `C` and `K_η`
  (`TauCeti.SeibergWitten.mul_integral_norm_sq_le_of_diracOperator_eq_zero`), and by
  Cauchy–Schwarz `√r ∫ |∂bar_a α| ≤ √(8 C² A) Vol(M)` when `|∂bar_a α|²` is integrable
  (`TauCeti.SeibergWitten.sqrt_mul_integral_norm_le_of_diracOperator_eq_zero`).

Taubes's absolute rate for `∂bar_a α` needs the energy bound: the bound
`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∂_a α‖₂ + 1)` of
`TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero` is
relative to `‖∂_a α‖₂`.

## Main results

* `TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_mk_sq_le_of_diracOperator_eq_zero`:
  `r ∫ |1 - |α|²| ≤ 2 C₀ + Vol(M)`, so `∫ |1 - |α|²| = O(h²)`.
* `TauCeti.SeibergWitten.mul_integral_norm_sq_le_of_diracOperator_eq_zero`:
  `r ∫ |∂bar_a α|² ≤ 8 C² A Vol(M)`, so `‖∂bar_a α‖₂ = O(h)` when `|∂bar_a α|²` is integrable.
* `TauCeti.SeibergWitten.sqrt_mul_integral_norm_le_of_diracOperator_eq_zero`:
  `√r ∫ |∂bar_a α| ≤ √(8 C² A) Vol(M)` when `|∂bar_a α|²` is integrable, so
  `∫ |∂bar_a α| = O(h)`.
* `TauCeti.SeibergWitten.covariantDBar_trivial_addOneForm_smulRightOneForm_mk_inner`: `D` is the
  antiholomorphic derivative of `α` on `M × ℂ` with the connection `d + i θ`.
* `TauCeti.SeibergWitten.abs_integralTopForm_cutoffCurrent_wedge_add_le_of_diracOperator_eq_zero`:
  the pairings of the cutoff current and of the curvature current of a solution with a fixed
  smooth two-form differ by `O(r^(-1/2))`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2 and Section 5.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceComparisonRates :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  (hΩ : ∀ x, o.hodgeStar hkl (Ω x) = Ω x) (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) {ω₀ : SmoothForm I M ℝ 2}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u v, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = ω₀.val x ![u, v])
  {e : OrthonormalBasis (Fin 4) ℝ U} {J₀ : AlmostComplexStructure U}
  (he₀ : J₀ (e 0) = e 1) (he₂ : J₀ (e 2) = e 3)
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  (hτJ : ∀ x a, τ x (JT x a) = J₀ (τ x a))
  {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
  (hcan : ∀ x v, c x (JT x v) (u x) = J x (c x v (u x)))
  (hu₀ : ∀ x, κ x (u x) ∈ positiveHalfSpinors o ρ)
  (hphase : ∀ x, cov.phaseForm J u x = 0) (hD₀ : ∀ x, cov.diracOperator c u x = 0)
  (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
  {L D : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hL : ∀ x w, L x w =
    ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
  (hDL : ∀ x w, D x w = (L x w + Complex.I * L x (JT x w)) / 2)

omit [FiniteDimensional ℂ W] [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
include hκJ hPu hu₁ in
/-- The canonical component `α = ⟪u, χ⟫ + i ⟪J u, χ⟫` of a spinor has the norm of its projection
`P χ` onto the canonical line, and `1 - |α|²` differs from the defect `1 - |χ|²` of the whole spinor
by `|χ - P χ|²`: `|1 - |α|²| ≤ |1 - |χ|²| + |χ - P χ|²`. -/
private theorem abs_one_sub_norm_mk_sq_le (x : M) (s : V x) :
    |1 - ‖(⟨⟪u x, s⟫, ⟪J x (u x), s⟫⟩ : ℂ)‖ ^ 2| ≤ |1 - ‖s‖ ^ 2| + ‖s - P x s‖ ^ 2 := by
  obtain ⟨hPadj, hPP, -⟩ :=
    inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry κ hκJ hu₁ hPu
  have hα : ‖(⟨⟪u x, s⟫, ⟪J x (u x), s⟫⟩ : ℂ)‖ ^ 2 = ‖P x s‖ ^ 2 := by
    rw [hPu, norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id
      (inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
      (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x)), hu₁, Complex.sq_norm,
      Complex.normSq_mk]
    ring
  have hsplit := (ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) (hPadj x)
    ).norm_sq_eq_add_norm_sq s
  simp only [ContinuousLinearMap.coe_coe, LinearMap.sub_apply, one_apply_eq_self] at hsplit
  rw [hα, hsplit, show 1 - ‖P x s‖ ^ 2 = 1 - (‖P x s‖ ^ 2 + ‖s - P x s‖ ^ 2) + ‖s - P x s‖ ^ 2 by
    ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg ‖s - P x s‖)])

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hΩ hΩ₂ hδ hΩω hu₁ hPu in
/-- **The vacuum defect of the canonical component for solutions.** In the setting of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, with `P` the
projection onto the complex line of a unit section `u` of the canonical line, let `C₀`
dominate the constant `(2 (C² + 8 C) + 2 √2 K_η) Vol(M)` of the `L¹` defect bound and the constant
`64 (C + 1)⁶` of the pointwise bound on `β`. Then for `r ≥ max 1 (2 C₀)` the canonical component
`α = ⟪u, χ⟫ + i ⟪J u, χ⟫` of a solution satisfies

`r ∫ |1 - |α|²| ≤ 2 C₀ + Vol(M)`

for the Riemannian volume: `∫ |1 - |α|²| = O(r⁻¹)`, with a constant independent of `r` and of the
solution. -/
theorem mul_integral_abs_one_sub_norm_mk_sq_le_of_diracOperator_eq_zero {C C₀ : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hL₀ : (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M ≤ C₀)
    (hC₀ : 64 * (C + 1) ^ 6 ≤ C₀) (hr1 : 1 ≤ r) (hr : 2 * C₀ ≤ r) :
    r * ∫ x, |1 - ‖(⟨⟪u x, σ x⟫, ⟪J x (u x), σ x⟫⟩ : ℂ)‖ ^ 2| ∂riemannianVolume I M ≤
      2 * C₀ + riemannianTotalVolume I M := by
  set μ := riemannianVolume I M
  have hr0 : 0 < r := by linarith
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) hC₀
  obtain ⟨hPadj, hPP, hPJ⟩ :=
    inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry κ hκJ hu₁ hPu
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hχc : Continuous fun x ↦ |1 - ‖σ x‖ ^ 2| :=
    (continuous_const.sub (hσ.continuous.norm_bundle.pow 2)).abs
  have hβc : Continuous fun x ↦ ‖σ x - P x (σ x)‖ ^ 2 :=
    ((hσ.sub_section hφ).continuous.norm_bundle).pow 2
  -- `|1 - |α|²|` is a nonnegative function dominated by an integrable one.
  have hle : ∫ x, |1 - ‖(⟨⟪u x, σ x⟫, ⟪J x (u x), σ x⟫⟩ : ℂ)‖ ^ 2| ∂μ ≤
      ∫ x, |1 - ‖σ x‖ ^ 2| ∂μ + ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ := by
    rw [← integral_add (hint hχc) (hint hβc)]
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ((hint hχc).add (hint hβc))
      (.of_forall fun x ↦ abs_one_sub_norm_mk_sq_le κ hκJ hu₁ hPu x (σ x))
  -- Taubes's `L¹` defect bound for `χ` and the `L²` bound `∫ |β|² = O(r⁻²)`.
  have hχ := mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ
    hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
    oM hδ hΩω hC hr0
  have hβ := integral_norm_sub_sq_le_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp
    hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ
    hΩω hC hL₀ hC₀ hr1 hr
  -- `r · 2 C₀ (C₀ + Vol) / r² ≤ C₀ + Vol` because `2 C₀ ≤ r`.
  have hβr : r * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ ≤ C₀ + riemannianTotalVolume I M := by
    have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
    calc r * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ
        ≤ r * (2 * C₀ * (C₀ + riemannianTotalVolume I M) / r ^ 2) :=
          mul_le_mul_of_nonneg_left hβ hr0.le
      _ = 2 * C₀ / r * (C₀ + riemannianTotalVolume I M) := by field_simp
      _ ≤ 1 * (C₀ + riemannianTotalVolume I M) := by
          gcongr
          rwa [div_le_one hr0]
      _ = C₀ + riemannianTotalVolume I M := one_mul _
  nlinarith [mul_le_mul_of_nonneg_left hle hr0.le]

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hΩ hΩ₂ hδ hΩω he₀ he₂ hτJ hu hu₁ hcan hu₀ hphase hD₀ hPu hL hDL in
/-- **Taubes's absolute `L²` rate for `∂bar_a α` for solutions.** In the setting of
`TauCeti.SeibergWitten.`
`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero`, suppose moreover
that the frames read the field `Ω` of the curvature equation from a coclosed two-form `ω₀` of `M`,
as in `TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`. Then
for `r ≥ max 1 (C² + 8 C)` the complex-antilinear part `D = ∂bar_a α` of the covariant derivative
of the canonical component `α` of a solution satisfies

`r ∫ |∂bar_a α|² ≤ 8 C² A Vol(M)`

with `A = 2 (C² + 8 C) + 2 √2 K_η + 4 + 6 (C + 1)² + 16 C² (C² + 1)`, for the Riemannian volume and
the operator norm. When `|∂bar_a α|²` is integrable this says `‖∂bar_a α‖₂ = O(r^(-1/2))`, with a
constant independent of `r` and of the solution. -/
theorem mul_integral_norm_sq_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    r * ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 * ((2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
        16 * C ^ 2 * (C ^ 2 + 1)) * riemannianTotalVolume I M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  have hr0 : 0 < r := by linarith
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  obtain ⟨hPadj, hPP, hPJ⟩ :=
    inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry κ hκJ hu₁ hPu
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hA : 0 ≤ 2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
      16 * C ^ 2 * (C ^ 2 + 1) := by
    have hKη : 0 ≤ Kη := (norm_nonneg _).trans (hη x₀)
    positivity
  -- If `|∂bar_a α|²` is not integrable, its integral vanishes.
  by_cases hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) μ; swap
  · rw [integral_undef hDi, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hA hV)
  -- `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`, the energy bound on `∇'φ`, and `|φ|² ≤ 2`.
  have hZ := integral_norm_sq_le_div_mul_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
    hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD he₀ he₂ hτJ hu hu₁ hcan hu₀
    hphase hD₀ hPu hL hDL hC hr0 (by nlinarith) hDi
  have hE := integral_innerCovariantDerivative_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM
    hδ hΩω hC hr1 hrK
  have hφ := integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hC hr0 hrK
  calc r * ∫ x, ‖D x‖ ^ 2 ∂μ
      ≤ r * (8 * C ^ 2 / r * (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂μ + ∫ x, ‖P x (σ x)‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hZ hr0.le
    _ = 8 * C ^ 2 * (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂μ + ∫ x, ‖P x (σ x)‖ ^ 2 ∂μ) := by
        field_simp
    _ ≤ _ := by
        gcongr
        linarith

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hΩ hΩ₂ hδ hΩω he₀ he₂ hτJ hu hu₁ hcan hu₀ hphase hD₀ hPu hL hDL in
/-- **Taubes's `L¹` rate for `∂bar_a α` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_norm_sq_le_of_diracOperator_eq_zero`, if `|∂bar_a α|²` is
integrable then

`√r ∫ |∂bar_a α| ≤ √(8 C² A) Vol(M)`

with `A = 2 (C² + 8 C) + 2 √2 K_η + 4 + 6 (C + 1)² + 16 C² (C² + 1)`, for the Riemannian volume and
the operator norm: `∫ |∂bar_a α| = O(r^(-1/2))`, with a constant
independent of `r` and of the solution. This is the rate that the comparison between the cutoff
current and the curvature current of a Hermitian line asks of `∫ |∂bar α|`, for `α` read as a
section of the trivial line `M × ℂ` as in the module docstring. -/
theorem sqrt_mul_integral_norm_le_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr1 : 1 ≤ r)
    (hrK : C ^ 2 + 8 * C ≤ r) (hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) (riemannianVolume I M)) :
    √r * ∫ x, ‖D x‖ ∂riemannianVolume I M ≤
      √(8 * C ^ 2 * (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
        16 * C ^ 2 * (C ^ 2 + 1))) * riemannianTotalVolume I M := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  set B := 8 * C ^ 2 * (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
    16 * C ^ 2 * (C ^ 2 + 1))
  have hr0 : 0 < r := by linarith
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  have hB : 0 ≤ B := by
    have hKη : 0 ≤ Kη := (norm_nonneg _).trans (hη x₀)
    have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
    positivity
  have h₂D := mul_integral_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω he₀ he₂ hτJ hu hu₁
    hcan hu₀ hphase hD₀ hPu hL hDL hC hr1 hrK
  rw [← mul_assoc] at h₂D
  -- Cauchy–Schwarz on the whole manifold: `(∫ |D|)² ≤ Vol(M) ∫ |D|²`.
  have hCS := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := μ) (fun x ↦ ‖D x‖) Set.univ
    (measure_ne_top μ _) (by simpa only [norm_norm] using hDi.integrableOn)
  rw [setIntegral_univ, setIntegral_univ, ← riemannianTotalVolume_def] at hCS
  have hsq : (√r * ∫ x, ‖D x‖ ∂μ) ^ 2 ≤ (√B * riemannianTotalVolume I M) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr0.le, Real.sq_sqrt hB]
    calc r * (∫ x, ‖D x‖ ∂μ) ^ 2 ≤ r * (riemannianTotalVolume I M * ∫ x, ‖D x‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hCS hr0.le
      _ = riemannianTotalVolume I M * (r * ∫ x, ‖D x‖ ^ 2 ∂μ) := by ring
      _ ≤ riemannianTotalVolume I M * (B * riemannianTotalVolume I M) :=
          mul_le_mul_of_nonneg_left h₂D hV
      _ = B * riemannianTotalVolume I M ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
include hJs hu hσ in
/-- The canonical component `α = ⟪u, χ⟫ + i ⟪J u, χ⟫` of a smooth spinor is a smooth function. -/
private theorem contMDiff_mk_inner :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ (⟨⟪u y, σ y⟫, ⟪J y (u y), σ y⟫⟩ : ℂ) := by
  have h₁ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ⟪u y, σ y⟫ := hu.inner_bundle hσ
  have h₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ⟪J y (u y), σ y⟫ :=
    (hJs.clm_bundle_apply hu).inner_bundle hσ
  have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.comp (h₁.prodMk_space h₂)
  exact h.congr fun y ↦ by simp [Complex.equivRealProdCLM_symm_apply, Complex.mk_eq_add_mul_I]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
include hJs hu hσ hL hDL in
/-- **`D` is the antiholomorphic derivative of `α` on the trivial line.** Read as a section of
`M × ℂ` with the connection `d + i θ`, the canonical component `α = ⟪u, χ⟫ + i ⟪J u, χ⟫` has
`L = dα + i θ α`, so its antiholomorphic derivative for an almost complex structure `j` with
endomorphism field `JT` is `D = (L + i L ∘ JT) / 2`. -/
theorem covariantDBar_trivial_addOneForm_smulRightOneForm_mk_inner
    (j : SmoothAlmostComplexStructure I M) (hj : ∀ x v, j x v = JT x v) (x : M) :
    ((_root_.CovariantDerivative.trivial ℂ).addOneForm
      (smulRightOneForm θ (Bundle.Trivial.complexStructure M))).covariantDBar
        (Bundle.Trivial.complexStructure M) j
        (fun y ↦ (⟨⟪u y, σ y⟫, ⟪J y (u y), σ y⟫⟩ : ℂ)) x = D x := by
  have hα := (contMDiff_mk_inner hJs hσ hu).mdifferentiable (by simp) x
  -- The derivative of `α` has components `d⟪u, χ⟫` and `d⟪J u, χ⟫`.
  have hdα (w : TangentSpace I x) : mvfderiv I (fun y ↦ (⟨⟪u y, σ y⟫, ⟪J y (u y), σ y⟫⟩ : ℂ)) x w =
      ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w, mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w⟩ := by
    apply Complex.ext
    · have h := Complex.reCLM.mvfderiv_comp_apply hα w
      simp only [Function.comp_def, Complex.reCLM_apply] at h
      exact h.symm
    · have h := Complex.imCLM.mvfderiv_comp_apply hα w
      simp only [Function.comp_def, Complex.imCLM_apply] at h
      exact h.symm
  ext w
  rw [covariantDBar_trivial_addOneForm_smulRightOneForm_apply, hDL, hL, hL, hj, hdα, hdα]
  apply Complex.ext <;> simp <;> ring

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hΩ hΩ₂ hδ hΩω he₀ he₂ hτJ hu hu₁ hcan hu₀ hphase hD₀ hPu hL hDL in
/-- **The cutoff current and the curvature current of a solution have nearby pairings.** In the
setting of `TauCeti.SeibergWitten.sqrt_mul_integral_norm_le_of_diracOperator_eq_zero`, on a
nonempty closed oriented four-manifold with an almost complex structure `j` whose endomorphism
field is `JT`, read the canonical component `α = ⟪u, χ⟫ + i ⟪J u, χ⟫` of a solution as a section of
the trivial line `M × ℂ` with the connection `d + i θ`, whose curvature form is `dθ`. Let `Θ` be its
cutoff current for a smooth cutoff `ψ` with `|ψ| ≤ 1` that vanishes near `0` and on `[0, ε)`, and
let `ζ` be a smooth two-form with `dζ` of comass at most `A₁` and `d((-j)^* dζ)` of comass at most
`A₂`. Then for `r ≥ max (max 1 (2 C₀)) (C² + 8 C)`,

`|∫ Θ ∧ ζ + ∫ dθ ∧ ζ| ≤ (A₂ / (2 ε)) (2 C₀ + Vol(M)) / r + (2 A₁ / √ε) √B Vol(M) / √r`

with `B = 8 C² (2 (C² + 8 C) + 2 √2 K_η + 4 + 6 (C + 1)² + 16 C² (C² + 1))`. The connection
`d + i θ` has curvature `F_a = i dθ` (real curvature form `dθ`), so `i F_a = -dθ`, and the pairings
of `Θ / 2π` and of the curvature current `i F_a / 2π` with `ζ` differ by `O(r^(-1/2))`, with
constants independent of `r` and of the solution. -/
theorem abs_integralTopForm_cutoffCurrent_wedge_add_le_of_diracOperator_eq_zero [Nonempty M]
    (j : SmoothAlmostComplexStructure I M) (hj : ∀ x v, j x v = JT x v) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψnhds : ψ =ᶠ[𝓝 0] 0) {ε : ℝ} (hε : 0 < ε)
    (hψε : ∀ t, 0 ≤ t → t < ε → ψ t = 0) (hψ₁ : ∀ t, |ψ t| ≤ 1) (ζ : SmoothForm I M ℝ 2)
    {A₁ A₂ : ℝ} (hA₁ : ∀ x, ‖mextDeriv ζ.val x‖ ≤ A₁)
    (hA₂ : ∀ x, ‖mextDeriv (fun y ↦
      (mextDeriv ζ.val y).compContinuousLinearMap (-j.toEndomorphism y)) x‖ ≤ A₂)
    {C C₀ : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hL₀ : (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M ≤ C₀)
    (hC₀ : 64 * (C + 1) ^ 6 ≤ C₀) (hr1 : 1 ≤ r) (hr : 2 * C₀ ≤ r) (hrK : C ^ 2 + 8 * C ≤ r) :
    |integralTopForm oM ((((_root_.CovariantDerivative.trivial ℂ).addOneForm
        (smulRightOneForm θ (Bundle.Trivial.complexStructure M))).cutoffCurrent
          (Bundle.Trivial.complexStructure M) ψ
          (fun y ↦ (⟨⟪u y, σ y⟫, ⟪J y (u y), σ y⟫⟩ : ℂ))).wedge ζ.val) +
        integralTopForm oM ((mextDeriv θ.val).wedge ζ.val)| ≤
      A₂ / (2 * ε) * ((2 * C₀ + riemannianTotalVolume I M) / r) +
        2 * A₁ / √ε * (√(8 * C ^ 2 * (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
          16 * C ^ 2 * (C ^ 2 + 1))) * riemannianTotalVolume I M / √r) := by
  set α : M → ℂ := fun y ↦ ⟨⟪u y, σ y⟫, ⟪J y (u y), σ y⟫⟩
  set μ := riemannianVolume I M
  set B := 8 * C ^ 2 * (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη + 4 + 6 * (C + 1) ^ 2 +
    16 * C ^ 2 * (C ^ 2 + 1))
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hr0 : 0 < r := by linarith
  have hα : ContMDiff I 𝓘(ℝ, ℂ) ∞ α := contMDiff_mk_inner hJs hσ hu
  have hDeq := covariantDBar_trivial_addOneForm_smulRightOneForm_mk_inner (θ := θ) (hJs := hJs)
    (hσ := hσ) (hu := hu) (hL := hL) (hDL := hDL) j hj
  -- `|∂bar α| = |D|` is continuous, so the comparison of `M × ℂ` applies with the bound `|D|`.
  have hDc : Continuous fun x ↦ ‖D x‖ :=
    (continuous_norm_covariantDBar_trivial_addOneForm_smulRightOneForm θ j hα).congr fun x ↦ by
      rw [hDeq]
  have hcmp := (_root_.CovariantDerivative.isHermitianLine_trivial_addOneForm_smulRightOneForm
    θ).abs_integralTopForm_cutoffCurrent_wedge_add_le j
    (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hα⟩) hψ hψnhds hε hψε hψ₁ oM ζ hA₁ hA₂ hDc
    fun x ↦ (congrArg norm (hDeq x)).le
  rw [_root_.CovariantDerivative.lineCurvatureForm_trivial_addOneForm_smulRightOneForm] at hcmp
  -- Read both integrals against the Riemannian measure.
  have hαc : Continuous fun x ↦ |1 - ‖α x‖ ^ 2| :=
    (continuous_const.sub (hα.continuous.norm.pow 2)).abs
  rw [integralTopForm_smul_riemannianVolumeForm oM hαc (.of_compactSpace _),
    integralTopForm_smul_riemannianVolumeForm oM hDc (.of_compactSpace _)] at hcmp
  -- Taubes's rates for the two integrals.
  have h₁ := mul_integral_abs_one_sub_norm_mk_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ
    hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω
    hu₁ hPu hC hL₀ hC₀ hr1 hr
  have h₂ := sqrt_mul_integral_norm_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
    hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω he₀ he₂ hτJ hu
    hu₁ hcan hu₀ hphase hD₀ hPu hL hDL hC hr1 hrK
    ((hDc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hA₁0 : 0 ≤ A₁ := le_trans (by positivity) (hA₁ x₀)
  have hA₂0 : 0 ≤ A₂ := le_trans (by positivity) (hA₂ x₀)
  refine hcmp.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · rwa [le_div_iff₀ hr0, mul_comm]
  · rwa [le_div_iff₀ (Real.sqrt_pos.2 hr0), mul_comm]

end TauCeti.SeibergWitten
