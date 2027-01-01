/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
public import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# The mass of the curvature current of a large-parameter solution

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
and the metric they define. A solution `(θ, χ)` of the Seiberg–Witten equations perturbed by `r ω`
(`TauCeti.SeibergWitten.IsLargeParameterSolution`) has the connection `∇ + θ ⊗ J`, for a fixed
reference connection `∇`. If the closed two-form `f₀` is the real curvature form of the reference
connection, then `f₀ - dθ` is that of the solution, and its curvature current is

`ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ`.

This file proves that the mass of this current is bounded independently of `r` and of the solution,
although the curvature itself is of size `r`. The form `f₀` may be any smooth two-form.

**The argument.** Taubes's bounds on the self-dual and anti-self-dual parts of the curvature say
that `|dθ| ≤ A δ + K` pointwise, where `δ = (r / 4) |1 - |χ|²|` is the density of the defect measure
(`TauCeti.SeibergWitten.IsCurvatureDensity`). So the mass of the current on a set `U` is at most
`C (E_r(U) + Vol(U))` (`TauCeti.Manifold.Orientation.localMass_formCurrent_le_of_norm_le`), where
`E_r(U) = ∫_U δ` is the defect energy. The total defect energy of a solution is bounded. An `L²`
bound on the curvature would only give a bound of size `√r`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_localMass_formCurrent_le_of_isLargeParameterSolution`: the
  local mass of the curvature current is at most a multiple of the defect energy plus the volume.
* `TauCeti.SeibergWitten.exists_forall_mass_formCurrent_le_of_isLargeParameterSolution`: the mass of
  the curvature current is bounded independently of `r`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, (5.3).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section Closed

variable [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M] [MeasurableSpace M]
  [BorelSpace M] [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ

/-- **The local mass of the curvature current of a solution.** On a closed symplectic four-manifold
with a compatible metric, let `f₀` be a smooth two-form and `Λ ≥ 0`. There are constants `C` and
`r₀` such that for `r ≥ r₀`, for every solution with forcing bounded by `Λ`, the local mass of the
current `ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ` on every set `U` is at most `C (E_r(U) + Vol(U))`, where
`E_r(U) = (r / 4) ∫_U |1 - |χ|²|` is the defect energy. -/
theorem exists_forall_localMass_formCurrent_le_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f₀ : SmoothForm I M ℝ 2) :
    ∃ C : ℝ≥0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ U : Set M, Current.localMass
          ((2 * π)⁻¹ • oM.formCurrent (j := 2) (l := 2) (f₀ - mextDerivₗ I 1 θ).val) U ≤
        C * (defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖)
          (fun x ↦ ‖χ x - P x (χ x)‖) U + riemannianVolume I M U) := by
  obtain ⟨K, hK, r₀, hr₀, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨B, hB⟩ :=
    (f₀.isSmoothForm.of_le bot_le : IsSmoothForm I 0 f₀.val).exists_bound_norm_of_isCompact
      isCompact_univ
  set D : ℝ := 2 + K + (K * (K + 4) + B)
  refine ⟨‖(2 * π)⁻¹‖₊ * ((2 + 2).choose 2 * D.toNNReal), r₀, hr₀, fun r hr θ η χ h U ↦ ?_⟩
  have hden := (hsol r hr h).1.isCurvatureDensity (hr₀.trans hr) hK.le
  have hD : 0 ≤ D := by positivity
  have hF (y : M) : ‖(f₀ - mextDerivₗ I 1 θ).val y‖ ≤
      D * (r / 4 * |1 - ‖‖P y (χ y)‖‖ ^ 2 - ‖‖χ y - P y (χ y)‖‖ ^ 2|) + D := by
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, Pi.add_apply]
    refine (norm_add_le (f₀.val y) ((-mextDerivₗ I 1 θ).val y)).trans ?_
    have h₁ := hden.norm_le (by positivity) (by positivity) y
    have h₂ := hB y (mem_univ y)
    have h₃ := mul_nonneg (by positivity : 0 ≤ K * (K + 4) + B) (hden.nonneg y)
    simp only [D, add_mul] at h₁ h₃ ⊢
    linarith
  rw [Current.localMass_smul, defectMeasure_def, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((oM.localMass_formCurrent_le_of_norm_le
    ((f₀ - mextDerivₗ I 1 θ).isSmoothForm.of_le bot_le) hD hF U).trans_eq ?_) _
  rw [← mul_add, ENNReal.coe_mul, mul_assoc, ENNReal.coe_natCast, ENNReal.ofNNReal_toNNReal]

/-- **The mass of the curvature current of a solution is bounded independently of `r`.** On a closed
symplectic four-manifold with a compatible metric, let `f₀` be a smooth two-form and `Λ ≥ 0`. There
are constants `C` and `r₀` such that for `r ≥ r₀`, for every solution with forcing bounded by `Λ`,
the current `ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ` has mass at most `C`. -/
theorem exists_forall_mass_formCurrent_le_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f₀ : SmoothForm I M ℝ 2) :
    ∃ C : ℝ≥0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      Current.mass ((2 * π)⁻¹ • oM.formCurrent (j := 2) (l := 2) (f₀ - mextDerivₗ I 1 θ).val) ≤
        C := by
  obtain ⟨K, -, r₁, hr₁, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨C, r₂, -, hC⟩ := exists_forall_localMass_formCurrent_le_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ f₀
  have hvol : riemannianVolume I M univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨C * (K.toNNReal + (riemannianVolume I M univ).toNNReal), max r₁ r₂,
    le_max_of_le_left hr₁, fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  rw [← Current.localMass_univ, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_toNNReal hvol]
  refine (hC r hr₂' h univ).trans ?_
  gcongr
  exact (hsol r hr₁' h).2.2

end Closed

end TauCeti.SeibergWitten
