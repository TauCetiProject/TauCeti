/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.SolutionGradientBound
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.RefinedAntiSelfDual
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.UniformCurvature
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Lipschitz
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Taubes's Hermitian curvature theorem for solutions on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`j` and the metric they define. Let `V` be a bundle of Clifford modules over `M` with a metric
Clifford connection `∇` and a parallel complex structure `J`, and let `P` be the projection of the
positive spinors to the canonical line. Consider the solutions of the Seiberg–Witten equations
perturbed by `r ω`, in the form

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω) + η`,

where `D'` is the Dirac operator of `∇' = ∇ + θ ⊗ J`, `σ_χ` is the Clifford two-form of `χ`, and `η`
is a forcing which is bounded together with `∇η` and `dd*η`
(`TauCeti.SeibergWitten.IsLargeParameterSolution`). The real curvature form of the solution is
`-F` for `F = dθ`, up to the fixed curvature of `∇`. This file proves, for `r` large and with
constants that depend neither on `r` nor on the solution:

* Taubes's refined bound `|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C`;
* the Hermitian curvature theorem `F(v, j v) ≤ C |v|²`, which says that the Hermitian part of the
  real curvature form is bounded below by `-C g`;
* the density bounds `a σ² ≤ E_r(B_σ(z)) ≤ b σ²` for the defect energy
  `E_r(B) = (r / 4) ∫_B |1 - |χ|²|`, the lower one at the points where `|P χ|` is not close to `1`;
* the bound `N / σ²` for the number of balls of radius `σ` that cover the set where `|P χ|` is not
  close to `1`, which contains the zeros of `P χ`.

## The argument

The modules `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.RefinedAntiSelfDual`,
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.UniformCurvature` and
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold` prove the four results from
estimates which a solution is assumed to satisfy. Here all of these estimates are derived from the
two equations.

1. The Kähler form `ω` is self-dual, of norm `√2`, and coclosed as it is closed. So the bounds of
   `TauCeti.SeibergWitten.coarse_bounds_of_diracOperator_eq_zero` apply. They give the bounds on
   `|χ|²`, on `|χ - P χ|²`, on `F⁺` and on the `ω`-component of `F`, the vector equation as an
   estimate, and the bound on `r ∫ |1 - |χ|²|`.
2. Taubes's gradient bound
   (`TauCeti.SeibergWitten.`
   `exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero`)
   gives `|∇ᴾ(P χ)| ≤ C √r` for the connection `∇ᴾ` which `∇'` induces on the image of `P`. This
   connection is metric, so `|P χ|` is `C √r`-Lipschitz for the Riemannian distance
   (`CovariantDerivative.IsMetricCompatible.lipschitzWith_norm`).

## Main definitions

* `TauCeti.SeibergWitten.IsLargeParameterSolution`: solutions of the equations with forcing bounded
  by `Λ`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_norm_apply_le_add_of_isLargeParameterSolution`: the growth
  bound for `|P χ|`.
* `TauCeti.SeibergWitten.exists_forall_isCoarselyBounded_of_isLargeParameterSolution`: solutions
  satisfy Taubes's coarse estimates, the growth bound for `|P χ|` and the bound on the total defect
  energy.
* `TauCeti.SeibergWitten.`
  `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isLargeParameterSolution`: the
  refined bound on `|F⁻|`.
* `TauCeti.SeibergWitten.exists_forall_apply_vecCons_self_apply_le_of_isLargeParameterSolution`: the
  Hermitian curvature theorem.
* `TauCeti.SeibergWitten.`
  `exists_forall_defectMeasure_closedBall_le_and_ofReal_mul_sq_le_of_isLargeParameterSolution`: the
  density bounds for the defect energy.
* `TauCeti.SeibergWitten.exists_forall_coveringNumber_le_of_isLargeParameterSolution`: the covering
  bound.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Propositions 3.1, 3.2 and 3.4, Lemma 3.6).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section Definition

variable (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Solutions of the Seiberg–Witten equations at parameter `r`, with bounded forcing.** Let `V` be
a bundle of Clifford modules over an oriented Riemannian four-manifold, with a reference connection
`∇ = cov`, a complex structure `J` and isometries `κ` of the fibres with a model Clifford module.
The spinor `χ` and the one-form `θ` solve the Dirac equation `D' χ = 0` for the connection
`∇' = ∇ + θ ⊗ J`, and the curvature equation `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`, where `σ_χ` is the
Clifford two-form of `χ` and `ω₀` is a fixed two-form, such as a symplectic form. The spinor `χ` is
smooth and positive, and the forcing `η`, its covariant derivative `∇η` and `dd*η` are bounded
by `Λ`. -/
structure IsLargeParameterSolution (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (cov : _root_.CovariantDerivative I F V) (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    (J : Π x : M, V x →L[ℝ] V x) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W) (ω₀ : SmoothForm I M ℝ 2) (r Λ : ℝ)
    (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π x : M, V x) : Prop where
  /-- The spinor is smooth. -/
  contMDiff : CMDiff ∞ (T% χ)
  /-- The spinor is positive. -/
  mem_positiveHalfSpinors : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ
  /-- The Dirac equation for the connection `∇ + θ ⊗ J`. -/
  diracOperator_eq_zero : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0
  /-- The curvature equation. -/
  add_hodgeStar_apply_eq : ∀ x (u w : TangentSpace I x),
    (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
      r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]
  /-- The forcing is bounded. -/
  abs_apply_le : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖
  /-- The covariant derivative of the forcing is bounded. -/
  abs_derivBilinearTensor_le : ∀ x (u w v : TangentSpace I x),
    |(leviCivitaConnection I M).derivBilinearTensor (SmoothBundleForm.toBilinearSection η) x u w v|
      ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖
  /-- The form `dd*η` is bounded. -/
  abs_mextDerivₗ_codifferential_le : ∀ x (u w : TangentSpace I x),
    |(mextDerivₗ I 1 (SmoothForm.codifferential oM rfl η)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖

omit [VectorBundle ℝ F V] in
variable {ρ} in
/-- A solution with forcing bounded by `Λ` is a solution with forcing bounded by every `Λ' ≥ Λ`. -/
theorem IsLargeParameterSolution.mono {oM : Manifold.Orientation I M (Fin (2 + 2))}
    {cov : _root_.CovariantDerivative I F V} {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x}
    {J : Π x : M, V x →L[ℝ] V x} {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} {ω₀ : SmoothForm I M ℝ 2}
    {r Λ Λ' : ℝ} {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π x : M, V x}
    (h : IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ θ η χ) (hΛ : Λ ≤ Λ') :
    IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ' θ η χ where
  contMDiff := h.contMDiff
  mem_positiveHalfSpinors := h.mem_positiveHalfSpinors
  diracOperator_eq_zero := h.diracOperator_eq_zero
  add_hodgeStar_apply_eq := h.add_hodgeStar_apply_eq
  abs_apply_le x u w := (h.abs_apply_le x u w).trans (by gcongr)
  abs_derivBilinearTensor_le x u w v := (h.abs_derivBilinearTensor_le x u w v).trans (by gcongr)
  abs_mextDerivₗ_codifferential_le x u w :=
    (h.abs_mextDerivₗ_codifferential_le x u w).trans (by gcongr)

end Definition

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

/-! ### The estimates of a solution -/

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The growth bound for a component of the spinor.** Let `∇ᴾ` be the connection which
`∇ + θ ⊗ J` induces on the image of the field `P` of orthogonal projections. If the squared
Hilbert–Schmidt norm `|∇ᴾ(P χ)|²` is at most `B` everywhere, then `|P χ|` grows at most at the rate
`√B`: `|P χ|(x) ≤ |P χ|(y) + √B dist(x, y)`. -/
private theorem norm_apply_le_add_of_innerCovariantDerivative_le [IsRiemannianManifold I M]
    (hcov : cov.IsMetricCompatible) (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫_ℝ = -⟪s, J x t⟫_ℝ)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
    (θ : SmoothForm I M ℝ 1) {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) {B : ℝ}
    (hB : ∀ x, ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
      (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x ≤ B) (x y : M) :
    ‖P x (χ x)‖ ≤ ‖P y (χ y)‖ + √B * dist x y := by
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hcov' := (hcov.addOneForm_smulRightOneForm θ hJskew).projected
    (fun x ↦ hP.mdifferentiable (by simp) x) hPadj hPP
  have h := hcov'.lipschitzWith_norm (σ := fun y ↦ P y (χ y)) (C := (√B).toNNReal)
    ((hP.clm_bundle_apply hχ).of_le (by simp)) fun x v ↦ by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      exact (norm_apply_le_sqrt_innerCovariantDerivative _ _ x v).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB x)) (norm_nonneg _))
  simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using h.le_add_mul x y

/-- The arithmetic of the coarse bounds: `f`, `b` and `s` are the norms of `P χ`, `χ - P χ` and `χ`,
and `a` is the `ω`-component of `F`. The functions `1 - f²` and `max (1 - f²) 0` differ only where
`f > 1`, by at most `B / r`. -/
private theorem mul_sq_le_and_abs_add_le {r D B T a f b s : ℝ} (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hs : s ^ 2 = f ^ 2 + b ^ 2) (hs₁ : s ^ 2 ≤ 1 + B / r)
    (hb : b ^ 2 ≤ D / r * max (1 - f ^ 2) 0 + D / r ^ 2)
    (ha : |a / 2 + r / 8 * max (1 - f ^ 2) 0| ≤ T) :
    r * b ^ 2 ≤ 2 * D ∧ |a / 2 + r / 8 * (1 - f ^ 2 + b ^ 2)| ≤ T + (2 * D + B) / 8 := by
  have hr0 : 0 < r := by linarith
  have hw : max (1 - f ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg f]) zero_le_one
  have hb' : r * b ^ 2 ≤ 2 * D := (le_div_iff₀' hr0).1 (sq_le_two_mul_div hr hD hw hb)
  have hf : r * (f ^ 2 - 1) ≤ B := by
    have h : f ^ 2 - 1 ≤ B / r := by linarith [sq_nonneg b]
    rwa [le_div_iff₀ hr0, mul_comm] at h
  have hb₀ : 0 ≤ r * b ^ 2 := by positivity
  refine ⟨hb', ?_⟩
  rw [abs_le] at ha ⊢
  rcases le_total (1 - f ^ 2) 0 with h | h
  · rw [max_eq_right h] at ha
    have := mul_nonpos_of_nonneg_of_nonpos hr0.le h
    constructor <;> linarith [ha.1, ha.2]
  · rw [max_eq_left h] at ha
    constructor <;> linarith [ha.1, ha.2]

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

/-- **The growth bound for the canonical component of a solution.** For `r` large, every solution
with forcing bounded by `Λ` satisfies `|P χ|(x) ≤ |P χ|(y) + C √r dist(x, y)`, with `C` independent
of `r` and of the solution. This is the integrated form of Taubes's gradient bound
`|∇ᴾ(P χ)| ≤ C √r`. -/
theorem exists_forall_norm_apply_le_add_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ x y, ‖P x (χ x)‖ ≤ ‖P y (χ y)‖ + C * √r * dist x y := by
  have hkl : 2 + 2 = finrank ℝ U := (Fact.out : finrank ℝ U = 4).symm
  have hΩ (x : M) := hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o hkl (hτo x) (hΩω x)
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  obtain ⟨C, hC, r₀, -, hgrad⟩ :=
    exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ
      (hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω))
      hΩω hkl hΩ hΩ₂ hPκ hΛ
  refine ⟨√(2 * C), by positivity, max r₀ 1, le_max_right _ _, fun r hr θ η χ h x y ↦ ?_⟩
  obtain ⟨hr₀, hr1⟩ := max_le_iff.1 hr
  have hr0 : 0 < r := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine norm_apply_le_add_of_innerCovariantDerivative_le hcov (fun x ↦
    inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)) hP hPadj hPP θ
    h.contMDiff (fun z ↦ ?_) x y
  have hw : max (1 - ‖P z (χ z)‖ ^ 2) 0 ≤ 1 :=
    max_le (by linarith [sq_nonneg ‖P z (χ z)‖]) zero_le_one
  have hβ := mul_nonneg hr0.le (innerCovariantDerivative_self_nonneg
    ((cov.addOneForm (smulRightOneForm θ J)).projected P) (fun y ↦ χ y - P y (χ y)) z)
  calc _ ≤ C * r * max (1 - ‖P z (χ z)‖ ^ 2) 0 + C :=
        (le_add_of_nonneg_right hβ).trans
          (hgrad r hr₀ θ η χ h.contMDiff h.mem_positiveHalfSpinors h.diracOperator_eq_zero
            h.add_hodgeStar_apply_eq h.abs_apply_le h.abs_derivBilinearTensor_le
            h.abs_mextDerivₗ_codifferential_le z)
    _ ≤ C * r * 1 + C * r := by
        gcongr
        exact le_mul_of_one_le_right hC.le hr1
    _ = 2 * C * r := by ring

omit [IsRiemannianManifold I M] in
/-- **The estimates of a solution that do not involve `F⁻`.** For `r` large, with one constant `K`
for all solutions: the `ω`-component of `F`, the bounds on `|χ|²`, `|χ - P χ|²` and `F⁺`, the vector
equation as an estimate, and the `L¹` bound on `1 - |χ|²`. -/
private theorem exists_forall_estimates {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      (∀ x, |alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) ((mextDerivₗ I 1 θ).val x) / 2 +
          r / 8 * (1 - ‖P x (χ x)‖ ^ 2 + ‖χ x - P x (χ x)‖ ^ 2)| ≤ K) ∧
      (∀ x, ‖χ x‖ ^ 2 ≤ 1 + K / r) ∧ (∀ x, r * ‖χ x - P x (χ x)‖ ^ 2 ≤ K) ∧
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + K) ∧
      (∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ K * ‖χ x‖) ∧
      r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤ K := by
  have hkl : 2 + 2 = finrank ℝ U := (Fact.out : finrank ℝ U = 4).symm
  obtain ⟨B, hB, D, hD, S, hS, r₀, hr₀, hbound⟩ :=
    exists_forall_coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ
      (hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω)) hΩω
      hkl (fun x ↦ hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o hkl (hτo x) (hΩω x))
      (fun x ↦ SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm
        hjo.inner_apply_apply (hΩω x)) hPκ hΛ
  refine ⟨S + 2 * D + B + 1, by positivity, r₀, hr₀, fun r hr θ η χ h ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  obtain ⟨hχ, hβ, hW, hint, hF⟩ := hbound r hr θ η χ h.contMDiff h.mem_positiveHalfSpinors
    h.diracOperator_eq_zero h.add_hodgeStar_apply_eq h.abs_apply_le
  have hest (x : M) := mul_sq_le_and_abs_add_le hr1 hD hB
    ((ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x)
      (hPadj x)).norm_sq_eq_add_norm_sub_apply_sq (χ x)) (hχ x) (hβ x) (hF x).2
  refine ⟨fun x ↦ ?_, fun x ↦ (hχ x).trans ?_, fun x ↦ (hest x).1.trans (by linarith),
    fun x ↦ (hF x).1.trans (by gcongr; linarith), fun x ↦ (hW x).trans (by gcongr; linarith),
    hint.trans (by linarith)⟩
  · rw [alternatingFormInner_comm]
    exact (hest x).2.trans (by linarith)
  · gcongr
    linarith

/-! ### The coarse estimates, the refined bound and the Hermitian curvature theorem -/

/-- **Solutions satisfy Taubes's coarse estimates.** For every `Λ ≥ 0` there are constants `K` and
`r₀` such that for `r ≥ r₀` every solution with forcing bounded by `Λ` has the following properties.
The closed form `-dθ`, which is the real curvature form up to the fixed curvature of the reference
connection, satisfies with `|P χ|` and `|χ - P χ|` Taubes's coarse estimates with constant `K`; the
growth bound `|P χ|(x) ≤ |P χ|(y) + K √r dist(x, y)` holds; and the total defect energy
`(r / 4) ∫ |1 - |χ|²|` is at most `K`. -/
theorem exists_forall_isCoarselyBounded_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      IsCoarselyBounded hjo (-mextDerivₗ I 1 θ) (fun x ↦ ‖P x (χ x)‖)
        (fun x ↦ ‖χ x - P x (χ x)‖) r K ∧
      (∀ x y, ‖P x (χ x)‖ ≤ ‖P y (χ y)‖ + K * √r * dist x y) ∧
      defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖)
        (fun x ↦ ‖χ x - P x (χ x)‖) univ ≤ ENNReal.ofReal K := by
  have hkl : 2 + 2 = finrank ℝ U := (Fact.out : finrank ℝ U = 4).symm
  have hΩ (x : M) := hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o hkl (hτo x) (hΩω x)
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  obtain ⟨K₁, hK₁, r₁, hr₁, hest⟩ := exists_forall_estimates o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
    hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨K₂, hK₂, r₂, -, hgrow⟩ := exists_forall_norm_apply_le_add_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨K₃, hK₃, r₃, -, hasd⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_diracOperator_eq_zero o hQ hρ h₂
      oM hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ
      (hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω))
      hΩω hkl hΩ hΩ₂ hPκ hΛ
  refine ⟨K₁ + K₂ + K₃, by positivity, max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr0 : 0 < r := by linarith
  obtain ⟨hωF, hχ, hβ, hsd, -, hint⟩ := hest r hr₁' h
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hφc := (hP.clm_bundle_apply h.contMDiff).continuous.norm_bundle
  have hcb := isCoarselyBounded_neg_mextDerivₗ (K := K₁ + K₂ + K₃) hjo hPadj hPP hr0
    (by linarith : K₁ ≤ _) (by linarith : K₃ ≤ _) h.contMDiff hφc hωF hχ hβ hsd
    (hasd r hr₃' θ η χ h.contMDiff h.mem_positiveHalfSpinors h.diracOperator_eq_zero
      h.add_hodgeStar_apply_eq h.abs_apply_le h.abs_mextDerivₗ_codifferential_le)
  exact ⟨hcb, fun x y ↦ (hgrow r hr₂' h x y).trans (by gcongr; linarith),
    (defectMeasure_univ_le_ofReal_of_mul_integral_abs_le hPadj hPP hr0.le hφc hcb.continuous_right
      hint).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **Taubes's refined bound on the anti-self-dual curvature, for solutions.** On a closed
symplectic four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and
`r₀` such that for `r ≥ r₀` every solution with forcing bounded by `Λ` satisfies
`|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` on all of `M`, for `F = dθ`. The constants do not depend on `r`
or on the solution. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isLargeParameterSolution
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C := by
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  have hδ := hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω)
  obtain ⟨K₁, hK₁, r₁, hr₁, hest⟩ := exists_forall_estimates o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
    hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨K₂, hK₂, r₂, -, hgrow⟩ := exists_forall_norm_apply_le_add_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨C, hC, r₃, -, hrefined⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isClosed_kahlerTwoForm (P := P)
      hjo hω hcov hcomp hcd
      (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
        (κ := (κ x).toLinearIsometry) (hκc x))
      (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
        (κ := (κ x).toLinearIsometry) (hκc x))
      (fun x ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
      (fun x ↦ apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
      (fun x ↦ apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x))
      hJs hJp hPadj hPP (A := K₁) (by positivity : 0 ≤ Λ + 1 + K₁ + K₂)
  refine ⟨C, hC, max r₁ (max r₂ r₃), le_max_of_le_left hr₁, fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  obtain ⟨hωF, hχ, hβ, hsd, hW, hint⟩ := hest r hr₁' h
  -- The terms of the curvature equation without `χ` form `ζ = η - (r / 4) ω`.
  refine hrefined r hr₃' θ (η - (r / 4) • j.kahlerTwoForm hjo.inner_apply_apply) χ h.contMDiff
    h.diracOperator_eq_zero
    (fun x u w ↦ add_hodgeStar_apply_eq_add_sub_smul (h.add_hodgeStar_apply_eq x u w))
    (fun x u w ↦ ?_) (fun x u w ↦ ?_) (fun x ↦ (hW x).trans ?_) hint
    (fun x ↦ (hωF x).trans (by linarith)) (fun x ↦ (hχ x).trans ?_)
    (fun x ↦ (hβ x).trans (by linarith)) (fun x ↦ (hsd x).trans (by linarith))
    fun x y ↦ (hgrow r hr₂' h x y).trans ?_
  · refine (abs_sub_smul_apply_le (hΩω x) (hΩ₂ x) hr1 (h.abs_apply_le x u w)).trans ?_
    gcongr ?_ * _ * _ * _
    linarith
  · -- `ω` is coclosed, so `d d* ζ = d d* η`.
    rw [map_sub, map_smul, hδ, smul_zero, sub_zero]
    refine (h.abs_mextDerivₗ_codifferential_le x u w).trans ?_
    gcongr
    nlinarith
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

/-- **Taubes's Hermitian curvature theorem.** On a closed symplectic four-manifold with a compatible
almost complex structure `j`, for every `Λ ≥ 0` there are constants `C` and `r₀` such that for
`r ≥ r₀` every solution with forcing bounded by `Λ` satisfies `F(v, j v) ≤ C |v|²` for every tangent
vector `v`, where `F = dθ`. The real curvature form of the solution is `-F` up to the fixed
curvature of the reference connection, so this says that its Hermitian part
`B(v, w) = -(F(v, j w) + F(w, j v)) / 2` is at least `-C g`. The constants do not depend on `r` or
on the solution, although the curvature itself is of size `r`. -/
theorem exists_forall_apply_vecCons_self_apply_le_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ x (v : TangentSpace I x), (mextDerivₗ I 1 θ).val x ![v, j x v] ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, r₀, hr₀, hrefined⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  refine ⟨C / √2 + Λ / 2, by positivity, r₀, hr₀, fun r hr θ η χ h x v ↦ ?_⟩
  refine apply_vecCons_self_apply_le_of_sqrt_alternatingFormInner_antiSelfDualPart_le
    hjo.inner_apply_apply
    (inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ (κ := (κ x).toLinearIsometry)
      (hκc x))
    (apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x))
    (inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
    (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
    (by linarith : 0 ≤ r) (fun u w ↦ ?_) (h.abs_apply_le x) (hrefined r hr h x) v
  rw [h.add_hodgeStar_apply_eq, mul_sub]

/-! ### The defect energy of a solution -/

/-- **The density bounds for the defect energy of a solution.** On a closed symplectic four-manifold
with a compatible metric, let `Λ ≥ 0` and `s₀ < 1`. There are constants `c₀, a, b, σ₀ > 0` and `r₀`
such that for `r ≥ r₀`, for every solution with forcing bounded by `Λ` and every ball of radius
`σ ≥ c₀ / √r` about a point `z`, the defect energy `E_r(B) = (r / 4) ∫_B |1 - |χ|²|` is at most
`b σ²`, and it is at least `a σ²` if `|P χ|² ≤ s₀` at `z` and `σ ≤ σ₀`. -/
theorem exists_forall_defectMeasure_closedBall_le_and_ofReal_mul_sq_le_of_isLargeParameterSolution
    {Λ s₀ : ℝ} (hΛ : 0 ≤ Λ) (hs₀ : s₀ < 1) :
    ∃ c₀ > 0, ∃ a > 0, ∃ b > 0, ∃ σ₀ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ (z : M) (σ : ℝ), c₀ / √r ≤ σ →
        defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖) (fun x ↦ ‖χ x - P x (χ x)‖)
          (closedBall z σ) ≤ ENNReal.ofReal (b * σ ^ 2) ∧
        (‖P z (χ z)‖ ^ 2 ≤ s₀ → σ ≤ σ₀ → ENNReal.ofReal (a * σ ^ 2) ≤
          defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖) (fun x ↦ ‖χ x - P x (χ x)‖)
            (closedBall z σ)) := by
  obtain ⟨K, hK, r₁, hr₁, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨c₀, hc₀, a, ha, σ₀, hσ₀, r₂, -, hlow⟩ :=
    exists_forall_ofReal_mul_sq_le_defectMeasure_closedBall (G := ℝ) (G' := ℝ) hjo hω hK.le hs₀
  obtain ⟨b, hb, hup⟩ :=
    exists_forall_defectMeasure_closedBall_le (G := ℝ) (G' := ℝ) hjo hω hK.le hK.le hc₀
  refine ⟨c₀, hc₀, a, ha, b, hb, σ₀, hσ₀, max r₁ r₂, le_max_of_le_left hr₁,
    fun r hr θ η χ h z σ hσ ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  obtain ⟨hcb, hgrow, hmass⟩ := hsol r hr₁' h
  exact ⟨hup r (hr₁.trans hr₁') _ _ _ hcb hmass z σ hσ, fun hz hσ' ↦
    hlow r hr₂' _ _ _ hcb z (by rwa [norm_norm]) (by simpa only [norm_norm] using (hgrow · z)) σ hσ
      hσ'⟩

/-- **Taubes's covering bound for the set where the canonical component of a solution is small.** On
a closed symplectic four-manifold with a compatible metric, let `Λ ≥ 0` and `s₀ < 1`. There are
constants `c₀, σ₀ > 0`, `N ≥ 0` and `r₀` such that for `r ≥ r₀` and every solution with forcing
bounded by `Λ`, the set `{|P χ|² ≤ s₀}`, which contains the zeros of `P χ` if `s₀ ≥ 0`, is covered
by at most `N / σ²` closed balls of radius `σ` centred in it, for every `0 < σ ≤ σ₀` with
`r ≥ (2 c₀ / σ)²`. -/
theorem exists_forall_coveringNumber_le_of_isLargeParameterSolution {Λ s₀ : ℝ} (hΛ : 0 ≤ Λ)
    (hs₀ : s₀ < 1) :
    ∃ c₀ > 0, ∃ N ≥ 0, ∃ σ₀ > (0 : ℝ), ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ σ : ℝ≥0, σ ≠ 0 → (σ : ℝ) ≤ σ₀ → (2 * c₀ / σ) ^ 2 ≤ r →
        (coveringNumber σ {z | ‖P z (χ z)‖ ^ 2 ≤ s₀} : ENNReal) ≤ ENNReal.ofReal (N / σ ^ 2) := by
  obtain ⟨K, hK, r₁, hr₁, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨c₀, hc₀, N, hN, σ₀, hσ₀, r₂, -, hcover⟩ :=
    exists_forall_coveringNumber_le_of_isCoarselyBounded (G := ℝ) (G' := ℝ) hjo hω hK.le hK.le hs₀
  refine ⟨c₀, hc₀, N, hN, σ₀, hσ₀, max r₁ r₂, le_max_of_le_left hr₁, fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  obtain ⟨hcb, hgrow, hmass⟩ := hsol r hr₁' h
  simpa only [norm_norm] using hcover r hr₂' _ _ _ hcb (by simpa only [norm_norm] using hgrow) hmass

end Closed

end TauCeti.SeibergWitten
