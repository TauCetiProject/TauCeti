/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.CurvatureCurrent
import TauCeti.Geometry.Manifold.Current.DeRham
import TauCeti.Geometry.Manifold.Current.Mass.SequentialCompactness
import TauCeti.Geometry.Manifold.Current.Mass.WeakLimit
import TauCeti.MeasureTheory.Measure.FiniteMeasure.LowerDensity
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UpperDensity
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits of large-parameter solutions on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
and the metric they define. Consider solutions `(θ, χ)` of the Seiberg–Witten equations perturbed by
`r ω`, with bounded forcing (`TauCeti.SeibergWitten.IsLargeParameterSolution`), at parameters
`r → ∞`. Let `α = P χ` be the component of the normalized spinor on the canonical line. To a
solution belong

* its curvature current `ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ`, where the closed two-form `f₀` is the real
  curvature form of the reference connection;
* its defect measure `(r / 4) |1 - |χ|²| d(vol_g)` (`TauCeti.SeibergWitten.defectMeasure`);
* the closed sets `{|α|² ≤ s₀}` for `s₀ < 1`, which contain the zeros of `α` if `s₀ ≥ 0`.

This file takes the limits of all three along one subsequence, for one and the same metric, and
proves the properties of the limits that follow from the uniform estimates on solutions. All
constants depend on the bound `Λ` for the forcing, on `s₀` and on the fixed geometry, but not on the
sequence of solutions.

**Extraction.** Every sequence of solutions with `r → ∞` has a subsequence along which the currents
converge to a current `T` on every test form, the defect measures converge weakly to a finite
measure `ν`, and any given closed sets converge to a closed set `Z₀` in the Hausdorff distance. The
current `T` is closed, and its pairing with closed forms is that of `(2 π)⁻¹ f₀`, so it represents
the same real cohomology class.

**Properties.** They hold for limits along any nontrivial filter.

* The local mass of `T` is at most `C (ν + d(vol_g))`.
* `ν(B_σ(x)) ≤ b σ²` for all `x` and `σ`, so `ν ≤ b μH[2]`. In particular `ν` has no atoms.
* If the closed sets lie in `{|α|² ≤ s₀}`, then `ν(B_σ(x)) ≥ a σ²` for `x ∈ Z₀` and `σ ≤ σ₀`. So
  `(a / 4) μH[2] Z₀ ≤ ν(U)` for every open set `U` containing `Z₀`, and `μH[2] Z₀` is bounded.

The estimates come from `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic` and
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.CurvatureCurrent`. The density bounds
hold for solutions at the scales above a multiple of `r^(-1/2)`, which tends to zero, so they pass
to the limit at every scale. It is not proved here that `T` is positive or of type `(1, 1)`, or that
`T` and `ν` are supported in `Z₀`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_exists_strictMono_tendsto_of_isLargeParameterSolution`: the
  common subsequence, and the closedness and the pairings of the limit current.
* `TauCeti.SeibergWitten.exists_forall_localMass_le_of_tendsto_of_isLargeParameterSolution`: the
  local mass of the limit current.
* `TauCeti.SeibergWitten.`
  `exists_forall_ofReal_mul_sq_le_measure_closedBall_of_tendsto_of_isLargeParameterSolution`: the
  lower density bound of `ν` on `Z₀`.
* `TauCeti.SeibergWitten.`
  `exists_forall_measure_closedBall_le_of_tendsto_of_isLargeParameterSolution`: the upper density
  bound of `ν`.
* `TauCeti.SeibergWitten.exists_forall_hausdorffMeasure_le_of_tendsto_of_isLargeParameterSolution`:
  the bound on the two-dimensional Hausdorff measure of `Z₀`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5 (the weak limit of the curvature currents, and
  Lemma 5.2 for the Hausdorff measure of the limit set).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative
  Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold NNReal Real RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-- The scales `c / √r` tend to zero as `r → ∞`. -/
private theorem tendsto_div_sqrt {ι : Type*} {l : Filter ι} {r : ι → ℝ} (c : ℝ)
    (hr : Tendsto r l atTop) : Tendsto (fun i ↦ c / √(r i)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)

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

/-! ### The defect measure and the sublevel sets of a solution -/

section Basic

variable {ω₀ : SmoothForm I M ℝ 2} {r Λ s₀ : ℝ} {κ : Π x : M, V x ≃ₗᵢ[ℝ] W}
  {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π x : M, V x}

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- The norm of the canonical component of a solution is continuous. -/
theorem IsLargeParameterSolution.continuous_norm_apply
    (h : IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ θ η χ)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x))) :
    Continuous fun x ↦ ‖P x (χ x)‖ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  exact (hP.clm_bundle_apply h.contMDiff).continuous.norm_bundle

omit [FiniteDimensional ℂ W] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- On a closed manifold the defect measure of a solution is finite. -/
theorem IsLargeParameterSolution.isFiniteMeasure_defectMeasure [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (h : IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ θ η χ)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x))) :
    IsFiniteMeasure (defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖)
      (fun x ↦ ‖χ x - P x (χ x)‖)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hβ : Continuous fun x ↦ ‖χ x - P x (χ x)‖ :=
    (h.contMDiff.sub_section (hP.clm_bundle_apply h.contMDiff)).continuous.norm_bundle
  have hc : Continuous fun x ↦ r / 4 * |1 - ‖‖P x (χ x)‖‖ ^ 2 - ‖‖χ x - P x (χ x)‖‖ ^ 2| :=
    continuous_const.mul ((continuous_const.sub ((h.continuous_norm_apply o hP).norm.pow 2)).sub
      (hβ.norm.pow 2)).abs
  rw [defectMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).2

end Basic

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

/-! ### Properties of the limits -/

/-- The defect measures of solutions have uniformly bounded mass. -/
private theorem exists_forall_eventually_mass_le {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} {r : ι → ℝ} {θ : ι → SmoothForm I M ℝ 1}
      {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y} {μ : ι → FiniteMeasure M},
      Tendsto r l atTop →
      (∀ᶠ i in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in l, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      ∀ᶠ i in l, (μ i).mass ≤ K := by
  obtain ⟨K, -, r₀, -, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  refine ⟨K.toNNReal, fun {ι l r θ η χ μ} hr h hμ ↦ ?_⟩
  filter_upwards [h, hμ, hr.eventually_ge_atTop r₀] with i hi hμi hri
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, hμi]
  exact (hsol (r i) hri hi).2.2

/-- **The local mass of the limit current.** Along a nontrivial filter let `r → ∞`, and let the
defect measures of solutions with forcing bounded by `Λ` converge weakly to `ν` and their currents
`ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ` converge to `T` on every test form. Then the local mass of `T` on
every set `U` is at most `C (ν(U) + Vol(U))`, with `C` independent of the solutions. -/
theorem exists_forall_localMass_le_of_tendsto_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f₀ : SmoothForm I M ℝ 2) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ} {θ : ι → SmoothForm I M ℝ 1}
      {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y} {μ : ι → FiniteMeasure M}
      {ν : FiniteMeasure M} {T : Current I M 2}, Tendsto r l atTop →
      (∀ᶠ i in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in l, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      Tendsto μ l (𝓝 ν) →
      (∀ ζ, Tendsto (fun i ↦ ((2 * π)⁻¹ •
        oM.formCurrent (j := 2) (l := 2) (f₀ - mextDerivₗ I 1 (θ i)).val) ζ) l (𝓝 (T ζ))) →
      ∀ U : Set M, Current.localMass T U ≤ C * ((ν : Measure M) U + riemannianVolume I M U) := by
  obtain ⟨C, r₀, -, hC⟩ := exists_forall_localMass_formCurrent_le_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ f₀
  refine ⟨C, fun {ι l} _ {r θ η χ μ ν T} hr hsol hμ hν hT U ↦ ?_⟩
  let vol : FiniteMeasure M := ⟨riemannianVolume I M, inferInstance⟩
  have hlim : Tendsto (fun i ↦ C • (μ i + vol)) l (𝓝 (C • (ν + vol))) :=
    (hν.add tendsto_const_nhds).const_smul C
  have hval (m : FiniteMeasure M) (A : Set M) : ((C • (m + vol) : FiniteMeasure M) : Measure M) A =
      C * ((m : Measure M) A + riemannianVolume I M A) := by
    rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_add, smul_apply,
      add_apply, FiniteMeasure.toMeasure_mk, ENNReal.smul_def, smul_eq_mul]
  rw [← hval]
  refine Current.localMass_le_of_tendsto hT hlim ?_ U
  filter_upwards [hsol, hμ, hr.eventually_ge_atTop r₀] with i hi hμi hri K _
  rw [hval, hμi]
  exact hC (r i) hri hi K

/-- **The lower density bound for the limit measure.** Along a nontrivial filter let `r → ∞`, let
the defect measures of solutions with forcing bounded by `Λ` converge weakly to `ν`, and let closed
subsets of `{|P χ|² ≤ s₀}`, `s₀ < 1`, converge to `Z₀` in the Hausdorff distance. Then
`ν(B_σ(x)) ≥ a σ²` for every `x ∈ Z₀` and `0 < σ ≤ σ₀`, and `(a / 4) μH[2] Z₀ ≤ ν(U)` for every
open set `U` containing `Z₀`. The constants `a, σ₀ > 0` do not depend on the solutions. -/
theorem exists_forall_ofReal_mul_sq_le_measure_closedBall_of_tendsto_of_isLargeParameterSolution
    {Λ s₀ : ℝ} (hΛ : 0 ≤ Λ) (hs₀ : s₀ < 1) :
    ∃ a > 0, ∃ σ₀ > 0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
      {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
      {μ : ι → FiniteMeasure M} {ν : FiniteMeasure M} {Z : ι → Closeds M} {Z₀ : Closeds M},
      Tendsto r l atTop →
      (∀ᶠ i in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in l, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      (∀ᶠ i in l, (Z i : Set M) ⊆ {z | ‖P z (χ i z)‖ ^ 2 ≤ s₀}) →
      Tendsto μ l (𝓝 ν) → Tendsto Z l (𝓝 Z₀) →
      (∀ x ∈ Z₀, ∀ σ, 0 < σ → σ ≤ σ₀ →
        ENNReal.ofReal (a * σ ^ 2) ≤ (ν : Measure M) (closedBall x σ)) ∧
      ∀ U, IsOpen U → (Z₀ : Set M) ⊆ U →
        ENNReal.ofReal (a / 4) * μH[2] (Z₀ : Set M) ≤ (ν : Measure M) U := by
  obtain ⟨c₀, -, a, ha, σ₀, hσ₀, r₀, -, hlow⟩ :=
    exists_forall_ofReal_mul_sq_le_defectMeasure_closedBall_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ hs₀
  refine ⟨a, ha, σ₀, hσ₀, fun {ι l} _ {r θ η χ μ ν Z Z₀} hr hsol hμ hZs hν hZ ↦ ?_⟩
  have hdens : ∀ᶠ i in l, ∀ y ∈ Z i, ∀ σ, c₀ / √(r i) ≤ σ → σ ≤ σ₀ →
      ENNReal.ofReal (a * σ ^ 2) ≤ (μ i : Measure M) (closedBall y σ) := by
    filter_upwards [hsol, hμ, hZs, hr.eventually_ge_atTop r₀] with i hi hμi hZi hri y hy σ hσ hσ'
    rw [hμi]
    exact hlow (r i) hri hi y (hZi hy) σ hσ hσ'
  refine ⟨fun x hx σ hσ hσ' ↦ FiniteMeasure.le_measure_closedBall_of_tendsto hν hZ
    (tendsto_div_sqrt c₀ hr) hdens hx hσ hσ', fun U hU hZU ↦ ?_⟩
  have h := FiniteMeasure.mul_hausdorffMeasure_le_measure_of_tendsto hν hZ
    (tendsto_div_sqrt c₀ hr) hσ₀ hdens hU hZU
  norm_num at h ⊢
  exact h

/-- **The upper density bound for the limit measure.** Along a nontrivial filter let `r → ∞`, and
let the defect measures of solutions with forcing bounded by `Λ` converge weakly to `ν`. Then
`ν(B_σ(x)) ≤ b σ²` for every point `x` and every radius `σ ≥ 0`, and `ν(A) ≤ b μH[2] A` for every
set `A`. The constant `b` does not depend on the solutions. -/
theorem exists_forall_measure_closedBall_le_of_tendsto_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ b > 0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ} {θ : ι → SmoothForm I M ℝ 1}
      {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y} {μ : ι → FiniteMeasure M}
      {ν : FiniteMeasure M}, Tendsto r l atTop →
      (∀ᶠ i in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in l, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      Tendsto μ l (𝓝 ν) →
      (∀ x σ, 0 ≤ σ → (ν : Measure M) (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ 2)) ∧
        ∀ A : Set M, (ν : Measure M) A ≤ ENNReal.ofReal b * μH[2] A := by
  obtain ⟨b, hb, r₀, -, hup⟩ :=
    exists_forall_defectMeasure_closedBall_le_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ one_pos
  refine ⟨b, hb, fun {ι l} _ {r θ η χ μ ν} hr hsol hμ hν ↦ ?_⟩
  have hdens (x : M) (R : ℝ) : ∀ᶠ i in l, ∀ σ, 1 / √(r i) ≤ σ → σ ≤ R →
      (μ i : Measure M) (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ 2) := by
    filter_upwards [hsol, hμ, hr.eventually_ge_atTop r₀] with i hi hμi hri σ hσ _
    rw [hμi]
    exact hup (r i) hri hi x σ hσ
  refine ⟨fun x σ hσ ↦ ?_, fun A ↦ ?_⟩
  · exact FiniteMeasure.measure_closedBall_le_of_tendsto hν (tendsto_div_sqrt 1 hr)
      (hdens x (σ + 1)) hσ (lt_add_one σ)
  · exact_mod_cast FiniteMeasure.measure_le_mul_hausdorffMeasure_of_tendsto hν
      (tendsto_div_sqrt 1 hr) hb one_pos fun x _ ↦ hdens x 1

/-- **The limit set has bounded two-dimensional Hausdorff measure.** Along a nontrivial filter let
`r → ∞`, let the defect measures of solutions with forcing bounded by `Λ` converge weakly, and let
closed subsets of `{|P χ|² ≤ s₀}`, `s₀ < 1`, converge to `Z₀` in the Hausdorff distance. Then
`μH[2] Z₀ ≤ N`, with `N` independent of the solutions. -/
theorem exists_forall_hausdorffMeasure_le_of_tendsto_of_isLargeParameterSolution {Λ s₀ : ℝ}
    (hΛ : 0 ≤ Λ) (hs₀ : s₀ < 1) :
    ∃ N : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ} {θ : ι → SmoothForm I M ℝ 1}
      {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y} {μ : ι → FiniteMeasure M}
      {ν : FiniteMeasure M} {Z : ι → Closeds M} {Z₀ : Closeds M}, Tendsto r l atTop →
      (∀ᶠ i in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in l, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      (∀ᶠ i in l, (Z i : Set M) ⊆ {z | ‖P z (χ i z)‖ ^ 2 ≤ s₀}) →
      Tendsto μ l (𝓝 ν) → Tendsto Z l (𝓝 Z₀) → μH[2] (Z₀ : Set M) ≤ N := by
  obtain ⟨a, ha, σ₀, -, hlow⟩ :=
    exists_forall_ofReal_mul_sq_le_measure_closedBall_of_tendsto_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ hs₀
  obtain ⟨K, hmass⟩ := exists_forall_eventually_mass_le o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  refine ⟨K / (a / 4).toNNReal, fun {ι l} _ {r θ η χ μ ν Z Z₀} hr hsol hμ hZs hν hZ ↦ ?_⟩
  have hK : ν.mass ≤ K := le_of_tendsto hν.mass (hmass hr hsol hμ)
  have ha' : (a / 4).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  rw [ENNReal.coe_div ha', ENNReal.le_div_iff_mul_le (.inl (by simpa using ha')) (.inl (by simp)),
    mul_comm]
  refine ((hlow hr hsol hμ hZs hν hZ).2 univ isOpen_univ (subset_univ _)).trans ?_
  rw [← FiniteMeasure.ennreal_mass]
  exact_mod_cast hK

/-! ### Extraction of the limits -/

/-- **Weak limits of large-parameter solutions.** Let `f₀` be a closed two-form, and consider a
sequence of solutions with forcing bounded by `Λ` and `r → ∞`, with defect measures `μ n`, and any
closed sets `Z n`, for instance `{|P χ|² ≤ s₀}`. Along a common subsequence

* the currents `ζ ↦ (2 π)⁻¹ ∫ (f₀ - dθ) ∧ ζ` converge to a current `T` on every test form,
* the defect measures converge weakly to a finite measure `ν`,
* the sets `Z n` converge to a closed set `Z₀` in the Hausdorff distance.

The current `T` is closed, and `T(σ) = (2 π)⁻¹ ∫ f₀ ∧ σ` for every closed form `σ`. The masses of
`T` and of `ν` are at most `C`, which does not depend on the sequence. The defect measures are
finite by `TauCeti.SeibergWitten.IsLargeParameterSolution.isFiniteMeasure_defectMeasure`. -/
theorem exists_forall_exists_strictMono_tendsto_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {f₀ : SmoothForm I M ℝ 2} (hf₀ : f₀.IsClosed) :
    ∃ C : ℝ≥0, ∀ {r : ℕ → ℝ} {θ : ℕ → SmoothForm I M ℝ 1} {η : ℕ → SmoothForm I M ℝ 2}
      {χ : ℕ → Π y : M, V y} {μ : ℕ → FiniteMeasure M} (Z : ℕ → Closeds M),
      Tendsto r atTop atTop →
      (∀ᶠ i in atTop, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r i) Λ (θ i) (η i) (χ i)) →
      (∀ᶠ i in atTop, (μ i : Measure M) = defectMeasure (riemannianVolume I M) (r i)
        (fun x ↦ ‖P x (χ i x)‖) (fun x ↦ ‖χ i x - P x (χ i x)‖)) →
      ∃ (φ : ℕ → ℕ) (T : Current I M 2) (ν : FiniteMeasure M) (Z₀ : Closeds M), StrictMono φ ∧
        (∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent (j := 2) (l := 2)
          (f₀ - mextDerivₗ I 1 (θ (φ n))).val) ζ) atTop (𝓝 (T ζ))) ∧
        Tendsto (fun n ↦ μ (φ n)) atTop (𝓝 ν) ∧ Tendsto (fun n ↦ Z (φ n)) atTop (𝓝 Z₀) ∧
        Current.boundaryCLM T = 0 ∧
        (∀ σ : SmoothForm I M ℝ 2, σ.IsClosed →
          T (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact) =
            (2 * π)⁻¹ * integralTopForm oM (RoughForm.wedge f₀.val σ.val)) ∧
        Current.mass T ≤ C ∧ ν.mass ≤ C := by
  obtain ⟨C₁, r₁, -, hC₁⟩ := exists_forall_mass_formCurrent_le_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ f₀
  obtain ⟨C₂, hC₂⟩ := exists_forall_eventually_mass_le o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  refine ⟨max C₁ C₂, fun {r θ η χ μ} Z hr hsol hμ ↦ ?_⟩
  let S (n : ℕ) : Current I M 2 :=
    (2 * π)⁻¹ • oM.formCurrent (j := 2) (l := 2) (f₀ - mextDerivₗ I 1 (θ n)).val
  -- From some index `N` on, the currents and the measures have bounded mass.
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (hsol.and (hr.eventually_ge_atTop r₁)).and (hC₂ hr hsol hμ)
  -- Extract the three limits one after the other.
  obtain ⟨T, φ₁, hT, hφ₁, hlimT⟩ := Current.exists_strictMono_tendsto_of_mass_le
    (T := fun n ↦ S (n + N)) fun n ↦
      let h := (hN (n + N) (Nat.le_add_left N n)).1
      hC₁ _ h.2 h.1
  obtain ⟨ν, hν, φ₂, hφ₂, hlimν⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace M C₂).tendsto_subseq
      fun n ↦ (hN (φ₁ n + N) (Nat.le_add_left N _)).2
  obtain ⟨Z₀, φ₃, hφ₃, hlimZ⟩ := CompactSpace.tendsto_subseq fun n ↦ Z (φ₁ (φ₂ n) + N)
  have hφ : StrictMono fun n ↦ φ₁ (φ₂ (φ₃ n)) + N :=
    ((hφ₁.comp hφ₂).comp hφ₃).add_const N
  have hlim (ζ : TestForm I M 2) : Tendsto (fun n ↦ S (φ₁ (φ₂ (φ₃ n)) + N) ζ) atTop (𝓝 (T ζ)) :=
    (hlimT ζ).comp (hφ₂.comp hφ₃).tendsto_atTop
  refine ⟨_, T, ν, Z₀, hφ, hlim, hlimν.comp hφ₃.tendsto_atTop, hlimZ, ?_, fun σ hσ ↦ ?_,
    hT.trans (by simp), hν.trans (le_max_right _ _)⟩
  · refine Current.boundaryCLM_eq_zero_of_tendsto hlim (.of_forall fun n ↦ ?_)
    have hf := hf₀.sub (SmoothForm.isClosed_mextDerivₗ (θ (φ₁ (φ₂ (φ₃ n)) + N)))
    rw [map_smul, Manifold.Orientation.boundaryCLM_formCurrent_of_mextDeriv_eq_zero oM
      ((SmoothForm.isSmoothForm _).of_le (by simp)) ((SmoothForm.isClosed_def _).1 hf), smul_zero]
  · refine tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [smul_apply, smul_eq_mul,
      oM.formCurrent_apply_ofSmoothForm_eq_of_sub_mem_exactForms (B := f₀) ?_ _ hσ,
      Manifold.Orientation.formCurrent_apply oM
        ((isSmoothForm_def ∞ _).1 f₀.isSmoothForm).continuous, TestForm.coe_formEquiv_ofSmoothForm]
    rw [sub_sub_cancel_left, exactForms_succ]
    exact ⟨-θ (φ₁ (φ₂ (φ₃ n)) + N), map_neg _ _⟩

end Closed

end TauCeti.SeibergWitten
