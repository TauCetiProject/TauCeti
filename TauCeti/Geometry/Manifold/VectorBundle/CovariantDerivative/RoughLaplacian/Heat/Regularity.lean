/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Heat
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.Similarity
import TauCeti.Analysis.Semigroups.CauchyProblem.Eigenbasis
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Positive-time regularity of bundle heat

In a Hilbert basis of eigensections, bundle heat is the ℓ² multiplication semigroup transported
to sections. The rough-Laplacian domain consists of sections whose eigenvalue-weighted
coefficients are square-summable.

For positive time the exponentially damped coefficients lie in the domain of the rough
Laplacian. The heat orbit thus solves the differential equation in `L²` at every positive
time. Its squared `L²` norm has derivative equal to minus twice the energy of its Sobolev
representative.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti TauCeti.Semigroups
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

local notation "L²" => LpSection ℝ F V 2 (riemannianVolume I M)

/-- The smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRoughHeatRegularity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

section Coordinates

variable {ι : Type*} {μ : ι → ℝ≥0}

/-- In a Hilbert basis of eigensections the rough heat semigroup is the multiplication semigroup
on square-summable coefficients transported to sections. -/
theorem roughHeatSemigroup_eq_similar_ofLpMultiplication {b : HilbertBasis ι ℝ L²}
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov).domain,
      roughLaplacian cov ⟨b i, hi⟩ = (μ i : ℝ) • b i) :
    (roughHeatSemigroup cov).toStronglyContinuousSemigroup =
      (ContractionSemigroup.toStronglyContinuousSemigroup
        (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num) μ)).similar
          b.repr.symm.toContinuousLinearEquiv :=
  StronglyContinuousSemigroup.eq_similar_ofLpMultiplication_of_generator_eq_smul
    (roughHeatSemigroup_generator_eq_smul_of_roughLaplacian_eq_smul hb)

/-- The rough-Laplacian domain in an eigensection basis is the square-summability condition
for the coefficients multiplied by their eigenvalues. -/
theorem mem_domain_roughLaplacian_iff_memℓp {b : HilbertBasis ι ℝ L²}
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov).domain,
      roughLaplacian cov ⟨b i, hi⟩ = (μ i : ℝ) • b i) (f : L²) :
    f ∈ (roughLaplacian cov).domain ↔ Memℓp (fun i ↦ (μ i : ℝ) * b.repr f i) 2 := by
  rw [← roughHeatSemigroup_domain cov]
  exact StronglyContinuousSemigroup.mem_domain_iff_memℓp_of_generator_eq_smul
    (m := μ) (roughHeatSemigroup_generator_eq_smul_of_roughLaplacian_eq_smul hb) f

end Coordinates

variable [I.Boundaryless]

/-- Heat evolution at every positive time lies in the domain of the rough Laplacian. -/
theorem roughHeatSemigroup_mem_domain (hcov : cov.IsMetricCompatible) (f : L²)
    {t : ℝ≥0} (ht : 0 < t) : roughHeatSemigroup cov t f ∈ (roughLaplacian cov).domain := by
  obtain ⟨s, b, ν, _, hb, hν, _, _, heig, _⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov
  let μ : s → ℝ≥0 := fun i ↦ ⟨ν i, hν i⟩
  have hμ_apply (i : s) : (μ i : ℝ) = ν i := rfl
  have hμ : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov).domain,
      roughLaplacian cov ⟨b i, hi⟩ = (μ i : ℝ) • b i := by
    simpa only [hb, hμ_apply] using heig
  rw [← roughHeatSemigroup_domain cov, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact StronglyContinuousSemigroup.apply_mem_domain_of_generator_eq_smul
    (m := μ) (roughHeatSemigroup_generator_eq_smul_of_roughLaplacian_eq_smul hμ) ht f

private def roughHeatSemigroupRealDomain (hcov : cov.IsMetricCompatible) (f : L²)
    {t : ℝ} (ht : 0 < t) : (roughLaplacian cov).domain :=
  ⟨roughHeatSemigroup cov t.toNNReal f,
    roughHeatSemigroup_mem_domain hcov f (Real.toNNReal_pos.mpr ht)⟩

/-- At positive real times the heat orbit lies in the domain of its generator. -/
theorem realOperator_roughHeatSemigroup_mem_generator_domain
    (hcov : cov.IsMetricCompatible) (f : L²) {t : ℝ} (ht : 0 < t) :
    (roughHeatSemigroup cov).toStronglyContinuousSemigroup.realOperator t f ∈
      (roughHeatSemigroup cov).toStronglyContinuousSemigroup.generator.domain := by
  rw [roughHeatSemigroup_realOperator_apply, mem_roughHeatSemigroup_generator_domain_iff]
  exact (roughHeatSemigroupRealDomain hcov f ht).property

/-- Every positive-time section is the value of a Sobolev section. -/
theorem roughHeatSemigroup_mem_range_toLp (hcov : cov.IsMetricCompatible) (f : L²)
    {t : ℝ≥0} (ht : 0 < t) : roughHeatSemigroup cov t f ∈ Set.range (toLp cov) := by
  obtain ⟨w, hw, _⟩ := exists_energyForm_eq_inner_roughLaplacian
    ⟨_, roughHeatSemigroup_mem_domain hcov f ht⟩
  exact ⟨w, hw⟩

/-- Heat evolution solves the rough-Laplacian equation in `L²` at positive times. -/
theorem hasDerivAt_roughHeatSemigroup (hcov : cov.IsMetricCompatible) (f : L²)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ roughHeatSemigroup cov s.toNNReal f)
      (-roughLaplacian cov ⟨roughHeatSemigroup cov t.toNNReal f,
        roughHeatSemigroup_mem_domain hcov f (Real.toNNReal_pos.mpr ht)⟩) t := by
  let S := (roughHeatSemigroup cov).toStronglyContinuousSemigroup
  have hu : S.realOperator (t / 2) f ∈ S.domain := by
    rw [← S.generator_domain]
    exact realOperator_roughHeatSemigroup_mem_generator_domain hcov f (half_pos ht)
  have hv := S.hasDerivAt_realOperator_of_mem_domain (half_pos ht).le (half_lt_self ht) hu
  let y := roughHeatSemigroupRealDomain hcov f ht
  have hdom : S.realOperator t f ∈ S.generator.domain :=
    realOperator_roughHeatSemigroup_mem_generator_domain hcov f ht
  have hg : S.generator ⟨S.realOperator t f, hdom⟩ = -roughLaplacian cov y :=
    (congrArg S.generator (Subtype.ext (roughHeatSemigroup_realOperator_apply t f))).trans
      (roughHeatSemigroup_generator_apply y)
  simpa only [S, roughHeatSemigroup_realOperator_apply, y, roughHeatSemigroupRealDomain] using
    hv.congr_deriv hg

/-- The squared `L²` norm dissipates twice the energy of the positive-time Sobolev section. -/
theorem hasDerivAt_norm_sq_roughHeatSemigroup (hcov : cov.IsMetricCompatible) (f : L²)
    {t : ℝ} (ht : 0 < t) (w : cov.SobolevH1)
    (hw : toLp cov w = roughHeatSemigroup cov t.toNNReal f) :
    HasDerivAt (fun s : ℝ ↦ ‖roughHeatSemigroup cov s.toNNReal f‖ ^ 2)
      (-2 * energyForm w w) t := by
  let y := roughHeatSemigroupRealDomain hcov f ht
  obtain ⟨v, hv, hQ⟩ := exists_energyForm_eq_inner_roughLaplacian y
  have hsame : v = w := toLp_injective hcov (hv.trans hw.symm)
  subst v
  have hnorm := (hasDerivAt_roughHeatSemigroup hcov f ht).norm_sq
  apply hnorm.congr_deriv
  calc
    2 * ⟪(y : L²), -roughLaplacian cov y⟫_ℝ =
        -(2 * ⟪roughLaplacian cov y, (y : L²)⟫_ℝ) := by
      rw [inner_neg_right, real_inner_comm, mul_neg]
    _ = -2 * energyForm w w := by rw [← hv, ← hQ w, neg_mul]

end CovariantDerivative.SobolevH1
