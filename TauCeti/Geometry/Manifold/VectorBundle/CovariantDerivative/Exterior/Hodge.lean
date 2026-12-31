/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.FormalAdjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.FormInner
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential

/-!
# The Hodge decomposition of vector-valued one-forms

Let `∇` be a metric connection on a Riemannian vector bundle `V` over a compact Riemannian manifold
`M`. The operator `Δ = d_∇* d_∇ + ∇ ∇*` on `V`-valued one-forms is elliptic and symmetric, and its
kernel is the space of harmonic one-forms (`CovariantDerivative.harmonicOneForms`). By the Fredholm
alternative

`Γ(T*M ⊗ V) = Δ Γ(T*M ⊗ V) ⊕ ℋ¹`

with `ℋ¹` finite-dimensional, and the range of `Δ` contains that of `d_∇*`.

## Main results

* `IsMetricCompatible.isCompl_range_ker_smoothOneFormLaplacian`: the
  decomposition.
* `IsMetricCompatible.exists_eq_add_mem_harmonicOneForms`: every one-form is
  `d_∇* d_∇ σ + ∇ ∇* σ + γ` with `γ` harmonic.
* `CovariantDerivative.finiteDimensional_harmonicOneForms`: the harmonic one-forms of a smooth
  connection form a finite-dimensional space.
* `IsMetricCompatible.range_smoothExteriorCodifferential_le_range_smoothOneFormLaplacian`:
  the coexact one-forms are in the range of `Δ`.
* `IsMetricCompatible.exists_sub_smoothCovariantDerivative_mem_harmonicOneForms`: for a flat
  connection, every closed one-form differs from a harmonic one by some `∇ σ`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (exterior covariant derivatives) and §4.2 (the deformation complex).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Module MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- An elliptic operator which is symmetric for a smooth metric `g`, given as data, splits the
smooth sections into its range and its kernel. -/
private theorem isCompl_range_ker_of_metric {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I₀]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I₀ ∞ F V) {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯} {k : ℕ}
    {hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hsymm : ∀ u v : Cₛ^∞⟮I₀; F, V⟯, ∫ x, g.inner x (D u x) (v x) ∂riemannianVolume I₀ M =
      ∫ x, g.inner x (u x) (D v x) ∂riemannianVolume I₀ M) :
    IsCompl (LinearMap.range D) (LinearMap.ker D) := by
  let _ : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ F V := ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  exact hDe.isCompl_range_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume hD
    (LinearMap.isFormalAdjoint_iff.2 fun u v _ ↦ hsymm u v)

/-- On a compact Riemannian manifold, the harmonic one-forms of a smooth connection form a
finite-dimensional space: they lie in the kernel of the elliptic operator `d_∇* d_∇ + ∇ ∇*`. -/
theorem finiteDimensional_harmonicOneForms {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I₀]
    (cov : _root_.CovariantDerivative I₀ F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I₀ (CoordinateSpace n) (TangentSpace I₀ : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] :
    FiniteDimensional ℝ (cov.harmonicOneForms covT) := by
  have := IsSectionElliptic.finiteDimensional_ker
    (cov.smoothOneFormLaplacian_mem_differentialOperators_two covT)
    (cov.isSectionLaplaceType_smoothOneFormLaplacian covT).isSectionElliptic
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker (cov.smoothOneFormLaplacian covT))
    fun α hα ↦ ?_
  rw [LinearMap.mem_ker, smoothOneFormLaplacian_apply, (mem_harmonicOneForms.1 hα).1,
    (mem_harmonicOneForms.1 hα).2, map_zero, map_zero, add_zero]

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V}
  [ContMDiffCovariantDerivative cov ∞]

namespace IsMetricCompatible

/-- **The Hodge decomposition of vector-valued one-forms.** On a compact Riemannian manifold, for a
metric connection on `V`, every smooth `V`-valued one-form is uniquely the sum of
`(d_∇* d_∇ + ∇ ∇*) β` for some `β` and of a harmonic one-form. -/
theorem isCompl_range_ker_smoothOneFormLaplacian (hcov : cov.IsMetricCompatible) :
    IsCompl (LinearMap.range (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M)))
      (LinearMap.ker (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M))) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsManifold I₀ (∞ + 1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
  refine isCompl_range_ker_of_metric (hilbertSchmidtRiemannianMetric I₀ M ∞ F V)
    (cov.isSectionLaplaceType_smoothOneFormLaplacian
      (leviCivitaConnection I₀ M)).isSectionElliptic fun α β ↦ ?_
  simp only [hilbertSchmidtRiemannianMetric_inner]
  simp_rw [(α _).hilbertSchmidtInner_comm]
  rw [hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian _ _
      (ContMDiffSection.isClosed_tsupport _).isCompact,
    hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian _ _
      (ContMDiffSection.isClosed_tsupport _).isCompact]
  simp_rw [valuedFormInner_comm (cov.smoothExteriorCovDeriv α _),
    real_inner_comm (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) α _)]

/-- **The Hodge decomposition of a one-form**: for a metric connection on a compact Riemannian
manifold, every smooth one-form is the sum of a coexact form `d_∇* d_∇ σ`, an exact form `∇ ∇* σ`
and a harmonic form. -/
theorem exists_eq_add_mem_harmonicOneForms (hcov : cov.IsMetricCompatible)
    (α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯) :
    ∃ σ, ∃ γ ∈ cov.harmonicOneForms (leviCivitaConnection I₀ M),
      α = cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M)
          (cov.smoothExteriorCovDeriv σ) +
        cov.smoothCovariantDerivative (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) σ) +
          γ := by
  obtain ⟨_, ⟨σ, rfl⟩, γ, hγ, hsum⟩ := Submodule.mem_sup.1
    (hcov.isCompl_range_ker_smoothOneFormLaplacian.sup_eq_top ▸ Submodule.mem_top (x := α))
  rw [hcov.ker_smoothOneFormLaplacian] at hγ
  exact ⟨σ, γ, hγ, by rw [← hsum, smoothOneFormLaplacian_apply]⟩

/-- **Closed one-forms are cohomologous to harmonic ones**, for a flat metric connection on a
compact Riemannian manifold: if `d_∇ α = 0`, then `α - ∇ σ` is harmonic for some section `σ`. -/
theorem exists_sub_smoothCovariantDerivative_mem_harmonicOneForms (hcov : cov.IsMetricCompatible)
    (hflat : ∀ x, cov.curvatureTensor x = 0)
    {α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯}
    (hα : cov.smoothExteriorCovDeriv α = 0) :
    ∃ σ, α - cov.smoothCovariantDerivative σ ∈
      cov.harmonicOneForms (leviCivitaConnection I₀ M) := by
  obtain ⟨_, ⟨σ, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1
    (hcov.isCompl_range_ker_smoothCovariantDerivative.sup_eq_top ▸ Submodule.mem_top (x := α))
  have hdσ : cov.smoothExteriorCovDeriv (cov.smoothCovariantDerivative σ) = 0 :=
    LinearMap.congr_fun (cov.smoothExteriorCovDeriv_comp_smoothCovariantDerivative_eq_zero hflat) σ
  rw [map_add, hdσ, zero_add] at hα
  exact ⟨σ, by rw [add_sub_cancel_left]; exact mem_harmonicOneForms.2 ⟨hb, hα⟩⟩

/-- **The coexact one-forms `d_∇* η` are of the form `(d_∇* d_∇ + ∇ ∇*) β`**, for a metric
connection on a compact Riemannian manifold. Indeed the harmonic part of `d_∇* η` is
`L²`-orthogonal both to `d_∇* η` and to the range of the symmetric operator `d_∇* d_∇ + ∇ ∇*`. -/
theorem range_smoothExteriorCodifferential_le_range_smoothOneFormLaplacian
    (hcov : cov.IsMetricCompatible) :
    LinearMap.range (cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M)) ≤
      LinearMap.range (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M)) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rintro _ ⟨η, rfl⟩
  -- Decompose `d_∇* η = Δ β + h` with `h` harmonic.
  obtain ⟨_, ⟨β, rfl⟩, h, hh, hsum⟩ := Submodule.mem_sup.1
    (hcov.isCompl_range_ker_smoothOneFormLaplacian.sup_eq_top ▸ Submodule.mem_top
      (x := cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) η))
  rw [hcov.ker_smoothOneFormLaplacian, mem_harmonicOneForms] at hh
  have hc : IsCompact h.tsupport := (ContMDiffSection.isClosed_tsupport _).isCompact
  -- `∫ ⟪d_∇* η, h⟫ = ∫ ⟨η, d_∇ h⟩ = 0` and `∫ ⟪Δ β, h⟫ = ∫ ⟨d_∇ β, d_∇ h⟩ + ∫ ⟪∇* β, ∇* h⟫ = 0`.
  have hd := hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential η h (.inr hc)
  have hΔ := hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian β h hc
  simp only [hh.1, hh.2, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, inner_zero_right,
    integral_zero, add_zero] at hd hΔ
  have hint (γ : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯) :
      Integrable (fun x ↦ (γ x).hilbertSchmidtInner (h x)) (riemannianVolume I₀ M) :=
    (γ.contMDiff.hilbertSchmidtInner_bundle h.contMDiff).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 : h = 0 := by
    refine ContMDiffSection.eq_zero_of_integral_hilbertSchmidtInner_self_eq_zero
      (μ := riemannianVolume I₀ M) hc ?_
    rw [← hsum] at hd
    simpa only [ContMDiffSection.coe_add, Pi.add_apply,
      ContinuousLinearMap.hilbertSchmidtInner_add_left, integral_add (hint _) (hint _), hΔ,
      zero_add] using hd
  exact ⟨β, by rw [← hsum, h2, add_zero]⟩

end IsMetricCompatible

end CovariantDerivative
