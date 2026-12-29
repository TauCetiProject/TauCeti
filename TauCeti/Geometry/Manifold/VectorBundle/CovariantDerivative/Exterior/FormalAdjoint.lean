/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.FormInner
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The exterior codifferential as a formal adjoint, and harmonic one-forms

Let `∇` be a metric connection on a Riemannian vector bundle `V` over a Riemannian manifold `M`. The
operator `d_∇*` on `V`-valued two-forms (`CovariantDerivative.smoothExteriorCodifferential`) is
defined by contracting a covariant derivative. This file proves that it is the formal adjoint of the
exterior covariant derivative `d_∇` on one-forms,

`∫ ⟪d_∇* η, α⟫ dV = ∫ ⟨η, d_∇ α⟩ dV`

if `η` or `α` has compact support. The left inner product is the Hilbert–Schmidt one, and the right
one is `TauCeti.valuedFormInner`, in which `e_i ∧ e_j` for `i < j` is orthonormal.

This gives the energy identity of `Δ = d_∇* d_∇ + ∇ ∇*`,

`∫ ⟪Δ α, β⟫ dV = ∫ ⟨d_∇ α, d_∇ β⟩ dV + ∫ ⟪∇* α, ∇* β⟫ dV`

for compactly supported `β`. On a compact manifold `Δ α = 0` if and only if `α` is harmonic:
`∇* α = 0` and `d_∇ α = 0`. If `∇` is flat, then `d_∇ ∘ ∇ = 0`, hence `∇* ∘ d_∇* = 0`, and an
equation `Δ α + d_∇* ζ = 0` splits into `∇* α = 0` and `d_∇* (d_∇ α + ζ) = 0`.

## Main definitions

* `CovariantDerivative.harmonicOneForms`: the harmonic `V`-valued one-forms.

## Main results

* `IsMetricCompatible.integral_hilbertSchmidtInner_smoothExteriorCodifferential`:
  integration by parts for `d_∇*`.
* `IsMetricCompatible.integral_hilbertSchmidtInner_smoothOneFormLaplacian`: the
  energy identity.
* `IsMetricCompatible.disjoint_range_smoothExteriorCodifferential_ker_smoothExteriorCovDeriv`,
  `IsMetricCompatible.disjoint_range_smoothExteriorCovDeriv_ker_smoothExteriorCodifferential`:
  on a compact manifold, the range of `d_∇*` meets the kernel of `d_∇` trivially, and the range of
  `d_∇` meets the kernel of `d_∇*` trivially.
* `IsMetricCompatible.ker_smoothOneFormLaplacian`: the kernel of `Δ` is the space
  of harmonic one-forms.
* `IsMetricCompatible.smoothCovariantDerivative_eq_zero_of_smoothFormalAdjoint_add_eq_zero`: for a
  flat connection, `∇* (d_∇* ζ + ∇ σ) = 0` implies `∇ σ = 0`.
* `IsMetricCompatible.smoothOneFormLaplacian_add_smoothExteriorCodifferential_eq_zero_iff`:
  for a flat connection, `Δ α + d_∇* ζ = 0` if and only if `∇* α = 0` and `d_∇* (d_∇ α + ζ) = 0`.
* `IsMetricCompatible.smoothExteriorCovDeriv_add_eq_zero_iff`: the obstruction to
  `d_∇ α + ζ = 0` lies in the kernel of `d_∇*`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (exterior covariant derivatives and their formal adjoints).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- **The harmonic one-forms** of a connection `∇` on `V`: the smooth `V`-valued one-forms `α` with
`∇* α = 0` and `d_∇ α = 0`. The connection `covT` on the tangent bundle, usually the Levi-Civita
connection, enters the formula for the formal adjoint `∇*`. -/
def harmonicOneForms : Submodule ℝ Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ :=
  LinearMap.ker (cov.smoothFormalAdjoint covT) ⊓ LinearMap.ker cov.smoothExteriorCovDeriv

variable {cov covT} in
@[simp]
theorem mem_harmonicOneForms
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯} :
    α ∈ cov.harmonicOneForms covT ↔
      cov.smoothFormalAdjoint covT α = 0 ∧ cov.smoothExteriorCovDeriv α = 0 :=
  .rfl

end Harmonic

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Integration by parts for the formal adjoint of a connection which is compatible with a smooth
metric `g` on `V`, given as data. -/
private theorem integral_inner_formalAdjoint_of_metric (g : ContMDiffRiemannianMetric I ∞ F V)
    (hg : ∀ ⦃x : M⦄ ⦃X : Π x : M, TangentSpace I x⦄ ⦃σ τ : Π x : M, V x⦄,
        MDiffAt (T% X) x → MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        mvfderiv I (fun y ↦ g.inner y (σ y) (τ y)) x (X x) =
          g.inner x (cov σ x (X x)) (τ x) + g.inner x (σ x) (cov τ x (X x)))
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (τ : Cₛ^∞⟮I; F, V⟯)
    (h : IsCompact α.tsupport ∨ IsCompact τ.tsupport) :
    ∫ x, g.inner x (cov.smoothFormalAdjoint (leviCivitaConnection I M) α x) (τ x)
        ∂riemannianVolume I M =
      ∫ x, ∑ i, g.inner x (α x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (cov τ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) ∂riemannianVolume I M := by
  let _ : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ F V := ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  have hcov : cov.IsMetricCompatible := (g.isMetricCompatible_iff_inner (by simp) cov).2 hg
  have key : ∫ x, ⟪cov.formalAdjoint (leviCivitaConnection I M) α x, τ x⟫ ∂riemannianVolume I M =
      ∫ x, (α x).hilbertSchmidtInner (cov τ x) ∂riemannianVolume I M := by
    simp only [ContMDiffSection.tsupport_def] at h
    rcases h with h | h
    · exact hcov.integral_inner_formalAdjoint_of_isCompact_left α.contMDiff τ.contMDiff h
    · exact hcov.integral_inner_formalAdjoint α.contMDiff τ.contMDiff h
  simpa only [smoothFormalAdjoint_apply,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ _),
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle] using key

end Metric

section FormalAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The contraction of a two-form `η` with `∇α` is `⟨η, d_∇ α⟩`, since `η` is alternating and
`d_∇ α` is the antisymmetrization of `∇α`. -/
private theorem sum_hilbertSchmidtInner_hom_eq (cov : _root_.CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : covT.torsion = 0)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯)
    (η : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) (x : M) :
    ∑ i, (SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)).hilbertSchmidtInner
          (covT.hom cov α x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) =
      valuedFormInner (TangentSpace I x) (V x) 2 (η x) (cov.smoothExteriorCovDeriv α x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h := two_mul_valuedFormInner_two_eq_sum b (η x) (cov.smoothExteriorCovDeriv α x)
  simp only [cov.smoothExteriorCovDeriv_apply_eq_hom_sub_hom ht, inner_sub_right,
    Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm (f := fun i j ↦ ⟪η x ![b i, b j], covT.hom cov α x (b j) (b i)⟫)] at h
  simp only [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b,
    SmoothBundleForm.toBilinearSection_apply_apply, SmoothBundleForm.coe_ofContMDiffSection]
  have h' : ∑ j, ∑ i, ⟪η x ![b i, b j], covT.hom cov α x (b j) (b i)⟫ =
      -∑ i, ∑ j, ⟪η x ![b i, b j], covT.hom cov α x (b i) (b j)⟫ := by
    simp only [← Finset.sum_neg_distrib, ← inner_neg_left, ← (η x).apply_vecCons_swap]
  rw [h'] at h
  linarith

variable [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Integration by parts for the exterior covariant derivative**:
`∫ ⟪d_∇* η, α⟫ dV = ∫ ⟨η, d_∇ α⟩ dV` for a metric connection `∇`, a two-form `η` and a one-form `α`
with values in `V`, one of which has compact support. So the operator `d_∇*` defined by contraction
with the Levi-Civita connection is the formal adjoint of `d_∇`. -/
theorem IsMetricCompatible.integral_hilbertSchmidtInner_smoothExteriorCodifferential
    (hcov : cov.IsMetricCompatible)
    (η : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯)
    (h : IsCompact η.tsupport ∨ IsCompact α.tsupport) :
    ∫ x, (cov.smoothExteriorCodifferential (leviCivitaConnection I M) η x).hilbertSchmidtInner
        (α x) ∂riemannianVolume I M =
      ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (η x) (cov.smoothExteriorCovDeriv α x)
        ∂riemannianVolume I M := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hsupp : (SmoothBundleForm.toBilinearSection
      (SmoothBundleForm.ofContMDiffSection η)).tsupport ⊆ η.tsupport := by
    simp only [ContMDiffSection.tsupport_def]
    refine closure_mono fun x hx h0 ↦ hx ?_
    ext u v
    simp [h0]
  have key := integral_inner_formalAdjoint_of_metric
    (cov := (leviCivitaConnection I M).hom cov) (hilbertSchmidtRiemannianMetric I M ∞ F V)
    (fun x X A B _ hA hB ↦ by
      simpa only [hilbertSchmidtRiemannianMetric_inner] using
        (isMetricCompatible_leviCivitaConnection I).mvfderiv_hilbertSchmidtInner hcov hA hB (X x))
    (SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection η)) α
    (h.imp_left fun hη ↦ hη.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) hsupp)
  simpa only [hilbertSchmidtRiemannianMetric_inner, smoothExteriorCodifferential_apply,
    sum_hilbertSchmidtInner_hom_eq cov (torsion_leviCivitaConnection_eq_zero I)] using key

/-- **The energy of the one-form Laplacian**: for a metric connection,
`∫ ⟪(d_∇* d_∇ + ∇ ∇*) α, β⟫ dV = ∫ ⟨d_∇ α, d_∇ β⟩ dV + ∫ ⟪∇* α, ∇* β⟫ dV` if `β` has compact
support. -/
theorem IsMetricCompatible.integral_hilbertSchmidtInner_smoothOneFormLaplacian
    (hcov : cov.IsMetricCompatible)
    (α β : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯)
    (hβ : IsCompact β.tsupport) :
    ∫ x, (cov.smoothOneFormLaplacian (leviCivitaConnection I M) α x).hilbertSchmidtInner (β x)
        ∂riemannianVolume I M =
      ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (cov.smoothExteriorCovDeriv α x)
          (cov.smoothExteriorCovDeriv β x) ∂riemannianVolume I M +
        ∫ x, ⟪cov.smoothFormalAdjoint (leviCivitaConnection I M) α x,
          cov.smoothFormalAdjoint (leviCivitaConnection I M) β x⟫ ∂riemannianVolume I M := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hint (γ : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
      Integrable (fun x ↦ (γ x).hilbertSchmidtInner (β x)) (riemannianVolume I M) :=
    (γ.contMDiff.hilbertSchmidtInner_bundle β.contMDiff).continuous.integrable_of_hasCompactSupport
      (.intro' hβ β.isClosed_tsupport fun x hx ↦ by simp [β.eq_zero_of_notMem_tsupport hx])
  have hN : ∫ x, ⟪cov.smoothFormalAdjoint (leviCivitaConnection I M) β x,
        cov.smoothFormalAdjoint (leviCivitaConnection I M) α x⟫ ∂riemannianVolume I M =
      ∫ x, (β x).hilbertSchmidtInner (cov.smoothCovariantDerivative
        (cov.smoothFormalAdjoint (leviCivitaConnection I M) α) x) ∂riemannianVolume I M := by
    simpa only [coe_smoothCovariantDerivative, coe_smoothFormalAdjoint] using
      hcov.integral_inner_formalAdjoint_of_isCompact_left β.contMDiff
        (cov.smoothFormalAdjoint (leviCivitaConnection I M) α).contMDiff
        (by simpa only [ContMDiffSection.tsupport_def] using hβ)
  rw [← hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential _ _ (.inr hβ)]
  simp_rw [real_inner_comm (cov.smoothFormalAdjoint (leviCivitaConnection I M) β _)] at hN ⊢
  rw [hN]
  simp_rw [(β _).hilbertSchmidtInner_comm]
  rw [← integral_add (hint _) (hint _)]
  simp only [smoothOneFormLaplacian_def, LinearMap.add_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_add, Pi.add_apply, ContinuousLinearMap.hilbertSchmidtInner_add_left]

end FormalAdjoint

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]

/-- **The obstruction to solving `d_∇ α + ζ = 0`.** Suppose that `d_∇* (d_∇ α + ζ) = 0` on a compact
manifold. Then `d_∇ α + ζ` vanishes if and only if `ζ` is `L²`-orthogonal to every two-form `η` with
`d_∇* η = 0`. -/
theorem IsMetricCompatible.smoothExteriorCovDeriv_add_eq_zero_iff
    (hcov : cov.IsMetricCompatible)
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯}
    {ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    (h : cov.smoothExteriorCodifferential (leviCivitaConnection I M)
      (cov.smoothExteriorCovDeriv α + ζ) = 0) :
    cov.smoothExteriorCovDeriv α + ζ = 0 ↔
      ∀ η, cov.smoothExteriorCodifferential (leviCivitaConnection I M) η = 0 →
        ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (η x) (ζ x) ∂riemannianVolume I M = 0 := by
  -- For `d_∇* η = 0`, the pairing with `ζ` is the pairing with `d_∇ α + ζ`.
  have key (η) (hη : cov.smoothExteriorCodifferential (leviCivitaConnection I M) η = 0) :
      ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (η x)
          ((cov.smoothExteriorCovDeriv α + ζ) x) ∂riemannianVolume I M =
        ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (η x) (ζ x) ∂riemannianVolume I M := by
    have hd := hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential η α
      (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)
    simp only [hη, ContMDiffSection.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.hilbertSchmidtInner_zero_left, integral_zero] at hd
    have hint (ψ) :=
      (ContMDiffSection.continuous_valuedFormInner_two η ψ).integrable_of_hasCompactSupport
        (μ := riemannianVolume I M) (.of_compactSpace _)
    simp only [ContMDiffSection.coe_add, Pi.add_apply, map_add]
    rw [integral_add (hint _) (hint _), ← hd, zero_add]
  refine ⟨fun h0 η hη ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← key η hη, h0]
    simp
  · exact ContMDiffSection.eq_zero_of_integral_valuedFormInner_self_eq_zero
      (ContMDiffSection.isClosed_tsupport _).isCompact ((key _ h).trans (h0 _ h))

end Compact

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [CompactSpace M] [I.Boundaryless]

namespace IsMetricCompatible

/-- **The range of `d_∇*` meets the kernel of `d_∇` trivially**, on a compact manifold and for a
metric connection. -/
theorem disjoint_range_smoothExteriorCodifferential_ker_smoothExteriorCovDeriv
    (hcov : cov.IsMetricCompatible) :
    Disjoint (LinearMap.range (cov.smoothExteriorCodifferential (leviCivitaConnection I M)))
      (LinearMap.ker cov.smoothExteriorCovDeriv) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨η, rfl⟩ hη
  refine ContMDiffSection.eq_zero_of_integral_hilbertSchmidtInner_self_eq_zero
    (μ := riemannianVolume I M) (ContMDiffSection.isClosed_tsupport _).isCompact ?_
  rw [hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential _ _
    (.inl (ContMDiffSection.isClosed_tsupport _).isCompact), LinearMap.mem_ker.1 hη]
  simp

/-- **The range of `d_∇` meets the kernel of `d_∇*` trivially** in the two-forms, on a compact
manifold and for a metric connection. -/
theorem disjoint_range_smoothExteriorCovDeriv_ker_smoothExteriorCodifferential
    (hcov : cov.IsMetricCompatible) :
    Disjoint (LinearMap.range cov.smoothExteriorCovDeriv)
      (LinearMap.ker (cov.smoothExteriorCodifferential (leviCivitaConnection I M))) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨α, rfl⟩ hα
  refine ContMDiffSection.eq_zero_of_integral_valuedFormInner_self_eq_zero
    (μ := riemannianVolume I M) (ContMDiffSection.isClosed_tsupport _).isCompact ?_
  rw [← hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential _ _
    (.inl (ContMDiffSection.isClosed_tsupport _).isCompact), LinearMap.mem_ker.1 hα]
  simp

/-- **Harmonic one-forms.** On a compact manifold, for a metric connection, the kernel of
`d_∇* d_∇ + ∇ ∇*` consists of the one-forms `α` with `∇* α = 0` and `d_∇ α = 0`. -/
theorem ker_smoothOneFormLaplacian (hcov : cov.IsMetricCompatible) :
    LinearMap.ker (cov.smoothOneFormLaplacian (leviCivitaConnection I M)) =
      cov.harmonicOneForms (leviCivitaConnection I M) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  refine le_antisymm (fun α hα ↦ ?_) fun α hα ↦ ?_
  · have h := hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian α α
      (ContMDiffSection.isClosed_tsupport _).isCompact
    rw [LinearMap.mem_ker.1 hα] at h
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.hilbertSchmidtInner_zero_left, integral_zero] at h
    have h' := (add_eq_zero_iff_of_nonneg_left
      (integral_nonneg fun x ↦ valuedFormInner_self_nonneg _)
      (integral_nonneg fun x ↦ real_inner_self_nonneg)).1 h.symm
    exact mem_harmonicOneForms.2 ⟨ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero
      (ContMDiffSection.isClosed_tsupport _).isCompact h'.2,
      ContMDiffSection.eq_zero_of_integral_valuedFormInner_self_eq_zero
        (ContMDiffSection.isClosed_tsupport _).isCompact h'.1⟩
  · simp [smoothOneFormLaplacian_def, (mem_harmonicOneForms.1 hα).1, (mem_harmonicOneForms.1 hα).2]

/-- **For a flat metric connection `∇* ∘ d_∇* = 0`**, on a compact manifold. -/
theorem smoothFormalAdjoint_comp_smoothExteriorCodifferential_eq_zero
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0) :
    cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
      cov.smoothExteriorCodifferential (leviCivitaConnection I M) = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  refine LinearMap.ext fun η ↦ ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero
    (μ := riemannianVolume I M) (ContMDiffSection.isClosed_tsupport _).isCompact ?_
  set σ := cov.smoothFormalAdjoint (leviCivitaConnection I M)
    (cov.smoothExteriorCodifferential (leviCivitaConnection I M) η) with hσ
  have h := hcov.integral_inner_formalAdjoint
    (cov.smoothExteriorCodifferential (leviCivitaConnection I M) η).contMDiff σ.contMDiff
    isClosed_closure.isCompact
  rw [← coe_smoothCovariantDerivative cov σ,
    hcov.integral_hilbertSchmidtInner_smoothExteriorCodifferential _ _
      (.inl (ContMDiffSection.isClosed_tsupport _).isCompact),
    ← LinearMap.comp_apply cov.smoothExteriorCovDeriv,
    cov.smoothExteriorCovDeriv_comp_smoothCovariantDerivative_eq_zero hflat] at h
  simpa [hσ] using h

/-- **The exact part of a solution of `∇* (d_∇* ζ + ∇ σ) = 0` vanishes**, on a compact manifold
and for a flat metric connection: then `∇ σ = 0`. Indeed `∇* ∘ d_∇* = 0`, and the range of `∇` meets
the kernel of `∇*` trivially. -/
theorem smoothCovariantDerivative_eq_zero_of_smoothFormalAdjoint_add_eq_zero
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    {ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    {σ : Cₛ^∞⟮I; F, V⟯}
    (h : cov.smoothFormalAdjoint (leviCivitaConnection I M)
      (cov.smoothExteriorCodifferential (leviCivitaConnection I M) ζ +
        cov.smoothCovariantDerivative σ) = 0) :
    cov.smoothCovariantDerivative σ = 0 := by
  rw [map_add, ← LinearMap.comp_apply (cov.smoothFormalAdjoint (leviCivitaConnection I M)),
    hcov.smoothFormalAdjoint_comp_smoothExteriorCodifferential_eq_zero hflat,
    LinearMap.zero_apply, zero_add] at h
  exact Submodule.disjoint_def.1
    hcov.disjoint_range_smoothCovariantDerivative_ker_smoothFormalAdjoint _ ⟨_, rfl⟩ h

/-- **Kuranishi's equations.** On a compact manifold, for a flat metric connection and a two-form
`ζ`, the elliptic equation `(d_∇* d_∇ + ∇ ∇*) α + d_∇* ζ = 0` is equivalent to the two equations
`∇* α = 0` and `d_∇* (d_∇ α + ζ) = 0`. -/
theorem smoothOneFormLaplacian_add_smoothExteriorCodifferential_eq_zero_iff
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯)
    (ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) :
    cov.smoothOneFormLaplacian (leviCivitaConnection I M) α +
        cov.smoothExteriorCodifferential (leviCivitaConnection I M) ζ = 0 ↔
      cov.smoothFormalAdjoint (leviCivitaConnection I M) α = 0 ∧
        cov.smoothExteriorCodifferential (leviCivitaConnection I M)
          (cov.smoothExteriorCovDeriv α + ζ) = 0 := by
  have hΔ : cov.smoothOneFormLaplacian (leviCivitaConnection I M) α +
        cov.smoothExteriorCodifferential (leviCivitaConnection I M) ζ =
      cov.smoothExteriorCodifferential (leviCivitaConnection I M)
          (cov.smoothExteriorCovDeriv α + ζ) +
        cov.smoothCovariantDerivative (cov.smoothFormalAdjoint (leviCivitaConnection I M) α) := by
    rw [smoothOneFormLaplacian_def, map_add]
    exact add_right_comm _ _ _
  rw [hΔ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2, map_zero, add_zero]⟩
  -- Applying `∇*` gives `∇ ∇* α = 0`, hence `∇* α = 0`.
  have h1 := hcov.smoothCovariantDerivative_eq_zero_of_smoothFormalAdjoint_add_eq_zero hflat
    ((congrArg (cov.smoothFormalAdjoint (leviCivitaConnection I M)) h).trans (map_zero _))
  refine ⟨Submodule.disjoint_def.1
    hcov.disjoint_range_smoothFormalAdjoint_ker_smoothCovariantDerivative _ ⟨_, rfl⟩ h1, ?_⟩
  rwa [h1, add_zero] at h

end IsMetricCompatible

end Kernel

end CovariantDerivative
