/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Connections on Sobolev spaces and the linear Coulomb slice

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, `V` a smooth real vector bundle over `M`
with a smooth fibre metric, and `∇` a smooth metric connection on `V`. The connection and its formal
adjoint `∇* α = -tr_g ∇ α`, built with the Levi-Civita connection, are operators of order one
between the smooth sections of `V` and the smooth `V`-valued one-forms, the sections of
`Hom(TM, V)`. They act on distributional sections, and give bounded operators between the Sobolev
spaces

`∇ : H^s(V) → H^t(T*M ⊗ V)` and `∇* : H^s(T*M ⊗ V) → H^t(V)`

for all real orders with `t + 1 ≤ s` (`CovariantDerivative.sobolevCovariantDerivativeCLM`,
`CovariantDerivative.sobolevFormalAdjointCLM`). This file proves that for every real `s`

`H^s(T*M ⊗ V) = ∇ H^(s + 1)(V) ⊕ ker ∇*`

as a topological direct sum
(`CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`), and
that the same splitting holds on smooth one-forms. The connection is not elliptic when `n ≥ 2`, but
the connection Laplacian `∇*∇` is, so this is an instance of the splitting for operators `D` with
`D' ∘ D` elliptic (`TauCeti.IsSectionElliptic.isTopCompl_range_ker_of_disjoint`). In addition
`∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm of index zero, and the solutions of `∇ u = 0` in any
Sobolev space are the smooth parallel sections.

**Principal connections.** Let `P → M` be a principal `G`-bundle with connection form `Θ`, and `F` a
representation of `G` by linear isometries of an inner product space. The induced connection `d_Θ`
on `P ×_G F` is a metric connection, so the splitting applies to it
(`TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`). For the adjoint
representation, on the Lie algebra of `G` with an `Ad`-invariant inner product, this is the
decomposition

`H^s(T*M ⊗ ad P) = d_Θ H^(s + 1)(ad P) ⊕ ker d_Θ*`

of the tangent space at `Θ` to the space of `H^s` connections. The range of `d_Θ` is the space of
infinitesimal gauge transformations of `Θ`, its kernel on `H^(s + 1)(ad P)` the space of
infinitesimal gauge transformations fixing `Θ`, and `Θ + ker d_Θ*` is the affine Coulomb slice.

## Main definitions

* `CovariantDerivative.sobolevCovariantDerivativeCLM`,
  `CovariantDerivative.sobolevFormalAdjointCLM`: a smooth connection and its formal adjoint as
  bounded operators between Sobolev spaces.

## Main results

* `CovariantDerivative.IsMetricCompatible.isCompl_range_ker_smoothCovariantDerivative`:
  `Γ(T*M ⊗ V) = ∇ Γ(V) ⊕ ker ∇*`.
* `CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`:
  `H^s(T*M ⊗ V) = ∇ H^(s + 1)(V) ⊕ ker ∇*`.
* `CovariantDerivative.IsMetricCompatible.isFredholm_sobolevFormalAdjointCLM_comp`,
  `CovariantDerivative.IsMetricCompatible.index_sobolevFormalAdjointCLM_comp`:
  `∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm of index zero.
* `CovariantDerivative.ker_sobolevCovariantDerivativeCLM`: parallel Sobolev sections are smooth.
* `TauCeti.AssociatedBundle.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`: the splitting for
  the connection induced by a principal connection on an associated bundle.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the slice `A + ker d_A*` and the splitting
  `Ω¹(Σ, ad P) = im d_A ⊕ ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {s t : ℝ}

/-- **A connection on Sobolev spaces.** A smooth connection `∇` on `V` as a bounded operator
`H^s(V) → H^t(T*M ⊗ V)`, for real orders with `t + 1 ≤ s`. It agrees with `∇` on smooth sections
(`CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection`). -/
def sobolevCovariantDerivativeCLM (h : t + 1 ≤ s) : A.sobolevSpace s →L[ℝ] B.sobolevSpace t :=
  A.sobolevDifferentialOperatorCLM B cov.smoothCovariantDerivative_mem_differentialOperators_one
    (by simpa using h)

/-- Unfolding `CovariantDerivative.sobolevCovariantDerivativeCLM` to the action of a differential
operator on Sobolev spaces. -/
theorem sobolevCovariantDerivativeCLM_def (h : t + 1 ≤ s) :
    cov.sobolevCovariantDerivativeCLM A B h = A.sobolevDifferentialOperatorCLM B
      cov.smoothCovariantDerivative_mem_differentialOperators_one (by simpa using h) :=
  (rfl)

/-- On smooth sections, the operator on Sobolev spaces is the connection. -/
@[simp]
theorem sobolevCovariantDerivativeCLM_ofContMDiffSection (h : t + 1 ≤ s)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    cov.sobolevCovariantDerivativeCLM A B h (A.ofContMDiffSection s σ) =
      B.ofContMDiffSection t (cov.smoothCovariantDerivative σ) :=
  A.sobolevDifferentialOperatorCLM_ofContMDiffSection B _ _ σ

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  (covT : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- **The formal adjoint of a connection on Sobolev spaces.** The formal adjoint
`∇* α = -tr_g ∇ α` of a smooth connection `∇` on `V`, built with a smooth connection on the tangent
bundle, as a bounded operator `H^s(T*M ⊗ V) → H^t(V)`, for real orders with `t + 1 ≤ s`. It agrees
with `CovariantDerivative.smoothFormalAdjoint` on smooth `V`-valued one-forms
(`CovariantDerivative.sobolevFormalAdjointCLM_ofContMDiffSection`). -/
def sobolevFormalAdjointCLM (h : t + 1 ≤ s) : B.sobolevSpace s →L[ℝ] A.sobolevSpace t :=
  B.sobolevDifferentialOperatorCLM A
    (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) (by simpa using h)

/-- Unfolding `CovariantDerivative.sobolevFormalAdjointCLM` to the action of a differential operator
on Sobolev spaces. -/
theorem sobolevFormalAdjointCLM_def (h : t + 1 ≤ s) :
    cov.sobolevFormalAdjointCLM A B covT h = B.sobolevDifferentialOperatorCLM A
      (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) (by simpa using h) :=
  (rfl)

/-- On smooth one-forms, the operator on Sobolev spaces is the formal adjoint `∇*`. -/
@[simp]
theorem sobolevFormalAdjointCLM_ofContMDiffSection (h : t + 1 ≤ s)
    (α : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯) :
    cov.sobolevFormalAdjointCLM A B covT h (B.ofContMDiffSection s α) =
      A.ofContMDiffSection t (cov.smoothFormalAdjoint covT α) :=
  B.sobolevDifferentialOperatorCLM_ofContMDiffSection A _ _ α

end Operators

section Splitting

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V}
  [ContMDiffCovariantDerivative cov ∞]

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCovariantDerivative :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevCovariantDerivative :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

namespace IsMetricCompatible

/-- The range of a metric connection `∇` on smooth sections meets the kernel of `∇*` trivially, and
the range of `∇*` meets the kernel of `∇` trivially. -/
private theorem disjoint_range_ker (hcov : cov.IsMetricCompatible) :
    Disjoint (LinearMap.range cov.smoothCovariantDerivative)
        (LinearMap.ker (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M))) ∧
      Disjoint (LinearMap.range (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)))
        (LinearMap.ker cov.smoothCovariantDerivative) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have hμ : HasSmoothPositiveDensity (CoordinateSpace n) (riemannianVolume I₀ M) :=
    hasSmoothPositiveDensity_riemannianVolume
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- The one-forms are read on the copy of `Hom(TM, V)` carrying the Hilbert–Schmidt metric.
  have hadj := hcov.isFormalAdjoint_smoothCovariantDerivative
  constructor
  · refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨σ, rfl⟩ hσ
    simpa using Submodule.disjoint_def.1 hadj.disjoint_range_ker _ ⟨σ, rfl⟩
      (by simpa using hσ)
  · refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨α, rfl⟩ hα
    refine Submodule.disjoint_def.1 hadj.symm.disjoint_range_ker _
      ⟨WithFiberMetric.contMDiffSectionEquiv _ α, ?_⟩ ?_
    · simp
    · simpa using hα

/-- For a metric connection `∇` and the Levi-Civita connection, `∇* ∘ ∇` is elliptic, and formally
self-adjoint for the Riemannian volume. -/
private theorem isSectionElliptic_and_isFormalAdjoint_comp [MeasurableSpace M] [BorelSpace M]
    (hcov : cov.IsMetricCompatible) :
    ∃ hL : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) ∘ₗ cov.smoothCovariantDerivative ∈
        differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ 2,
      IsSectionElliptic ⟨_, hL⟩ ∧
        (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) ∘ₗ
          cov.smoothCovariantDerivative).IsFormalAdjoint
          (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) ∘ₗ cov.smoothCovariantDerivative)
          (riemannianVolume I₀ M) := by
  simp only [← smoothRoughLaplacian_eq_smoothFormalAdjoint_comp]
  exact ⟨cov.smoothRoughLaplacian_mem_differentialOperators_two _,
    (cov.isSectionLaplaceType_smoothRoughLaplacian _).isSectionElliptic,
    hcov.isFormalAdjoint_smoothRoughLaplacian⟩

/-- **The splitting `Γ(T*M ⊗ V) = ∇ Γ(V) ⊕ ker ∇*`.** For a metric connection `∇` on a Riemannian
vector bundle over a compact Riemannian manifold, every smooth `V`-valued one-form is uniquely the
sum of `∇ σ`, for a smooth section `σ` of `V`, and a smooth one-form `β` with `∇* β = 0`. -/
theorem isCompl_range_ker_smoothCovariantDerivative (hcov : cov.IsMetricCompatible) :
    IsCompl (LinearMap.range cov.smoothCovariantDerivative)
      (LinearMap.ker (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M))) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe, hLL⟩ := hcov.isSectionElliptic_and_isFormalAdjoint_comp
  exact hLe.isCompl_range_ker_of_disjoint hasSmoothPositiveDensity_riemannianVolume hLL
    hcov.disjoint_range_ker.1 hcov.disjoint_range_ker.2

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)

/-- **The splitting `H^s(T*M ⊗ V) = ∇ H^(s + 1)(V) ⊕ ker ∇*`.** For a metric connection `∇` on a
Riemannian vector bundle over a compact Riemannian manifold and every real order `s`, the
`V`-valued one-forms of class `H^s` are the topological direct sum of the range of `∇` on
`H^(s + 1)(V)` and the kernel of `∇* : H^s(T*M ⊗ V) → H^(s - 1)(V)`. -/
theorem isTopCompl_range_ker_sobolevCovariantDerivativeCLM (hcov : cov.IsMetricCompatible) :
    (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1))).range.IsTopCompl
      (cov.sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M)
        (sub_add_cancel s 1).le).ker := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe, hLL⟩ := hcov.isSectionElliptic_and_isFormalAdjoint_comp
  exact hLe.isTopCompl_range_ker_of_disjoint A B _ _ hasSmoothPositiveDensity_riemannianVolume hLL
    hcov.disjoint_range_ker.1 hcov.disjoint_range_ker.2 _ _ (by push_cast; ring)

/-- **The connection Laplacian is Fredholm on Sobolev spaces.** For a metric connection `∇` over a
compact Riemannian manifold, `∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm for every real `s`. -/
theorem isFredholm_sobolevFormalAdjointCLM_comp (hcov : cov.IsMetricCompatible) :
    ((cov.sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le).comp
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)))).IsFredholm := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe, hLL⟩ := hcov.isSectionElliptic_and_isFormalAdjoint_comp
  have h : s - 1 + (2 : ℕ) = s + 1 := by push_cast; ring
  rw [sobolevFormalAdjointCLM_def, sobolevCovariantDerivativeCLM_def,
    A.sobolevDifferentialOperatorCLM_comp B A _ _ hL _ _ h.le]
  exact hLe.isFredholm_sobolevDifferentialOperatorCLM A A
    hasSmoothPositiveDensity_riemannianVolume hLL h

/-- **The connection Laplacian has index zero on Sobolev spaces**, being formally self-adjoint. -/
theorem index_sobolevFormalAdjointCLM_comp (hcov : cov.IsMetricCompatible) :
    ((cov.sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le).comp
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)))).index = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe, hLL⟩ := hcov.isSectionElliptic_and_isFormalAdjoint_comp
  have h : s - 1 + (2 : ℕ) = s + 1 := by push_cast; ring
  rw [sobolevFormalAdjointCLM_def, sobolevCovariantDerivativeCLM_def,
    A.sobolevDifferentialOperatorCLM_comp B A _ _ hL _ _ h.le,
    hLe.index_sobolevDifferentialOperatorCLM A A hasSmoothPositiveDensity_riemannianVolume hLL h,
    sub_self]

end IsMetricCompatible

end Splitting

/-! ### Parallel sections -/

section Kernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V)
  [ContMDiffCovariantDerivative cov ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s t : ℝ}

/-- **Parallel sections of Sobolev class are smooth.** For a smooth connection `∇` on a vector
bundle `V`, the solutions of `∇ u = 0` in `H^s(V)`, for any real `s`, are the smooth parallel
sections. -/
theorem ker_sobolevCovariantDerivativeCLM (h : t + 1 ≤ s) :
    (cov.sobolevCovariantDerivativeCLM A B h).ker =
      (LinearMap.ker cov.smoothCovariantDerivative).map (A.ofContMDiffSection s) := by
  -- For any Riemannian metric on `M`, the operator `∇*∇` is elliptic.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤)
    (F := CoordinateSpace n) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hLe := (cov.isSectionLaplaceType_smoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M)).isSectionElliptic
  simp only [smoothRoughLaplacian_eq_smoothFormalAdjoint_comp] at hLe
  exact hLe.ker_sobolevDifferentialOperatorCLM_of_comp A B _
    (cov.smoothFormalAdjoint_mem_differentialOperators_one _) (by simpa using h)

end Kernel

end CovariantDerivative

/-! ### Connections induced by principal connections -/

namespace TauCeti.AssociatedBundle

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [IsIsometricSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevAssociated :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **The linear Coulomb slice at a smooth principal connection.** Let `Θ` be a connection form on a
principal `G`-bundle `P` over a compact Riemannian manifold `M`, and `F` a representation of `G` by
isometries. For the covariant derivative `d_Θ` induced on `P ×_G F` and every real order `s`,
`H^s(T*M ⊗ P ×_G F) = d_Θ H^(s + 1)(P ×_G F) ⊕ ker d_Θ*` as a topological direct sum. For the
adjoint representation, `TauCeti.Lie.AdjointModule`, with an `Ad`-invariant inner product, this
splits the `ad P`-valued one-forms of class `H^s` into the infinitesimal gauge transformations of
`Θ` and the direction `ker d_Θ*` of the Coulomb slice `Θ + ker d_Θ*`. The smooth vector bundle
structure is supplied by `TauCeti.AssociatedBundle.contMDiffVectorBundle`. -/
theorem isTopCompl_range_ker_sobolevCovariantDerivativeCLM
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ AssociatedBundle G P F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AssociatedBundle G P F x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
    ((covariantDerivative (F := F) Θ).sobolevCovariantDerivativeCLM A B
        (le_refl (s + 1))).range.IsTopCompl
      ((covariantDerivative (F := F) Θ).sobolevFormalAdjointCLM A B
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M)
        (sub_add_cancel s 1).le).ker := by
  have : ContMDiffSMul IG 𝓘(ℝ, F) 1 G F := ContMDiffSMul.of_le (M := F) (m := ∞) (by simp)
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hΘ ⊤
  exact (isMetricCompatible_covariantDerivative
    hΘ).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s

end TauCeti.AssociatedBundle
