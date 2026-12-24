/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
`D' ∘ D` elliptic
(`TauCeti.IsSectionElliptic.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint`). In
addition `∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm for every smooth connection `∇`, with no
metric on `V`, and of index zero when `∇` is metric. The solutions of `∇ u = 0` in any Sobolev space
are the smooth parallel sections.

The splitting for the connection induced by a principal connection on an associated bundle, the
linear Coulomb slice, is in
`TauCeti/Geometry/Manifold/VectorBundle/Associated/CovariantDerivative/Sobolev.lean`.

## Main definitions

* `CovariantDerivative.sobolevCovariantDerivativeCLM`,
  `CovariantDerivative.sobolevFormalAdjointCLM`: a smooth connection and its formal adjoint as
  bounded operators between Sobolev spaces.

## Main results

* `CovariantDerivative.IsMetricCompatible.isCompl_range_ker_smoothCovariantDerivative`:
  `Γ(T*M ⊗ V) = ∇ Γ(V) ⊕ ker ∇*`.
* `CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeCLM`:
  `H^s(T*M ⊗ V) = ∇ H^(s + 1)(V) ⊕ ker ∇*`.
* `CovariantDerivative.isFredholm_sobolevFormalAdjointCLM_comp`:
  `∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm.
* `CovariantDerivative.IsMetricCompatible.index_sobolevFormalAdjointCLM_comp`: for a metric
  connection, its index is zero.
* `CovariantDerivative.ker_sobolevCovariantDerivativeCLM`: parallel Sobolev sections are smooth.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the splitting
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
  {r s t : ℝ}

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

/-- The connection on Sobolev spaces is the restriction of its action on distributional sections. -/
@[simp]
theorem toDistribution_sobolevCovariantDerivativeCLM (h : t + 1 ≤ s) (u : A.sobolevSpace s) :
    B.toDistribution t (cov.sobolevCovariantDerivativeCLM A B h u) =
      BundleDistribution.differentialOperatorCLM
        cov.smoothCovariantDerivative_mem_differentialOperators_one (A.toDistribution s u) :=
  A.toDistribution_sobolevDifferentialOperatorCLM B _ _ u

/-- Applying the connection after lowering the order of the source. -/
@[simp]
theorem sobolevCovariantDerivativeCLM_inclusion (h : t + 1 ≤ r) (hrs : r ≤ s)
    (u : A.sobolevSpace s) :
    cov.sobolevCovariantDerivativeCLM A B h (A.inclusion hrs u) =
      cov.sobolevCovariantDerivativeCLM A B (h.trans hrs) u :=
  A.sobolevDifferentialOperatorCLM_inclusion B _ _ hrs u

/-- Lowering the order of the target after applying the connection. -/
@[simp]
theorem inclusion_sobolevCovariantDerivativeCLM (h : t + 1 ≤ s) (hrt : r ≤ t)
    (u : A.sobolevSpace s) :
    B.inclusion hrt (cov.sobolevCovariantDerivativeCLM A B h u) =
      cov.sobolevCovariantDerivativeCLM A B ((add_le_add_left hrt 1).trans h) u :=
  A.inclusion_sobolevDifferentialOperatorCLM B _ _ hrt u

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

/-- The formal adjoint on Sobolev spaces is the restriction of its action on distributional
sections. -/
@[simp]
theorem toDistribution_sobolevFormalAdjointCLM (h : t + 1 ≤ s) (α : B.sobolevSpace s) :
    A.toDistribution t (cov.sobolevFormalAdjointCLM A B covT h α) =
      BundleDistribution.differentialOperatorCLM
        (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) (B.toDistribution s α) :=
  B.toDistribution_sobolevDifferentialOperatorCLM A _ _ α

/-- Applying the formal adjoint after lowering the order of the source. -/
@[simp]
theorem sobolevFormalAdjointCLM_inclusion (h : t + 1 ≤ r) (hrs : r ≤ s) (α : B.sobolevSpace s) :
    cov.sobolevFormalAdjointCLM A B covT h (B.inclusion hrs α) =
      cov.sobolevFormalAdjointCLM A B covT (h.trans hrs) α :=
  B.sobolevDifferentialOperatorCLM_inclusion A _ _ hrs α

/-- Lowering the order of the target after applying the formal adjoint. -/
@[simp]
theorem inclusion_sobolevFormalAdjointCLM (h : t + 1 ≤ s) (hrt : r ≤ t) (α : B.sobolevSpace s) :
    A.inclusion hrt (cov.sobolevFormalAdjointCLM A B covT h α) =
      cov.sobolevFormalAdjointCLM A B covT ((add_le_add_left hrt 1).trans h) α :=
  B.inclusion_sobolevDifferentialOperatorCLM A _ _ hrt α

end Operators

/-! ### The connection Laplacian -/

section Laplacian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V)
  [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The composite `∇* ∘ ∇ : H^(s + 1)(V) → H^(s - 1)(V)` is the operator on Sobolev spaces of the
differential operator `∇* ∘ ∇` of order at most two. -/
private theorem sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM
    (hL : cov.smoothFormalAdjoint covT ∘ₗ cov.smoothCovariantDerivative ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ 2)
    (h : s - 1 + (2 : ℕ) = s + 1) :
    (cov.sobolevFormalAdjointCLM A B covT (sub_add_cancel s 1).le).comp
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1))) =
      A.sobolevDifferentialOperatorCLM A hL h.le := by
  rw [sobolevFormalAdjointCLM_def, sobolevCovariantDerivativeCLM_def,
    A.sobolevDifferentialOperatorCLM_comp B A _ _ hL _ _ h.le]

/-- **The connection Laplacian is Fredholm on Sobolev spaces.** For a smooth connection `∇` on a
vector bundle `V` over a compact Riemannian manifold and a smooth connection on its tangent bundle,
`∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)` is Fredholm for every real `s`, since `∇*∇` is elliptic. No
metric on `V` is involved. -/
theorem isFredholm_sobolevFormalAdjointCLM_comp :
    ((cov.sobolevFormalAdjointCLM A B covT (sub_add_cancel s 1).le).comp
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)))).IsFredholm := by
  have hLe := (cov.isSectionLaplaceType_smoothRoughLaplacian covT).isSectionElliptic
  simp only [smoothRoughLaplacian_eq_smoothFormalAdjoint_comp] at hLe
  have h : s - 1 + (2 : ℕ) = s + 1 := by push_cast; ring
  rw [sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM cov covT A B s _ h]
  exact hLe.isFredholm_sobolevDifferentialOperatorCLM A A h

end Laplacian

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
  exact hLe.isTopCompl_range_ker_sobolevDifferentialOperatorCLM_of_disjoint A B _ _
    hasSmoothPositiveDensity_riemannianVolume hLL hcov.disjoint_range_ker.1
    hcov.disjoint_range_ker.2 _ _ (by push_cast; ring)

/-- **The connection Laplacian has index zero on Sobolev spaces.** For a metric connection `∇` over
a compact Riemannian manifold, `∇*∇ : H^(s + 1)(V) → H^(s - 1)(V)`, which is Fredholm
(`CovariantDerivative.isFredholm_sobolevFormalAdjointCLM_comp`), has index zero, being formally
self-adjoint. -/
theorem index_sobolevFormalAdjointCLM_comp (hcov : cov.IsMetricCompatible) :
    ((cov.sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le).comp
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)))).index = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe, hLL⟩ := hcov.isSectionElliptic_and_isFormalAdjoint_comp
  have h : s - 1 + (2 : ℕ) = s + 1 := by push_cast; ring
  rw [sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM cov _ A B s hL h,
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
