/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.SobolevCoefficient
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.SobolevCoefficient.Elliptic

/-!
# Connections whose coefficient is of Sobolev class

Let `∇` be a smooth metric connection on a Riemannian vector bundle `V` over a compact Riemannian
manifold `M` of dimension `n`, `Q : U × V → T*M ⊗ V` a smooth fibrewise bilinear map and
`a ∈ H^s(U)` with `n < 2 s`. This file studies the operator

`∇_a u = ∇ u + Q(a, u)`

and its formal adjoint `∇_a* β = ∇* β + Qᵗ(a, β)`. For `U = T*M ⊗ End V` and `Q(a, u) = a(·) u`
these are the connections of class `H^s` on `V`. For `U = T*M ⊗ ad P` and the infinitesimal action
of `ad P` they are the connections induced on an associated bundle by a principal connection of
class `H^s`.

The operators are bounded, depend continuously on `a`, and `∇_a* ∇_a : H^(s + 1)(V) → H^(s - 1)(V)`
is Fredholm of index zero. The `V`-valued one-forms of class `H^s` split as

`H^s(T*M ⊗ V) = ∇_a H^(s + 1)(V) ⊕ ker ∇_a*`.

## Main definitions

* `CovariantDerivative.sobolevCovariantDerivativeAddCLM`: the operator `∇ + Q(a, ·)`.
* `CovariantDerivative.sobolevFormalAdjointAddCLM`: the operator `∇* + Qᵗ(a, ·)`.

## Main results

* `CovariantDerivative.continuous_sobolevCovariantDerivativeAddCLM`,
  `CovariantDerivative.continuous_sobolevFormalAdjointAddCLM`: continuity in `a`.
* `CovariantDerivative.isFredholm_sobolevFormalAdjointAddCLM_comp`,
  `CovariantDerivative.IsMetricCompatible.index_sobolevFormalAdjointAddCLM_comp`: the connection
  Laplacian is Fredholm, of index zero for a metric connection.
* `CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM`:
  the splitting.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the splitting
  `Ω¹(Σ, ad P) = im d_A ⊕ ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped Manifold ContDiff

namespace CovariantDerivative

/-- The operator norm on bilinear maps `F × ℝⁿ → F`, the instance that is found by unification.
Instance search does not reach it inside the space of trilinear maps below. -/
local instance instNormedAddCommGroupCLMCoordinateSpaceCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] CoordinateSpace n →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `CovariantDerivative.instNormedAddCommGroupCLMCoordinateSpaceCLM` for
scalar multiplication. -/
local instance instNormedSpaceCLMCoordinateSpaceCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] CoordinateSpace n →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V)
  [ContMDiffCovariantDerivative cov ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition η 𝓘(ℝ, CoordinateSpace n) (K →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K →L[ℝ] F →L[ℝ] CoordinateSpace n →L[ℝ] F,
    fun x : M ↦ U x →L[ℝ] V x →L[ℝ] TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x⟯)
  {r s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **A connection with a coefficient of class `H^s`.** For a smooth connection `∇` on `V`, a smooth
fibrewise bilinear map `Q : U × V → T*M ⊗ V` and `a ∈ H^s(U)` with `dim M < 2 s`, the operator
`∇_a u = ∇ u + Q(a, u)`, bounded `H^r(V) → H^t(T*M ⊗ V)` for `t + 1 ≤ r` and `t ≤ s ≤ r`. -/
def sobolevCovariantDerivativeAddCLM (h : t + 1 ≤ r) (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s) : A.sobolevSpace r →L[ℝ] B.sobolevSpace t :=
  A.sobolevDifferentialOperatorAddCLM B C Q
    cov.smoothCovariantDerivative_mem_differentialOperators_one (by simpa using h) hs hsr hts a

/-- Expansion of `∇_a` into the connection `∇` on Sobolev spaces and the zeroth-order term. -/
theorem sobolevCovariantDerivativeAddCLM_apply (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s)
    (u : A.sobolevSpace r) :
    cov.sobolevCovariantDerivativeAddCLM A B C Q h hs hsr hts a u =
      cov.sobolevCovariantDerivativeCLM A B h u +
        B.inclusion hts (C.sobolevBilinOfFinrankLtTwoMulL A B Q hs a (A.inclusion hsr u)) := by
  rw [sobolevCovariantDerivativeCLM_def]
  exact A.sobolevDifferentialOperatorAddCLM_apply B C Q _ _ hs hsr hts a u

/-- On smooth sections, for a smooth coefficient, `∇_a σ = ∇ σ + Q(a, σ)`. -/
@[simp]
theorem sobolevCovariantDerivativeAddCLM_ofContMDiffSection (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s)
    (a : Cₛ^∞⟮I₀; K, U⟯) (σ : Cₛ^∞⟮I₀; F, V⟯) :
    cov.sobolevCovariantDerivativeAddCLM A B C Q h hs hsr hts (C.ofContMDiffSection s a)
      (A.ofContMDiffSection r σ) =
        B.ofContMDiffSection t (cov.smoothCovariantDerivative σ + (Q.clmApply a).clmApply σ) :=
  A.sobolevDifferentialOperatorAddCLM_ofContMDiffSection B C Q _ _ hs hsr hts a σ

/-- **Continuous dependence of `∇_a` on the coefficient** `a ∈ H^s(U)`, for the operator norm. -/
@[fun_prop]
theorem continuous_sobolevCovariantDerivativeAddCLM (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) :
    Continuous (cov.sobolevCovariantDerivativeAddCLM A B C Q h hs hsr hts) :=
  A.continuous_sobolevDifferentialOperatorAddCLM B C Q _ _ hs hsr hts

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevCoefficient :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

local instance instIsContinuousRiemannianBundleTangentSpaceCovariantDerivativeSobolevCoefficient :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The formal adjoint of a connection with a coefficient of class `H^s`.** The operator
`∇_a* β = ∇* β + Qᵗ(a, β)`, for the metric transpose `Qᵗ` of `Q` with respect to the fibre inner
product of `V` and the Hilbert–Schmidt inner product of `T*M ⊗ V`, and `∇*` built with the
Levi-Civita connection. -/
def sobolevFormalAdjointAddCLM (h : t + 1 ≤ r) (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s) : B.sobolevSpace r →L[ℝ] A.sobolevSpace t :=
  B.sobolevDifferentialOperatorAddCLM A C
    ((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V).transposeSection
      (hilbertSchmidtRiemannianMetric I₀ M ∞ F V) Q)
    (cov.smoothFormalAdjoint_mem_differentialOperators_one (leviCivitaConnection I₀ M))
    (by simpa using h) hs hsr hts a

/-- Expansion of `∇_a*` into the formal adjoint `∇*` on Sobolev spaces and the zeroth-order term. -/
theorem sobolevFormalAdjointAddCLM_apply (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) (a : C.sobolevSpace s)
    (β : B.sobolevSpace r) :
    cov.sobolevFormalAdjointAddCLM A B C Q h hs hsr hts a β =
      cov.sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M) h β +
        A.inclusion hts (C.sobolevBilinOfFinrankLtTwoMulL B A
          ((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V).transposeSection
            (hilbertSchmidtRiemannianMetric I₀ M ∞ F V) Q) hs a (B.inclusion hsr β)) := by
  rw [sobolevFormalAdjointCLM_def]
  exact B.sobolevDifferentialOperatorAddCLM_apply A C _ _ _ hs hsr hts a β

/-- On smooth one-forms, for a smooth coefficient, `∇_a* β = ∇* β + Qᵗ(a, β)`. -/
@[simp]
theorem sobolevFormalAdjointAddCLM_ofContMDiffSection (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s)
    (a : Cₛ^∞⟮I₀; K, U⟯)
    (β : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯) :
    cov.sobolevFormalAdjointAddCLM A B C Q h hs hsr hts (C.ofContMDiffSection s a)
      (B.ofContMDiffSection r β) =
        A.ofContMDiffSection t (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) β +
          (((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V).transposeSection
            (hilbertSchmidtRiemannianMetric I₀ M ∞ F V) Q).clmApply a).clmApply β) :=
  B.sobolevDifferentialOperatorAddCLM_ofContMDiffSection A C _ _ _ hs hsr hts a β

/-- **Continuous dependence of `∇_a*` on the coefficient** `a ∈ H^s(U)`, for the operator norm. -/
@[fun_prop]
theorem continuous_sobolevFormalAdjointAddCLM (h : t + 1 ≤ r)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hsr : s ≤ r) (hts : t ≤ s) :
    Continuous (cov.sobolevFormalAdjointAddCLM A B C Q h hs hsr hts) :=
  B.continuous_sobolevDifferentialOperatorAddCLM A C _ _ _ hs hsr hts

omit [CompactSpace M] [IsContMDiffRiemannianBundle I₀ ∞ F V] in
/-- `∇* ∘ ∇` is an elliptic differential operator of order `1 + 1`. -/
private theorem exists_isSectionElliptic_comp :
    ∃ hL : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) ∘ₗ cov.smoothCovariantDerivative ∈
        differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ (1 + 1),
      IsSectionElliptic ⟨_, hL⟩ := by
  simp only [← smoothRoughLaplacian_eq_smoothFormalAdjoint_comp]
  exact ⟨cov.smoothRoughLaplacian_mem_differentialOperators_two _,
    (cov.isSectionLaplaceType_smoothRoughLaplacian _).isSectionElliptic⟩

/-- **The connection Laplacian with coefficients of class `H^s` is Fredholm**, as an operator
`∇_a* ∇_a : H^(s + 1)(V) → H^(s - 1)(V)`, for `dim M < 2 s`. The connection `∇` need not be
metric. -/
theorem isFredholm_sobolevFormalAdjointAddCLM_comp
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : C.sobolevSpace s) :
    (cov.sobolevFormalAdjointAddCLM A B C Q (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a ∘L
      cov.sobolevCovariantDerivativeAddCLM A B C Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a).IsFredholm := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe⟩ := cov.exists_isSectionElliptic_comp
  exact hLe.isFredholm_comp_sobolevDifferentialOperatorAddCLM A B C Q _ _ _ hs (by simp) (by simp)
    (lt_add_one s) (sub_one_lt s) a

variable {cov}

namespace IsMetricCompatible

/-- Integration by parts for `∇` and `∇*` on smooth sections over a compact manifold, for the
Hilbert–Schmidt metric. -/
private theorem integral_hilbertSchmidt_inner_smoothCovariantDerivative [MeasurableSpace M]
    [BorelSpace M] (hcov : cov.IsMetricCompatible) (σ : Cₛ^∞⟮I₀; F, V⟯)
    (τ : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯) :
    ∫ x, (hilbertSchmidtRiemannianMetric I₀ M ∞ F V).inner x (τ x)
        (cov.smoothCovariantDerivative σ x) ∂riemannianVolume I₀ M =
      ∫ x, inner ℝ (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) τ x) (σ x)
        ∂riemannianVolume I₀ M := by
  simpa using (hcov.integral_inner_formalAdjoint τ.contMDiff σ.contMDiff
    isClosed_closure.isCompact).symm

variable (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : C.sobolevSpace s)

/-- **The connection Laplacian with coefficients of class `H^s` has index zero**, as an operator
`∇_a* ∇_a : H^(s + 1)(V) → H^(s - 1)(V)`, for a smooth metric connection `∇` and `dim M < 2 s`. -/
theorem index_sobolevFormalAdjointAddCLM_comp (hcov : cov.IsMetricCompatible) :
    (cov.sobolevFormalAdjointAddCLM A B C Q (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a ∘L
      cov.sobolevCovariantDerivativeAddCLM A B C Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a).index = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe⟩ := cov.exists_isSectionElliptic_comp
  exact hLe.index_comp_sobolevDifferentialOperatorAddCLM A B C Q _ _ _
    hcov.integral_hilbertSchmidt_inner_smoothCovariantDerivative hs (by simp) (by simp)
    (lt_add_one s) (sub_one_lt s) a

/-- **The splitting `H^s(T*M ⊗ V) = ∇_a H^(s + 1)(V) ⊕ ker ∇_a*` for a coefficient of class `H^s`.**
Let `∇` be a smooth metric connection on `V` over a compact Riemannian manifold,
`Q : U × V → T*M ⊗ V` a smooth fibrewise bilinear map and `a ∈ H^s(U)` with `dim M < 2 s`. For
`∇_a = ∇ + Q(a, ·)`, the `V`-valued one-forms of class `H^s` are the topological direct sum of the
range of `∇_a` on `H^(s + 1)(V)` and the kernel of `∇_a* : H^s(T*M ⊗ V) → H^(s - 1)(V)`. -/
theorem isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM (hcov : cov.IsMetricCompatible) :
    (cov.sobolevCovariantDerivativeAddCLM A B C Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a).range.IsTopCompl
      (cov.sobolevFormalAdjointAddCLM A B C Q (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le
        a).ker := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hL, hLe⟩ := cov.exists_isSectionElliptic_comp
  exact hLe.isTopCompl_range_ker_sobolevDifferentialOperatorAddCLM A B C Q _ _
    hcov.integral_hilbertSchmidt_inner_smoothCovariantDerivative hs (by simp) (by simp)
    (lt_add_one s) (sub_one_lt s) a

end IsMetricCompatible

end CovariantDerivative
