/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Quadratic
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Regularity of one-forms in Coulomb gauge

Let `M` be a compact Riemannian manifold of dimension `n` modelled on `ℝⁿ`, `∇` a smooth connection
on a real vector bundle `V` over `M`, and `Q` a smooth fibrewise bilinear map sending two `V`-valued
one-forms to a `V`-valued two-form. This file shows that a `V`-valued one-form `a` of class `H^s`,
`s > n / 2`, satisfying

`d_∇ a + Q (a, a) = f`,  `∇* a = g`

with `f` and `g` smooth, is smooth
(`CovariantDerivative.exists_ofContMDiffSection_eq_of_coulombGauge`). For the adjoint bundle of a
principal bundle and `Q (a, a) = ½ [a ∧ a]`, the first equation prescribes the curvature of the
connection `∇ + a` and the second is the Coulomb gauge condition relative to `∇`.

Neither `d_∇` nor `∇*` is elliptic, but `d_∇* d_∇ + ∇ ∇*` is
(`CovariantDerivative.isSectionLaplaceType_smoothOneFormLaplacian`). Applying `d_∇*` to the first
equation and `∇` to the second gives

`(d_∇* d_∇ + ∇ ∇*) a + d_∇* (Q (a, a)) = d_∇* f + ∇ g`,

an elliptic equation of order two with a quadratic term of order one, to which
`TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin` applies.

The action of `d_∇` on Sobolev spaces of distributional sections is
`CovariantDerivative.sobolevExteriorCovDerivCLM`.

## Main definitions

* `CovariantDerivative.sobolevCurvature`: the curvature `Ω + d_∇ a + ½ [a ∧ a]` of a perturbation
  `a` of class `H^s`, `s > n / 2`, for a smooth fibrewise bracket on `V`.

## Main results

* `CovariantDerivative.inclusion_sobolevCurvature`: the curvature does not depend on the order in
  which it is taken.
* `CovariantDerivative.continuous_sobolevCurvature`: the curvature is continuous.
* `CovariantDerivative.hasFDerivAt_sobolevCurvature`: the curvature is differentiable, with
  derivative `b ↦ d_∇ b + ½ [a ∧ b] + ½ [b ∧ a]` at `a`.
* `CovariantDerivative.exists_ofContMDiffSection_eq_of_coulombGauge`: regularity of solutions of
  `d_∇ a + Q (a, a) = f`, `∇* a = g`.
* `CovariantDerivative.exists_ofContMDiffSection_eq_of_sobolevCurvature_eq`: a perturbation with
  smooth curvature and smooth `∇* a` is smooth.
* `CovariantDerivative.continuous_ofContMDiffSection_of_coulombGauge`,
  `CovariantDerivative.continuous_ofContMDiffSection_of_sobolevCurvature_eq`: on the smooth
  solutions of these equations, with fixed right-hand sides, continuity in `H^s` implies continuity
  in every `H^q`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 and §4.2 (regularity of connections in Coulomb gauge).
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

section Operator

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
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) ((E [⋀^Fin 2]→L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {r s t : ℝ}

/-! ### The curvature of a Sobolev perturbation -/

variable [CompactSpace M]
  (Ω : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin 2]→L[ℝ] F,
    fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] V x⟯)
  (μ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x →L[ℝ] V x⟯)

/-- **The curvature `Ω + d_∇ a + ½ [a ∧ a]` of a perturbation of class `H^s`.** Here `a` is a
`V`-valued one-form of class `H^s`, `dim M < 2 s`, on a compact manifold, `Ω` is a smooth `V`-valued
two-form and the bracket is a smooth fibrewise bilinear map `μ` on `V`, so that
`½ [a ∧ a] (u, v) = ½ (μ (a u, a v) - μ (a v, a u))`. The result is of class `H^t` for `t + 1 ≤ s`.
If `V` is the adjoint bundle of a principal bundle, `∇` and `Ω` are the covariant derivative and the
curvature of a connection `Θ` and `μ` is the Lie bracket, this is the curvature of `Θ + a`. -/
def sobolevCurvature (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s) (a : B.sobolevSpace s) :
    C.sobolevSpace t :=
  C.ofContMDiffSection t Ω + cov.sobolevExteriorCovDerivCLM B C ht a +
    C.inclusion (by linarith) (B.sobolevBilinOfFinrankLtTwoMulL B C
      (SmoothBundleForm.wedgeOneSection ((2⁻¹ : ℝ) • μ)) hs a a)

/-- Unfolding `CovariantDerivative.sobolevCurvature`. -/
theorem sobolevCurvature_def (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s) (a : B.sobolevSpace s) :
    cov.sobolevCurvature B C Ω μ hs ht a =
      C.ofContMDiffSection t Ω + cov.sobolevExteriorCovDerivCLM B C ht a +
        C.inclusion (by linarith) (B.sobolevBilinOfFinrankLtTwoMulL B C
          (SmoothBundleForm.wedgeOneSection ((2⁻¹ : ℝ) • μ)) hs a a) :=
  (rfl)

/-- On a smooth one-form `α`, the curvature `Ω + d_∇ α + ½ [α ∧ α]` is computed pointwise: it is
the Sobolev class of every smooth two-form `f` with these values. -/
theorem sobolevCurvature_ofContMDiffSection (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s)
    (α : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯)
    {f : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] V x⟯}
    (hf : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x), f x ![u, v] = Ω x ![u, v] +
      cov.smoothExteriorCovDeriv α x ![u, v] +
        (2⁻¹ : ℝ) • (μ x (α x u) (α x v) - μ x (α x v) (α x u))) :
    cov.sobolevCurvature B C Ω μ hs ht (B.ofContMDiffSection s α) = C.ofContMDiffSection t f := by
  rw [sobolevCurvature_def, sobolevExteriorCovDerivCLM_ofContMDiffSection,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection, ← map_add, ← map_add]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] :=
    ⟨w 0, w 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  simp [hf, smul_sub]

/-- Lowering the order in which the curvature `Ω + d_∇ a + ½ [a ∧ a]` is taken does not change
it. -/
@[simp]
theorem inclusion_sobolevCurvature (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s) (hrt : r ≤ t)
    (a : B.sobolevSpace s) :
    C.inclusion hrt (cov.sobolevCurvature B C Ω μ hs ht a) =
      cov.sobolevCurvature B C Ω μ hs ((add_le_add_left hrt 1).trans ht) a := by
  rw [sobolevCurvature_def, sobolevCurvature_def, map_add, map_add,
    SquareChartPartition.inclusion_ofContMDiffSection, inclusion_sobolevExteriorCovDerivCLM,
    SquareChartPartition.inclusion_inclusion]

/-- The curvature `a ↦ Ω + d_∇ a + ½ [a ∧ a]` is continuous from `H^s` to `H^t`. -/
theorem continuous_sobolevCurvature (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s) :
    Continuous (cov.sobolevCurvature B C Ω μ hs ht) := by
  unfold sobolevCurvature
  fun_prop

/-- **The linearized curvature.** The derivative at `a` of the curvature
`a ↦ Ω + d_∇ a + ½ [a ∧ a]`, from `H^s` to `H^t`, is `b ↦ d_∇ b + ½ [a ∧ b] + ½ [b ∧ a]`. -/
theorem hasFDerivAt_sobolevCurvature (hs : finrank ℝ E < 2 * s) (ht : t + 1 ≤ s)
    (a : B.sobolevSpace s) :
    letI q := B.sobolevBilinOfFinrankLtTwoMulL B C
      (SmoothBundleForm.wedgeOneSection ((2⁻¹ : ℝ) • μ)) hs
    HasFDerivAt (cov.sobolevCurvature B C Ω μ hs ht)
      (cov.sobolevExteriorCovDerivCLM B C ht +
        C.inclusion (by linarith : t ≤ s) ∘L (q a + q.flip a)) a := by
  set q := B.sobolevBilinOfFinrankLtTwoMulL B C
    (SmoothBundleForm.wedgeOneSection ((2⁻¹ : ℝ) • μ)) hs
  have hq : HasFDerivAt (fun a ↦ q a a) (q a + q.flip a) a :=
    (q.hasFDerivAt_apply_self a).congr_fderiv (add_comm _ _)
  exact ((cov.sobolevExteriorCovDerivCLM B C ht).hasFDerivAt.const_add _).add
    ((C.inclusion _).hasFDerivAt.comp a hq)

end Operator

section Regularity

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
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (covT : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
    (CoordinateSpace n →L[ℝ] F) →L[ℝ] (CoordinateSpace n →L[ℝ] F) →L[ℝ]
      CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
        TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯)
  {s t : ℝ}

/-- On distributional sections, `d_∇* d_∇ + ∇ ∇*` acts through the actions of its factors. -/
private theorem differentialOperatorCLM_smoothOneFormLaplacian_apply
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (CoordinateSpace n →L[ℝ] F)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x)) :
    BundleDistribution.differentialOperatorCLM
        (cov.smoothOneFormLaplacian_mem_differentialOperators_two covT) T =
      BundleDistribution.differentialOperatorCLM
          (cov.smoothExteriorCodifferential_mem_differentialOperators_one covT)
          (BundleDistribution.differentialOperatorCLM
            cov.smoothExteriorCovDeriv_mem_differentialOperators_one T) +
        BundleDistribution.differentialOperatorCLM
          cov.smoothCovariantDerivative_mem_differentialOperators_one
          (BundleDistribution.differentialOperatorCLM
            (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) T) := by
  have h₁ := comp_mem_differentialOperators
    (cov.smoothExteriorCodifferential_mem_differentialOperators_one covT)
    cov.smoothExteriorCovDeriv_mem_differentialOperators_one
  have h₂ := comp_mem_differentialOperators
    cov.smoothCovariantDerivative_mem_differentialOperators_one
    (cov.smoothFormalAdjoint_mem_differentialOperators_one covT)
  simp only [smoothOneFormLaplacian_def]
  rw [BundleDistribution.differentialOperatorCLM_add h₁ h₂,
    ← BundleDistribution.differentialOperatorCLM_comp
      (cov.smoothExteriorCodifferential_mem_differentialOperators_one covT)
      cov.smoothExteriorCovDeriv_mem_differentialOperators_one h₁,
    ← BundleDistribution.differentialOperatorCLM_comp
      cov.smoothCovariantDerivative_mem_differentialOperators_one
      (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) h₂,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- If `d_∇ T + q = f` and `∇* T = g` as distributional sections, with `f` and `g` smooth, then
`(d_∇* d_∇ + ∇ ∇*) T + d_∇* q = d_∇* f + ∇ g`. -/
private theorem differentialOperatorCLM_smoothOneFormLaplacian_add_eq
    {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (CoordinateSpace n →L[ℝ] F)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x)}
    {q : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M (CoordinateSpace n [⋀^Fin 2]→L[ℝ] F)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x)}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hf : BundleDistribution.differentialOperatorCLM
        cov.smoothExteriorCovDeriv_mem_differentialOperators_one T + q =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) _ f)
    (hg : BundleDistribution.differentialOperatorCLM
        (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) T =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) _ g) :
    BundleDistribution.differentialOperatorCLM
        (cov.smoothOneFormLaplacian_mem_differentialOperators_two covT) T +
      BundleDistribution.differentialOperatorCLM
        (cov.smoothExteriorCodifferential_mem_differentialOperators_one covT) q =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) _
        (cov.smoothExteriorCodifferential covT f + cov.smoothCovariantDerivative g) := by
  rw [differentialOperatorCLM_smoothOneFormLaplacian_apply, hg, add_right_comm, ← map_add, hf,
    BundleDistribution.differentialOperatorCLM_ofSection,
    BundleDistribution.differentialOperatorCLM_ofSection]
  exact (BundleDistribution.ofSection_add
    ((cov.smoothExteriorCodifferential covT f).contMDiff.continuous.locallyIntegrableSection _)
    ((cov.smoothCovariantDerivative g).contMDiff.continuous.locallyIntegrableSection _)).symm

/-- **Regularity in Coulomb gauge.** Let `∇` be a smooth connection on a vector bundle `V` over a
compact Riemannian manifold `M` of dimension `n`, `Q` a smooth fibrewise bilinear map from pairs of
`V`-valued one-forms to `V`-valued two-forms, and `a` a `V`-valued one-form of class `H^s`,
`n < 2 s`. If `d_∇ a + Q (a, a)` and `∇* a` are smooth, then `a` is smooth. Here `∇*` may be built
with any smooth connection on the tangent bundle. -/
theorem exists_ofContMDiffSection_eq_of_coulombGauge
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) {a : B.sobolevSpace s}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hf : cov.sobolevExteriorCovDerivCLM B C ht a +
      C.inclusion (by linarith) (B.sobolevBilinOfFinrankLtTwoMulL B C Q hs a a) =
        C.ofContMDiffSection t f)
    (hg : cov.sobolevFormalAdjointCLM A B covT ht a = A.ofContMDiffSection t g) :
    ∃ α, B.ofContMDiffSection s α = a := by
  -- The two equations, as equations of distributional sections.
  have hf' := congrArg (C.toDistribution t) hf
  have hg' := congrArg (A.toDistribution t) hg
  rw [map_add, toDistribution_sobolevExteriorCovDerivCLM,
    SquareChartPartition.toDistribution_inclusion,
    SquareChartPartition.toDistribution_ofContMDiffSection] at hf'
  rw [toDistribution_sobolevFormalAdjointCLM,
    SquareChartPartition.toDistribution_ofContMDiffSection] at hg'
  -- Apply `d_∇*` to the first and `∇` to the second, and add.
  exact (cov.isSectionLaplaceType_smoothOneFormLaplacian
    covT).isSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin B C Q one_lt_two hs
    (cov.differentialOperatorCLM_smoothOneFormLaplacian_add_eq covT hf' hg')

/-- **Curvature form of the regularity theorem.** If a `V`-valued one-form `a` of class `H^s`,
`n < 2 s`, has smooth curvature `Ω + d_∇ a + ½ [a ∧ a]`
(`CovariantDerivative.sobolevCurvature`) and smooth `∇* a`, then `a` is smooth. -/
theorem exists_ofContMDiffSection_eq_of_sobolevCurvature_eq
    {Ω : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {μ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] F,
      fun x : M ↦ V x →L[ℝ] V x →L[ℝ] V x⟯}
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) {a : B.sobolevSpace s}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hf : cov.sobolevCurvature B C Ω μ hs ht a = C.ofContMDiffSection t f)
    (hg : cov.sobolevFormalAdjointCLM A B covT ht a = A.ofContMDiffSection t g) :
    ∃ α, B.ofContMDiffSection s α = a := by
  rw [sobolevCurvature_def, add_assoc, ← eq_sub_iff_add_eq', ← map_sub] at hf
  exact cov.exists_ofContMDiffSection_eq_of_coulombGauge A B C covT _ hs ht hf hg

/-- **On solutions in Coulomb gauge, continuity in `H^s` implies continuity in every `H^q`.** Let
`∇` be a smooth connection on a vector bundle `V` over a compact Riemannian manifold `M` of
dimension `n` and `Q` a smooth fibrewise bilinear map from pairs of `V`-valued one-forms to
`V`-valued two-forms.
If a family `α x` of smooth solutions of `d_∇ α + Q (α, α) = f`, `∇* α = g`, with fixed smooth `f`
and `g`, is continuous in `H^s`, `n < 2 s`, then it is continuous in `H^q` for every `q`. -/
theorem continuous_ofContMDiffSection_of_coulombGauge
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {X : Type*} [TopologicalSpace X]
    {α : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x⟯}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hf : ∀ x, cov.smoothExteriorCovDeriv (α x) + (Q.clmApply (α x)).clmApply (α x) = f)
    (hg : ∀ x, cov.smoothFormalAdjoint covT (α x) = g)
    (hc : Continuous fun x ↦ B.ofContMDiffSection s (α x)) (q : ℝ) :
    Continuous fun x ↦ B.ofContMDiffSection q (α x) := by
  refine (cov.isSectionLaplaceType_smoothOneFormLaplacian
    covT).isSectionElliptic.continuous_ofContMDiffSection_of_add_bilin B Q
    (cov.smoothExteriorCodifferential_mem_differentialOperators_one covT) one_lt_two hs
    (f := cov.smoothExteriorCodifferential covT f + cov.smoothCovariantDerivative g)
    (fun x ↦ ?_) hc q
  rw [smoothOneFormLaplacian_apply, hg, add_right_comm, ← map_add, hf]

/-- **Curvature form of the comparison of topologies.** If a family `α x` of smooth `V`-valued
one-forms with fixed smooth curvature `Ω + d_∇ α + ½ [α ∧ α]`
(`CovariantDerivative.sobolevCurvature`) and fixed smooth `∇* α` is continuous in `H^s`, `n < 2 s`,
then it is continuous in `H^q` for every `q`. -/
theorem continuous_ofContMDiffSection_of_sobolevCurvature_eq
    {Ω : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {μ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] F,
      fun x : M ↦ V x →L[ℝ] V x →L[ℝ] V x⟯}
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {X : Type*} [TopologicalSpace X]
    {α : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x⟯}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hf : ∀ x, cov.sobolevCurvature B C Ω μ hs ht (B.ofContMDiffSection s (α x)) =
      C.ofContMDiffSection t f)
    (hg : ∀ x, cov.smoothFormalAdjoint covT (α x) = g)
    (hc : Continuous fun x ↦ B.ofContMDiffSection s (α x)) (q : ℝ) :
    Continuous fun x ↦ B.ofContMDiffSection q (α x) := by
  refine cov.continuous_ofContMDiffSection_of_coulombGauge B covT
    (SmoothBundleForm.wedgeOneSection ((2⁻¹ : ℝ) • μ)) hs (f := f - Ω) (fun x ↦ ?_) hg hc q
  have h := hf x
  rw [sobolevCurvature_def, sobolevExteriorCovDerivCLM_ofContMDiffSection,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection, ← map_add, ← map_add, add_assoc] at h
  exact eq_sub_of_add_eq' (C.ofContMDiffSection_injective t h)

end Regularity

end CovariantDerivative
