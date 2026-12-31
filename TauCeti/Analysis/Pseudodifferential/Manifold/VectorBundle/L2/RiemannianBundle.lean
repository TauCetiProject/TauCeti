/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.WithFiberMetric
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.LpSection.BundleMap
import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric.Isometry

/-!
# Elliptic regularity in the fibre norms of a Riemannian bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density and `V` a smooth real vector bundle over `M` whose fibres carry inner products forming a
smooth metric. Let `P` and `Q` be real operators on the smooth sections of `V`, formally adjoint to
each other, with `Q` elliptic. A weak solution `u ∈ L²(V, μ)` of `Q u = f`, for a smooth section
`f`, is the class of a smooth section `σ` with `Q σ = f`
(`TauCeti.exists_ofCompactlySupported_eq_of_forall_inner_eq`). In particular this holds for a
formally self-adjoint operator `P = Q` of Laplace type
(`TauCeti.IsSectionLaplaceType.exists_ofCompactlySupported_eq_of_forall_inner_eq`).

The same statement for a smooth metric `g` given as data, and so for the sections of the copy
`TauCeti.WithFiberMetric g` of `V`, is `TauCeti.exists_toLp_eq_of_forall_inner_eq`. For `g` the
metric of the fibres of `V`, the identity of the fibres is an isometry onto this copy
(`TauCeti.WithFiberMetric.toWithFiberMetricₗᵢ`), and the statement here follows by transport.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8.
-/

public section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **Weak solutions of real elliptic equations with smooth right-hand sides are smooth**, in the
fibre norms of a Riemannian bundle `V`. Let `P` and `Q` be real operators on the smooth sections of
`V`, formally adjoint to each other for `μ`, such that the complexification of `Q` is an elliptic
classical pseudodifferential operator of order `m ≥ 0`. If `u ∈ L²(V, μ)` satisfies
`⟪u, P φ⟫ = ⟪f, φ⟫` for a smooth section `f` and all smooth sections `φ`, then `u` is the class of a
smooth section `σ` with `Q σ = f`. -/
theorem exists_ofCompactlySupported_eq_of_forall_inner_eq
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {m : ℝ} (hm : 0 ≤ m)
    {P Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q)) (hPQ : P.IsFormalAdjoint Q μ)
    {u : LpSection ℝ F V 2 μ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hu : ∀ φ, ⟪u, LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨P φ, by simp⟩⟫_ℝ =
      ⟪LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨f, by simp⟩,
        LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨φ, by simp⟩⟫_ℝ) :
    ∃ σ, Q σ = f ∧ LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨σ, by simp⟩ = u := by
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V
  let G := g.toContinuousRiemannianMetric
  have hG (x : M) (v w : V x) : G.inner x v w = ⟪v, w⟫_ℝ := by
    rw [ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner]
  have hm₀ := (WithFiberMetric.isContinuousBundleMap_toWithFiberMetricₗᵢ G
    hG).aestronglyMeasurableBundleMap (aemeasurable_id (μ := μ))
  -- The identity `L²(V) → L²(V, g)`, which sends the class of a smooth section to its class.
  let T : LpSection ℝ F V 2 μ →ₗᵢ[ℝ] LpSection ℝ F (WithFiberMetric G) 2 μ :=
    LpSection.compBundleMapₗᵢ 2 (.id μ)
      (fun x ↦ (WithFiberMetric.toWithFiberMetricₗᵢ G hG x).toLinearIsometry) hm₀
  have hT (σ : Cₛ^∞⟮I₀; F, V⟯) : T (LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨σ, by simp⟩) =
      WithFiberMetric.toLp μ 2 G σ := by
    refine LpSection.ext _ _ ?_
    filter_upwards [LpSection.coeFn_compBundleMapₗᵢ (.id μ) hm₀
        (LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨σ, by simp⟩),
      LpSection.coeFn_ofCompactlySupported (𝕜 := ℝ) (p := 2) (μ := μ)
        (⟨σ, by simp⟩ : compactlySupported I₀ F ∞ V),
      WithFiberMetric.coeFn_toLp μ 2 G σ] with x h₁ h₂ h₃
    rw [h₃, ← h₂]
    exact h₁.trans (WithFiberMetric.toWithFiberMetricₗᵢ_apply G hG x _)
  obtain ⟨σ, hσ, hσu⟩ := exists_toLp_eq_of_forall_inner_eq hμ g hm rfl hQ hQe
    ((LinearMap.isFormalAdjoint_contMDiffSectionEquiv_iff G G).2 fun s t hst ↦ by
      simpa only [hG] using hPQ.integral_inner_eq hst) (u := T u) (f := f)
    fun φ ↦ by rw [← hT, ← hT, ← hT, T.inner_map_map, T.inner_map_map, hu]
  exact ⟨σ, hσ, T.injective ((hT σ).trans hσu)⟩

open scoped TauCeti.Complexification in
/-- **Elliptic regularity for operators of Laplace type**, in the fibre norms of a Riemannian bundle
`V`. Let `D` be a real operator of Laplace type on the smooth sections of `V`, formally self-adjoint
for `μ`. If `u ∈ L²(V, μ)` satisfies `⟪u, D φ⟫ = ⟪f, φ⟫` for a smooth section `f` and all smooth
sections `φ`, then `u` is the class of a smooth section `σ` with `D σ = f`. -/
theorem IsSectionLaplaceType.exists_ofCompactlySupported_eq_of_forall_inner_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {D : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ 2} {c : ℝ}
    (hD : IsSectionLaplaceType D c)
    (hDD : (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯).IsFormalAdjoint D μ)
    {u : LpSection ℝ F V 2 μ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hu : ∀ φ, ⟪u, LpSection.ofCompactlySupported ℝ I₀ 2 μ
        ⟨(D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) φ, by simp⟩⟫_ℝ =
      ⟪LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨f, by simp⟩,
        LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨φ, by simp⟩⟫_ℝ) :
    ∃ σ, (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) σ = f ∧
      LpSection.ofCompactlySupported ℝ I₀ 2 μ ⟨σ, by simp⟩ = u :=
  TauCeti.exists_ofCompactlySupported_eq_of_forall_inner_eq hμ zero_le_two
    (by simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators D.property)
    hD.isSectionClassicalElliptic_complexifyLinearMap hDD hu

end TauCeti
