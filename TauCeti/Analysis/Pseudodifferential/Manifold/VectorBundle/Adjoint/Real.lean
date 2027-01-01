/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.WithFiberMetric

/-!
# Formal adjoints of real pseudodifferential operators between vector bundles

Let `V` and `W` be smooth real vector bundles of finite rank over a compact manifold `M` modelled on
`ℝⁿ`, with smooth Riemannian metrics `gV` and `gW`, and let `μ` be a measure on `M`, finite on
compact sets, with a smooth positive density. A real operator `P : Γ(V) → Γ(W)` is studied through
its complexification `P_ℂ : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` (`ContMDiffSection.complexifyLinearMap`), for the
Hermitian metrics of `gV` and `gW`. If `P_ℂ` is a classical pseudodifferential operator of order
`m`, then `P` has a formal adjoint `Q : Γ(W) → Γ(V)` for `μ`, `gV` and `gW`, again a real operator
(`TauCeti.exists_isFormalAdjoint_of_complexifyLinearMap_mem`), and the complexification of every
such `Q` is a classical pseudodifferential operator of order `m`
(`TauCeti.complexifyLinearMap_mem_of_isFormalAdjoint`).

Both follow from the statements for Hermitian metrics in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint`. The Hermitian formal adjoint
`R` of `P_ℂ` satisfies `∫ ⟪1 ⊗ P s, 1 ⊗ t⟫ dμ = ∫ ⟪1 ⊗ s, R (1 ⊗ t)⟫ dμ` for real sections `s` and
`t`, and the real part of `⟪1 ⊗ s, v⟫` is the pairing of `s` with the real part of `v`, so
`t ↦ Re R (1 ⊗ t)` is a formal adjoint of `P`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7
  (adjoints on `ℝⁿ`) and §18.1 after Definition 18.1.20 (operators between sections of vector
  bundles).
-/

public section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Installs the Hermitian fibres of `g` on `ℂ ⊗ V`, the real structure they induce and the smooth
-- structure of `ℂ ⊗ V` for it.
local macro "smooth_hermitian_fibres " g:term:max F:term:max V:term:max I:term:max : tactic =>
  `(tactic| (
    let := fun x ↦ ($g).complexificationNormedAddCommGroup x
    let := fun x ↦ ($g).complexificationInnerProductSpace x
    let : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] $V x)).toModule
    have : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    have : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) $I :=
      instContMDiffVectorBundleComplexification))

/-- **Formal adjoints of real pseudodifferential operators are pseudodifferential.** Let
`P : Γ(V) → Γ(W)` be a real operator whose complexification is a classical pseudodifferential
operator of order `m`, and let `Q : Γ(W) → Γ(V)` be formally adjoint to `P` for `μ` and the metrics
`gV` and `gW`. Then the complexification of `Q` is a classical pseudodifferential operator of order
`m`. -/
theorem complexifyLinearMap_mem_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {gV : ContMDiffRiemannianMetric I₀ ∞ F V} {gW : ContMDiffRiemannianMetric I₀ ∞ G W}
    {Q : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m := by
  smooth_hermitian_fibres gV F V I₀
  smooth_hermitian_fibres gW G W I₀
  exact mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
    gV.isContMDiffRiemannianBundle_rclikeToReal_complexification
    gW.isContMDiffRiemannianBundle_rclikeToReal_complexification hP
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPQ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- The metric of a real section `a` with the real part of `v` is the real part of the Hermitian
pairing of `1 ⊗ a` with `v`. -/
private theorem inner_realPartLinearMap_eq_re_inner (g : ContMDiffRiemannianMetric I₀ ∞ F V)
    (a : Cₛ^∞⟮I₀; F, V⟯) (v : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) (x : M) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    g.inner x (a x) (realPartLinearMap I₀ F ∞ V v x) =
      RCLike.re ⟪oneTmulLinearMap I₀ F ∞ V a x, v x⟫_ℂ := by
  simp [g.complexificationInnerProductSpace_inner]

/-- **Real pseudodifferential operators have real formal adjoints.** Let `P : Γ(V) → Γ(W)` be a real
operator whose complexification `P_ℂ` is a classical pseudodifferential operator of order `m`. Then
some real operator `Q : Γ(W) → Γ(V)` is formally adjoint to `P` for `μ` and the metrics `gV` and
`gW`. It is the real part of the Hermitian formal adjoint of `P_ℂ` on real sections, and its
complexification is again classical of order `m`
(`TauCeti.complexifyLinearMap_mem_of_isFormalAdjoint`). -/
theorem exists_isFormalAdjoint_of_complexifyLinearMap_mem
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (gV : ContMDiffRiemannianMetric I₀ ∞ F V) (gW : ContMDiffRiemannianMetric I₀ ∞ G W)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯,
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap) μ := by
  smooth_hermitian_fibres gV F V I₀
  smooth_hermitian_fibres gW G W I₀
  obtain ⟨R, -, hR⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ
      gV.isContMDiffRiemannianBundle_rclikeToReal_complexification
      gW.isContMDiffRiemannianBundle_rclikeToReal_complexification hP
  refine ⟨realPartLinearMap I₀ F ∞ V ∘ₗ R.restrictScalars ℝ ∘ₗ oneTmulLinearMap I₀ G ∞ W,
    ((LinearMap.isFormalAdjoint_contMDiffSectionEquiv_iff _ _).2 fun s t _ ↦ ?_).symm⟩
  -- Both sides are the real parts of the Hermitian pairings of `1 ⊗ s` and `1 ⊗ t`.
  have h := congrArg RCLike.re (hR (oneTmulLinearMap I₀ F ∞ V s) (oneTmulLinearMap I₀ G ∞ W t))
  rw [← integral_re (integrable_inner_complexification gW
      (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)),
    ← integral_re (integrable_inner_complexification gV
      (.inl (ContMDiffSection.isClosed_tsupport _).isCompact))] at h
  simp only [complexifyLinearMap_oneTmulLinearMap, ← inner_realPartLinearMap_eq_re_inner,
    realPartLinearMap_oneTmulLinearMap] at h
  -- The value of the composite at `t`. The evaluation lemmas are applied as terms, since `simp` and
  -- `rw` do not identify the two real module structures on the sections of `ℂ ⊗ W`.
  have hQt : (realPartLinearMap I₀ F ∞ V ∘ₗ R.restrictScalars ℝ ∘ₗ oneTmulLinearMap I₀ G ∞ W) t =
      realPartLinearMap I₀ F ∞ V (R (oneTmulLinearMap I₀ G ∞ W t)) :=
    (LinearMap.comp_apply _ _ t).trans (congrArg _
      ((LinearMap.comp_apply _ _ t).trans (LinearMap.restrictScalars_apply ℝ R _)))
  simpa only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner, hQt] using h

end TauCeti
