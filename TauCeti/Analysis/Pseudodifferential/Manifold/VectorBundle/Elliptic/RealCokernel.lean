/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The cokernel of a real elliptic differential operator

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `V`, `W` smooth real
vector bundles with smooth Riemannian metrics. Let `D : Γ(V) → Γ(W)` be a real elliptic differential
operator (`TauCeti.IsSectionElliptic`) and `D' : Γ(W) → Γ(V)` a formal adjoint of `D` for `μ` and
the metrics (`LinearMap.IsFormalAdjoint`). This file proves the Fredholm alternative for `D` on
smooth sections:

`Γ(W) = D Γ(V) ⊕ ker D'`

(`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`): `D u = f` has a smooth
solution exactly when `f` is `L²`-orthogonal to `ker D'`
(`TauCeti.IsSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero`), and `ker D'` is
finite-dimensional (`TauCeti.IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint`). So the
cokernel `Γ(W) ⧸ D Γ(V)` of `D` is represented by the smooth solutions of `D' v = 0`, and has
their dimension
(`TauCeti.IsSectionElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`).
The kernel of `D` is finite-dimensional as well (`TauCeti.IsSectionElliptic.finiteDimensional_ker`).

For instance, the Atiyah–Hitchin–Singer operator `δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` of an
oriented Riemannian four-manifold is elliptic
(`TauCeti.SeibergWitten.isSectionElliptic_asdDeformationSection`), and the kernel of its formal
adjoint consists of the closed functions and the closed self-dual forms
(`TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint`), the harmonic representatives of
`H⁰ ⊕ H⁺`. Applied to `δ₀` and its formal adjoint read on sections, the decomposition above says
that these harmonic forms complement the range of `δ₀`, the complement through which its
determinant line is identified with that of the harmonic model.

**Complexification.** The elliptic theory of `TauCeti.IsSectionClassicalElliptic` is set up for
complex bundles. The complexification `D_ℂ` of `D` (`ContMDiffSection.complexifyLinearMap`),
acting on the sections of the complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W`, is an elliptic classical
pseudodifferential operator
(`TauCeti.complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.isSectionClassicalElliptic_complexifyLinearMap_iff`). The complexified metric
`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`
(`Bundle.ContMDiffRiemannianMetric.complexification`) is invariant under multiplication by `i`,
and for it the complexification `D'_ℂ` of `D'` is a formal adjoint of `D_ℂ`, since `D_ℂ` and
`D'_ℂ` act on real and imaginary parts separately. The complex decomposition
`Γ(ℂ ⊗ W) = D_ℂ Γ(ℂ ⊗ V) ⊕ ker D'_ℂ`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`) then gives the real one
by taking real parts.

## Main definitions

* `IsContMDiffRiemannianBundle.contMDiffRiemannianMetric`: the inner products of the fibres of a
  smooth Riemannian bundle, as a smooth Riemannian metric.

## Main results

* `TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`: `Γ(W) = D Γ(V) ⊕ ker D'` on
  smooth sections.
* `TauCeti.IsSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero`: `D u = f` is solvable
  exactly when `f` is orthogonal to `ker D'`.
* `TauCeti.IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint`: `ker D'` is
  finite-dimensional.
* `TauCeti.IsSectionElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`: `ker D'`
  has the dimension of the cokernel of `D`.
* `TauCeti.IsSectionElliptic.finiteDimensional_ker`: `ker D` is finite-dimensional.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§9 and 11
  (the range of an elliptic operator on a compact manifold and its orthogonal complement).
-/

public section

noncomputable section

open Bundle MeasureTheory ContMDiffSection
open scoped ContDiff Manifold TensorProduct RealInnerProductSpace TauCeti.Complexification

/-! ### The metric of a smooth Riemannian bundle -/

namespace IsContMDiffRiemannianBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) (n : ℕ∞ω) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : B → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle IB n F V]

/-- The inner products of the fibres of a `C^n` Riemannian bundle, as a `C^n` Riemannian metric.
Unlike `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`, it takes the inner
products from the inner product spaces of the fibres, not from a `RiemannianBundle` instance. -/
def contMDiffRiemannianMetric : ContMDiffRiemannianMetric IB n F V :=
  let h := IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
  { inner := h.choose
    symm := fun x v w ↦ by rw [← h.choose_spec.2, ← h.choose_spec.2, real_inner_comm]
    pos := fun x v hv ↦ by rw [← h.choose_spec.2]; exact real_inner_self_pos.2 hv
    isVonNBounded := fun x ↦ (NormedSpace.isVonNBounded_iff ℝ).2 <|
      (Metric.isBounded_ball (x := (0 : V x)) (r := 1)).subset fun v hv ↦ by
        rw [Set.mem_ofPred_eq, ← h.choose_spec.2, real_inner_self_eq_norm_sq] at hv
        rw [mem_ball_zero_iff]
        nlinarith [norm_nonneg v]
    contMDiff := h.choose_spec.1 }

/-- The metric `IsContMDiffRiemannianBundle.contMDiffRiemannianMetric` is the inner product of the
fibres. -/
@[simp]
theorem contMDiffRiemannianMetric_inner (x : B) (v w : V x) :
    (contMDiffRiemannianMetric IB n F V).inner x v w = ⟪v, w⟫ :=
  ((IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F)
    (E := V)).choose_spec.2 x v w).symm

end IsContMDiffRiemannianBundle

namespace TauCeti

/-! ### The kernel -/

section Kernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The kernel of a real elliptic operator is finite-dimensional.** On a compact manifold, the
smooth solutions of `D u = 0` for a real elliptic differential operator `D : Γ(V) → Γ(W)` form a
finite-dimensional real vector space. -/
theorem IsSectionElliptic.finiteDimensional_ker
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) : FiniteDimensional ℝ (LinearMap.ker D) := by
  have := ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).finiteDimensional_ker_restrictScalars
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD)
  -- `s ↦ 1 ⊗ s` embeds `ker D` into `ker D_ℂ`.
  refine Module.Finite.of_injective ((oneTmulLinearMap I₀ F ∞ V).restrict
    (q := (LinearMap.ker (complexifyLinearMap D)).restrictScalars ℝ) fun s hs ↦ ?_) ?_
  · simp [complexifyLinearMap_oneTmulLinearMap, LinearMap.mem_ker.1 hs]
  · intro s t hst
    simpa using congrArg (realPartLinearMap I₀ F ∞ V ∘ Subtype.val) hst

end Kernel

/-! ### The cokernel -/

section Cokernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

namespace IsSectionElliptic

/-- The complexification of a real elliptic differential operator and of its formal adjoint
satisfy the complex Fredholm alternative, `Γ(ℂ ⊗ W) = D_ℂ Γ(ℂ ⊗ V) ⊕ ker D'_ℂ`, and `ker D'_ℂ`
is finite-dimensional. This is the input of the real statements below. -/
private theorem isCompl_and_finiteDimensional_complexifyLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    IsCompl (LinearMap.range (complexifyLinearMap D)) (LinearMap.ker (complexifyLinearMap D')) ∧
      FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap D')) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  -- Install the complexified metrics on the fibres of `ℂ ⊗ V` and `ℂ ⊗ W`, keeping their
  -- topologies and their real and complex module structures.
  let g := IsContMDiffRiemannianBundle.contMDiffRiemannianMetric I₀ ∞ F V
  let g' := IsContMDiffRiemannianBundle.contMDiffRiemannianMetric I₀ ∞ G W
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] V x) := g.complexificationNormedAddCommGroup
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] W x) := g'.complexificationNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] V x) := fun x ↦
    .ofCoreOfTopology (g.complexification.toRiemannianMetric.toCore x)
      (g.complexification.toRiemannianMetric.continuousAt x)
      (g.complexification.toRiemannianMetric.isVonNBounded x)
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] W x) := fun x ↦
    .ofCoreOfTopology (g'.complexification.toRiemannianMetric.toCore x)
      (g'.complexification.toRiemannianMetric.continuousAt x)
      (g'.complexification.toRiemannianMetric.isVonNBounded x)
  have hV (x : M) (v w : ℂ ⊗[ℝ] V x) : ⟪v, w⟫ = g.complexification.inner x v w := rfl
  have hW (x : M) (v w : ℂ ⊗[ℝ] W x) : ⟪v, w⟫ = g'.complexification.inner x v w := rfl
  have : IsContMDiffRiemannianBundle I₀ ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    ⟨⟨g.complexification.inner, g.complexification.contMDiff, hV⟩⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ (Complexification G) (fun x ↦ ℂ ⊗[ℝ] W x) :=
    ⟨⟨g'.complexification.inner, g'.complexification.contMDiff, hW⟩⟩
  -- `D'_ℂ` is a formal adjoint of `D_ℂ`: both act on real and imaginary parts separately.
  have hadj : ((complexifyLinearMap D).restrictScalars ℝ).IsFormalAdjoint
      ((complexifyLinearMap D').restrictScalars ℝ) μ := by
    refine LinearMap.isFormalAdjoint_iff.2 fun s t _ ↦ ?_
    simp only [LinearMap.restrictScalars_apply, hV, hW,
      Bundle.ContMDiffRiemannianMetric.complexification_inner, g, g',
      IsContMDiffRiemannianBundle.contMDiffRiemannianMetric_inner, ← realPartLinearMap_apply,
      ← imaginaryPartLinearMap_apply, realPartLinearMap_complexifyLinearMap,
      imaginaryPartLinearMap_complexifyLinearMap]
    -- Every smooth section over the compact `M` has compact support.
    have hK (σ : Cₛ^∞⟮I₀; G, W⟯) : IsCompact σ.tsupport :=
      (ContMDiffSection.isClosed_tsupport σ).isCompact
    have hK' (σ : Cₛ^∞⟮I₀; F, V⟯) : IsCompact σ.tsupport :=
      (ContMDiffSection.isClosed_tsupport σ).isCompact
    rw [integral_add (integrable_inner (s := D (realPartLinearMap I₀ F ∞ V s)) (.inr (hK _)))
        (integrable_inner (s := D (imaginaryPartLinearMap I₀ F ∞ V s)) (.inr (hK _))),
      integral_add (integrable_inner (.inr (hK' (D' (realPartLinearMap I₀ G ∞ W t)))))
        (integrable_inner (.inr (hK' (D' (imaginaryPartLinearMap I₀ G ∞ W t))))),
      hDD'.integral_inner_eq (.inr (hK _)), hDD'.integral_inner_eq (.inr (hK _))]
  -- The complexified metrics are invariant under multiplication by `i`.
  have hE (x : M) (v w : ℂ ⊗[ℝ] V x) : ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫ :=
    g.complexification_inner_smul_I x v w
  have hF (x : M) (v w : ℂ ⊗[ℝ] W x) : ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫ :=
    g'.complexification_inner_smul_I x v w
  have hPe := (isSectionClassicalElliptic_complexifyLinearMap_iff hD).2 hDe
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD
  exact ⟨hPe.isCompl_range_ker_of_isFormalAdjoint hμ hE hF hP hadj,
    hPe.finiteDimensional_ker_of_isFormalAdjoint hμ hE hF hP hadj⟩

/-- **The smooth sections are the range of a real elliptic operator plus the kernel of its formal
adjoint.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`D : Γ(V) → Γ(W)` be a real elliptic differential operator between bundles with smooth Riemannian
metrics, and `D'` a formal adjoint of `D` for `μ` and these metrics. Then `Γ(W) = D Γ(V) ⊕ ker D'`,
so the smooth solutions of `D' v = 0` represent the cokernel of `D`. This is the real form of
`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`. -/
theorem isCompl_range_ker_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    IsCompl (LinearMap.range D) (LinearMap.ker D') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  refine ⟨Submodule.disjoint_def.2 fun f hf hD'f ↦ ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun f _ ↦ ?_)⟩
  · -- `∫ ‖D u‖² dμ = ∫ ⟪u, D' (D u)⟫ dμ = 0`.
    obtain ⟨u, rfl⟩ := hf
    refine eq_zero_of_integral_inner_self_eq_zero (μ := μ)
      (ContMDiffSection.isClosed_tsupport _).isCompact ?_
    rw [hDD'.integral_inner_eq (.inl (ContMDiffSection.isClosed_tsupport _).isCompact),
      LinearMap.mem_ker.1 hD'f]
    simp
  · -- Decompose `1 ⊗ f = D_ℂ u + v` with `D'_ℂ v = 0` and take real parts.
    obtain ⟨_, ⟨u, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.1
      ((isCompl_and_finiteDimensional_complexifyLinearMap hμ hD hDe hDD').1.sup_eq_top ▸
        Submodule.mem_top (x := oneTmulLinearMap I₀ G ∞ W f))
    refine Submodule.mem_sup.2 ⟨_, ⟨realPartLinearMap I₀ F ∞ V u, rfl⟩,
      realPartLinearMap I₀ G ∞ W v, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ← realPartLinearMap_complexifyLinearMap, LinearMap.mem_ker.1 hv,
        map_zero]
    · simpa using congrArg (realPartLinearMap I₀ G ∞ W) huv

/-- **Solvability of a real elliptic equation.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the equation `D u = f` has a
smooth solution exactly when `f` is `L²`-orthogonal to every smooth solution of `D' v = 0`. This is
the real form of `TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`.
-/
theorem exists_eq_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) (f : Cₛ^∞⟮I₀; G, W⟯) :
    (∃ u, D u = f) ↔ ∀ v ∈ LinearMap.ker D', ∫ x, ⟪f x, v x⟫ ∂μ = 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have hK (σ : Cₛ^∞⟮I₀; G, W⟯) : IsCompact σ.tsupport :=
    (ContMDiffSection.isClosed_tsupport σ).isCompact
  -- `∫ ⟪D u, v⟫ dμ = ∫ ⟪u, D' v⟫ dμ = 0` for `v ∈ ker D'`.
  have horth (u : Cₛ^∞⟮I₀; F, V⟯) (v) (hv : v ∈ LinearMap.ker D') : ∫ x, ⟪D u x, v x⟫ ∂μ = 0 := by
    rw [hDD'.integral_inner_eq (.inr (hK v)), LinearMap.mem_ker.1 hv]
    simp
  refine ⟨fun ⟨u, hu⟩ v hv ↦ hu ▸ horth u v hv, fun h ↦ ?_⟩
  -- Write `f = D u + v` with `v ∈ ker D'`; then `∫ ‖v‖² dμ = ∫ ⟪f, v⟫ dμ = 0`.
  obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD').sup_eq_top ▸ Submodule.mem_top (x := f))
  refine ⟨u, ?_⟩
  have h0 : ∫ x, ⟪v x, v x⟫ ∂μ = 0 := by
    have := h v hv
    simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left] at this
    rwa [integral_add (integrable_inner (.inr (hK v))) (integrable_inner (.inr (hK v))),
      horth u v hv, zero_add] at this
  simp [eq_zero_of_integral_inner_self_eq_zero (hK v) h0]

/-- **The formal adjoint of a real elliptic operator has a finite-dimensional kernel.** Under the
hypotheses of `TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the smooth
solutions of `D' v = 0` form a finite-dimensional real vector space. -/
theorem finiteDimensional_ker_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    FiniteDimensional ℝ (LinearMap.ker D') := by
  have hfin := (isCompl_and_finiteDimensional_complexifyLinearMap hμ hD hDe hDD').2
  have : FiniteDimensional ℝ ((LinearMap.ker (complexifyLinearMap D')).restrictScalars ℝ) :=
    .of_fg (Module.Finite.iff_fg.1 hfin).restrictScalars
  -- `s ↦ 1 ⊗ s` embeds `ker D'` into `ker D'_ℂ`.
  refine Module.Finite.of_injective ((oneTmulLinearMap I₀ G ∞ W).restrict
    (q := (LinearMap.ker (complexifyLinearMap D')).restrictScalars ℝ) fun s hs ↦ ?_) ?_
  · simp [complexifyLinearMap_oneTmulLinearMap, LinearMap.mem_ker.1 hs]
  · intro s t hst
    simpa using congrArg (realPartLinearMap I₀ G ∞ W ∘ Subtype.val) hst

/-- **The kernel of the formal adjoint has the dimension of the cokernel.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the smooth solutions of
`D' v = 0` have the dimension of the cokernel `Γ(W) ⧸ D Γ(V)` of `D` acting on smooth sections,
which involves neither `μ` nor the metrics. -/
theorem finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    Module.finrank ℝ (LinearMap.ker D') =
      Module.finrank ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD')).finrank_eq.symm

end IsSectionElliptic

end Cokernel

end TauCeti
