/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Commutator
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.Family
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Rough Laplacians of smooth families of connections

Let `∇ᵖ` be a smooth family of connections on a vector bundle `V → M`
(`TauCeti.Manifold.IsSmoothConnectionFamily`) and `∇ᵀᵖ` a smooth family of connections on the
tangent bundle, both indexed by the points `p` of a manifold `P`. This file shows that for a jointly
smooth family `σ_p` of sections and Riemannian metrics `g_p` with jointly smooth inner products, the
rough Laplacian `∇ᵖ*∇ᵖ σ_p = -tr_{g_p} ∇²σ_p` is jointly smooth in the parameter and the point of
`M`. So the operators `∇ᵖ*∇ᵖ` form a smooth family of differential operators: applied to a fixed
smooth section, they give sections that are jointly smooth in `p` and the point. The same holds for
the positive connection Laplacians `1 + ∇ᵖ*∇ᵖ` of complex-linear connections on a complex bundle.

Near a point of `M`, `∇ᵖ*∇ᵖ σ = -∑ᵢⱼ gⁱʲ_p ∇²σ(Fᵢ, Fⱼ)` for the chart frame `Fᵢ` and the inverse
`gⁱʲ_p` of its Gram matrix for `g_p`. The coefficients `gⁱʲ_p` are jointly smooth
(`TauCeti.Manifold.contMDiffAt_chartInvGramMatrix_family`), and the terms `∇²σ(Fᵢ, Fⱼ)` are jointly
smooth by `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative`.

## Main results

* `TauCeti.Manifold.contMDiffAt_roughLaplacian_of_contMDiffAt_secondCovariantDerivative`: the
  rough Laplacians of a family are jointly smooth where its second covariant derivatives are.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_roughLaplacian_of_contMDiff_metric`: joint
  smoothness of the rough Laplacian when the metric varies too.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_roughLaplacian`: joint smoothness of the
  rough Laplacian for a fixed metric.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_id_add_complexSmoothRoughLaplacian`: joint
  smoothness of `(1 + ∇ᵖ*∇ᵖ) u` for complex-linear connections and a fixed smooth section `u`.

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle CovariantDerivative Riemannian.Tensor
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : P → CovariantDerivative I F V} [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
  {covT : P → CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [IsManifold J 1 P] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- **The rough Laplacian of a family from its second covariant derivatives.** Let `g_p` be
Riemannian metrics on `M` whose inner products are jointly smooth in the parameter `p` and the point
at `q₀`, and `∇ᵖ` and `∇ᵀᵖ` families of connections on `V` and on the tangent bundle. If for all
smooth vector fields `X` and `Y` the second covariant derivatives `∇²σ_p(X, Y)` are jointly smooth
at `q₀`, then so are the rough Laplacians `∇ᵖ*∇ᵖ σ_p`, formed with `g_p`: near `q₀` they are
`-∑ᵢⱼ gⁱʲ_p ∇²σ_p(Fᵢ, Fⱼ)` in the chart frame `Fᵢ`. -/
theorem contMDiffAt_roughLaplacian_of_contMDiffAt_secondCovariantDerivative
    {g : P → RiemannianMetric (TangentSpace I : M → Type _)} {q₀ : P × M}
    (hg : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) q₀)
    {σ : P → Π x : M, V x}
    (hσ : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ (fun q : P × M ↦ TotalSpace.mk' F q.2
        ((cov q.1).secondCovariantDerivative (covT q.1) (σ q.1) q.2 (X q.2) (Y q.2))) q₀) :
    ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ (fun q : P × M ↦ TotalSpace.mk' F q.2
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g q.1⟩
      (cov q.1).roughLaplacian (covT q.1) (σ q.1) q.2)) q₀ := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) q₀.2
  have hx : q₀.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) q₀.2
  -- Smooth vector fields that agree with the chart frame near the point.
  obtain ⟨G, hG, hGe⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞)
    (Module.finBasis ℝ E) le_rfl hx
  -- Near the point, `∇ᵖ*∇ᵖ σ_p = -∑ᵢⱼ gⁱʲ_p ∇²σ_p(Fᵢ, Fⱼ)` in the chart frame.
  refine (ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ _ contMDiffAt_snd fun i _ ↦
    ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ _ contMDiffAt_snd fun j _ ↦
      (contMDiffAt_chartInvGramMatrix_family hx hg i j).neg.smul_totalSpace
        (hσ (G i) (G j) (hG i) (hG j))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (hGe.and (e.open_baseSet.mem_nhds hx))]
    with q ⟨hq, hqe⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g q.1⟩
  refine congrArg (TotalSpace.mk' F q.2) ?_
  refine (roughLaplacian_def (cov q.1) _ (σ q.1) q.2).trans ?_
  rw [metricTrace_eq_sum_chartInvGramMatrix q₀.2 (by simpa [e] using hqe)]
  simp [chartLocalFrame_def, hq, e]

/-- **Joint smoothness of the rough Laplacian when the metric varies.** Let `g_p` be Riemannian
metrics on `M` whose inner products are jointly smooth in the parameter `p` and the point, `∇ᵖ` and
`∇ᵀᵖ` smooth families of connections on `V` and on the tangent bundle, and `σ_p` a jointly smooth
family of sections. Then the rough Laplacians `∇ᵖ*∇ᵖ σ_p`, formed with `g_p`, are jointly smooth in
the parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_roughLaplacian_of_contMDiff_metric
    (hcov : IsSmoothConnectionFamily J cov) (hcovT : IsSmoothConnectionFamily J covT)
    {g : P → RiemannianMetric (TangentSpace I : M → Type _)}
    (hg : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)))
    {σ : P → Π x : M, V x} (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ fun q : P × M ↦ TotalSpace.mk' F q.2
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g q.1⟩
      (cov q.1).roughLaplacian (covT q.1) (σ q.1) q.2) := fun q₀ ↦
  contMDiffAt_roughLaplacian_of_contMDiffAt_secondCovariantDerivative (hg q₀) fun _ _ hX hY ↦
    hcov.contMDiff_secondCovariantDerivative hcovT hσ (X := fun _ ↦ _) (Y := fun _ ↦ _)
      (hX.comp contMDiff_snd) (hY.comp contMDiff_snd) q₀

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Joint smoothness of the rough Laplacian.** For a fixed smooth Riemannian metric on `M`, smooth
families `∇ᵖ` of connections on `V` and `∇ᵀᵖ` of connections on the tangent bundle, and a jointly
smooth family `σ_p` of sections, the rough Laplacians `∇ᵖ*∇ᵖ σ_p` are jointly smooth in the
parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_roughLaplacian (hcov : IsSmoothConnectionFamily J cov)
    (hcovT : IsSmoothConnectionFamily J covT) {σ : P → Π x : M, V x}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 ((cov q.1).roughLaplacian (covT q.1) (σ q.1) q.2) :=
  hcov.contMDiff_roughLaplacian_of_contMDiff_metric hcovT
    (g := fun _ ↦ RiemannianBundle.g)
    (IsContMDiffRiemannianBundle.contMDiff_innerSL.comp contMDiff_snd) hσ

end Real

section Complex

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  {cov : P → CovariantDerivative I V E} [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
  {covT : P → CovariantDerivative I EM (TangentSpace I : M → Type _)}
  [∀ p, ContMDiffCovariantDerivative (covT p) ∞]

/-- For smooth families `∇ᵖ` of complex-linear connections on `E` and `∇ᵀᵖ` of connections on the
tangent bundle, and a smooth section `u`, the sections `(1 + ∇ᵖ*∇ᵖ) u` are jointly smooth in the
parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_id_add_complexSmoothRoughLaplacian
    (hcov : IsSmoothConnectionFamily J cov) (hcovT : IsSmoothConnectionFamily J covT)
    (hJ : ∀ (p : P) (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
      cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v) (u : Cₛ^∞⟮I; V, E⟯) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, V)) ∞ fun q : P × M ↦ TotalSpace.mk' V q.2
      ((LinearMap.id + (cov q.1).complexSmoothRoughLaplacian (covT q.1) (hJ q.1) :
        Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) u q.2) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hu : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, V)) ∞
      fun q : P × M ↦ TotalSpace.mk' V q.2 (u q.2) := u.contMDiff.comp contMDiff_snd
  simpa using hu.add_sectionAlong (hcov.contMDiff_roughLaplacian hcovT (σ := fun _ ↦ u) hu)

end Complex

end TauCeti.Manifold
