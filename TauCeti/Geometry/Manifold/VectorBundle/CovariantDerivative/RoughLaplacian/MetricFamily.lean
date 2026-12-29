/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.Family
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The rough Laplacian of a smooth family of Riemannian metrics

Let `g_p` be a family of Riemannian metrics on a manifold `M`, parametrized by a manifold `P`, whose
inner products are jointly smooth in the parameter and the point, and let `∇` be a smooth connection
on a vector bundle `V` over `M`. The rough Laplacian `∇*∇_p σ = -tr_{g_p} ∇²_p σ` of a section `σ`
depends on `g_p` twice: through the trace, and through the Levi-Civita connection `∇ᵖ` in the second
covariant derivative

`∇²_p σ(X, Y) = ∇_X (∇_Y σ) - ∇_{∇ᵖ_X Y} σ`.

This file shows that `(p, x) ↦ (∇*∇_p σ)(x)` is jointly smooth
(`CovariantDerivative.contMDiff_uncurry_roughLaplacian_leviCivitaConnection`). The connection on `V`
and the section may vary too: the Levi-Civita connections `∇ᵖ` are a smooth family of connections
(`TauCeti.Manifold.isSmoothConnectionFamily_leviCivitaConnection`), so for a smooth family `Dᵖ` of
connections on `V`, of finite rank, and a jointly smooth family `σ_p` of sections,
`(p, x) ↦ (Dᵖ*Dᵖ σ_p)(x)`, formed with `g_p`, is jointly smooth
(`TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_roughLaplacian_leviCivitaConnection`).

In the chart frame `Fᵢ` at a point, whose Gram matrix for `g_p` has inverse `(gⁱʲ_p)`,

`∇*∇_p σ = -∑ᵢⱼ gⁱʲ_p (∇_{Fᵢ} (∇_{Fⱼ} σ) - ∇_{∇ᵖ_{Fᵢ} Fⱼ} σ)`.

The first term in the parentheses does not depend on `p`; the coefficients `gⁱʲ_p` are jointly
smooth (`TauCeti.Manifold.contMDiffAt_chartInvGramMatrix_family`), and so are the vector fields
`∇ᵖ_{Fᵢ} Fⱼ`, by the Koszul formula
(`Bundle.ContMDiffRiemannianMetric.contMDiffOn_uncurry_leviCivitaConnection`). So the second
covariant derivatives along smooth vector fields are jointly smooth
(`CovariantDerivative.contMDiffOn_uncurry_secondCovariantDerivative_leviCivitaConnection`), and the
sum above gives the result
(`TauCeti.Manifold.contMDiffAt_roughLaplacian_of_contMDiffAt_secondCovariantDerivative`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 4 (the second covariant derivative) and Theorem 5.10 (the Koszul formula).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle FiberBundle Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP 1 P] {σ : Π y : M, V y}
  {g : P → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- **The second covariant derivatives of a smooth family of metrics are jointly smooth.** Let `u`
be an open set. If the inner products of the metrics `g_p` are jointly smooth in the parameter `p`
and the point on `P × u`, then for a smooth connection on `V`, a smooth section `σ` of `V`, and
vector fields `X` and `Y` which are smooth on `u`, the second covariant derivative `∇²σ(X, Y)`
formed with the Levi-Civita connection of `g_p` is jointly smooth on `P × u`. -/
theorem contMDiffOn_uncurry_secondCovariantDerivative_leviCivitaConnection
    {u : Set M} (hu : IsOpen u)
    (hg : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (univ ×ˢ u))
    (hσ : CMDiff ∞ (T% σ)) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff[u] ∞ (T% X)) (hY : CMDiff[u] ∞ (T% Y)) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : P × M ↦ TotalSpace.mk' F q.2
        (cov.secondCovariantDerivative (g q.1).leviCivitaConnection σ q.2 (X q.2) (Y q.2)))
      (univ ×ˢ u) := by
  have hsnd : ContMDiffOn (IP.prod I) I ∞ (Prod.snd : P × M → M) (univ ×ˢ u) := contMDiffOn_snd
  have hmaps : MapsTo (Prod.snd : P × M → M) (univ ×ˢ u) u := fun q hq ↦ hq.2
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  have hD := cov.contMDiff_covariantDerivative (n := ∞) hσ'
  -- `∇²σ(X, Y) = ∇_X (∇_Y σ) - ∇_{∇ᵖ_X Y} σ`, whose first term does not depend on the metric.
  have h₁ := (cov.contMDiffOn_apply hu hX (n := ∞) (by
    simpa using hD.contMDiffOn.clm_bundle_apply hY)).comp hsnd hmaps
  have hLC := ContMDiffRiemannianMetric.contMDiffOn_uncurry_leviCivitaConnection (n := ∞) le_rfl hu
    (by simpa using hg) (by simpa using hY)
  have h₂ := (hD.comp_contMDiffOn hsnd).clm_bundle_apply
    (hLC.clm_bundle_apply (hX.comp hsnd hmaps))
  refine (h₁.sub_sectionAlong h₂).congr fun q hq ↦ ?_
  rw [cov.secondCovariantDerivative_apply_of_mdifferentiableAt _ hσ
    ((hY.contMDiffAt (hu.mem_nhds hq.2)).mdifferentiableAt (by simp))]

/-- **The rough Laplacians of a smooth family of metrics are jointly smooth.** Let `g_p` be a family
of Riemannian metrics on `M` whose inner products are jointly smooth in the parameter `p` and the
point, and let `∇` be a smooth connection on `V`. For every section `σ` of `V`, the rough Laplacian
`(∇*∇ σ)(x)` formed with the metric `g_p` and its Levi-Civita connection is jointly smooth in
`(p, x)`; it is zero when `σ` is not smooth. -/
theorem contMDiff_uncurry_roughLaplacian_leviCivitaConnection
    (hg : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)))
    (σ : Π y : M, V y) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞ fun q : P × M ↦ TotalSpace.mk' F q.2
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g q.1).toRiemannianMetric⟩
      cov.roughLaplacian (g q.1).leviCivitaConnection σ q.2) := by
  by_cases hσ : CMDiff ∞ (T% σ)
  swap
  · refine ((contMDiff_zeroSection ℝ V).comp contMDiff_snd).congr fun q ↦ ?_
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g q.1).toRiemannianMetric⟩
    exact congrArg (TotalSpace.mk' F q.2) (roughLaplacian_of_not_contMDiff cov _ hσ q.2)
  -- Near each point, the rough Laplacian is a sum of second covariant derivatives along the chart
  -- frame, which are jointly smooth.
  exact fun q₀ ↦ contMDiffAt_roughLaplacian_of_contMDiffAt_secondCovariantDerivative
    (g := fun p ↦ (g p).toRiemannianMetric) (cov := fun _ ↦ cov)
    (covT := fun p ↦ (g p).leviCivitaConnection) (σ := fun _ ↦ σ) (hg q₀) fun X Y hX hY ↦
      (cov.contMDiffOn_uncurry_secondCovariantDerivative_leviCivitaConnection isOpen_univ
        hg.contMDiffOn hσ hX.contMDiffOn hY.contMDiffOn).contMDiffAt (by simp)

end CovariantDerivative

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {g : P → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

variable [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : P → CovariantDerivative I F V}
  [∀ p, CovariantDerivative.ContMDiffCovariantDerivative (cov p) ∞]

/-- **Joint smoothness of the rough Laplacian when the metric and the connection vary.** Let `g_p`
be Riemannian metrics on `M` whose inner products are jointly smooth in the parameter `p` and the
point, `∇ᵖ` a smooth family of connections on `V`, and `σ_p` a jointly smooth family of sections.
Then the rough Laplacians `(∇ᵖ*∇ᵖ σ_p)(x)`, formed with `g_p` and its Levi-Civita connection, are
jointly smooth in `(p, x)`. -/
theorem IsSmoothConnectionFamily.contMDiff_roughLaplacian_leviCivitaConnection
    (hcov : IsSmoothConnectionFamily IP cov)
    (hg : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)))
    {σ : P → Π x : M, V x} (hσ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2)) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞ fun q : P × M ↦ TotalSpace.mk' F q.2
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g q.1).toRiemannianMetric⟩
      (cov q.1).roughLaplacian (g q.1).leviCivitaConnection (σ q.1) q.2) :=
  hcov.contMDiff_roughLaplacian_of_contMDiff_metric
    (isSmoothConnectionFamily_leviCivitaConnection hg) (g := fun p ↦ (g p).toRiemannianMetric) hg hσ

end TauCeti.Manifold
