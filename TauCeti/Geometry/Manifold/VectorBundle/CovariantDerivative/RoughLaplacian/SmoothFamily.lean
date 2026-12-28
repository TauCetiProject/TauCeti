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
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Rough Laplacians of smooth families of connections

Let `∇ᵖ` be a smooth family of connections on a vector bundle `V → M`
(`TauCeti.Manifold.IsSmoothConnectionFamily`) and `∇ᵀᵖ` a smooth family of connections on the
tangent bundle, both indexed by the points `p` of a manifold `P`. This file shows that the second
covariant derivative

`∇²σ(X, Y) = ∇ᵖ_X (∇ᵖ_Y σ) - ∇ᵖ_{∇ᵀᵖ_X Y} σ`

of jointly smooth families `σ_p`, `X_p`, `Y_p` is jointly smooth in the parameter and the point of
`M`, and so is the rough Laplacian `∇ᵖ*∇ᵖ σ_p = -tr_g ∇²σ_p` for a fixed smooth Riemannian metric
`g`. So the operators `∇ᵖ*∇ᵖ` form a smooth family of differential operators: applied to a fixed
smooth section, they give sections that are jointly smooth in `p` and the point. The same holds for
the positive connection Laplacians `1 + ∇ᵖ*∇ᵖ` of complex-linear connections on a complex bundle.

Near a point of `M`, `∇ᵖ*∇ᵖ σ = -∑ᵢⱼ gⁱʲ ∇²σ(Fᵢ, Fⱼ)` for the chart frame `Fᵢ` and the inverse
`gⁱʲ` of its Gram matrix, neither of which depends on the parameter.

## Main results

* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative`: joint smoothness
  of the second covariant derivative.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_roughLaplacian`: joint smoothness of the
  rough Laplacian.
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

/-- **Joint smoothness of the second covariant derivative.** For smooth families `∇ᵖ` of connections
on `V` and `∇ᵀᵖ` of connections on the tangent bundle, and jointly smooth families `σ_p` of sections
and `X_p`, `Y_p` of vector fields, the sections `∇²σ_p(X_p, Y_p)` are jointly smooth in the
parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative
    (hcov : IsSmoothConnectionFamily J cov) (hcovT : IsSmoothConnectionFamily J covT)
    {σ : P → Π x : M, V x}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2))
    {X Y : P → Π x : M, TangentSpace I x}
    (hX : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (X q.1 q.2))
    (hY : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (Y q.1 q.2)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ fun q : P × M ↦ TotalSpace.mk' F q.2
      ((cov q.1).secondCovariantDerivative (covT q.1) (σ q.1) q.2 (X q.1 q.2) (Y q.1 q.2)) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hslice (p : P) : ContMDiff I (J.prod I) ∞ fun x : M ↦ (p, x) :=
    contMDiff_const.prodMk contMDiff_id
  refine ((hcov.contMDiff_apply_family hX (σ := fun p x ↦ cov p (σ p) x (Y p x))
    (hcov.contMDiff_apply_family hY hσ)).sub_sectionAlong
    (hcov.contMDiff_apply_family (X := fun p x ↦ covT p (Y p) x (X p x))
      (hcovT.contMDiff_apply_family hX hY) hσ)).congr fun q ↦ ?_
  rw [(cov q.1).secondCovariantDerivative_apply (covT q.1) (hσ.comp (hslice q.1)) q.2
    (hY.comp (hslice q.1))]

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
      fun q : P × M ↦ TotalSpace.mk' F q.2 ((cov q.1).roughLaplacian (covT q.1) (σ q.1) q.2) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro q₀
  let e := trivializationAt E (TangentSpace I) q₀.2
  have hx : q₀.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) q₀.2
  -- Smooth vector fields that agree with the chart frame near the point.
  obtain ⟨G, hG, hGe⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞)
    (Module.finBasis ℝ E) le_rfl hx
  have hterm (i j) : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ (fun q : P × M ↦
      TotalSpace.mk' F q.2 (-chartInvGramMatrix (I := I) q₀.2 q.2 i j •
        (cov q.1).secondCovariantDerivative (covT q.1) (σ q.1) q.2 (G i q.2) (G j q.2))) q₀ :=
    (((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) q₀.2 i j).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).neg.comp q₀ contMDiffAt_snd).smul_totalSpace
      (hcov.contMDiff_secondCovariantDerivative hcovT hσ (X := fun _ ↦ G i) (Y := fun _ ↦ G j)
        ((hG i).comp contMDiff_snd) ((hG j).comp contMDiff_snd) q₀)
  refine (ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ _ contMDiffAt_snd fun i _ ↦
    ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ _ contMDiffAt_snd fun j _ ↦
      hterm i j).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (hGe.and (e.open_baseSet.mem_nhds hx))]
    with q ⟨hq, hqe⟩
  rw [roughLaplacian_eq_neg_sum_chartDualFrame (cov q.1) (covT q.1) q₀.2 (by simpa [e] using hqe)]
  simp [chartDualFrame_apply, chartLocalFrame_def, hq, e]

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
