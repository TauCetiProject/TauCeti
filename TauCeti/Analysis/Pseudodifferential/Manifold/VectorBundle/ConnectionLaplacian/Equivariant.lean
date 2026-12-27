/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Topology.VectorBundle.LinearAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.LinearAction
import TauCeti.Topology.VectorBundle.LinearAction.RestrictScalars

/-!
# Equivariant nonnegative Laplacians for compact Lie group actions

Let a compact Lie group `G` act smoothly on a closed manifold `M` and on a complex vector bundle
`E` over `M`, by fibrewise complex-linear maps `Φ g y : E (g⁻¹ • y) → E y` preserving a smooth
Hermitian metric. The equivariant spectral theory of elliptic operators on `E` (invariant
fractional powers, change of order at constant equivariant index) needs a `G`-invariant smooth
positive density on `M` and a positive elliptic operator on `Γ(E)` which is formally self-adjoint
for that density, commutes with `G` and has a scalar principal symbol, so that composing with its
powers changes the symbol of an operator only by a positive factor. This file shows that such a pair
always exists, so that no invariant metric or connection has to be assumed.

The density is the Riemannian volume of a `G`-invariant metric on `M`
(`TauCeti.of_forall_riemannianBundle_inner_mfderiv`), and the operator is the rough Laplacian
`N = ∇*∇` of a `G`-invariant complex-linear metric connection `∇` on `E`, both obtained by Haar
averaging
(`exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul_and_smul_section`, in the
namespace `TauCeti.LinearBundleAction`). Since `N` is nonnegative, `1 + N` is strictly positive
(`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`), and it is again elliptic
(`TauCeti.IsSectionClassicalElliptic.id_add`) and commutes with `G`.

## Main results

* `TauCeti.LinearBundleAction.exists_measurePreserving_smul_and_isSectionClassicalElliptic_two`:
  the existence of an invariant smooth positive density and an equivariant, formally self-adjoint,
  nonnegative elliptic operator of order `2` whose principal symbol is a positive scalar.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (`G`-invariant metrics and elliptic operators, for `G` compact).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.LinearBundleAction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G] [T2Space G] [MulAction G M]

/-- **Equivariant nonnegative elliptic operators exist.** Let a compact Lie group `G` act smoothly
on a smooth complex vector bundle `E` of finite rank over a closed manifold `M`, by fibrewise
complex-linear maps `Φ` preserving a Hermitian metric whose real part is a smooth Riemannian
metric. Then there are a finite `G`-invariant measure `μ` on `M` with a smooth positive density and
an elliptic differential operator `N` of order `2` on the smooth sections of `E` whose principal
symbol is a positive scalar at nonzero covectors, which is formally self-adjoint and nonnegative
for `μ` and commutes with the action of `G`: if `v = g • u`, that is `v y = Φ g y (u (g⁻¹ • y))`,
then `N v = g • N u`. -/
theorem exists_measurePreserving_smul_and_isSectionClassicalElliptic_two
    (Φ : LinearBundleAction ℂ V E G)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hΦ : ContMDiff (IG.prod (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun q : G × TotalSpace V E ↦
        TotalSpace.mk' V (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (hnorm : ∀ (g : G) (y : M) (u : E (g⁻¹ • y)), ‖Φ g y u‖ = ‖u‖) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ HasSmoothPositiveDensity (CoordinateSpace n) μ ∧
      (∀ g : G, MeasurePreserving (g • ·) μ μ) ∧
      ∃ N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        N ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ 2 ∧
        IsSectionClassicalElliptic 2 N ∧
        (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
          (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧
            ∀ x ξ, sectionClassicalPrincipalSymbol 2 N x ξ = (w x ξ : ℂ) • LinearMap.id) ∧
        (∀ u v, ∫ x, ⟪N u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, N v x⟫_ℂ ∂μ) ∧
        (∀ u, 0 ≤ RCLike.re (∫ x, ⟪N u x, u x⟫_ℂ ∂μ)) ∧
        ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Φ g y (N u (g⁻¹ • y)) := by
  -- The action on the base is smooth, being the projection of the action on the total space.
  have hsymm := (Φ.restrictScalars ℝ).contMDiff_inv_smul_of_contMDiff (n := ∞)
    (by simpa using hΦ)
  have : ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M := by
    constructor
    simpa [Function.comp_def] using
      hsymm.comp (contMDiff_snd.prodMk ((contMDiff_inv IG ∞).comp contMDiff_fst))
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have := ContMDiffSMul.contMDiffConstSMul IG (I' := 𝓘(ℝ, CoordinateSpace n)) (G := G) (M := M)
    (n := ∞)
  -- Fix an invariant Riemannian metric on `M` and an invariant connection on `E`.
  refine of_forall_riemannianBundle_inner_mfderiv (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) IG G
    fun hG ↦ ?_
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨cov, hcov, hmet, hI, hinv⟩ :=
    Φ.exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul_and_smul_section
      hE hΦ hnorm
  have hJ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :
      cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v :=
    hI (σ.contMDiff.mdifferentiable (by simp) x) v
  refine ⟨riemannianVolume 𝓘(ℝ, CoordinateSpace n) M, inferInstance,
    hasSmoothPositiveDensity_riemannianVolume,
    fun g ↦ measurePreserving_smul_riemannianVolume g (hG g),
    cov.complexSmoothRoughLaplacian
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ,
    cov.complexSmoothRoughLaplacian_mem_differentialOperators_two _ hJ,
    cov.isSectionClassicalElliptic_complexSmoothRoughLaplacian _ hJ,
    ⟨fun _ ξ ↦ ‖ξ‖ ^ 2, fun _ ξ hξ ↦ pow_pos ((norm_pos_iff (a := ξ)).2 hξ) 2,
      cov.sectionClassicalPrincipalSymbol_complexSmoothRoughLaplacian _ hJ⟩,
    cov.integral_inner_complexSmoothRoughLaplacian_left_eq_right hJ hE hmet,
    cov.re_integral_inner_complexSmoothRoughLaplacian_nonneg hJ hE hmet, fun g u v huv y ↦ ?_⟩
  refine cov.complexSmoothRoughLaplacian_smul_section hJ (fun k z ↦ (Φ k z : _ →L[ℂ] _))
    (fun k ↦ ?_) (fun k σ hσ z ↦ hinv k (hσ.mdifferentiable (by simp) _)) g u v huv y
  simpa only [RiemannianIsometry.coe_constSMul] using
    (RiemannianIsometry.constSMul k (hG k)).isLocalRiemannianIsometry

end TauCeti.LinearBundleAction
