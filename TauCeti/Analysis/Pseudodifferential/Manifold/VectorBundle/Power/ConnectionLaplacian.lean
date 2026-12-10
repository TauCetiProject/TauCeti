/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Equivariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Isometry

/-!
# The spectral powers of an invariant positive connection Laplacian

Let `M` be a closed Riemannian manifold, `E` a smooth complex vector bundle over `M` with a
Hermitian metric whose real part is a smooth Riemannian metric, and `∇` a complex-linear metric
connection on `E`. Let `A` be the realization in `L²(E, dV)`, with domain `H²(M; E)`, of the
positive connection Laplacian `L = 1 + ∇*∇`, a strictly positive self-adjoint operator with compact
resolvent (`isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian` in the
namespace `CovariantDerivative`).

Let a group `G` act on `M` by smooth isometries and on `E` by fibrewise linear isometries `Φ`
mapping smooth sections to smooth sections, so that `G` acts on `L²(E, dV)` by the unitary
representation `Φ.lpSectionRepresentation`; the Riemannian volume is invariant
(`TauCeti.measurePreserving_smul_riemannianVolume`). If `∇` is invariant,
`∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`, then `L` commutes with the action
(`CovariantDerivative.id_add_complexSmoothRoughLaplacian_smul_section`), and so the spectral powers
of `A` are invariant. In the namespace `CovariantDerivative`:

* every negative power `A^{-s}` commutes with the representation
  (`commute_negPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`);
* the action preserves the domain `H^{2 s}(M; E)` of every positive power `A^s` and commutes with
  `A^s` there
  (`isEquivariant_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`).

These are the invariant powers `L^{1/2}` and `L^{-σ}` used to change the order of an equivariant
elliptic operator while keeping it equivariant. Haar averaging over a compact Lie group produces
smooth invariant connections
(`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`), not necessarily
metric or complex linear.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (`G`-invariant elliptic operators) and §9 (the normalization by `L^{1/2}`).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E)
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)

local instance instIsContinuousRiemannianBundleTangentSpaceConnectionLaplacianPower :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceConnectionLaplacianPower :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (Φ : IsometricBundleAction ℂ V E G)
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x u,
      mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hinv : ∀ (g : G) (σ : Π x : M, E x),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      (fun x ↦ TotalSpace.mk' V x (σ x)) → ∀ y,
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        ((Φ g y).toContinuousLinearMap.restrictScalars ℝ : E (g⁻¹ • y) →L[ℝ] E y) ∘L
          cov σ (g⁻¹ • y) ∘L
            mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (fun z : M ↦ g⁻¹ • z) y)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] in
include hG hinv in
/-- The positive connection Laplacian `1 + ∇*∇` of an invariant connection commutes with an action
by isometries of `M`, in the form taken by the equivariant spectral theory. -/
private theorem id_add_complexSmoothRoughLaplacian_smul_section_of_inner (g : G)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (LinearMap.id + cov.complexSmoothRoughLaplacian
      (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v y =
      Φ g y ((LinearMap.id + cov.complexSmoothRoughLaplacian
        (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ :
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u
        (g⁻¹ • y)) := by
  refine cov.id_add_complexSmoothRoughLaplacian_smul_section hJ
    (fun k z ↦ (Φ k z).toContinuousLinearMap) (fun k ↦ ?_) hinv g u v huv y
  simpa only [RiemannianIsometry.coe_constSMul] using
    (RiemannianIsometry.constSMul k (hG k)).isLocalRiemannianIsometry

include hE hcov hΦ hG hinv in
/-- **The negative powers of an invariant positive connection Laplacian are invariant.** On a
closed Riemannian manifold, let a group `G` act by isometries and on a Hermitian bundle `E` by
fibrewise linear isometries `Φ`, mapping smooth sections to smooth sections, and let `∇` be a
complex-linear metric connection on `E` invariant under the action. Then every negative power
`A^{-s}` of the realization `A` of `1 + ∇*∇` in `L²(E, dV)` commutes with the representation of
`G` on `L²(E, dV)`. -/
theorem commute_negPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (s : ℝ≥0) (g : G) :
    Commute ((sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
      hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).negPow
        (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
          hcov he ψ t ρ hρ b hψ hρψ)
        (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ) s)
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2 g) :=
  IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization Φ _
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ) hΦ
    (cov.id_add_complexSmoothRoughLaplacian_smul_section_of_inner hJ Φ hG hinv) _ _
    (cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov he
      ψ t ρ hρ b hψ hρψ) s g

include hE hcov hΦ hG hinv in
/-- **The positive powers of an invariant positive connection Laplacian are invariant.** On a
closed Riemannian manifold, let a group `G` act by isometries and on a Hermitian bundle `E` by
fibrewise linear isometries `Φ`, mapping smooth sections to smooth sections, and let `∇` be a
complex-linear metric connection on `E` invariant under the action. Then for every real `s ≥ 0`,
the representation of `G` on `L²(E, dV)` preserves the domain `H^{2 s}(M; E)` of the positive
power `A^s` of the realization `A` of `1 + ∇*∇`, and commutes with `A^s` there. -/
theorem isEquivariant_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (s : ℝ≥0) :
    ((sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).posPow
        (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
          hcov he ψ t ρ hρ b hψ hρψ)
        (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ) s).IsEquivariant
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2)
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2) :=
  IsSectionClassicalElliptic.isEquivariant_posPow_sectionChartSobolevRealization Φ _
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ) hΦ
    (cov.id_add_complexSmoothRoughLaplacian_smul_section_of_inner hJ Φ hG hinv) _ _
    (fun f ↦ (sq_nonneg _).trans
      (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hcov he ψ t ρ hρ b hψ hρψ f))
    (cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov he
      ψ t ρ hρ b hψ hρψ) s

end CovariantDerivative
