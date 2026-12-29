/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ContinuousFamily

/-!
# Powers of connection Laplacians depend continuously on the connection

Let `M` be a closed Riemannian manifold modelled on `ℝⁿ` and `E` a Hermitian vector bundle over `M`.
Let `∇^y` be complex-linear metric connections on `E`, indexed by a topological space `Y`, for
instance a compact set of parameters, and let `L_y = 1 + (∇^y)*∇^y` be the positive connection
Laplacians. The Riemannian metric of `M` and the Hermitian metric of `E` are fixed. Suppose that the
connections depend continuously on `y` in the `C^∞` topology: for every smooth vector field `X` and
every smooth section `σ`, the sections `∇^y_X σ` depend continuously on `y` for the topology
`ContMDiffSection.frameTopology`.

The realization of `L_y` in `L²(E, dV)` is self-adjoint with compact resolvent and bounded below by
`1`. This file shows that its spectral powers `L_y^{-s}`, `s ≥ 0`, extend from smooth sections to
isomorphisms `H^r(M; E) ≃ H^{r + 2 s}(M; E)` for every real `r`, with inverses extending `L_y^s`,
and that both depend continuously on `y` in the operator norm
(`TauCeti.Manifold.exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian`).

For every smooth section `u` the sections `L_y u` depend continuously on `y`
(`CovariantDerivative.continuous_complexSmoothRoughLaplacian_apply`), so the statement is the
theorem on powers of continuous families of elliptic differential operators
(`exists_continuous_negPow_posPow_of_mem_differentialOperators` in the namespace
`TauCeti.IsSectionClassicalElliptic`). No constant in it has to be uniform in `y`: ellipticity and
the lower bound `1` hold for each connection.

The hypothesis holds for `∇^y = D^{c y}` when `D^p` is a smooth family of connections, indexed by
the points `p` of a manifold (`TauCeti.Manifold.IsSmoothConnectionFamily`), and `c` is continuous
(`TauCeti.Manifold.IsSmoothConnectionFamily.continuous_alongVectorField_apply`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle ContMDiffSection CovariantDerivative MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace TauCeti.Manifold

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
  {Y : Type*} [TopologicalSpace Y] {cov : Y → CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [∀ y, ContMDiffCovariantDerivative (cov y) ∞]
  (hJ : ∀ (y : Y) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    cov y (Complex.I • ⇑σ) x v = Complex.I • cov y σ x v)

local instance instIsContinuousRiemannianBundleTangentSpaceConnectionLaplacianFamily :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceConnectionLaplacianFamily :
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

/-- **Powers of connection Laplacians depend continuously on the connection.** On a closed
Riemannian manifold `M`, let `∇^y` be complex-linear connections on a Hermitian bundle `E`, metric
for the real part of the Hermitian metric and indexed by a topological space, such that for every
smooth vector field `X` and every smooth section `σ` the sections `∇^y_X σ` depend continuously on
`y` in the `C^∞` topology `ContMDiffSection.frameTopology` of a covering family of smooth frames.
Let `A y` be the realization of `1 + ∇*∇`, `∇ = ∇^y`, in `L²(E, dV)`. For all real `s ≥ 0` and `r`
there are isomorphisms `L y : H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the spectral powers
`A_y^{-s}` from smooth sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹`
depend continuously on `y` in the operator norm. -/
theorem exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      ∀ y, (cov y).IsMetricCompatible)
    {o : Type*} (f : o → Trivialization V (π V E)) [∀ j, MemTrivializationAtlas (f j)]
    (U : o → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    (hc : letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
      ∀ (X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n,
          (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          Continuous fun y ↦ (cov y).alongVectorField X σ) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v =
            (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
              hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + (cov y).complexSmoothRoughLaplacian
                (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ y)) zero_le_two).negPow
            (isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
            (hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ) s
            (ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ hu,
        (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
              hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + (cov y).complexSmoothRoughLaplacian
                (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ y)) zero_le_two).posPow
            (isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
            (hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ) s
            ⟨ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u, hu⟩ =
            ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := isTopologicalAddGroup_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  obtain ⟨L, hneg, hpos, hL, hLs⟩ :=
    IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_mem_differentialOperators
      (m := 2) two_pos
      (fun y ↦ add_mem (differentialOperators_mono (Nat.zero_le 2)
          (mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl))
        ((cov y).complexSmoothRoughLaplacian_mem_differentialOperators_two _ (hJ y)))
      f U hU hcover (fun u ↦ continuous_const.add
        (continuous_complexSmoothRoughLaplacian_apply _ hJ f U hU hcover hc u))
      (fun y ↦ isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
        (cov y) _ (hJ y))
      (fun y ↦ isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
        (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
      (fun y ↦ hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
        (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
      (fun y f ↦ (sq_nonneg _).trans
        (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ f))
      (fun y ↦ ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot
        (cov y) (hJ y) hE (hcov y) he ψ t ρ hρ b hψ hρψ) s r
  exact ⟨L, hneg, fun y u v _ ↦ hpos y u v, hL, hLs⟩

end TauCeti.Manifold
