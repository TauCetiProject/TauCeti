/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Powers of connection Laplacians depend continuously on the connection

Let `M` be a closed Riemannian manifold modelled on `ℝⁿ` and `E` a Hermitian vector bundle over `M`.
Let `∇ᵖ` be a smooth family of complex-linear connections on `E`
(`CovariantDerivative.IsSmoothFamily`), indexed by the points `p` of a real normed space `Q`, and
let `L_p = 1 + ∇ᵖ*∇ᵖ` be the positive connection Laplacians. The Riemannian metric of `M` and the
Hermitian metric of `E` are fixed.

* For every smooth section `u` the sections `L_p u` are jointly smooth in `p` and the point of `M`
  (`CovariantDerivative.IsSmoothFamily.contMDiff_id_add_complexSmoothRoughLaplacian`).
* The extensions `L_p : H^r(M; E) → H^{r - 2}(M; E)` depend continuously on `p` in the operator
  norm, for every real `r`
  (`continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian` in the namespace
  `CovariantDerivative.IsSmoothFamily`).
* Let `c : Y → Q` be a continuous family of parameters, for instance the inclusion of a compact set,
  for which every `∇^{c y}` is a metric connection. The realization of `L_{c y}` in `L²(E, dV)` is
  then self-adjoint with compact resolvent and bounded below by `1`, and its spectral powers
  `L_{c y}^{-s}`, `s ≥ 0`, extend from smooth sections to isomorphisms
  `H^r(M; E) ≃ H^{r + 2 s}(M; E)` for every real `r`, with inverses extending `L_{c y}^s`. Both
  depend continuously on `y` in the operator norm
  (`exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian` in the namespace
  `CovariantDerivative.IsSmoothFamily`).

The last statement is the general theorem on powers of continuous families of elliptic operators
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow`). No constant in it has to be
uniform in `y`: ellipticity and the lower bound `1` hold for each connection.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace CovariantDerivative

/-! ### Joint smoothness -/

section JointSmoothness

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
  {cov : P → _root_.CovariantDerivative I V E} [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
  {covT : P → _root_.CovariantDerivative I EM (TangentSpace I : M → Type _)}
  [∀ p, ContMDiffCovariantDerivative (covT p) ∞]

/-- For smooth families `∇ᵖ` of complex-linear connections on `E` and `∇ᵀᵖ` of connections on the
tangent bundle, and a smooth section `u`, the sections `(1 + ∇ᵖ*∇ᵖ) u` are jointly smooth in the
parameter and the point of `M`. -/
theorem IsSmoothFamily.contMDiff_id_add_complexSmoothRoughLaplacian (hcov : IsSmoothFamily J cov)
    (hcovT : IsSmoothFamily J covT)
    (hJ : ∀ (p : P) (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
      cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v) (u : Cₛ^∞⟮I; V, E⟯) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, V)) ∞ fun q : P × M ↦ TotalSpace.mk' V q.2
      ((LinearMap.id + (cov q.1).complexSmoothRoughLaplacian (covT q.1) (hJ q.1) :
        Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) u q.2) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hu : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, V)) ∞
      fun q : P × M ↦ TotalSpace.mk' V q.2 (u q.2) := u.contMDiff.comp contMDiff_snd
  simpa using hu.add_sectionAlong (hcov.contMDiff_roughLaplacian hcovT (σ := fun _ ↦ u) hu)

end JointSmoothness

/-! ### Continuity of the powers -/

section Powers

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
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {cov : Q → _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
  (hs : IsSmoothFamily 𝓘(ℝ, Q) cov)
  (hJ : ∀ (p : Q) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    cov p (Complex.I • ⇑σ) x v = Complex.I • cov p σ x v)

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

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
include hs hψ hρψ in
/-- **Continuity of connection Laplacians on the Sobolev scale.** For a smooth family `∇ᵖ` of
complex-linear connections, the extensions `H^r(M; E) → H^{r - 2}(M; E)` of `1 + ∇ᵖ*∇ᵖ` depend
continuously on `p` in the operator norm, for every real `r`. -/
theorem IsSmoothFamily.continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian
    (r : ℝ) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (LinearMap.id + (cov p).complexSmoothRoughLaplacian
        (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ p)) r (r - 2) :=
  continuous_sectionChartSobolevExtension_of_mem_differentialOperators (m := 2)
    (fun p ↦ add_mem (differentialOperators_mono (Nat.zero_le 2)
        (mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl))
      ((cov p).complexSmoothRoughLaplacian_mem_differentialOperators_two _ (hJ p)))
    (hs.contMDiff_id_add_complexSmoothRoughLaplacian (isSmoothFamily_const _) hJ) hψ hρψ
    (by norm_num)

include hs in
/-- **Powers of connection Laplacians depend continuously on the connection.** On a closed
Riemannian manifold `M`, let `∇ᵖ` be a smooth family of complex-linear connections on a Hermitian
bundle `E`, with parameter `p` in a real normed space, and let `c` be a continuous map from a
topological space `Y` to the parameters such that every `∇^{c y}` is metric for the real part of the
Hermitian metric. Let `A y` be the realization of `1 + ∇*∇`, `∇ = ∇^{c y}`, in `L²(E, dV)`. For all
real `s ≥ 0` and `r` there are isomorphisms `L y : H^r(M; E) ≃ H^{r + 2 s}(M; E)` that extend the
spectral powers `A_y^{-s}` from smooth sections and whose inverses extend `A_y^s`, and both `L y`
and `(L y)⁻¹` depend continuously on `y` in the operator norm. -/
theorem IsSmoothFamily.exists_continuous_negPow_posPow_id_add_complexSmoothRoughLaplacian
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {Y : Type*} [TopologicalSpace Y] {c : Y → Q} (hc : Continuous c)
    (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      ∀ y, (cov (c y)).IsMetricCompatible) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v =
            (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
              hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + (cov (c y)).complexSmoothRoughLaplacian
                (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ (c y))) zero_le_two).negPow
            (isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
            (hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ) s
            (ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ hu,
        (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
              hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + (cov (c y)).complexSmoothRoughLaplacian
                (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) (hJ (c y))) zero_le_two).posPow
            (isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
            (hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
              (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ) s
            ⟨ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u, hu⟩ =
            ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * 2) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  obtain ⟨L, hneg, hpos, hL, hLs⟩ := IsSectionClassicalElliptic.exists_continuous_negPow_posPow
    two_pos
    (fun y ↦ isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
      (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
    (fun y ↦ hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
      (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
    (fun y f ↦ (sq_nonneg _).trans
      (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
        (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ f))
    (fun y ↦ ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot
      (cov (c y)) (hJ (c y)) hE (hcov y) he ψ t ρ hρ b hψ hρψ)
    (fun y ↦ id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators
      (cov (c y)) _ (hJ (c y)))
    (fun y ↦ isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
      (cov (c y)) _ (hJ (c y)))
    (fun r ↦ (hs.continuous_sectionChartSobolevExtension_id_add_complexSmoothRoughLaplacian
      hJ he ψ t ρ hρ b hψ hρψ r).comp hc) s r
  exact ⟨L, hneg, fun y u v _ ↦ hpos y u v, hL, hLs⟩

end Powers

end CovariantDerivative
