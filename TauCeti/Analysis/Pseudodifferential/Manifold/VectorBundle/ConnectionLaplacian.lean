/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Complex

/-!
# The connection Laplacian of a Hermitian bundle as a pseudodifferential operator

Let `M` be a manifold modelled on `ℝⁿ` with a smooth Riemannian metric, `E` a smooth complex vector
bundle over `M` and `∇` a complex-linear connection on `E`, so that the rough Laplacian `∇*∇` is a
complex-linear operator on the smooth sections (`CovariantDerivative.complexSmoothRoughLaplacian`).
This file places `∇*∇`, and the **positive connection Laplacian** `L = 1 + ∇*∇`, in the calculus of
classical pseudodifferential operators between bundles
(`TauCeti.sectionClassicalPseudodifferentialOperators`). On a closed manifold it shows that the
realization of `L` in `L²` is a strictly positive self-adjoint operator with compact resolvent, and
identifies the domains of its spectral powers with Sobolev spaces.

* `∇*∇` and `L` are classical pseudodifferential operators of order `2`
  (`complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators`),
  as complex differential operators of order at most `2`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators`).
* They are elliptic (`CovariantDerivative.isSectionClassicalElliptic_complexSmoothRoughLaplacian`,
  `CovariantDerivative.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian`): the
  principal symbol of both is `‖ξ‖² Id` in the Fourier convention
  (`CovariantDerivative.sectionClassicalPrincipalSymbol_complexSmoothRoughLaplacian`,
  `CovariantDerivative.sectionClassicalPrincipalSymbol_id_add_complexSmoothRoughLaplacian`), since
  the rough Laplacian is of Laplace type
  (`CovariantDerivative.isSectionLaplaceType_smoothRoughLaplacian`) and the ellipticity of a
  differential operator as a classical pseudodifferential operator is that of its geometric
  principal symbol (`TauCeti.isSectionClassicalElliptic_iff_isSectionElliptic`).

Now let `M` be closed, with Riemannian volume `dV`, and let `E` carry a Hermitian metric whose real
part is a smooth Riemannian metric, for which `∇` is metric. Read the Sobolev spaces `H^s(M; E)`
through chart and frame data whose cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`), and
let `A` be the realization of `L` in `L²(E, dV)` with domain `H²(M; E)`
(`TauCeti.sectionChartSobolevRealization`).

* The realization of `∇*∇` with domain `H²(M; E)` is self-adjoint
  (`isSelfAdjoint_sectionChartSobolevRealization_complexSmoothRoughLaplacian`), since `∇*∇` is a
  formally self-adjoint elliptic operator.
* `A` is self-adjoint with compact resolvent
  (`isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`,
  `hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`),
  since `L` is a formally self-adjoint elliptic operator of positive order
  (`CovariantDerivative.integral_inner_id_add_complexSmoothRoughLaplacian_left_eq_right`).
* `A` is bounded below by `1`: `‖f‖² ≤ re ⟪A f, f⟫` for `f` in its domain
  (`norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`).
  On a smooth section `u`, `re ⟪A u, u⟫ = ‖u‖² + re ∫ ⟪∇*∇ u, u⟫ dV` and the second term is
  nonnegative (`CovariantDerivative.re_integral_inner_complexSmoothRoughLaplacian_nonneg`); both
  sides are continuous on `H²(M; E)`, in which the smooth sections are dense. In particular `A` is
  injective (`ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot`).
  With ellipticity, these are the hypotheses of the theorems on spectral powers
  (`isSectionClassicalElliptic_and_isSelfAdjoint_id_add_complexSmoothRoughLaplacian`).
* So `A` has spectral powers `A^s`, and for every real `s ≥ 0` the domain of `A^s` is the Sobolev
  space `H^{2 s}(M; E)`
  (`domain_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`),
  by the identification of the domains of the powers of a strictly positive elliptic operator
  (`TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`). In
  particular `dom A^{1/2} = H¹(M; E)`.

## References

* P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index Theorem*, 2nd
  ed., CRC Press, 1995, §1.2 (operators of Laplace type) and §1.6 (the spectral theory of elliptic
  operators on a closed manifold).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`) and
  Chapter II, §10 (powers of positive elliptic operators).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace CovariantDerivative

/-! ### The rough Laplacian as a classical pseudodifferential operator -/

section Pseudodifferential

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E)
  [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)) [ContMDiffCovariantDerivative covT ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)

/-- **The rough Laplacian is a classical pseudodifferential operator of order `2`.** -/
theorem complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators :
    cov.complexSmoothRoughLaplacian covT hJ ∈ sectionClassicalPseudodifferentialOperators 2 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (cov.complexSmoothRoughLaplacian_mem_differentialOperators_two covT hJ)

/-- The positive connection Laplacian `1 + ∇*∇` is a classical pseudodifferential operator of
order `2`. -/
theorem id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators :
    LinearMap.id + cov.complexSmoothRoughLaplacian covT hJ ∈
      sectionClassicalPseudodifferentialOperators 2 :=
  id_add_mem_sectionClassicalPseudodifferentialOperators
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators covT hJ)
    (k := 2) (by norm_num)

variable [FiniteDimensional ℂ V]

/-- **The principal symbol of the rough Laplacian** is `σ₂(∇*∇)(x, ξ) = ‖ξ‖² Id` in the Fourier
convention, the norm being the one the metric induces on `T*ₓM`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_complexSmoothRoughLaplacian (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol 2 (cov.complexSmoothRoughLaplacian covT hJ) x ξ =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector, ContinuousLinearMap.opNorm_zero]
  have hsymb := sectionClassicalPrincipalSymbol_apply_of_mem_differentialOperators
    (cov.complexSmoothRoughLaplacian_mem_differentialOperators_two covT hJ) x hξ
  have hreal := (cov.isSectionLaplaceType_smoothRoughLaplacian covT).sectionPrincipalSymbol_apply
    BoundarylessManifold.isInteriorPoint ξ
  refine LinearMap.ext fun v ↦ ?_
  simp only [Nat.cast_ofNat, cov.restrictScalars_complexSmoothRoughLaplacian covT hJ] at hsymb
  -- As a real operator `∇*∇` is of Laplace type, with geometric symbol `-‖ξ‖² Id`.
  refine (hsymb v).trans ((congrArg (Complex.I ^ 2 • ·) (hreal v)).trans ?_)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Complex.I_sq, one_mul]
  module

/-- **The principal symbol of the positive connection Laplacian** `1 + ∇*∇` is `‖ξ‖² Id`, that of
the rough Laplacian, since the identity has order `0`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_id_add_complexSmoothRoughLaplacian (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol 2 (LinearMap.id + cov.complexSmoothRoughLaplacian covT hJ) x ξ =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [add_comm, sectionClassicalPrincipalSymbol_add_of_mem_sub_one,
    sectionClassicalPrincipalSymbol_complexSmoothRoughLaplacian]
  exact sectionClassicalPseudodifferentialOperators_le 1 (by norm_num)
    id_mem_sectionClassicalPseudodifferentialOperators

/-- **The rough Laplacian is elliptic.** Its principal symbol of order `2` is `‖ξ‖² Id` in the
Fourier convention, invertible at every nonzero covector. -/
theorem isSectionClassicalElliptic_complexSmoothRoughLaplacian :
    IsSectionClassicalElliptic 2 (cov.complexSmoothRoughLaplacian covT hJ) := by
  -- As a real operator it is the rough Laplacian, which is of Laplace type.
  have h := (isSectionClassicalElliptic_iff_isSectionElliptic
    (cov.complexSmoothRoughLaplacian_mem_differentialOperators_two covT hJ)).2 <| by
      convert (cov.isSectionLaplaceType_smoothRoughLaplacian covT).isSectionElliptic using 2
      exact cov.restrictScalars_complexSmoothRoughLaplacian covT hJ
  simpa using h

/-- **The positive connection Laplacian `1 + ∇*∇` is elliptic.** It differs from the rough
Laplacian by an operator of order `0`. -/
theorem isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian :
    IsSectionClassicalElliptic 2 (LinearMap.id + cov.complexSmoothRoughLaplacian covT hJ) :=
  (cov.isSectionClassicalElliptic_complexSmoothRoughLaplacian covT hJ).id_add (k := 1) (by norm_num)

end Pseudodifferential

/-! ### The positive connection Laplacian in `L²` -/

section Realization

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

local instance instIsContinuousRiemannianBundleTangentSpaceConnectionLaplacian :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceConnectionLaplacian :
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

include hE hcov in
/-- The realization of the rough Laplacian `∇*∇` in `L²(E, dV)` with domain `H²(M; E)` is
symmetric, for a complex-linear connection on a Hermitian bundle over a closed Riemannian manifold
that is metric for the real part of the Hermitian metric. -/
theorem isFormalAdjoint_sectionChartSobolevRealization_complexSmoothRoughLaplacian :
    (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ
      (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).IsFormalAdjoint
      (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ
        hρψ he ψ t ρ hρ b hψ hρψ
        (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
        zero_le_two) :=
  isFormalAdjoint_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.integral_inner_complexSmoothRoughLaplacian_left_eq_right hJ hE hcov)

include hE hcov in
/-- **The realization of `∇*∇` is self-adjoint.** On a closed Riemannian manifold, for a
complex-linear connection on a Hermitian bundle that is metric for the real part of the Hermitian
metric, the realization of the rough Laplacian `∇*∇` in `L²(E, dV)` with domain the Sobolev space
`H²(M; E)` is self-adjoint. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_complexSmoothRoughLaplacian :
    IsSelfAdjoint (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t
      ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two) := by
  have hLe := cov.isSectionClassicalElliptic_complexSmoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  exact hLe.isSelfAdjoint_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ zero_le_two hE
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.integral_inner_complexSmoothRoughLaplacian_left_eq_right hJ hE hcov)

include hE hcov in
/-- **The realization of `1 + ∇*∇` is self-adjoint.** On a closed Riemannian manifold, for a
complex-linear connection on a Hermitian bundle that is metric for the real part of the Hermitian
metric, the realization of `L = 1 + ∇*∇` in `L²(E, dV)` with domain the Sobolev space `H²(M; E)` is
self-adjoint. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian :
    IsSelfAdjoint (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t
      ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two) := by
  have hLe := cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  exact hLe.isSelfAdjoint_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ zero_le_two hE
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.integral_inner_id_add_complexSmoothRoughLaplacian_left_eq_right hJ hE hcov)

include hE hcov in
/-- **The realization of `1 + ∇*∇` has compact resolvent.** -/
theorem hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian :
    (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).HasCompactResolvent := by
  have hLe := cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  exact hLe.hasCompactResolvent_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ hE
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    two_pos (cov.integral_inner_id_add_complexSmoothRoughLaplacian_left_eq_right hJ hE hcov)

include hE hcov in
/-- **The realization of `1 + ∇*∇` is bounded below by `1`**: `‖f‖² ≤ re ⟪L f, f⟫` for every `f`
in its domain `H²(M; E)`. For a smooth section `u`, `re ⟪L u, u⟫ = ‖u‖² + re ∫ ⟪∇*∇ u, u⟫ dV`
with a nonnegative second term, and the smooth sections are dense in `H²(M; E)`. -/
theorem norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (f : (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ
      hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).domain) :
    ‖(f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))‖ ^ 2 ≤
      RCLike.re ⟪sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
        hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
          cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
        zero_le_two f,
        (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ :=
  norm_sq_le_re_inner_sectionChartSobolevRealization_id_add zero_le_two
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.re_integral_inner_complexSmoothRoughLaplacian_nonneg hJ hE hcov) f

include hE hcov in
/-- **The realization of `1 + ∇*∇` is injective**, being bounded below by `1`. -/
theorem ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot :
    (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).ker = ⊥ :=
  ker_sectionChartSobolevRealization_id_add zero_le_two
    (cov.complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.re_integral_inner_complexSmoothRoughLaplacian_nonneg hJ hE hcov)

include hE hcov in
/-- **The spectral hypotheses for `1 + ∇*∇`.** `P = 1 + ∇*∇` is an elliptic classical operator of
order `2`, and its realization `A` in `L²(E, dV)` with domain `H²(M; E)` is self-adjoint with
compact resolvent, satisfies `0 ≤ re ⟪A f, f⟫` on its domain, and is injective. These are the
hypotheses of the theorems on the spectral powers of elliptic operators. -/
theorem isSectionClassicalElliptic_and_isSelfAdjoint_id_add_complexSmoothRoughLaplacian :
    let P := LinearMap.id +
      cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
    let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ P zero_le_two
    (P ∈ sectionClassicalPseudodifferentialOperators 2 ∧ IsSectionClassicalElliptic 2 P) ∧
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
      (∀ f : A.domain, 0 ≤ RCLike.re
        ⟪A f, (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ) ∧
      A.ker = ⊥ :=
  ⟨⟨cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ,
      cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ⟩,
    cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE hcov
      he ψ t ρ hρ b hψ hρψ,
    cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
      hcov he ψ t ρ hρ b hψ hρψ,
    fun f ↦ (sq_nonneg _).trans
      (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hcov he ψ t ρ hρ b hψ hρψ f),
    cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov he
      ψ t ρ hρ b hψ hρψ⟩

include hE hcov in
/-- **The Sobolev domains of the powers of `1 + ∇*∇`.** On a closed Riemannian manifold, let `∇`
be a complex-linear connection on a Hermitian bundle `E`, metric for the real part of the Hermitian
metric, and let `L` be the realization of `1 + ∇*∇` in `L²(E, dV)`, a strictly positive self-adjoint
operator with compact resolvent. For every real `s ≥ 0`, the domain of the spectral power `L^s` is
the Sobolev space `H^{2 s}(M; E)`. -/
theorem domain_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (s : ℝ≥0) :
    ((sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).posPow
        (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
          hcov he ψ t ρ hρ b hψ hρψ)
        (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ) s).domain =
      LinearMap.range (sectionChartSobolevToLpSection
        (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b
        hasSmoothPositiveDensity_riemannianVolume hψ hρψ (mul_nonneg s.coe_nonneg zero_le_two) :
        sectionChartSobolevSpace he ψ t ρ hρ b (s * 2) →ₗ[ℂ]
          LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) := by
  have hLe := cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  exact hLe.domain_posPow_sectionChartSobolevRealization _ _ (fun f ↦ (sq_nonneg _).trans
      (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hcov he ψ t ρ hρ b hψ hρψ f))
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov he
      ψ t ρ hρ b hψ hρψ) s

end Realization

end CovariantDerivative
