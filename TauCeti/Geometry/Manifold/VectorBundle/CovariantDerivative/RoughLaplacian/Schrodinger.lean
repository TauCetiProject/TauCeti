/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator

/-!
# The smooth bundle Schrödinger operator

Adding a smooth fibrewise endomorphism to the connection Laplacian preserves its
principal symbol. A symmetric endomorphism preserves formal self-adjointness for the
Riemannian volume. On a trivial real line the operator is `-Δ + q`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

open CovariantDerivative (leviCivitaConnection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : CovariantDerivative I F V} [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {K : Π x : M, V x →L[ℝ] V x}
  (hK : CMDiff ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x : M ↦ V x →L[ℝ] V x) x (K x)))

local notation "S" => Cₛ^∞⟮I; F, V⟯
local notation "DO" => differentialOperators ℝ C^∞⟮I, M; ℝ⟯ S S

/-- Multiplication of smooth sections by a smooth fibrewise endomorphism. -/
def smoothPotential : S →ₗ[ℝ] S where
  toFun s := ⟨fun x ↦ K x (s x), hK.clm_bundle_apply s.contMDiff⟩
  map_add' s t := ContMDiffSection.ext fun x ↦ map_add (K x) (s x) (t x)
  map_smul' c s := ContMDiffSection.ext fun x ↦ map_smul (K x) c (s x)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffVectorBundle ∞ F V I] in
@[simp]
theorem smoothPotential_apply (s : S) (x : M) : smoothPotential hK s x = K x (s x) := by
  unfold smoothPotential
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffVectorBundle ∞ F V I] in
/-- A smooth bundle endomorphism acts as a differential operator of order zero. -/
theorem smoothPotential_mem_differentialOperators_zero : smoothPotential hK ∈ DO 0 := by
  refine mem_differentialOperators_zero_iff.2 fun f s ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smoothPotential_apply, ContMDiffSection.smul_apply, map_smul]

variable (cov)

/-- The smooth Schrödinger operator `∇*∇ + K`, as a differential operator of order two. -/
def smoothSchrodinger : DO 2 :=
  ⟨cov.smoothRoughLaplacian (leviCivitaConnection I M) + smoothPotential hK,
    add_mem (cov.smoothRoughLaplacian_mem_differentialOperators_two _)
      (differentialOperators_le_succ 1 (differentialOperators_le_succ 0
        (smoothPotential_mem_differentialOperators_zero hK)))⟩

/-- Pointwise expression of the smooth bundle Schrödinger operator. -/
@[simp]
theorem smoothSchrodinger_apply (s : S) (x : M) :
    (smoothSchrodinger cov hK : S →ₗ[ℝ] S) s x =
      cov.roughLaplacian (leviCivitaConnection I M) s x + K x (s x) := by
  simp only [smoothSchrodinger, LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
    CovariantDerivative.smoothRoughLaplacian_apply, smoothPotential_apply]

section Trivial

variable {K₀ : Π x : M, Trivial M ℝ x →L[ℝ] Trivial M ℝ x}
  (hK₀ : CMDiff ∞ (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
    (E := fun x : M ↦ Trivial M ℝ x →L[ℝ] Trivial M ℝ x) x (K₀ x)))

/-- On the trivial real line with the flat connection, a scalar potential gives
the negative Laplace–Beltrami operator plus multiplication. -/
theorem smoothSchrodinger_trivial_apply (q : M → ℝ)
    (hq : ∀ x (v : Trivial M ℝ x), K₀ x v = q x * v)
    (s : Cₛ^∞⟮I; ℝ, Trivial M ℝ⟯) (x : M) :
    (smoothSchrodinger (CovariantDerivative.trivial ℝ) hK₀ :
      Cₛ^∞⟮I; ℝ, Trivial M ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, Trivial M ℝ⟯) s x =
      -Manifold.laplaceBeltrami I (fun y ↦ (s y : ℝ)) x + q x * s x := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (s y : ℝ)) := by
    intro y
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using s.contMDiff y
  rw [smoothSchrodinger_apply, CovariantDerivative.roughLaplacian_trivial hs, hq]

end Trivial

variable [FiniteDimensional ℝ F]

/-- The smooth Schrödinger operator has Laplace type with leading scale one. -/
theorem isSectionLaplaceType_smoothSchrodinger :
    IsSectionLaplaceType (smoothSchrodinger cov hK) 1 := by
  let P : DO 2 := ⟨cov.smoothRoughLaplacian (leviCivitaConnection I M),
    cov.smoothRoughLaplacian_mem_differentialOperators_two _⟩
  have hK₁ : smoothPotential hK ∈ DO 1 :=
    differentialOperators_le_succ 0 (smoothPotential_mem_differentialOperators_zero hK)
  let Q : DO 2 := ⟨smoothPotential hK, differentialOperators_le_succ 1 hK₁⟩
  exact (show IsSectionLaplaceType P 1 from
    cov.isSectionLaplaceType_smoothRoughLaplacian _).add_of_mem_differentialOperators_one
      (Q := Q) hK₁

variable [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ F V]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- The smooth Schrödinger operator is formally self-adjoint for a metric connection
and a symmetric potential. -/
theorem isFormalAdjoint_smoothSchrodinger_self (hcov : cov.IsMetricCompatible)
    (hsymm : ∀ x (v w : V x), ⟪K x v, w⟫_ℝ = ⟪v, K x w⟫_ℝ) :
    (smoothSchrodinger cov hK : S →ₗ[ℝ] S).IsFormalAdjoint
      (smoothSchrodinger cov hK : S →ₗ[ℝ] S) (riemannianVolume I M) := by
  let : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hL := hcov.isFormalAdjoint_smoothRoughLaplacian
  have hP : (smoothPotential hK).IsFormalAdjoint (smoothPotential hK) (riemannianVolume I M) := by
    refine LinearMap.isFormalAdjoint_iff.2 fun s t _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    simpa only [smoothPotential_apply] using hsymm x (s x) (t x)
  have hLs := tsupport_differentialOperators_section_apply_subset
    (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection I M))
  have hPs := tsupport_differentialOperators_section_apply_subset
    (smoothPotential_mem_differentialOperators_zero hK)
  simpa only [smoothSchrodinger] using hL.add hP hLs hPs hLs hPs

end TauCeti
