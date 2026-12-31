/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealCokernel
import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Poincare

/-!
# The Laplacian `∇*∇'` of two nearby connections

Let `∇` and `∇'` be smooth metric connections on a Riemannian vector bundle `V` over a Riemannian
manifold `M`. The operator `∇*∇'` on the smooth sections of `V` has the principal symbol of the
rough Laplacian `∇*∇`, so it is of Laplace type, and its formal adjoint is `∇'*∇`. It is the
linearization of the Coulomb gauge condition: a one-form `α` can be moved by some `∇'u` into the
kernel of `∇*` exactly when `∇*∇' u = -∇*α` has a solution.

Suppose that `M` is closed and that `∇' - ∇`, a one-form with values in the endomorphisms of `V`, is
uniformly small. Then the kernel of `∇'*∇` is the space of `∇`-parallel sections. Indeed, let
`∇'*∇ζ = 0`, and let `τ` be the difference of `ζ` and its parallel part, so that `∇τ = ∇ζ`. Then
`∇'τ` is orthogonal to `∇ζ`, and it differs from `∇ζ` by `(∇' - ∇)τ`, which is small relative to
`∇ζ` by the Poincaré inequality. Hence, by the Fredholm alternative, `∇*∇'u = f` has a smooth
solution exactly when `f` is orthogonal to the `∇`-parallel sections, the same condition as for the
rough Laplacian of `∇`. In particular every one-form is the sum of one in the kernel of `∇*` and one
of the form `∇'u`.

The kernel of `∇*∇'` itself need not consist of parallel sections, but it does if `∇*∇'` vanishes on
the `∇`-parallel sections.

## Main results

In the namespace `CovariantDerivative`:

* `isSectionLaplaceType_smoothFormalAdjoint_comp_smoothCovariantDerivative`: `∇*∇'` is of Laplace
  type.

In the namespace `CovariantDerivative.IsMetricCompatible`:

* `isFormalAdjoint_smoothFormalAdjoint_comp`: the formal adjoint of `∇*∇'` is `∇'*∇`.
* `exists_forall_exists_smoothFormalAdjoint_comp_eq_iff`: the solvability of `∇*∇'u = f` for `∇'`
  near `∇`.
* `exists_forall_exists_smoothFormalAdjoint_add_eq_zero`: for `∇'` near `∇`, every one-form can be
  moved by some `∇'u` into the kernel of `∇*`.
* `exists_forall_apply_eq_zero_of_smoothFormalAdjoint_eq_zero`: the kernel of `∇*∇'` for `∇'` near
  `∇`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3.1 and §4.2.1 (the Coulomb gauge condition relative to a nearby connection).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic operators on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Riemannian.Tensor TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov cov' : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

omit [FiniteDimensional ℝ F] in
/-- The operator `∇*∇'` of two connections on a vector bundle has order at most two. -/
theorem smoothFormalAdjoint_comp_smoothCovariantDerivative_mem_differentialOperators_two :
    cov.smoothFormalAdjoint covT ∘ₗ cov'.smoothCovariantDerivative ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2 :=
  comp_mem_differentialOperators (cov.smoothFormalAdjoint_mem_differentialOperators_one covT)
    cov'.smoothCovariantDerivative_mem_differentialOperators_one

/-- **The operator `∇*∇'` is of Laplace type** with constant `1`, for any two connections `∇` and
`∇'` on a vector bundle over a Riemannian manifold: its principal symbol is that of the rough
Laplacian of `∇`. -/
theorem isSectionLaplaceType_smoothFormalAdjoint_comp_smoothCovariantDerivative :
    IsSectionLaplaceType ⟨cov.smoothFormalAdjoint covT ∘ₗ cov'.smoothCovariantDerivative,
      cov.smoothFormalAdjoint_comp_smoothCovariantDerivative_mem_differentialOperators_two cov'
        covT⟩ 1 := by
  refine isSectionLaplaceType_iff.2 ⟨one_pos, fun x hx ξ ↦ LinearMap.ext fun v ↦ ?_⟩
  refine (LinearMap.congr_fun (sectionPrincipalSymbol_comp hx
    ⟨_, cov.smoothFormalAdjoint_mem_differentialOperators_one covT⟩
    ⟨_, cov'.smoothCovariantDerivative_mem_differentialOperators_one⟩ ξ) v).trans ?_
  rw [LinearMap.comp_apply, sectionPrincipalSymbol_smoothCovariantDerivative_apply,
    sectionPrincipalSymbol_smoothFormalAdjoint_apply]
  simp [← inner_rieszDual, (rieszDual (I := I) x).norm_map]

end Symbol

section FormalAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov cov' : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The formal adjoint of `∇*∇'` is `∇'*∇`**, for two metric connections on a Riemannian vector
bundle over a Riemannian manifold without boundary and the Riemannian volume. -/
theorem IsMetricCompatible.isFormalAdjoint_smoothFormalAdjoint_comp (hcov : cov.IsMetricCompatible)
    (hcov' : cov'.IsMetricCompatible) :
    (cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
      cov'.smoothCovariantDerivative).IsFormalAdjoint
      (cov'.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ cov.smoothCovariantDerivative)
      (riemannianVolume I M) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have h := hcov.isFormalAdjoint_smoothCovariantDerivative.symm.comp
    hcov'.isFormalAdjoint_smoothCovariantDerivative
    (fun σ ↦ by simpa using cov'.tsupport_smoothCovariantDerivative_apply_subset σ)
    (fun σ ↦ by simpa using cov.tsupport_smoothCovariantDerivative_apply_subset σ)
  convert h using 1 <;> ext <;> simp

end FormalAdjoint

section Closed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [CompactSpace M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [CompactSpace M] in
/-- If `ρ` is `∇`-parallel and `|∇'τ - ∇τ| ≤ ε |τ|` for all sections `τ`, then `∇'(σ - ρ)` is close
to `∇σ`. -/
private theorem norm_smoothCovariantDerivative_sub_sub_le
    {cov' : CovariantDerivative I₀ F V} [ContMDiffCovariantDerivative cov' ∞] {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ (τ : Cₛ^∞⟮I₀; F, V⟯) x, ‖cov' τ x - cov τ x‖ ≤ ε * ‖τ x‖) (σ : Cₛ^∞⟮I₀; F, V⟯)
    {ρ : Cₛ^∞⟮I₀; F, V⟯} (hρ : cov ρ = 0) (x : M) :
    ‖cov'.smoothCovariantDerivative (σ - ρ) x - cov σ x‖ ≤ ε * (‖(σ - ρ) x‖ + ‖cov σ x‖) := by
  rw [smoothCovariantDerivative_apply, ← cov.apply_sub_of_apply_eq_zero σ hρ x]
  exact (h (σ - ρ) x).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)) hε)

/-- **A uniform vanishing criterion for `∇σ`.** Let `∇` be a smooth metric connection on a
Riemannian vector bundle over a closed Riemannian manifold. There is `δ > 0` such that, for every
smooth connection `∇'` with `|∇'τ - ∇τ| ≤ δ |τ|` for all sections `τ`, every smooth section `σ` such
that `∇σ` is `L²`-orthogonal to `∇'(σ - ρ)` for every `∇`-parallel section `ρ` is `∇`-parallel. -/
private theorem IsMetricCompatible.exists_forall_apply_eq_zero_of_integral_eq_zero
    [MeasurableSpace M] [BorelSpace M] (hcov : cov.IsMetricCompatible) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (cov' : CovariantDerivative I₀ F V) [ContMDiffCovariantDerivative cov' ∞],
      (∀ (τ : Cₛ^∞⟮I₀; F, V⟯) x, ‖cov' τ x - cov τ x‖ ≤ δ * ‖τ x‖) →
      ∀ σ : Cₛ^∞⟮I₀; F, V⟯, (∀ ρ : Cₛ^∞⟮I₀; F, V⟯, cov ρ = 0 →
        ∫ x, (cov'.smoothCovariantDerivative (σ - ρ) x).hilbertSchmidtInner (cov σ x)
          ∂riemannianVolume I₀ M = 0) → cov σ = 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  -- Compare `σ` with its parallel part `Qσ`, using the Poincaré inequality for `σ - Qσ`.
  obtain ⟨Q, C, hC, hQp, -, hQ⟩ := hcov.exists_linearMap_parallel_integral_norm_sub_sq_le
  refine ⟨1 / ((n + 1) * (C + 3)), by positivity, fun cov' _ h σ hσ ↦ ?_⟩
  exact cov.apply_eq_zero_of_integral_hilbertSchmidtInner_eq_zero (hQ σ) (hσ _ (hQp σ))
    (by positivity) (mul_one_div_mul_add_three_lt_two n C)
    (norm_smoothCovariantDerivative_sub_sub_le (by positivity) h σ (hQp σ))

/-- **Solvability of `∇*∇'u = f` near `∇`.** Let `∇` be a smooth metric connection on a Riemannian
vector bundle over a closed Riemannian manifold. There is `δ > 0` such that, for every smooth metric
connection `∇'` with `|∇'σ - ∇σ| ≤ δ |σ|` for all sections `σ`, the equation `∇*∇'u = f` has a
smooth solution `u` if and only if `f` is `L²`-orthogonal to the `∇`-parallel sections. -/
theorem IsMetricCompatible.exists_forall_exists_smoothFormalAdjoint_comp_eq_iff
    [MeasurableSpace M] [BorelSpace M] (hcov : cov.IsMetricCompatible) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (cov' : CovariantDerivative I₀ F V) [ContMDiffCovariantDerivative cov' ∞],
      cov'.IsMetricCompatible → (∀ (σ : Cₛ^∞⟮I₀; F, V⟯) x, ‖cov' σ x - cov σ x‖ ≤ δ * ‖σ x‖) →
      ∀ f : Cₛ^∞⟮I₀; F, V⟯,
        (∃ u, cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
          (cov'.smoothCovariantDerivative u) = f) ↔
        ∀ ρ : Cₛ^∞⟮I₀; F, V⟯, cov ρ = 0 → ∫ x, ⟪f x, ρ x⟫ ∂riemannianVolume I₀ M = 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  obtain ⟨δ, hδ, hpar⟩ := hcov.exists_forall_apply_eq_zero_of_integral_eq_zero
  refine ⟨δ, hδ, fun cov' _ hcov' h f ↦ ?_⟩
  refine ((isSectionLaplaceType_smoothFormalAdjoint_comp_smoothCovariantDerivative cov cov'
    (leviCivitaConnection I₀ M)).isSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero
      hasSmoothPositiveDensity_riemannianVolume _
      (hcov.isFormalAdjoint_smoothFormalAdjoint_comp hcov') f).trans
    (forall_congr' fun ζ ↦ imp_congr ⟨fun hζ ↦ ?_, fun hζ ↦ ?_⟩ Iff.rfl)
  · refine hpar cov' h ζ fun ρ _ ↦ ?_
    -- `∇ζ` is killed by `∇'*`, so it is orthogonal to `∇'(ζ - ρ)`.
    have horth := hcov'.integral_inner_formalAdjoint
      (cov.smoothCovariantDerivative ζ).contMDiff (ζ - ρ).contMDiff isClosed_closure.isCompact
    have h₀ x : cov'.formalAdjoint (leviCivitaConnection I₀ M)
        (cov.smoothCovariantDerivative ζ) x = 0 := by
      rw [← smoothFormalAdjoint_apply]
      exact congrArg (fun σ : Cₛ^∞⟮I₀; F, V⟯ ↦ σ x) (LinearMap.mem_ker.1 hζ)
    simp only [h₀, inner_zero_left, integral_zero, smoothCovariantDerivative_apply] at horth
    simp only [smoothCovariantDerivative_apply, ContinuousLinearMap.hilbertSchmidtInner_comm _
      (cov ζ _), ← horth]
  · have h₀ : cov.smoothCovariantDerivative ζ = 0 := ContMDiffSection.ext fun x ↦ by
      rw [smoothCovariantDerivative_apply, hζ, ContMDiffSection.coe_zero]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h₀, map_zero]

/-- **The Coulomb condition relative to a nearby connection.** Let `∇` be a smooth metric connection
on a Riemannian vector bundle over a closed Riemannian manifold. There is `δ > 0` such that, for
every smooth metric connection `∇'` with `|∇'σ - ∇σ| ≤ δ |σ|` for all sections `σ` and every smooth
one-form `α`, there is a smooth section `u` with `∇*(α + ∇'u) = 0`. -/
theorem IsMetricCompatible.exists_forall_exists_smoothFormalAdjoint_add_eq_zero
    (hcov : cov.IsMetricCompatible) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (cov' : CovariantDerivative I₀ F V) [ContMDiffCovariantDerivative cov' ∞],
      cov'.IsMetricCompatible → (∀ (σ : Cₛ^∞⟮I₀; F, V⟯) x, ‖cov' σ x - cov σ x‖ ≤ δ * ‖σ x‖) →
      ∀ α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯,
        ∃ u, cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
          (α + cov'.smoothCovariantDerivative u) = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  obtain ⟨δ, hδ, h⟩ := hcov.exists_forall_exists_smoothFormalAdjoint_comp_eq_iff
  refine ⟨δ, hδ, fun cov' _ hcov' hd α ↦ ?_⟩
  obtain ⟨u, hu⟩ := (h cov' hcov' hd
    (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) (-α))).2 fun ρ hρ ↦ by
      -- `∇*` maps into the orthogonal complement of the parallel sections.
      simp only [smoothFormalAdjoint_apply]
      rw [hcov.integral_inner_formalAdjoint (-α).contMDiff ρ.contMDiff isClosed_closure.isCompact]
      simp [hρ]
  exact ⟨u, by rw [map_add, hu, map_neg, add_neg_cancel]⟩

/-- **The kernel of `∇*∇'` near `∇`.** Let `∇` be a smooth metric connection on a Riemannian vector
bundle over a closed Riemannian manifold. There is `δ > 0` with the following property. Let `∇'` be
a smooth connection with `|∇'σ - ∇σ| ≤ δ |σ|` for all sections `σ`, and such that
`∇*∇'ρ = 0` for every `∇`-parallel section `ρ`. Then every smooth section `σ` with `∇*∇'σ = 0` is
`∇`-parallel. -/
theorem IsMetricCompatible.exists_forall_apply_eq_zero_of_smoothFormalAdjoint_eq_zero
    (hcov : cov.IsMetricCompatible) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (cov' : CovariantDerivative I₀ F V) [ContMDiffCovariantDerivative cov' ∞],
      (∀ (σ : Cₛ^∞⟮I₀; F, V⟯) x, ‖cov' σ x - cov σ x‖ ≤ δ * ‖σ x‖) →
      (∀ ρ : Cₛ^∞⟮I₀; F, V⟯, cov ρ = 0 → cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
        (cov'.smoothCovariantDerivative ρ) = 0) →
      ∀ σ : Cₛ^∞⟮I₀; F, V⟯, cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
        (cov'.smoothCovariantDerivative σ) = 0 → cov σ = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  obtain ⟨δ, hδ, hcrit⟩ := hcov.exists_forall_apply_eq_zero_of_integral_eq_zero
  refine ⟨δ, hδ, fun cov' _ h hpar σ hσ ↦ hcrit cov' h σ fun ρ hρ ↦ ?_⟩
  -- `∇'(σ - ρ)` is killed by `∇*`, so it is orthogonal to `∇σ`.
  have hα : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
      (cov'.smoothCovariantDerivative (σ - ρ)) = 0 := by
    rw [map_sub, map_sub, hσ, hpar ρ hρ, sub_zero]
  have hint := hcov.integral_inner_formalAdjoint
    (cov'.smoothCovariantDerivative (σ - ρ)).contMDiff σ.contMDiff isClosed_closure.isCompact
  have h₀ x : cov.formalAdjoint (leviCivitaConnection I₀ M)
      (cov'.smoothCovariantDerivative (σ - ρ)) x = 0 := by
    rw [← smoothFormalAdjoint_apply, hα, ContMDiffSection.coe_zero, Pi.zero_apply]
  simp only [h₀, inner_zero_left, integral_zero] at hint
  exact hint.symm

end Closed

end CovariantDerivative
