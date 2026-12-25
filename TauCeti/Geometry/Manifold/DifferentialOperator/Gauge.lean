/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Cancellation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# Strict reducibility of gauge generators

A strict relation for a generator `R` is a differential operator `Z` with `R ∘ Z = 0` on
all inputs. For a smooth connection, the symbol at a nonzero covector `ξ` sends `v` to
`ξ ⊗ v` and is injective. Left cancellation rules out nonzero relations for the covariant
derivative in every positive dimension, including dimension one. Applied to the adjoint
bundle this gives the assertion for the Yang–Mills gauge generator at any connection.

For Abelian gauge fields the parameter is a section of the trivial real line. The first
component `dε` already suffices for cancellation, including for the scalar electrodynamics
generator `ε ↦ (dε, -ieεφ)`. Individual parallel parameters can still be nonzero. In
dimension zero the covariant derivative itself vanishes, so even the identity operator
is a strict relation when the parameter space is nonzero.

These statements concern equality of operators before imposing equations of motion.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace CovariantDerivative

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- The principal symbol of a connection is injective at every nonzero covector. -/
theorem injective_sectionPrincipalSymbol_smoothCovariantDerivative {x : M}
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionPrincipalSymbol I hx
      ⟨cov.smoothCovariantDerivative, cov.smoothCovariantDerivative_mem_differentialOperators_one⟩
      ξ) := by
  obtain ⟨v, hv⟩ : ∃ v, ξ v ≠ 0 := not_forall.mp fun h ↦ hξ (ContinuousLinearMap.ext h)
  intro s t h
  rw [sectionPrincipalSymbol_smoothCovariantDerivative_apply,
    sectionPrincipalSymbol_smoothCovariantDerivative_apply] at h
  apply smul_right_injective (V x) hv
  simpa only [ContinuousLinearMap.smulRight_apply] using DFunLike.congr_fun h v

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- A differential operator taking values in parallel sections vanishes on a
positive-dimensional manifold without boundary. -/
theorem smoothCovariantDerivative_comp_eq_zero_iff [Nontrivial E] [BoundarylessManifold I M]
    {k : ℕ} {Z : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    cov.smoothCovariantDerivative ∘ₗ Z = 0 ↔ Z = 0 :=
  comp_eq_zero_iff_of_injective_sectionPrincipalSymbol
    cov.smoothCovariantDerivative_mem_differentialOperators_one hZ fun _ _ hξ ↦
      cov.injective_sectionPrincipalSymbol_smoothCovariantDerivative _ hξ

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- In dimension zero every section is parallel. -/
theorem smoothCovariantDerivative_eq_zero_of_subsingleton [Subsingleton E] :
    cov.smoothCovariantDerivative = 0 := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  ext v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- The identity is a nonzero strict relation of order zero in dimension zero, provided
the base is nonempty and the bundle has positive rank. -/
theorem exists_ne_zero_comp_eq_zero_of_subsingleton [Subsingleton E] [Nonempty M]
    [Nontrivial F] :
    ∃ Z : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯,
      Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 0 ∧ Z ≠ 0 ∧
        cov.smoothCovariantDerivative ∘ₗ Z = 0 := by
  refine ⟨LinearMap.id, mem_differentialOperators_zero_iff.mpr fun _ _ ↦ rfl, ?_,
    by rw [LinearMap.comp_id, smoothCovariantDerivative_eq_zero_of_subsingleton]⟩
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let s : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y ↦ (VectorBundle.continuousLinearEquivAt ℝ F V y).symm v,
      contMDiff_of_discreteTopology⟩
  intro h
  let x := Classical.arbitrary M
  apply hv
  apply (VectorBundle.continuousLinearEquivAt ℝ F V x).symm.injective
  rw [map_zero]
  exact congrArg (fun t : Cₛ^∞⟮I; F, V⟯ ↦ t x) (DFunLike.congr_fun h s)

end CovariantDerivative

namespace TauCeti

variable [Nontrivial E] [BoundarylessManifold I M] {k : ℕ}
  {Z : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯}

/-- No nonzero finite-order differential operator produces only locally constant real
gauge parameters. -/
theorem forall_mvfderiv_apply_eq_zero_iff
    (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    (∀ s x, mvfderiv I (fun y ↦ (Z s y : ℝ)) x = 0) ↔ Z = 0 := by
  rw [← (CovariantDerivative.trivial ℝ).smoothCovariantDerivative_comp_eq_zero_iff hZ]
  constructor
  · intro h
    refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, CovariantDerivative.smoothCovariantDerivative_apply,
      CovariantDerivative.trivial_apply]
    exact h s x
  · intro h s x
    have he := DFunLike.congr_fun h s
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at he
    rw [← CovariantDerivative.trivial_apply, ← CovariantDerivative.smoothCovariantDerivative_apply,
      he]
    rfl

/-- Strict irreducibility of the scalar electrodynamics generator. The matter component
requires no nonvanishing hypothesis on the field or on the coupling. -/
theorem scalarGauge_apply_eq_zero_iff (e : ℝ) (φ : M → ℂ)
    (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    (∀ s x, mvfderiv I (fun y ↦ (Z s y : ℝ)) x = 0 ∧
      -Complex.I * e * (Z s x : ℝ) * φ x = 0) ↔ Z = 0 := by
  exact ⟨fun h ↦ (forall_mvfderiv_apply_eq_zero_iff hZ).mp fun s x ↦ (h s x).1,
    fun h s x ↦ ⟨(forall_mvfderiv_apply_eq_zero_iff hZ).mpr h s x, by simp [h]⟩⟩

end TauCeti
