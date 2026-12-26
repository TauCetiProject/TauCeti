/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Strict irreducibility of gauge generators

A strict relation for a generator `R` is a differential operator `Z` with `R ∘ Z = 0` on
all inputs. For a connection, commuting a relation with a smooth function repeatedly
reduces its differential order. Differentiating these commutators recovers the preceding
one wherever the function has nonzero derivative. Thus a finite-order operator with
parallel values vanishes even for infinite-rank bundles over manifolds with boundary,
provided smooth vector fields and functions detect a direction at each point.

For Abelian fields the parameter can take values in any real normed space.
The first component `dε` already suffices for cancellation, including for the scalar
electrodynamics generator `ε ↦ (dε, -ieεφ)` with a real parameter. Individual parallel
parameters can still be nonzero. In dimension zero the covariant derivative vanishes,
so the identity operator is a strict relation when the parameter space is nonzero.

These statements concern equality of operators before imposing equations of motion.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace CovariantDerivative

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

variable {S : Type*} [AddCommMonoid S] [Module ℝ S] [Module C^∞⟮I, M; ℝ⟯ S]
  [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ S]
  {Z : S →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯)

/-- A finite-order operator with parallel values along `X` vanishes wherever
`X` differentiates a smooth function nontrivially. -/
theorem apply_eq_zero_of_alongVectorField_eq_zero
    {k : ℕ} (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k)
    (h : ∀ s, cov.alongVectorField X (Z s) = 0)
    (s : S) (x : M) (hx : mvfderiv I f x (X x) ≠ 0) :
    Z s x = 0 := by
  have aux (n : ℕ) (hn : ∀ t y, mvfderiv I f y (X y) ≠ 0 →
      ((smulCommutator ℝ f ^ n) Z t) y = 0) : Z s x = 0 := by
    induction n with
    | zero => simpa using hn s x hx
    | succ n ih =>
      apply ih
      intro t y hy
      let σ := ((smulCommutator ℝ f ^ (n + 1)) Z t)
      have hz : vectorFieldDerivation X f • σ = 0 := by
        refine ContMDiffSection.ext fun z ↦ ?_
        rw [ContMDiffSection.smul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
          ContMDiffSection.coe_zero, Pi.zero_apply]
        by_cases he : mvfderiv I f z (X z) = 0
        · rw [he, zero_smul]
        · rw [show σ z = 0 from hn t z he, smul_zero]
      have h0 := congrArg (fun τ ↦ cov.alongVectorField X τ y) hz
      rw [alongVectorField_smul, show σ y = 0 from hn t y hy, smul_zero, add_zero,
        map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply,
        show σ = (smulCommutator ℝ f ^ (n + 1)) Z t from rfl,
        cov.alongVectorField_smulCommutator_pow_succ X f h] at h0
      have ha : -((n : ℝ) + 1) * mvfderiv I f y (X y) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (by positivity)) hy
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hy)).resolve_left ha
  apply aux (k + 1)
  intro t y _
  rw [smulCommutator_pow_eq_zero hZ (Nat.lt_succ_self k), LinearMap.zero_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Strict irreducibility for the covariant derivative. An arbitrary module of
parameters may be used, and neither the rank of the bundle nor the presence of a
boundary is restricted. -/
theorem smoothCovariantDerivative_comp_eq_zero_iff_of_exists_mvfderiv_ne_zero
    (hsep : ∀ x : M, ∃ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (f : C^∞⟮I, M; ℝ⟯), mvfderiv I f x (X x) ≠ 0)
    {k : ℕ} (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    cov.smoothCovariantDerivative ∘ₗ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_, ?_⟩
  · obtain ⟨X, f, hx⟩ := hsep x
    refine cov.apply_eq_zero_of_alongVectorField_eq_zero X f hZ (fun t ↦ ?_) s x hx
    apply ContMDiffSection.ext
    intro y
    have he := DFunLike.congr_fun h t
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at he
    rw [alongVectorField_apply, ← smoothCovariantDerivative_apply, he]
    simp
  · rintro rfl
    simp

/-- On a positive-dimensional Hausdorff manifold with finite-dimensional model space,
a differential operator with parallel values is zero. This includes manifolds with
boundary and bundles of infinite rank. -/
theorem smoothCovariantDerivative_comp_eq_zero_iff
    [FiniteDimensional ℝ E] [T2Space M] [Nontrivial E]
    {k : ℕ} (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    cov.smoothCovariantDerivative ∘ₗ Z = 0 ↔ Z = 0 := by
  refine cov.smoothCovariantDerivative_comp_eq_zero_iff_of_exists_mvfderiv_ne_zero (fun x ↦ ?_) hZ
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨X, hX, hx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (show TangentSpace I x from v)
  obtain ⟨f, hf, hfx⟩ := exists_contMDiff_mvfderiv_apply_ne_zero (I := I) x (w := v) hv
  exact ⟨⟨X, hX⟩, ⟨f, hf⟩, show mvfderiv I f x (X x) ≠ 0 by rwa [hx]⟩

/-- The identity is a nonzero strict relation of order zero in dimension zero, provided
the base is nonempty and the bundle has positive rank. -/
theorem exists_ne_zero_smoothCovariantDerivative_comp_eq_zero_of_subsingleton
    [Subsingleton E] [Nonempty M] [Nontrivial F] :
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
  change s x = 0
  have he := congrArg (fun t : Cₛ^∞⟮I; F, V⟯ ↦ t x) (DFunLike.congr_fun h s)
  simpa only [LinearMap.id_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero,
    Pi.zero_apply] using he

end CovariantDerivative

namespace TauCeti

variable [Nontrivial E] [T2Space M] [FiniteDimensional ℝ E] {k : ℕ}
  {S : Type*} [AddCommMonoid S] [Module ℝ S] [Module C^∞⟮I, M; ℝ⟯ S]
  [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ S]

/-- A finite-order operator with vanishing derivative on every output is zero on a
positive-dimensional Hausdorff manifold with finite-dimensional model space. The target
of the flat derivative can have arbitrary dimension. -/
theorem forall_mvfderiv_apply_eq_zero_iff_of_mem_differentialOperators
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Z : S →ₗ[ℝ] Cₛ^∞⟮I; G, Bundle.Trivial M G⟯}
    (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    (∀ s x, mvfderiv I (fun y ↦ (Z s y : G)) x = 0) ↔ Z = 0 := by
  rw [← (CovariantDerivative.trivial G).smoothCovariantDerivative_comp_eq_zero_iff hZ]
  constructor
  · intro h
    refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, CovariantDerivative.smoothCovariantDerivative_apply,
      CovariantDerivative.trivial_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero,
      Pi.zero_apply]
    exact h s x
  · intro h s x
    have he := DFunLike.congr_fun h s
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at he
    rw [← CovariantDerivative.trivial_apply, ← CovariantDerivative.smoothCovariantDerivative_apply,
      he, ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Strict irreducibility of the scalar electrodynamics generator on a positive-dimensional
Hausdorff manifold with finite-dimensional model space. The field and the
coupling may vanish. -/
theorem forall_mvfderiv_apply_eq_zero_and_mul_eq_zero_iff_of_mem_differentialOperators
    {Z : S →ₗ[ℝ] Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯} (e : ℝ) (φ : M → ℂ)
    (hZ : Z ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ k) :
    (∀ s x, mvfderiv I (fun y ↦ (Z s y : ℝ)) x = 0 ∧
      -Complex.I * e * (Z s x : ℝ) * φ x = 0) ↔ Z = 0 := by
  have hd := forall_mvfderiv_apply_eq_zero_iff_of_mem_differentialOperators hZ
  exact ⟨fun h ↦ hd.mp fun s x ↦ (h s x).1,
    fun h s x ↦ ⟨hd.mpr h s x, by simp [h]⟩⟩

end TauCeti
