/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# Strict irreducibility of gauge generators

A strict relation for a generator `R` is a differential operator `Z` with `R ∘ Z = 0` on
all inputs. For a flat connection the result follows from
`CovariantDerivative.smoothCovariantDerivative_comp_eq_zero_iff` on the trivial bundle.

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
