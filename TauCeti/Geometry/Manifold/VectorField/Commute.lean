/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.CharP.Invertible

/-!
# Commutators of derivations along smooth vector fields

Evaluating the vanishing second exterior derivative of a function on a pair of
vector fields gives the commutator formula without completeness of the model space.
-/

public section

open Bundle TauCeti VectorField
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

/-- The commutator differentiates in the direction of the Lie bracket. -/
theorem vectorFieldDerivation_sub_eq_mvfderiv_mlieBracket (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    vectorFieldDerivation X (vectorFieldDerivation Y f) x -
      vectorFieldDerivation Y (vectorFieldDerivation X f) x =
        mvfderiv I f x (mlieBracket I X Y x) := by
  let df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  have he (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun y ↦ df.val y ![Z y]) = vectorFieldDerivation Z f := by
    funext y
    rw [vectorFieldDerivation_apply_apply]
    unfold df
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
  have hd : mextDeriv df.val = 0 := by
    unfold df
    rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  have h := SmoothForm.mextDeriv_apply_one (φ := df)
    (X.contMDiff.mdifferentiable (by simp) x) (Y.contMDiff.mdifferentiable (by simp) x)
  rw [hd, Pi.zero_apply, zero_apply, he, he] at h
  rw [vectorFieldDerivation_apply_apply, vectorFieldDerivation_apply_apply]
  have e := sub_eq_zero.mp h.symm
  rw [e]
  unfold df
  rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]

/-- Smooth vector fields with vanishing Lie bracket induce commuting derivations. -/
theorem vectorFieldDerivation_comm_of_mlieBracket_eq_zero
    (hX : ∀ x, mlieBracket I X Y x = 0) (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation X (vectorFieldDerivation Y f) =
      vectorFieldDerivation Y (vectorFieldDerivation X f) := by
  ext x
  rw [← sub_eq_zero, X.vectorFieldDerivation_sub_eq_mvfderiv_mlieBracket Y,
    hX, map_zero]

/-- The double divergence of any antisymmetric array along commuting fields vanishes. -/
theorem sum_vectorFieldDerivation_sum_eq_zero_of_antisymm {ι : Type*} [Fintype ι]
    (Z : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hZ : ∀ i j x, mlieBracket I (Z i) (Z j) x = 0)
    (U : ι → ι → C^∞⟮I, M; ℝ⟯) (hU : ∀ i j, U i j = -U j i) :
    (∑ i, vectorFieldDerivation (Z i) (∑ j, vectorFieldDerivation (Z j) (U j i))) = 0 := by
  simp only [map_sum]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · rw [TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℝ) (hU i i), map_zero, map_zero]
  · rw [(Z i).vectorFieldDerivation_comm_of_mlieBracket_eq_zero (Z j) (hZ i j),
      hU j i, map_neg, map_neg, neg_add_cancel]

end ContMDiffSection
