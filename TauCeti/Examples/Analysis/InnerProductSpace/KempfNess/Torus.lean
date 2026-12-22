/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.Torus
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Example: the hyperbolic one-parameter group of the plane

Let `𝔱` be the line spanned by `D = diag(1, -1)` in the symmetric operators of the plane, so that
`exp (t D) (x, y) = (exp t * x, exp (-t) * y)`. The minimal vectors are the vectors with `x² = y²`.
The orbit of `(1, 0)` is an open half-axis; it contains no minimal vector and is not closed. The two
branches of the hyperbola `x * y = 1` are closed and invariant, and the invariant function `x * y`
takes the same value on both, but a continuous invariant function separates them.

The line `𝔱` is not a maximal commuting subspace of the symmetric operators, being strictly
contained in the space of diagonal ones.
-/

public section

open NormedSpace Set
open scoped InnerProductSpace

namespace TauCeti.Examples.KempfNess

/-- The operator `diag(1, -1)` on the Euclidean plane. -/
noncomputable def hyperbolicGenerator : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, -1])

/-- The operator `diag(1, -1)` sends `(x, y)` to `(x, -y)`. -/
@[simp]
theorem hyperbolicGenerator_apply (v : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicGenerator v = !₂[v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [hyperbolicGenerator, Matrix.mulVec_diagonal]

/-- The exponentials act by `(x, y) ↦ (exp t * x, exp (-t) * y)`. -/
theorem exp_smul_hyperbolicGenerator_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    exp (t • hyperbolicGenerator) v = !₂[Real.exp t * v 0, Real.exp (-t) * v 1] := by
  have h0 : (t • hyperbolicGenerator) !₂[v 0, 0] = t • !₂[v 0, 0] := by
    ext i; fin_cases i <;> simp [hyperbolicGenerator_apply]
  have h1 : (t • hyperbolicGenerator) !₂[0, v 1] = (-t) • !₂[0, v 1] := by
    ext i; fin_cases i <;> simp [hyperbolicGenerator_apply]
  have hv : v = !₂[v 0, 0] + !₂[0, v 1] := by ext i; fin_cases i <;> simp
  rw [hv, map_add, ContinuousLinearMap.exp_apply_of_apply_eq_smul _ h0,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul _ h1, ← Real.exp_eq_exp_ℝ]
  ext i; fin_cases i <;> simp

/-- The operator `diag(1, -1)` is self-adjoint. -/
theorem isSelfAdjoint_hyperbolicGenerator : IsSelfAdjoint hyperbolicGenerator :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w ↦ by simp [PiLp.inner_apply]

/-- The multiples of `diag(1, -1)` are self-adjoint. -/
theorem isSelfAdjoint_of_mem_span {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ ℝ ∙ hyperbolicGenerator) : IsSelfAdjoint A := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
  exact (IsSelfAdjoint.all t).smul isSelfAdjoint_hyperbolicGenerator

/-- The multiples of `diag(1, -1)` commute. -/
theorem pairwise_commute_span :
    ((ℝ ∙ hyperbolicGenerator : Submodule ℝ _) :
      Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).Pairwise Commute := by
  intro A hA B hB _
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hA
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hB
  exact ContinuousLinearMap.ext fun v ↦ by
    simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_comm s t]

/-- The minimal vectors are the vectors with `x² = y²`. -/
theorem mem_minimalVectors_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ ((ℝ ∙ hyperbolicGenerator).expSubgroup pairwise_commute_span).minimalVectors ↔
      v 0 ^ 2 = v 1 ^ 2 := by
  rw [Submodule.mem_minimalVectors_expSubgroup_iff fun _ ↦ isSelfAdjoint_of_mem_span]
  have hv : ⟪hyperbolicGenerator v, v⟫_ℝ = v 0 ^ 2 - v 1 ^ 2 := by
    simp [hyperbolicGenerator_apply, PiLp.inner_apply]
    ring
  refine ⟨fun h ↦ sub_eq_zero.1 (hv ▸ h _ (Submodule.mem_span_singleton_self _)), fun h A hA ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
  rw [smul_apply, real_inner_smul_left, hv, h, sub_self, mul_zero]

/-- The orbit of `(1, 0)`, an open half-axis, is not closed. -/
theorem not_isClosed_orbit :
    ¬ IsClosed (MulAction.orbit ((ℝ ∙ hyperbolicGenerator).expSubgroup pairwise_commute_span)
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) := by
  rw [Submodule.isClosed_orbit_expSubgroup_iff fun _ ↦ isSelfAdjoint_of_mem_span,
    Submodule.orbit_expSubgroup]
  rintro ⟨_, ⟨A, hA, rfl⟩, h⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
  rw [mem_minimalVectors_iff] at h
  simp [exp_smul_hyperbolicGenerator_apply] at h

/-- A continuous invariant function separates the two branches of the hyperbola `x * y = 1`. -/
theorem exists_continuousMap_separating_branches :
    ∃ f : C(EuclideanSpace ℝ (Fin 2), ℝ),
      (∀ (t : ℝ) v, f !₂[Real.exp t * v 0, Real.exp (-t) * v 1] = f v) ∧
        EqOn f 0 {v | v 0 * v 1 = 1 ∧ 0 ≤ v 0} ∧ EqOn f 1 {v | v 0 * v 1 = 1 ∧ v 0 ≤ 0} := by
  have hprod (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      Real.exp t * v 0 * (Real.exp (-t) * v 1) = v 0 * v 1 := by
    rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 := by fun_prop
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 2) | v 0 * v 1 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  obtain ⟨f, hf, h0, h1, -⟩ :=
    Submodule.exists_continuousMap_expSubgroup_zero_one_of_isClosed
      (𝔱 := ℝ ∙ hyperbolicGenerator) (C := {v | v 0 * v 1 = 1 ∧ 0 ≤ v 0})
      (D := {v | v 0 * v 1 = 1 ∧ v 0 ≤ 0}) (fun _ ↦ isSelfAdjoint_of_mem_span)
      pairwise_commute_span
      (hclosed.and (isClosed_le continuous_const h0))
      (hclosed.and (isClosed_le h0 continuous_const))
      (fun A hA v hv ↦ by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
        rw [exp_smul_hyperbolicGenerator_apply]
        exact ⟨(hprod t v).trans hv.1, mul_nonneg (Real.exp_pos t).le hv.2⟩)
      (fun A hA v hv ↦ by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
        rw [exp_smul_hyperbolicGenerator_apply]
        exact ⟨(hprod t v).trans hv.1, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hv.2⟩)
      (disjoint_left.2 fun v hv hv' ↦ by
        have h : v 0 = 0 := le_antisymm hv'.2 hv.2
        simpa [h] using hv.1)
  refine ⟨f, fun t v ↦ ?_, h0, h1⟩
  rw [← exp_smul_hyperbolicGenerator_apply]
  exact hf _ (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)) v

end TauCeti.Examples.KempfNess
