/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.ConformalExponential
public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift

/-! Transfer a native homogeneous mode between genuine generalized weight
spaces and commute it with the respective shifted zero modes. This is the
weightwise form of the nilpotent-action argument in LogTensorPzJacobiModes
at Lean_VOA 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/

public section

noncomputable section

open LinearMap
open TauCeti.FormalVertexAxioms.WeakModule
open scoped VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

private theorem mode_shifted_zeroMode {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : M) :
    (B.L 0 - (a + ((d - n - 1 : ℤ) : ℂ)) • 1) (((B.field u)[[n]]) x) =
      ((B.field u)[[n]]) ((B.L 0 - a • 1) x) := by
  change B.L 0 (((B.field u)[[n]]) x) -
      (a + ((d - n - 1 : ℤ) : ℂ)) • (((B.field u)[[n]]) x) =
    ((B.field u)[[n]]) (B.L 0 x - a • x)
  rw [B.L_zero_ncoeff_field_apply_of_mem_grading hu, map_sub, map_smul]
  module

/-- The actual native mode sends an entire generalized weight to the shifted
generalized weight, including vectors off the ordinary eigenspace. -/
theorem mode_mapsTo_weight {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a : ℂ) :
    Set.MapsTo ((B.field u)[[n]]) (Weight B a)
      (Weight B (a + ((d - n - 1 : ℤ) : ℂ))) := by
  intro x hx
  obtain ⟨j, hj⟩ := Module.End.mem_genEigenspace_top.1 hx
  apply Module.End.mem_genEigenspace_top.2
  refine ⟨j, ?_⟩
  have hpow (k : ℕ) :
      ((B.L 0 - (a + ((d - n - 1 : ℤ) : ℂ)) • 1) ^ k) (((B.field u)[[n]]) x) =
        ((B.field u)[[n]]) (((B.L 0 - a • 1) ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ih, mode_shifted_zeroMode B hu]
  rw [LinearMap.mem_ker] at hj ⊢
  rw [hpow, hj, map_zero]

/-- A homogeneous native mode as a map between the actual generalized weights. -/
def weightMode {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a : ℂ) :
    Weight B a →ₗ[ℂ] Weight B (a + ((d - n - 1 : ℤ) : ℂ)) :=
  ((B.field u)[[n]]).restrict (mode_mapsTo_weight B hu n a)

@[simp] theorem coe_weightMode_apply {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : Weight B a) :
    (↑(weightMode B hu n a x) : M) = ((B.field u)[[n]]) x := by
  unfold weightMode
  rfl

/-- Each native mode intertwines the nilpotent part in its source and target. -/
theorem nilpotentPart_weightMode {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : Weight B a) :
    nilpotentPart B (a + ((d - n - 1 : ℤ) : ℂ)) (weightMode B hu n a x) =
      weightMode B hu n a (nilpotentPart B a x) := by
  apply Subtype.ext
  simp only [coe_weightMode_apply, coe_nilpotentPart_apply]
  exact mode_shifted_zeroMode B hu n a (x : M)

/-- The same restricted native mode with a specified equal output weight. -/
def weightModeAt {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a b : ℂ)
    (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) : Weight B a →ₗ[ℂ] Weight B b := by
  subst b
  exact weightMode B hu n a

/-- Forgetting the output subtype gives the actual native mode. -/
theorem coe_weightModeAt_apply {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a b : ℂ) (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) (x : Weight B a) :
    (↑(weightModeAt B hu n a b hb x) : M) = ((B.field u)[[n]]) x := by
  subst b
  exact coe_weightMode_apply B hu n a x

/-- Reindexing the output weight keeps the shifted nilpotent-action identity. -/
theorem nilpotentPart_weightModeAt {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a b : ℂ) (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) (x : Weight B a) :
    nilpotentPart B b (weightModeAt B hu n a b hb x) =
      weightModeAt B hu n a b hb (nilpotentPart B a x) := by
  subst b
  simpa only [weightModeAt] using nilpotentPart_weightMode B hu n a x

end TauCeti.VertexOperator.WeightCompletion
