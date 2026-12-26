/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Desargues
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Checks for Desargues' theorem

Desargues' theorem `Projectivization.desargues` has eight hypotheses besides the definition of
the three meets: the two triangles are not degenerate, they are in perspective from a point, and
their corresponding sides lie on distinct lines. This file checks, in the projective plane over
`ℚ`, that the hypotheses can all hold, and, in the projective plane over every division ring,
that none of the eight can be dropped.

* `TauCeti.Examples.ProjectivizationDesargues.exists_isCollinear_rat`: over `ℚ`, the triangles
  `[1:0:0], [0:1:0], [0:0:1]` and `[2:1:1], [1:2:1], [1:1:2]`, in perspective from `[1:1:1]`,
  satisfy every hypothesis; their meets are `[1:-1:0]`, `[1:0:-1]`, `[0:1:-1]`.
* `TauCeti.Examples.ProjectivizationDesargues.exists_not_isCollinear_of_not_perspective`: the
  perspectivity through `A` cannot be dropped.
* `TauCeti.Examples.ProjectivizationDesargues.exists_not_isCollinear_of_degenerate`: the first
  triangle cannot be degenerate.
* `TauCeti.Examples.ProjectivizationDesargues.exists_not_isCollinear_of_isCollinear_sides`: the
  sides `AB` and `A'B'` cannot lie on one line.

The statement of Desargues' theorem is symmetric under permuting the three labels and under
exchanging the two triangles. These symmetries carry the last three configurations to
configurations that violate any one of the eight hypotheses and satisfy the other seven; the
relabelled configurations are not stated separately.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem IV.5 and Theorem V.18.
-/

open Projectivization
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.ProjectivizationDesargues

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Three nonzero vectors of `K³` admitting only the trivial left relation give non-collinear
points. -/
private theorem not_isCollinear_mk_of_forall {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0)
    (h : ∀ a b c : K, a * u 0 + b * v 0 + c * w 0 = 0 → a * u 1 + b * v 1 + c * w 1 = 0 →
      a * u 2 + b * v 2 + c * w 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ¬ IsCollinear {mk K u hu, mk K v hv, mk K w hw} := by
  rw [← linearIndependent_iff_not_isCollinear_mk, Fintype.linearIndependent_iff]
  intro g hg
  have hg' (i : Fin 3) := congrFun hg i
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hg'
  obtain ⟨h₀, h₁, h₂⟩ := h (g 0) (g 1) (g 2) (hg' 0) (hg' 1) (hg' 2)
  intro i
  fin_cases i <;> assumption

variable (K) in
/-- The point `[1:0:0]`. -/
private abbrev e₀ : ℙ K (Fin 3 → K) :=
  mk K ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[0:1:0]`. -/
private abbrev e₁ : ℙ K (Fin 3 → K) :=
  mk K ![0, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[0:0:1]`. -/
private abbrev e₂ : ℙ K (Fin 3 → K) :=
  mk K ![0, 0, 1] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[1:1:1]`. -/
private abbrev p₁₁₁ : ℙ K (Fin 3 → K) :=
  mk K ![1, 1, 1] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[0:1:1]`. -/
private abbrev p₀₁₁ : ℙ K (Fin 3 → K) :=
  mk K ![0, 1, 1] (by simp [funext_iff, Fin.forall_fin_succ])

/-- The coordinate points are not collinear. -/
private theorem not_isCollinear_e₀_e₁_e₂ : ¬ IsCollinear {e₀ K, e₁ K, e₂ K} :=
  not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all

/-- A set containing the three coordinate points is not collinear. -/
private theorem not_isCollinear_of_coordinate_subset {s : Set (ℙ K (Fin 3 → K))}
    (h₀ : e₀ K ∈ s) (h₁ : e₁ K ∈ s) (h₂ : e₂ K ∈ s) : ¬ IsCollinear s := fun hs =>
  not_isCollinear_e₀_e₁_e₂ <| isCollinear_subset _ _ (by simp [Set.insert_subset_iff, *]) hs

/-- The perspectivity through `A` cannot be dropped from Desargues' theorem: over every division
ring, the triangles `A, B, C = [1:0:0], [0:1:0], [0:0:1]` and `A', B', C' = B, C, A`, with
`O = [0:0:1]`, satisfy every other hypothesis, and their meets `X = [0:1:0]`, `Y = [1:0:0]`,
`Z = [0:0:1]` are not collinear, while `{O, A, A'}` is not collinear. -/
theorem exists_not_isCollinear_of_not_perspective :
    ∃ O A B C A' B' C' X Y Z : ℙ K (Fin 3 → K),
      ¬ IsCollinear {A, B, C} ∧ ¬ IsCollinear {A', B', C'} ∧
      ¬ IsCollinear {O, A, A'} ∧ IsCollinear {O, B, B'} ∧ IsCollinear {O, C, C'} ∧
      ¬ IsCollinear {A, B, A', B'} ∧ ¬ IsCollinear {A, C, A', C'} ∧
      ¬ IsCollinear {B, C, B', C'} ∧
      IsCollinear {A, B, X} ∧ IsCollinear {A', B', X} ∧
      IsCollinear {A, C, Y} ∧ IsCollinear {A', C', Y} ∧
      IsCollinear {B, C, Z} ∧ IsCollinear {B', C', Z} ∧
      ¬ IsCollinear {X, Y, Z} :=
  ⟨e₂ K, e₀ K, e₁ K, e₂ K, e₁ K, e₂ K, e₀ K, e₁ K, e₀ K, e₂ K,
    not_isCollinear_e₀_e₁_e₂, not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    isCollinear_triple_left_self _ _, isCollinear_triple_self _ _,
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    isCollinear_triple_right_self _ _, isCollinear_triple_left_self _ _,
    isCollinear_triple_left_self _ _, isCollinear_triple_right_self _ _,
    isCollinear_triple_right_self _ _, isCollinear_triple_left_self _ _,
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp)⟩

/-- A triangle of Desargues' theorem cannot be degenerate: over every division ring,
`O = A = B = C = [1:1:1]` and the coordinate points `A', B', C' = [1:0:0], [0:1:0], [0:0:1]`
make `{A, B, C}` collinear and satisfy every other hypothesis, and their meets `X = A'`,
`Y = C'`, `Z = B'` are not collinear. -/
theorem exists_not_isCollinear_of_degenerate :
    ∃ O A B C A' B' C' X Y Z : ℙ K (Fin 3 → K),
      IsCollinear {A, B, C} ∧ ¬ IsCollinear {A', B', C'} ∧
      IsCollinear {O, A, A'} ∧ IsCollinear {O, B, B'} ∧ IsCollinear {O, C, C'} ∧
      ¬ IsCollinear {A, B, A', B'} ∧ ¬ IsCollinear {A, C, A', C'} ∧
      ¬ IsCollinear {B, C, B', C'} ∧
      IsCollinear {A, B, X} ∧ IsCollinear {A', B', X} ∧
      IsCollinear {A, C, Y} ∧ IsCollinear {A', C', Y} ∧
      IsCollinear {B, C, Z} ∧ IsCollinear {B', C', Z} ∧
      ¬ IsCollinear {X, Y, Z} := by
  -- No two coordinate points are collinear with `[1:1:1]`.
  have h₀₁ : ¬ IsCollinear {e₀ K, e₁ K, p₁₁₁ K} :=
    not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all
  have h₀₂ : ¬ IsCollinear {e₀ K, e₂ K, p₁₁₁ K} :=
    not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all
  have h₁₂ : ¬ IsCollinear {e₁ K, e₂ K, p₁₁₁ K} :=
    not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all
  have hsub {x y : ℙ K (Fin 3 → K)} (h : ¬ IsCollinear {x, y, p₁₁₁ K}) :
      ¬ IsCollinear {p₁₁₁ K, p₁₁₁ K, x, y} := fun h' =>
    h (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h')
  exact ⟨p₁₁₁ K, p₁₁₁ K, p₁₁₁ K, p₁₁₁ K, e₀ K, e₁ K, e₂ K, e₀ K, e₂ K, e₁ K,
    isCollinear_triple_self _ _, not_isCollinear_e₀_e₁_e₂, isCollinear_triple_self _ _,
    isCollinear_triple_self _ _, isCollinear_triple_self _ _, hsub h₀₁, hsub h₀₂, hsub h₁₂,
    isCollinear_triple_self _ _, isCollinear_triple_left_self _ _,
    isCollinear_triple_self _ _, isCollinear_triple_right_self _ _,
    isCollinear_triple_self _ _, isCollinear_triple_left_self _ _,
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp)⟩

/-- The corresponding sides of Desargues' theorem cannot lie on one line: over every division
ring, the triangles `A, B, C = [1:0:0], [0:1:0], [0:0:1]` and `A', B', C' = [0:1:0], [1:0:0],
[0:1:1]`, with `O = [0:1:0]`, have the sides `AB` and `A'B'` on one line and satisfy every other
hypothesis, and their meets `X = [1:0:0]`, `Y = [0:0:1]`, `Z = [0:1:1]` are not collinear. -/
theorem exists_not_isCollinear_of_isCollinear_sides :
    ∃ O A B C A' B' C' X Y Z : ℙ K (Fin 3 → K),
      ¬ IsCollinear {A, B, C} ∧ ¬ IsCollinear {A', B', C'} ∧
      IsCollinear {O, A, A'} ∧ IsCollinear {O, B, B'} ∧ IsCollinear {O, C, C'} ∧
      IsCollinear {A, B, A', B'} ∧
      ¬ IsCollinear {A, C, A', C'} ∧ ¬ IsCollinear {B, C, B', C'} ∧
      IsCollinear {A, B, X} ∧ IsCollinear {A', B', X} ∧
      IsCollinear {A, C, Y} ∧ IsCollinear {A', C', Y} ∧
      IsCollinear {B, C, Z} ∧ IsCollinear {B', C', Z} ∧
      ¬ IsCollinear {X, Y, Z} := by
  -- `[0:1:1]` is the sum of `[0:1:0]` and `[0:0:1]`, and is collinear with no other pair of
  -- coordinate points.
  have hq : IsCollinear {e₁ K, e₂ K, p₀₁₁ K} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by ext i; fin_cases i <;> simp)
  have hq' : IsCollinear {e₁ K, p₀₁₁ K, e₂ K} := by
    rwa [Set.pair_comm]
  have h₁₀ : ¬ IsCollinear {e₁ K, e₀ K, p₀₁₁ K} :=
    not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all
  have h₀₂ : ¬ IsCollinear {e₀ K, e₂ K, p₀₁₁ K} :=
    not_isCollinear_mk_of_forall _ _ _ fun a b c h₀ h₁ h₂ => by simp_all
  exact ⟨e₁ K, e₀ K, e₁ K, e₂ K, e₁ K, e₀ K, p₀₁₁ K, e₀ K, e₂ K, p₀₁₁ K,
    not_isCollinear_e₀_e₁_e₂, h₁₀, isCollinear_triple_left_self _ _,
    isCollinear_triple_self _ _, hq,
    by simpa using isCollinear_pair (e₁ K) (e₀ K),
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    not_isCollinear_of_coordinate_subset (by simp) (by simp) (by simp),
    isCollinear_triple_left_self _ _, isCollinear_triple_right_self _ _,
    isCollinear_triple_right_self _ _, hq', hq, isCollinear_triple_right_self _ _, h₀₂⟩

end DivisionRing

/-- Over `ℚ`, Desargues' theorem applies non-degenerately: the triangles
`A, B, C = [1:0:0], [0:1:0], [0:0:1]` and `A', B', C' = [2:1:1], [1:2:1], [1:1:2]`, in perspective
from `O = [1:1:1]`, with the meets `X = [1:-1:0]`, `Y = [1:0:-1]`, `Z = [0:1:-1]`, satisfy every
hypothesis of `Projectivization.desargues`, and the meets are collinear. -/
theorem exists_isCollinear_rat :
    ∃ O A B C A' B' C' X Y Z : ℙ ℚ (Fin 3 → ℚ),
      ¬ IsCollinear {A, B, C} ∧ ¬ IsCollinear {A', B', C'} ∧
      IsCollinear {O, A, A'} ∧ IsCollinear {O, B, B'} ∧ IsCollinear {O, C, C'} ∧
      ¬ IsCollinear {A, B, A', B'} ∧ ¬ IsCollinear {A, C, A', C'} ∧
      ¬ IsCollinear {B, C, B', C'} ∧
      IsCollinear {A, B, X} ∧ IsCollinear {A', B', X} ∧
      IsCollinear {A, C, Y} ∧ IsCollinear {A', C', Y} ∧
      IsCollinear {B, C, Z} ∧ IsCollinear {B', C', Z} ∧
      IsCollinear {X, Y, Z} := by
  -- Representatives: `a' = o + a`, `b' = o + b`, `c' = o + c`, and the meets are `a - b`,
  -- `a - c`, `b - c`.
  let A' : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![2, 1, 1] (by simp [funext_iff, Fin.forall_fin_succ])
  let B' : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 2, 1] (by simp [funext_iff, Fin.forall_fin_succ])
  let C' : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 1, 2] (by simp [funext_iff, Fin.forall_fin_succ])
  let X : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, -1, 0] (by simp [funext_iff, Fin.forall_fin_succ])
  let Y : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 0, -1] (by simp [funext_iff, Fin.forall_fin_succ])
  let Z : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![0, 1, -1] (by simp [funext_iff, Fin.forall_fin_succ])
  have hABC : ¬ IsCollinear {e₀ ℚ, e₁ ℚ, e₂ ℚ} := not_isCollinear_e₀_e₁_e₂
  have hABC' : ¬ IsCollinear {A', B', C'} :=
    (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 <| by norm_num [Matrix.det_fin_three]
  have hAB : ¬ IsCollinear {e₀ ℚ, e₁ ℚ, A'} :=
    (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 <| by norm_num [Matrix.det_fin_three]
  have hAC : ¬ IsCollinear {e₀ ℚ, e₂ ℚ, A'} :=
    (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 <| by norm_num [Matrix.det_fin_three]
  have hBC : ¬ IsCollinear {e₁ ℚ, e₂ ℚ, B'} :=
    (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 <| by norm_num [Matrix.det_fin_three]
  have hsub {x y z w : ℙ ℚ (Fin 3 → ℚ)} (h : ¬ IsCollinear {x, y, z}) :
      ¬ IsCollinear {x, y, z, w} := fun h' =>
    h (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h')
  have hOA : IsCollinear {p₁₁₁ ℚ, e₀ ℚ, A'} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by ext i; fin_cases i <;> norm_num)
  have hOB : IsCollinear {p₁₁₁ ℚ, e₁ ℚ, B'} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by ext i; fin_cases i <;> norm_num)
  have hOC : IsCollinear {p₁₁₁ ℚ, e₂ ℚ, C'} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by ext i; fin_cases i <;> norm_num)
  have hX : IsCollinear {e₀ ℚ, e₁ ℚ, X} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  have hX' : IsCollinear {A', B', X} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  have hY : IsCollinear {e₀ ℚ, e₂ ℚ, Y} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  have hY' : IsCollinear {A', C', Y} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  have hZ : IsCollinear {e₁ ℚ, e₂ ℚ, Z} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  have hZ' : IsCollinear {B', C', Z} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 (-1) (by ext i; fin_cases i <;> norm_num)
  exact ⟨p₁₁₁ ℚ, e₀ ℚ, e₁ ℚ, e₂ ℚ, A', B', C', X, Y, Z, hABC, hABC', hOA, hOB, hOC,
    hsub hAB, hsub hAC, hsub hBC, hX, hX', hY, hY', hZ, hZ',
    desargues hABC hABC' hOA hOB hOC (hsub hAB) (hsub hAC) (hsub hBC) hX hX' hY hY' hZ hZ'⟩

end TauCeti.Examples.ProjectivizationDesargues

