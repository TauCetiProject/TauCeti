/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.LinearAlgebra.Projectivization.GeneralPosition
public import TauCeti.LinearAlgebra.QuadraticForm.FinThree
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.Projectivization.Conic.Points
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# The conic `y² = xz`

The conic `y² = xz` in the projective plane over a field `K` consists of the points `[1:t:t²]` for
`t` in `K` and of the point `[0:0:1]`. This file describes its points and tangents, for use in the
examples on the theorems of Pascal and Brianchon.

* `TauCeti.Examples.ProjectivizationConic.parabola_rep_eq_zero_iff`: the points above are all the
  points of the conic.
* `TauCeti.Examples.ProjectivizationConic.isGeneralPosition_point`: no three of them are collinear.
* `TauCeti.Examples.ProjectivizationConic.natCard_parabola`: over a finite field with `q` elements
  there are `q + 1` of them, so six over `𝔽₅` and nine over `𝔽₈`. So the bound `max 4 (q + 1)` of
  `Projectivization.IsGeneralPosition.natCard_le_max_of_quadraticForm` is attained for `q ≥ 3`.
* `TauCeti.Examples.ProjectivizationConic.eq_point_of_orthogonal_tangent`: the line with normal
  `[t²:-2t:1]` (for `[0:0:1]`, the line with normal `[1:0:0]`) is tangent to the conic.
* `TauCeti.Examples.ProjectivizationConic.nucleus_orthogonal_tangent`: in characteristic two, all
  tangents pass through the nucleus `[0:1:0]`.
* `TauCeti.Examples.ProjectivizationConic.isGeneralPosition_hyperoval`: in characteristic two, no
  three points of the conic together with its nucleus are collinear. Over `𝔽₄` these are six points,
  and they lie on no conic (`TauCeti.Examples.ProjectivizationConic.not_exists_quadraticForm`).
-/

open Projectivization
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.ProjectivizationConic

variable {K : Type*} [Field K]

variable (K) in
/-- The quadratic form `y² - xz`, whose zero set is the conic `y² = xz`. -/
def parabola : QuadraticForm K (Fin 3 → K) :=
  .ternary ![0, 1, 0, 0, -1, 0]

@[simp]
theorem parabola_apply (v : Fin 3 → K) : parabola K v = v 1 ^ 2 - v 0 * v 2 := by
  simp [parabola, sub_eq_add_neg]

/-- The point `[1:t:t²]` of the conic `y² = xz` for `t` in `K`, and its point `[0:0:1]` for
`none`. -/
def point : Option K → ℙ K (Fin 3 → K)
  | none => mk K ![0, 0, 1] (by simp [funext_iff, Fin.forall_fin_succ])
  | some t => mk K ![1, t, t ^ 2] (by simp [funext_iff, Fin.forall_fin_succ])

@[simp]
theorem point_none :
    point (none : Option K) = mk K ![0, 0, 1] (by simp [funext_iff, Fin.forall_fin_succ]) :=
  (rfl)

@[simp]
theorem point_some (t : K) :
    point (some t) = mk K ![1, t, t ^ 2] (by simp [funext_iff, Fin.forall_fin_succ]) :=
  (rfl)

/-- The normal `[t²:-2t:1]` of the tangent of the conic `y² = xz` at `[1:t:t²]`, and the normal
`[1:0:0]` of its tangent at `[0:0:1]`. -/
def tangent : Option K → ℙ K (Fin 3 → K)
  | none => mk K ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ])
  | some t => mk K ![t ^ 2, -2 * t, 1] (by simp [funext_iff, Fin.forall_fin_succ])

@[simp]
theorem tangent_none :
    tangent (none : Option K) = mk K ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ]) :=
  (rfl)

@[simp]
theorem tangent_some (t : K) :
    tangent (some t) =
      mk K ![t ^ 2, -2 * t, 1] (by simp [funext_iff, Fin.forall_fin_succ]) :=
  (rfl)

theorem parabola_ne_zero : parabola K ≠ 0 := fun h => by
  simpa using congr($h ![0, 1, 0])

/-- The conic `y² = xz` consists of the points `[1:t:t²]` and of `[0:0:1]`. -/
theorem parabola_rep_eq_zero_iff {x : ℙ K (Fin 3 → K)} :
    parabola K x.rep = 0 ↔ x ∈ Set.range point := by
  constructor
  · induction x with | h v hv =>
    rw [QuadraticMap.map_rep_mk_eq_zero_iff, parabola_apply]
    intro h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 = 0 := by simpa [h0] using h
      refine ⟨none, (mk_eq_mk_iff' ..).2 ⟨(v 2)⁻¹, ?_⟩⟩
      have h2 : v 2 ≠ 0 := fun h2 => hv (by ext i; fin_cases i <;> assumption)
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨some (v 1 / v 0), (mk_eq_mk_iff' ..).2 ⟨(v 0)⁻¹, ?_⟩⟩
      ext i; fin_cases i <;> simp [h0] <;> field_simp
      linear_combination -h
  · rintro ⟨_ | t, rfl⟩
    · rw [point_none, QuadraticMap.map_rep_mk_eq_zero_iff]
      simp
    · rw [point_some, QuadraticMap.map_rep_mk_eq_zero_iff]
      simp

/-- The conic `y² = xz` and, in characteristic two, its nucleus `[0:1:0]`. -/
def hyperoval : Option (Option K) → ℙ K (Fin 3 → K)
  | none => mk K ![0, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])
  | some x => point x

@[simp]
theorem hyperoval_none :
    hyperoval (none : Option (Option K)) =
      mk K ![0, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ]) :=
  (rfl)

@[simp]
theorem hyperoval_some (x : Option K) : hyperoval (some x) = point x :=
  (rfl)

/-- No three points of the conic `y² = xz` are collinear. -/
theorem isGeneralPosition_point : IsGeneralPosition (point : Option K → ℙ K (Fin 3 → K)) := by
  refine (isGeneralPosition_iff_of_rank_eq_three (by simp)).2 ⟨?_, ?_⟩
  · rintro (_ | s) (_ | t) h
    · rfl
    · simp [mk_eq_mk_iff_crossProduct_eq_zero, cross_apply] at h
    · simp [mk_eq_mk_iff_crossProduct_eq_zero, cross_apply] at h
    · rw [point_some, point_some, mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      have h0 : a = 1 := by simpa using congrFun ha 0
      simpa [h0] using (congrFun ha 1).symm
  · rintro (_ | r) (_ | s) (_ | t) hrs hrt hst <;>
      simp only [ne_eq, not_true_eq_false, Option.some.injEq] at hrs hrt hst <;>
      simp only [point_none, point_some] <;>
      rw [isCollinear_mk_iff_det_eq_zero, Matrix.det_fin_three] <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one] <;> intro h
    · exact hst (sub_eq_zero.1 (by linear_combination -h))
    · exact hrt (sub_eq_zero.1 (by linear_combination h))
    · exact hrs (sub_eq_zero.1 (by linear_combination -h))
    · refine mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hrs) (sub_ne_zero.2 hrt))
        (sub_ne_zero.2 hst) ?_
      linear_combination -h

/-- Over a finite field with `q` elements, the conic `y² = xz` has `q + 1` points. -/
theorem natCard_parabola [Finite K] :
    Nat.card {x : ℙ K (Fin 3 → K) // parabola K x.rep = 0} = Nat.card K + 1 := by
  rw [← Finite.card_option, Nat.card_congr (Equiv.ofInjective point
    (isGeneralPosition_point.injective (by simp)))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => parabola_rep_eq_zero_iff)

/-- Over `𝔽₅`, the conic `y² = xz` has six points. -/
example [Fact (Nat.Prime 5)] :
    Nat.card {x : ℙ (ZMod 5) (Fin 3 → ZMod 5) // parabola (ZMod 5) x.rep = 0} = 6 := by
  rw [natCard_parabola, Nat.card_zmod]

/-- Over `𝔽₈`, the conic `y² = xz` has nine points. -/
example : Nat.card {x : ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3) //
    parabola (GaloisField 2 3) x.rep = 0} = 9 := by
  rw [natCard_parabola, GaloisField.card 2 3 three_ne_zero]
  norm_num

/-- The line with normal `tangent x` passes through `point x`. -/
theorem point_orthogonal_tangent (x : Option K) : (point x).orthogonal (tangent x) := by
  rcases x with _ | t
  · rw [point_none, tangent_none, orthogonal_mk]
    simp
  · rw [point_some, tangent_some, orthogonal_mk, Matrix.vec3_dotProduct]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- The line with normal `tangent x` meets the conic `y² = xz` only at `point x`. -/
theorem eq_point_of_orthogonal_tangent {x : Option K} {y : ℙ K (Fin 3 → K)}
    (hy : y.orthogonal (tangent x)) (h : parabola K y.rep = 0) : y = point x := by
  obtain ⟨z, rfl⟩ := parabola_rep_eq_zero_iff.1 h
  rcases x with _ | t <;> rcases z with _ | s
  · rfl
  · rw [point_some, tangent_none, orthogonal_mk] at hy
    simp at hy
  · rw [point_none, tangent_some, orthogonal_mk] at hy
    simp at hy
  · rw [point_some, tangent_some, orthogonal_mk, Matrix.vec3_dotProduct] at hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy
    have : (s - t) ^ 2 = 0 := by linear_combination hy
    rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)]

/-- The conic `y² = xz` has different tangents at different points. -/
theorem tangent_injective : Function.Injective (tangent : Option K → ℙ K (Fin 3 → K)) :=
  fun x y h => isGeneralPosition_point.injective (by simp) <|
    eq_point_of_orthogonal_tangent (h ▸ point_orthogonal_tangent x)
      (parabola_rep_eq_zero_iff.2 ⟨x, rfl⟩)

/-- In characteristic two, all tangents of the conic `y² = xz` pass through `[0:1:0]`. -/
theorem nucleus_orthogonal_tangent [CharP K 2] (x : Option K) :
    (hyperoval none).orthogonal (tangent x) := by
  rcases x with _ | t
  · rw [hyperoval_none, tangent_none, orthogonal_mk]
    simp
  · rw [hyperoval_none, tangent_some, orthogonal_mk]
    simp [CharTwo.two_eq_zero]

/-- In characteristic two, no three points of the conic `y² = xz` together with `[0:1:0]` are
collinear. -/
theorem isGeneralPosition_hyperoval [CharP K 2] :
    IsGeneralPosition (hyperoval : Option (Option K) → ℙ K (Fin 3 → K)) := by
  -- No secant of the conic passes through `[0:1:0]`.
  have key {x y : Option K} (hxy : x ≠ y) :
      ¬ IsCollinear {hyperoval none, hyperoval (some x), hyperoval (some y)} := by
    rcases x with _ | s <;> rcases y with _ | t <;>
      simp only [ne_eq, not_true_eq_false, Option.some.injEq] at hxy <;>
      simp only [hyperoval_none, hyperoval_some, point_none, point_some] <;>
      rw [isCollinear_mk_iff_det_eq_zero, Matrix.det_fin_three] <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one] <;> intro h
    · simp at h
    · simp at h
    · refine pow_ne_zero 2 (sub_ne_zero.2 hxy) ?_
      linear_combination h + (t ^ 2 - s * t) * CharTwo.two_eq_zero (R := K)
  have hne (x : Option K) : hyperoval none ≠ hyperoval (some x) :=
    let ⟨_, hy⟩ := exists_ne x
    ne₁₂_of_not_isCollinear (key hy.symm)
  obtain ⟨h₂, h₃⟩ := (isGeneralPosition_iff_of_rank_eq_three (by simp)).1
    (isGeneralPosition_point (K := K))
  refine (isGeneralPosition_iff_of_rank_eq_three (by simp)).2 ⟨?_, ?_⟩
  · rintro (_ | x) (_ | y) hxy
    exacts [rfl, (hne y hxy).elim, (hne x hxy.symm).elim, congr_arg some (h₂ hxy)]
  · rintro (_ | x) (_ | y) (_ | z) hxy hxz hyz <;>
      simp only [ne_eq, not_true_eq_false, Option.some.injEq] at hxy hxz hyz
    · exact key hyz
    · rw [Set.insert_comm]
      exact key hxz
    · rw [Set.pair_comm, Set.insert_comm]
      exact key hxy
    · exact h₃ x y z hxy hxz hyz

/-- Over `𝔽₄` there are six points in general position. For example, the five points of the conic
`y² = xz` and its nucleus are in general position (`isGeneralPosition_hyperoval`). -/
theorem exists_isGeneralPosition_galoisField :
    ∃ p : Fin 6 → ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2), IsGeneralPosition p := by
  have hcard : Nat.card (Option (Option (GaloisField 2 2))) = 6 := by
    rw [Finite.card_option, Finite.card_option, GaloisField.card 2 2 two_ne_zero]
    norm_num
  exact ⟨_, isGeneralPosition_hyperoval.comp
    (Finite.equivFinOfCardEq hcard).symm.injective⟩

/-- Over a field with at most four elements, no six points in general position lie on a conic. Over
`𝔽₂` and `𝔽₃` there are no six points in general position, but over `𝔽₄` there are. -/
theorem not_exists_quadraticForm [Finite K] (hK : Nat.card K ≤ 4) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : IsGeneralPosition p) :
    ¬ ∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0 := by
  rintro ⟨Q, hQ, h⟩
  have := hp.natCard_le_max_of_quadraticForm (by simp) hQ h
  rw [Nat.card_fin] at this
  omega

end TauCeti.Examples.ProjectivizationConic
