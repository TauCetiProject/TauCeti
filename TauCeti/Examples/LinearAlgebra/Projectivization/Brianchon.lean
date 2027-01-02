/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Projectivization.Conic
public import TauCeti.LinearAlgebra.Projectivization.Brianchon
import Mathlib.Algebra.Field.Rat
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# Checks for Brianchon's theorem

`Projectivization.brianchon` says that the diagonals of a hexagon pass through one point if its
sides are tangent to a conic at six points, no three of them collinear. This file applies it to some
conics, and checks that the condition on the points cannot be dropped.

* `TauCeti.Examples.ProjectivizationBrianchon.brianchon_parabola`: the theorem for any six tangents
  of the conic `y² = xz`. Over `𝔽₅`, these are all the tangents.
* `TauCeti.Examples.ProjectivizationBrianchon.cross_tangent_eq_nucleus`: in characteristic two, any
  two tangents of this conic meet at `[0:1:0]`, so all vertices of the hexagon are this point.
* `TauCeti.Examples.ProjectivizationBrianchon.not_exists_tangents`: over a field with at most four
  elements, the hypotheses of the theorem are never satisfied.
* `TauCeti.Examples.ProjectivizationBrianchon.isCollinear_diagonals_circle`: a hexagon over `ℚ` with
  sides tangent to `x² + y² = z²`, whose diagonals meet at `[1:-1:-17]`.
* `TauCeti.Examples.ProjectivizationBrianchon.exists_not_concurrent`: for the double line `z² = 0`
  there are six points and six lines that satisfy the other hypotheses, such that the diagonals do
  not pass through one point.
-/

open Projectivization TauCeti.Examples.ProjectivizationConic
open scoped LinearAlgebra.Projectivization Matrix

public section

namespace TauCeti.Examples.ProjectivizationBrianchon

section Field

variable {K : Type*} [Field K]

/-- Brianchon's theorem for six tangents of the conic `y² = xz`. -/
theorem brianchon_parabola [DecidableEq K] {x : Fin 6 → Option K} (hx : Function.Injective x) :
    ∃ O : ℙ K (Fin 3 → K),
      IsCollinear {cross (tangent (x 0)) (tangent (x 1)), cross (tangent (x 3)) (tangent (x 4)),
        O} ∧
      IsCollinear {cross (tangent (x 1)) (tangent (x 2)), cross (tangent (x 4)) (tangent (x 5)),
        O} ∧
      IsCollinear {cross (tangent (x 2)) (tangent (x 3)), cross (tangent (x 5)) (tangent (x 0)),
        O} :=
  have h₃ := ((isGeneralPosition_iff_of_rank_eq_three (by simp)).1
    (isGeneralPosition_point.comp hx)).2
  brianchon (parabola K) (point ∘ x) (tangent ∘ x) (fun i => parabola_rep_eq_zero_iff.2 ⟨x i, rfl⟩)
    (fun i j k hij hjk hik => h₃ i j k hij hik hjk) (fun i => point_orthogonal_tangent (x i))
    fun _ _ => eq_point_of_orthogonal_tangent

/-- In characteristic two, any two tangents of the conic `y² = xz` meet at its nucleus `[0:1:0]`. -/
theorem cross_tangent_eq_nucleus [DecidableEq K] [CharP K 2] {x y : Option K} (hxy : x ≠ y) :
    cross (tangent x) (tangent y) = (hyperoval none : ℙ K (Fin 3 → K)) :=
  (eq_cross_of_orthogonal (tangent_injective.ne hxy) (nucleus_orthogonal_tangent x)
    (nucleus_orthogonal_tangent y)).symm

/-- Over a field with at most four elements, no quadratic form, points and lines satisfy the
hypotheses of Brianchon's theorem. -/
theorem not_exists_tangents [Finite K] (hK : Nat.card K ≤ 4) :
    ¬ ∃ (Q : QuadraticForm K (Fin 3 → K)) (p t : Fin 6 → ℙ K (Fin 3 → K)),
      (∀ i, Q (p i).rep = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ IsCollinear {p i, p j, p k}) ∧
      (∀ i, (p i).orthogonal (t i)) ∧
      ∀ i (x : ℙ K (Fin 3 → K)), x.orthogonal (t i) → Q x.rep = 0 → x = p i := by
  classical
  rintro ⟨Q, p, t, hQ, hp, ht, htan⟩
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 6, ∃ k, i ≠ k ∧ j ≠ k) i j
    exact ne₁₂_of_not_isCollinear (hp i j k hne hjk hik) hij
  refine not_exists_quadraticForm hK ((isGeneralPosition_iff_of_rank_eq_three (by simp)).2
    ⟨hinj, fun i j k hij hik hjk => hp i j k hij hjk hik⟩) ⟨Q, ?_, hQ⟩
  -- If `Q = 0`, then the lines `t 0` and `t 1` have only one point each, but they meet.
  rintro rfl
  have h01 : p 0 ≠ p 1 := hinj.ne (by decide)
  have ht01 : t 0 ≠ t 1 := fun h => h01 (htan 1 _ (h ▸ ht 0) (by simp))
  exact h01 ((htan 0 _ (cross_orthogonal_left ht01) (by simp)).symm.trans
    (htan 1 _ (cross_orthogonal_right ht01) (by simp)))

end Field

section Circle

/-- The quadratic form `x² + y² - z²` over `ℚ`. -/
def circle : QuadraticForm ℚ (Fin 3 → ℚ) :=
  .ternary ![1, 1, -1, 0, 0, 0]

@[simp]
theorem circle_apply (v : Fin 3 → ℚ) : circle v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp [circle, sub_eq_add_neg]

/-- The points `[1:0:1]`, `[3:4:5]`, `[0:1:1]`, `[-1:0:1]`, `[-4:-3:5]`, `[0:-1:1]` of the conic
`x² + y² = z²`. -/
def circlePoint (i : Fin 6) : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ (![![1, 0, 1], ![3, 4, 5], ![0, 1, 1], ![-1, 0, 1], ![-4, -3, 5], ![0, -1, 1]] i)
    fun h => by fin_cases i <;> simpa using congrFun h 2

/-- The normals `[a:b:-c]` of the tangents of the conic `x² + y² = z²` at the points
`circlePoint i = [a:b:c]`. -/
def circleTangent (i : Fin 6) : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ (![![1, 0, -1], ![3, 4, -5], ![0, 1, -1], ![-1, 0, -1], ![-4, -3, -5], ![0, -1, -1]] i)
    fun h => by fin_cases i <;> simpa using congrFun h 2

/-- A point `[v]` of the conic `x² + y² = z²` on the tangent at a point `[a:b:c]` is `[a:b:c]`. -/
private theorem cross_eq_zero_of_tangent {v : Fin 3 → ℚ} {a b c : ℚ} (hc : c ≠ 0)
    (h : a ^ 2 + b ^ 2 = c ^ 2) (hv : v 0 * a + v 1 * b + v 2 * -c = 0)
    (hQ : v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 = 0) : v ⨯₃ ![a, b, c] = 0 := by
  have h₂ : v 0 * b - v 1 * a = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * h + c ^ 2 * hQ - (v 0 * a + v 1 * b + v 2 * c) * hv
  have h₁ : v 2 * a - v 0 * c = 0 := (mul_eq_zero.1 (by
    linear_combination -a * hv + v 0 * h - b * h₂ : c * (v 2 * a - v 0 * c) = 0)).resolve_left hc
  have h₀ : v 1 * c - v 2 * b = 0 := (mul_eq_zero.1 (by
    linear_combination b * hv - v 1 * h - a * h₂ : c * (v 1 * c - v 2 * b) = 0)).resolve_left hc
  simp [cross_apply, h₀, h₁, h₂]

/-- The points `circlePoint i` and the lines `circleTangent i` satisfy the hypotheses of Brianchon's
theorem for the conic `x² + y² = z²`. -/
theorem circle_hypotheses :
    (∀ i, circle (circlePoint i).rep = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        ¬ IsCollinear {circlePoint i, circlePoint j, circlePoint k}) ∧
      (∀ i, (circlePoint i).orthogonal (circleTangent i)) ∧
      ∀ i (x : ℙ ℚ (Fin 3 → ℚ)), x.orthogonal (circleTangent i) → circle x.rep = 0 →
        x = circlePoint i := by
  refine ⟨fun i => ?_, fun i j k hij hjk hik => ?_, fun i => ?_, fun i x => ?_⟩
  · rw [circlePoint, QuadraticMap.map_rep_mk_eq_zero_iff, circle_apply]
    fin_cases i <;> norm_num
  · rw [circlePoint, circlePoint, circlePoint, isCollinear_mk_iff_det_eq_zero,
      Matrix.det_fin_three]
    -- Compute the determinants in `ℤ`.
    let u : Fin 6 → Fin 3 → ℤ :=
      ![![1, 0, 1], ![3, 4, 5], ![0, 1, 1], ![-1, 0, 1], ![-4, -3, 5], ![0, -1, 1]]
    have hu (i : Fin 6) (l : Fin 3) : (![![1, 0, 1], ![3, 4, 5], ![0, 1, 1], ![-1, 0, 1],
        ![-4, -3, 5], ![0, -1, 1]] : Fin 6 → Fin 3 → ℚ) i l = u i l := by
      fin_cases i <;> fin_cases l <;> simp [u]
    have hdet : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        u i 0 * u j 1 * u k 2 - u i 0 * u j 2 * u k 1 - u i 1 * u j 0 * u k 2 +
          u i 1 * u j 2 * u k 0 + u i 2 * u j 0 * u k 1 - u i 2 * u j 1 * u k 0 ≠ 0 := by
      decide
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, hu]
    exact_mod_cast hdet i j k hij hjk hik
  · rw [circlePoint, circleTangent, orthogonal_mk, Matrix.vec3_dotProduct]
    fin_cases i <;> norm_num
  · induction x with | h v hv =>
    rw [circleTangent, orthogonal_mk, Matrix.vec3_dotProduct, QuadraticMap.map_rep_mk_eq_zero_iff,
      circle_apply, circlePoint, mk_eq_mk_iff_crossProduct_eq_zero]
    intro h hQ
    fin_cases i <;> exact cross_eq_zero_of_tangent (by norm_num) (by norm_num) h hQ

/-- The points `[2:1:2]`, `[1:3:3]`, `[1:-1:-1]`, `[3:1:-3]`, `[1:2:-2]`, `[1:-1:1]`. -/
def circleVertex (i : Fin 6) : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ (![![2, 1, 2], ![1, 3, 3], ![1, -1, -1], ![3, 1, -3], ![1, 2, -2], ![1, -1, 1]] i)
    fun h => by fin_cases i <;> simpa using congrFun h 2

/-- The vertices of the hexagon with the sides `circleTangent i` are the points `circleVertex i`. -/
theorem cross_circleTangent (i : Fin 6) :
    cross (circleTangent i) (circleTangent (i + 1)) = circleVertex i := by
  refine cross_mk_eq_mk _ _ _ (r := ![2, 1, -1, -1, -2, 1] i) ?_ ?_ <;> fin_cases i <;>
    norm_num [cross_apply]

/-- The diagonals of the hexagon with the sides `circleTangent i` pass through `[1:-1:-17]`. -/
theorem isCollinear_diagonals_circle :
    let O : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, -1, -17] (by simp)
    IsCollinear {circleVertex 0, circleVertex 3, O} ∧
      IsCollinear {circleVertex 1, circleVertex 4, O} ∧
      IsCollinear {circleVertex 2, circleVertex 5, O} := by
  refine ⟨?_, ?_, ?_⟩ <;> refine (isCollinear_mk_iff_det_eq_zero _ _ _).2 ?_ <;>
    norm_num [Matrix.det_fin_three]

end Circle

/-- In Brianchon's theorem the points cannot be collinear. The points `[1:i:0]` for `i = 0, ..., 5`
are distinct points of the double line `z² = 0`. The line `t i` joins `[1:i:0]` to `[0:0:1]` for
`i ≤ 2`, to `[1:1:1]` for `i = 3, 4` and to `[2:1:1]` for `i = 5`, so it meets the double line only
at `[1:i:0]`. But the diagonals of the hexagon with the sides `t i` do not pass through one
point. -/
theorem exists_not_concurrent :
    ∃ (Q : QuadraticForm ℚ (Fin 3 → ℚ)) (p t : Fin 6 → ℙ ℚ (Fin 3 → ℚ)),
      (∀ i, Q (p i).rep = 0) ∧ Function.Injective p ∧ (∀ i, (p i).orthogonal (t i)) ∧
      (∀ i (x : ℙ ℚ (Fin 3 → ℚ)), x.orthogonal (t i) → Q x.rep = 0 → x = p i) ∧
      ¬ ∃ O : ℙ ℚ (Fin 3 → ℚ),
        IsCollinear {cross (t 0) (t 1), cross (t 3) (t 4), O} ∧
        IsCollinear {cross (t 1) (t 2), cross (t 4) (t 5), O} ∧
        IsCollinear {cross (t 2) (t 3), cross (t 5) (t 0), O} := by
  let p (i : Fin 6) : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, (i : ℕ), 0] (by simp)
  let t (i : Fin 6) : ℙ ℚ (Fin 3 → ℚ) :=
    mk ℚ ![(i : ℕ), -1, ![0, 0, 0, -2, -3, -9] i] (by simp)
  refine ⟨.ternary ![0, 0, 1, 0, 0, 0], p, t, fun i => ?_, fun i j h => ?_, fun i => ?_,
    fun i x => ?_, ?_⟩
  · rw [QuadraticMap.map_rep_mk_eq_zero_iff]
    simp
  · have := congrFun ((mk_eq_mk_iff_crossProduct_eq_zero _ _).1 h) 2
    have h' : ((j : ℕ) : ℚ) = (i : ℕ) := by simpa [cross_apply, sub_eq_zero] using this
    exact Fin.ext (by exact_mod_cast h'.symm)
  · rw [orthogonal_mk, Matrix.vec3_dotProduct]
    simp
  · induction x with | h v hv =>
    rw [orthogonal_mk, Matrix.vec3_dotProduct, QuadraticMap.map_rep_mk_eq_zero_iff,
      mk_eq_mk_iff_crossProduct_eq_zero]
    intro h hQ
    have hv₂ : v 2 = 0 := by simpa using hQ
    have h' : v 0 * (i : ℕ) - v 1 = 0 := by simpa [hv₂, sub_eq_add_neg] using h
    simp [cross_apply, hv₂, h']
  -- The first two diagonals meet only at `[0:0:1]`, which is not on the third one.
  · have h₀₁ : cross (t 0) (t 1) = mk ℚ ![0, 0, 1] (by simp) :=
      cross_mk_eq_mk _ _ _ one_ne_zero (by norm_num [cross_apply])
    have h₁₂ : cross (t 1) (t 2) = mk ℚ ![0, 0, 1] (by simp) :=
      cross_mk_eq_mk _ _ _ one_ne_zero (by norm_num [cross_apply])
    have h₂₃ : cross (t 2) (t 3) = mk ℚ ![2, 4, 1] (by simp) :=
      cross_mk_eq_mk _ _ _ one_ne_zero (by norm_num [cross_apply])
    have h₃₄ : cross (t 3) (t 4) = mk ℚ ![1, 1, 1] (by simp) :=
      cross_mk_eq_mk _ _ _ one_ne_zero (by norm_num [cross_apply])
    have h₄₅ : cross (t 4) (t 5) = mk ℚ ![6, 21, 1] (by simp) :=
      cross_mk_eq_mk _ _ _ one_ne_zero (by norm_num [cross_apply])
    have h₅₀ : cross (t 5) (t 0) = mk ℚ ![9, 0, 5] (by simp) :=
      cross_mk_eq_mk _ _ _ (neg_ne_zero.2 one_ne_zero) (by norm_num [cross_apply])
    rw [h₀₁, h₁₂, h₂₃, h₃₄, h₄₅, h₅₀]
    rintro ⟨O, hO⟩
    induction O with | h w hw =>
    simp only [isCollinear_mk_iff_det_eq_zero, Matrix.det_fin_three] at hO
    norm_num at hO
    obtain ⟨h₀, h₁, h₂⟩ := hO
    refine hw (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith

end TauCeti.Examples.ProjectivizationBrianchon
