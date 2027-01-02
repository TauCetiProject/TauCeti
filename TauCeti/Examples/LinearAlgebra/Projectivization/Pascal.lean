/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Projectivization.Conic
public import TauCeti.LinearAlgebra.Projectivization.Pascal
import Mathlib.Algebra.Field.Rat
import TauCeti.Examples.LinearAlgebra.Projectivization.CoordinateTriangle
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.Projectivization.Conic.Points
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# Checks for Pascal's theorem

`Projectivization.exists_quadraticForm_iff_isCollinear` says that the vertices of a hexagon lie on a
conic exactly when the three meets of opposite sides are collinear, if consecutive vertices are
distinct and opposite sides lie on distinct lines. This file applies it to some hexagons, and checks
that its hypotheses cannot be dropped.

* `TauCeti.Examples.ProjectivizationPascal.isCollinear_meets_parabola`: the meets are collinear for
  every hexagon of distinct points of the conic `y² = xz`.
* `TauCeti.Examples.ProjectivizationPascal.isCollinear_meets_of_isCollinear`: if the vertices lie
  alternately on two lines, this is Pappus' theorem.
* `TauCeti.Examples.ProjectivizationPascal.not_isCollinear_meets_of_natCard_le_four`: over a field
  with at most four elements, the meets of a hexagon in general position are never collinear. Over
  `𝔽₄` there are such hexagons
  (`TauCeti.Examples.ProjectivizationConic.exists_isGeneralPosition_galoisField`).
* `TauCeti.Examples.ProjectivizationPascal.meets_hexagonRat` and
  `TauCeti.Examples.ProjectivizationPascal.exists_quadraticForm_hexagonRat_iff`: the meets in
  coordinates for a hexagon over `ℚ` with five vertices on the conic `y² = xz`. Its vertices lie on
  a conic exactly if the sixth vertex is on that conic.
* `TauCeti.Examples.ProjectivizationPascal.exists_not_isCollinear_of_eq`: two consecutive vertices
  cannot be equal.
* `TauCeti.Examples.ProjectivizationPascal.exists_not_isCollinear_of_isCollinear_sides`: two
  opposite sides cannot lie on one line.

The statement of the theorem is invariant under a cyclic shift of the vertices, so the last two
hexagons show that none of its nine hypotheses can be dropped.
-/

open Projectivization TauCeti.Examples.CoordinateTriangle TauCeti.Examples.ProjectivizationConic
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.ProjectivizationPascal

variable {K : Type*} [Field K]

/-- For a hexagon in general position, the six vertices lie on a conic exactly when the meets of
opposite sides are collinear. -/
theorem exists_quadraticForm_iff_of_isGeneralPosition [DecidableEq K]
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : IsGeneralPosition p) :
    (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ↔
      IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  obtain ⟨hinj, h₃⟩ := (isGeneralPosition_iff_of_rank_eq_three (by simp)).1 hp
  have hsub {i j k l : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ IsCollinear {p i, p j, p k, p l} := fun h =>
    h₃ i j k hij hik hjk (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h)
  exact exists_quadraticForm_iff_isCollinear p (fun i => hinj.ne (by decide +revert))
    (hsub (by decide) (by decide) (by decide)) (hsub (by decide) (by decide) (by decide))
    (hsub (by decide) (by decide) (by decide))

/-- Pascal's theorem for the conic `y² = xz`: for a hexagon whose vertices are distinct points of
the conic, the meets of opposite sides are collinear. -/
theorem isCollinear_meets_parabola [DecidableEq K] {x : Fin 6 → Option K}
    (hx : Function.Injective x) :
    IsCollinear {cross (cross (point (x 0)) (point (x 1))) (cross (point (x 3)) (point (x 4))),
      cross (cross (point (x 1)) (point (x 2))) (cross (point (x 4)) (point (x 5))),
      cross (cross (point (x 2)) (point (x 3))) (cross (point (x 5)) (point (x 0)))} :=
  (exists_quadraticForm_iff_of_isGeneralPosition (isGeneralPosition_point.comp hx)).1
    ⟨parabola K, parabola_ne_zero, fun i => parabola_rep_eq_zero_iff.2 ⟨x i, rfl⟩⟩

/-- Over a field with at most four elements, the meets of opposite sides of a hexagon in general
position are not collinear. -/
theorem not_isCollinear_meets_of_natCard_le_four [DecidableEq K] [Finite K] (hK : Nat.card K ≤ 4)
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : IsGeneralPosition p) :
    ¬ IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
      cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
      cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} :=
  (exists_quadraticForm_iff_of_isGeneralPosition hp).not.1 (not_exists_quadraticForm hK hp)

/-- Pappus' theorem as a case of Pascal's theorem: if the vertices of a hexagon lie alternately on
two lines, consecutive vertices are distinct and opposite sides lie on distinct lines, then the
meets of opposite sides are collinear. -/
theorem isCollinear_meets_of_isCollinear [DecidableEq K] {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : ∀ i, p i ≠ p (i + 1))
    (h₀ : ¬ IsCollinear {p 0, p 1, p 3, p 4}) (h₁ : ¬ IsCollinear {p 1, p 2, p 4, p 5})
    (h₂ : ¬ IsCollinear {p 2, p 3, p 5, p 0})
    (heven : IsCollinear {p 0, p 2, p 4}) (hodd : IsCollinear {p 1, p 3, p 5}) :
    IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
      cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
      cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  obtain ⟨Q, hQ, h⟩ := heven.exists_quadraticForm hodd
  exact (exists_quadraticForm_iff_isCollinear p hp h₀ h₁ h₂).1
    ⟨Q, hQ, fun i => h _ (by fin_cases i <;> simp)⟩

section Hypotheses

variable (K) in
/-- The point `[1:1:0]`. -/
private abbrev e₀₁ : ℙ K (Fin 3 → K) := mk K ![1, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])

private theorem e₀_ne_e₁ : e₀ K ≠ e₁ K :=
  ne₁₂_of_not_isCollinear not_isCollinear_e₀_e₁_e₂

private theorem e₀_ne_e₂ : e₀ K ≠ e₂ K :=
  ne₁₃_of_not_isCollinear not_isCollinear_e₀_e₁_e₂

private theorem e₁_ne_e₂ : e₁ K ≠ e₂ K :=
  ne₂₃_of_not_isCollinear not_isCollinear_e₀_e₁_e₂

variable [DecidableEq K]

private theorem cross_e₀_e₁ : cross (e₀ K) (e₁ K) = e₂ K :=
  cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply])

private theorem cross_e₀_e₂ : cross (e₀ K) (e₂ K) = e₁ K :=
  cross_mk_eq_mk _ _ _ (neg_ne_zero.2 one_ne_zero) (by simp [cross_apply])

private theorem cross_e₁_e₂ : cross (e₁ K) (e₂ K) = e₀ K :=
  cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply])

/-- Consecutive vertices must be distinct in Pascal's theorem. The hexagon `[1:0:0], [1:0:0],
[0:0:1], [0:1:0], [0:0:1], [0:1:0]` lies on the conic `xy = 0`, its first two vertices are equal,
and it satisfies every other hypothesis. Its meets, for which Mathlib's `cross v v = v` gives the
side through the first two vertices a value, are not collinear. -/
theorem exists_not_isCollinear_of_eq :
    ∃ p : Fin 6 → ℙ K (Fin 3 → K),
      (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ∧
      p 0 = p 1 ∧ (∀ i ≠ 0, p i ≠ p (i + 1)) ∧
      ¬ IsCollinear {p 0, p 1, p 3, p 4} ∧ ¬ IsCollinear {p 1, p 2, p 4, p 5} ∧
      ¬ IsCollinear {p 2, p 3, p 5, p 0} ∧
      ¬ IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  have hcoord {S : Set (ℙ K (Fin 3 → K))} (h : e₀ K ∈ S ∧ e₁ K ∈ S ∧ e₂ K ∈ S) :
      ¬ IsCollinear S := not_isCollinear_of_coordinate_subset h.1 h.2.1 h.2.2
  refine ⟨![e₀ K, e₀ K, e₂ K, e₁ K, e₂ K, e₁ K], ?_, rfl, ?_, hcoord (by simp),
    hcoord (by simp), hcoord (by simp),
    hcoord ?_⟩
  · obtain ⟨Q, hQ, h⟩ := (isCollinear_pair (e₀ K) (e₂ K)).exists_quadraticForm
      (isCollinear_pair (e₁ K) (e₂ K))
    exact ⟨Q, hQ, fun i => h _ (by fin_cases i <;> simp)⟩
  · simp [Fin.forall_fin_succ, e₀_ne_e₂, e₁_ne_e₂, e₁_ne_e₂.symm, e₀_ne_e₁.symm]
  · simp [cross_comm (e₂ K), cross_comm (e₁ K) (e₀ K), cross_e₀_e₁, cross_e₀_e₂, cross_e₁_e₂,
      Projectivization.cross_self]

/-- Opposite sides must lie on distinct lines in Pascal's theorem. The hexagon `[1:0:0], [0:1:0],
[0:0:1], [1:0:0], [0:1:0], [1:1:0]` lies on a conic, its first and fourth side lie on the line
`z = 0`, and it satisfies every other hypothesis, but its meets are not collinear. -/
theorem exists_not_isCollinear_of_isCollinear_sides :
    ∃ p : Fin 6 → ℙ K (Fin 3 → K),
      (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ∧
      (∀ i, p i ≠ p (i + 1)) ∧
      IsCollinear {p 0, p 1, p 3, p 4} ∧ ¬ IsCollinear {p 1, p 2, p 4, p 5} ∧
      ¬ IsCollinear {p 2, p 3, p 5, p 0} ∧
      ¬ IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  have h₀₁ : IsCollinear {e₀ K, e₁ K, e₀₁ K} :=
    isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by simp)
  have h₁₂ : ¬ IsCollinear {e₁ K, e₂ K, e₀₁ K} := by
    rw [isCollinear_mk_iff_det_eq_zero]
    simp [Matrix.det_fin_three]
  have h₂₀ : ¬ IsCollinear {e₂ K, e₀ K, e₀₁ K} := by
    rw [isCollinear_mk_iff_det_eq_zero]
    simp [Matrix.det_fin_three]
  have h₁ : cross (e₁ K) (e₀₁ K) = e₂ K :=
    cross_mk_eq_mk _ _ _ (neg_ne_zero.2 one_ne_zero) (by simp [cross_apply])
  have h₀ : cross (e₀₁ K) (e₀ K) = e₂ K :=
    cross_mk_eq_mk _ _ _ (neg_ne_zero.2 one_ne_zero) (by simp [cross_apply])
  refine ⟨![e₀ K, e₁ K, e₂ K, e₀ K, e₁ K, e₀₁ K], ?_, ?_, ?_, ?_, ?_,
    not_isCollinear_of_coordinate_subset ?_ ?_ ?_⟩
  · obtain ⟨Q, hQ, h⟩ := h₀₁.exists_quadraticForm (isCollinear_pair (e₂ K) (e₀ K))
    exact ⟨Q, hQ, fun i => h _ (by fin_cases i <;> simp)⟩
  · simp [Fin.forall_fin_succ, e₀_ne_e₁, e₁_ne_e₂, e₀_ne_e₂.symm,
      ne₁₃_of_not_isCollinear h₁₂, (ne₂₃_of_not_isCollinear h₂₀).symm]
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h₀₁
  · exact fun h => h₁₂ (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h)
  · exact fun h => h₂₀ (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h)
  all_goals simp [cross_comm (e₂ K), cross_e₀_e₁, cross_e₀_e₂, cross_e₁_e₂, h₀, h₁,
    Projectivization.cross_self]

end Hypotheses

section Rat

/-- The hexagon over `ℚ` with the vertices `[1:t:t²]` for `t = 0, ..., 4`, and `[1:5:c]`. -/
def hexagonRat (c : ℚ) : Fin 6 → ℙ ℚ (Fin 3 → ℚ) :=
  fun i => mk ℚ (![![1, 0, 0], ![1, 1, 1], ![1, 2, 4], ![1, 3, 9], ![1, 4, 16], ![1, 5, c]] i)
    fun h => by fin_cases i <;> simpa using congrFun h 0

/-- The meets of opposite sides of `hexagonRat c`. For `c = 25`, they are `[1:2:2]`, `[1:3:7]` and
`[0:1:5]`, on the line `8x - 5y + z = 0`. For `c = 26`, they are `[1:2:2]`, `[7:22:52]` and
`[1:-30:-156]`, which are not collinear. -/
theorem meets_hexagonRat (c : ℚ) :
    cross (cross (hexagonRat c 0) (hexagonRat c 1)) (cross (hexagonRat c 3) (hexagonRat c 4)) =
        mk ℚ ![1, 2, 2] (fun h => by simpa using congrFun h 0) ∧
      cross (cross (hexagonRat c 1) (hexagonRat c 2)) (cross (hexagonRat c 4) (hexagonRat c 5)) =
        mk ℚ ![c - 19, 4 * c - 82, 10 * c - 208]
          (fun h => by
            have h0 : c - 19 = 0 := by simpa using congrFun h 0
            have h1 : 4 * c - 82 = 0 := by simpa using congrFun h 1
            linarith) ∧
      cross (cross (hexagonRat c 2) (hexagonRat c 3)) (cross (hexagonRat c 5) (hexagonRat c 0)) =
        mk ℚ ![25 - c, 30, 6 * c] (fun h => by simpa using congrFun h 1) := by
  have h₀₁ : cross (hexagonRat c 0) (hexagonRat c 1) = mk ℚ ![0, -1, 1] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply])
  have h₁₂ : cross (hexagonRat c 1) (hexagonRat c 2) = mk ℚ ![2, -3, 1] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply]; norm_num)
  have h₂₃ : cross (hexagonRat c 2) (hexagonRat c 3) = mk ℚ ![6, -5, 1] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply]; norm_num)
  have h₃₄ : cross (hexagonRat c 3) (hexagonRat c 4) = mk ℚ ![12, -7, 1] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply]; norm_num)
  have h₄₅ : cross (hexagonRat c 4) (hexagonRat c 5) = mk ℚ ![4 * c - 80, 16 - c, 1] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply]; norm_num)
  have h₅₀ : cross (hexagonRat c 5) (hexagonRat c 0) = mk ℚ ![0, c, -5] (by simp) :=
    cross_mk_eq_mk _ _ _ one_ne_zero (by simp [cross_apply])
  rw [h₀₁, h₁₂, h₂₃, h₃₄, h₄₅, h₅₀]
  refine ⟨cross_mk_eq_mk _ _ _ (r := 6) (by norm_num) ?_, cross_mk_eq_mk _ _ _ one_ne_zero ?_,
    cross_mk_eq_mk _ _ _ one_ne_zero ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [cross_apply] <;> ring

/-- The hexagon `hexagonRat c` lies on a conic exactly if its last vertex `[1:5:c]` lies on the
conic `y² = xz` through the other five. -/
theorem exists_quadraticForm_hexagonRat_iff (c : ℚ) :
    (∃ Q : QuadraticForm ℚ (Fin 3 → ℚ), Q ≠ 0 ∧ ∀ i, Q (hexagonRat c i).rep = 0) ↔ c = 25 := by
  have hsub {x y z w : ℙ ℚ (Fin 3 → ℚ)} (h : ¬ IsCollinear {x, y, z}) :
      ¬ IsCollinear {x, y, z, w} := fun h' =>
    h (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h')
  obtain ⟨h₀, h₁, h₂⟩ := meets_hexagonRat c
  rw [exists_quadraticForm_iff_isCollinear _ ?_ (hsub ?_) (hsub ?_) ?_, h₀, h₁, h₂,
    isCollinear_mk_iff_det_eq_zero]
  · have hdet : (Matrix.of ![![1, 2, 2], ![c - 19, 4 * c - 82, 10 * c - 208],
        ![25 - c, 30, 6 * c]]).det = 48 * (c - 25) := by
      simp [Matrix.det_fin_three]
      ring
    rw [hdet, mul_eq_zero, sub_eq_zero]
    norm_num
  · refine fun i h => ?_
    have := congrFun ((mk_eq_mk_iff_crossProduct_eq_zero _ _).1 h) 2
    fin_cases i <;> norm_num [cross_apply] at this
  · exact (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 (by norm_num [Matrix.det_fin_three])
  · exact (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 (by norm_num [Matrix.det_fin_three])
  · refine fun h => (isCollinear_mk_iff_det_eq_zero _ _ _).not.2 ?_
      (isCollinear_subset {hexagonRat c 2, hexagonRat c 3, hexagonRat c 0} _
        (by simp [Set.insert_subset_iff]) h)
    norm_num [Matrix.det_fin_three]

end Rat

end TauCeti.Examples.ProjectivizationPascal
