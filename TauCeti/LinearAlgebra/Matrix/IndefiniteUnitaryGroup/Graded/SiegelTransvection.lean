/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Instances.Matrix

/-!
# Siegel (Eichler) transformations in the unipotent group of the grades

Let `R` be a commutative ring with an involution and `J = TauCeti.gradedGram X s N` the graded
Gram matrix on `X ⊕ Fin s`, with its grades `TauCeti.gradedGrade X s` (`0` on `X` and
`s - 1 - 2a` on the string vector `e_a`). Since `J` pairs only basis vectors of opposite grades,
the form `h(v, w) = star v ⬝ᵥ J *ᵥ w` vanishes on vectors whose grades never add up to zero
(`TauCeti.dotProduct_gradedGram_mulVec_eq_zero`). In particular, a vector `x` supported in
grades `> d` is orthogonal to every vector `w` supported in grades `≥ -d`
(`TauCeti.star_dotProduct_gradedGram_mulVec_eq_zero`); for `d ≥ 0` this makes `x` isotropic.

For Hermitian `J`, such `x` and `w` with `d ≥ 0`, and `c` with `c + star c + h(w, w) = 0`, the
Siegel transformation `S(x, w, c) : v ↦ v + h(x, v) (w + c x) - h(w, v) x` of
`Matrix.unitaryGroupOf.siegelTransvection` lies in the unipotent group of the grades
`TauCeti.gradedUnipotent X s N` (`TauCeti.siegelTransvection_mem_gradedUnipotent`): the matrix
`S(x, w, c) - 1` raises the grade by at least one for any `c`,
without assuming `J` Hermitian
(`TauCeti.raisesDegree_siegelTransvection_sub_one`). With `w = -y` and `c = -ς`, `S(x, w, c)` is
the Eichler map `v ↦ v + h(y, v) x - h(x, v) (y + ς x)`, and when `2` is invertible and `J` is
Hermitian the choice `ς = h(y, y) / 2` is admissible
(`TauCeti.exists_mem_gradedUnipotent_val_eq_siegelTransvection`). For `k ∈ ℤ`, vectors `x`
supported in grades `> max 0 k` and `y` supported in grade `-k` are the case `d = max 0 k`.

For a grade-one string index `q`, taking `x = e_q` and varying `y` on `X` prescribes
the row entries `(u - 1)_{q,X}` needed when averaging on the Bessel group.

## Main results

* `TauCeti.vecMul_gradedGram_apply_eq_zero`: the entry of `v ᵥ* J` at `l` only involves the
  entries of `v` of grade `-grade l`.
* `TauCeti.dotProduct_gradedGram_mulVec_eq_zero`: `v ⬝ᵥ J *ᵥ w = 0` when no grade of the support
  of `v` is opposite to a grade of the support of `w`.
* `TauCeti.star_dotProduct_gradedGram_mulVec_eq_zero`: vectors supported in grades `> d` are
  orthogonal to vectors supported in grades `≥ -d`.
* `TauCeti.raisesDegree_siegelTransvection_sub_one`: for such vectors `x`, `w` and `d ≥ 0`, the
  matrix `S(x, w, c) - 1` raises the grade by at least one.
* `TauCeti.siegelTransvection_mem_gradedUnipotent`: the Siegel transformation lies in the
  unipotent group of the grades.
* `TauCeti.exists_mem_gradedUnipotent_val_eq_siegelTransvection`: the Eichler map with
  `ς = h(y, y) / 2` is the matrix of an element of the unipotent group of the grades.
* `TauCeti.mul_apply_eq_add_of_mem_gradedUnipotent`: entries of products of unipotent elements
  in adjacent grades add up.
* `TauCeti.gradedRowTransvection`: the row transvection `S(x, -y, -h(y, y) / 2)` of `y : X → R`,
  with `TauCeti.gradedRowTransvection_mem_gradedUnipotent`, its row entries
  `TauCeti.gradedRowTransvection_apply_inr_inl` and its continuity
  `TauCeti.continuous_gradedRowTransvection`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Weil/Periods/BesselIntegral.lean`
  (declaration `New.Grading.exists_ratCoordMatrix_eq_eichlerMap`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The main statement follows this declaration, with its support conditions
  replaced by the more general ones above.
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952), for Eichler transformations.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ} {N : R}

/-! ### Siegel transformations in the unipotent group of the grades -/

section CommRing

variable [CommRing R] {d : ℤ} {x w : X ⊕ Fin s → R}

/-- For `0 ≤ d`, a vector `x` supported in grades `> d` and a vector `w` supported in grades
`≥ -d`, the Siegel transformation `S(x, w, c) = 1 + (w + c x) (σ(x)ᵀ J) - ε x (σ(w)ᵀ J)` of the
graded Gram matrix `J`, for any ring endomorphism `σ` and any scalars `ε` and `c`, differs from
the identity by a matrix raising the grade by at least one. -/
theorem raisesDegree_siegelTransvection_sub_one (σ : R →+* R) (ε c : R) (hd : 0 ≤ d)
    (hx : ∀ p, gradedGrade X s p ≤ d → x p = 0) (hw : ∀ q, gradedGrade X s q < -d → w q = 0) :
    RaisesDegree (gradedGrade X s) 1
      ((gradedGram X s N).siegelTransvection σ ε x w c - 1) := by
  -- An entry `j` of `σ(v)ᵀ J` is zero unless `v` has a nonzero entry of grade `-grade j`.
  have hvecMul (v : X ⊕ Fin s → R) (j : X ⊕ Fin s) (hj : ((σ ∘ v) ᵥ* gradedGram X s N) j ≠ 0) :
      ∃ m, v m ≠ 0 ∧ gradedGrade X s m + gradedGrade X s j = 0 := by
    by_contra! hv
    exact hj (vecMul_gradedGram_apply_eq_zero fun m hm ↦ by
      by_contra h
      exact hv m (Function.support_comp_subset (map_zero σ) v h) hm)
  rw [siegelTransvection_def, add_sub_assoc, add_sub_cancel_left]
  refine RaisesDegree.sub ?_ (RaisesDegree.smul ?_ ε) <;>
    refine raisesDegree_iff.2 fun i j hij ↦ ?_ <;> rw [vecMulVec_apply] at hij
  · -- `(w + c x)_i` and `(σ(x)ᵀ J)_j` are nonzero: `grade j < -d`, and `grade i ≥ -d`.
    obtain ⟨m, hm, hmj⟩ := hvecMul x j (right_ne_zero_of_mul hij)
    have hdm := not_le.1 (mt (hx m) hm)
    have hi : w i ≠ 0 ∨ x i ≠ 0 := by
      rcases Function.support_add w (c • x) (left_ne_zero_of_mul hij) with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Function.support_const_smul_subset c x hi)
    rcases hi with hi | hi
    · have := not_lt.1 (mt (hw i) hi)
      omega
    · have := not_le.1 (mt (hx i) hi)
      omega
  · -- `x_i` and `(σ(w)ᵀ J)_j` are nonzero: `grade i > d ≥ grade j`.
    obtain ⟨m, hm, hmj⟩ := hvecMul w j (right_ne_zero_of_mul hij)
    have := not_lt.1 (mt (hw m) hm)
    have := not_le.1 (mt (hx i) (left_ne_zero_of_mul hij))
    omega

variable [StarRing R]

/-- **Siegel transformations in the unipotent group of the grades.** For `0 ≤ d`, a vector `x`
supported in grades `> d` (hence isotropic), with Hermitian `J = gradedGram X s N`,
a vector `w` supported in grades `≥ -d` (hence orthogonal to `x`) and
`c` with `c + star c + h(w, w) = 0`, the Siegel transformation
`S(x, w, c) : v ↦ v + h(x, v) (w + c x) - h(w, v) x`, an isometry of the graded Gram matrix, lies
in the unipotent group of the grades. The isotropy and orthogonality hypotheses needed to form
it follow from the support conditions by `star_dotProduct_gradedGram_mulVec_eq_zero`. -/
theorem siegelTransvection_mem_gradedUnipotent {c : R} (hJ : (gradedGram X s N).IsHermitian)
    (hxx : star x ⬝ᵥ gradedGram X s N *ᵥ x = 0) (hxw : star x ⬝ᵥ gradedGram X s N *ᵥ w = 0)
    (hc : c + star c + star w ⬝ᵥ gradedGram X s N *ᵥ w = 0) (hd : 0 ≤ d)
    (hx : ∀ p, gradedGrade X s p ≤ d → x p = 0) (hw : ∀ q, gradedGrade X s q < -d → w q = 0) :
    unitaryGroupOf.siegelTransvection hJ hxx hxw hc ∈ gradedUnipotent X s N := by
  rw [mem_gradedUnipotent_iff_raisesDegree, unitaryGroupOf.val_siegelTransvection]
  exact raisesDegree_siegelTransvection_sub_one _ _ _ hd hx hw

/-- **Eichler maps in the unipotent group of the grades.** Let `2` be invertible and
`gradedGram X s N` be Hermitian. For `0 ≤ d`, a vector `x` supported in grades `> d` and a vector
`y` supported in grades `≥ -d`, the Eichler map
`v ↦ v + h(y, v) x - h(x, v) (y + ς x)` with `ς = h(y, y) / 2`,
which is the Siegel transformation `S(x, -y, -ς)`, is the matrix of an element of the unipotent
group of the grades. For `k ∈ ℤ`, `x` supported in grades `> max 0 k` and `y` supported in grade
`-k` satisfy these conditions with `d = max 0 k`. -/
theorem exists_mem_gradedUnipotent_val_eq_siegelTransvection [Invertible (2 : R)]
    {y : X ⊕ Fin s → R} (hJ : (gradedGram X s N).IsHermitian) (hd : 0 ≤ d)
    (hx : ∀ p, gradedGrade X s p ≤ d → x p = 0) (hy : ∀ q, gradedGrade X s q < -d → y q = 0) :
    ∃ u ∈ gradedUnipotent X s N, ((u : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) =
      (gradedGram X s N).siegelTransvection (starRingEnd R) 1 x (-y)
        (-(⅟2 * (star y ⬝ᵥ gradedGram X s N *ᵥ y))) := by
  have hy' : ∀ q, gradedGrade X s q < -d → (-y) q = 0 := fun q hq ↦ by
    rw [Pi.neg_apply, hy q hq, neg_zero]
  have hxx := star_dotProduct_gradedGram_mulVec_eq_zero (N := N) hx fun q hq ↦ hx q (by omega)
  have hxw := star_dotProduct_gradedGram_mulVec_eq_zero (N := N) hx hy'
  have hc : -(⅟2 * (star y ⬝ᵥ gradedGram X s N *ᵥ y)) +
      star (-(⅟2 * (star y ⬝ᵥ gradedGram X s N *ᵥ y))) +
      star (-y) ⬝ᵥ gradedGram X s N *ᵥ (-y) = 0 := by
    simpa only [star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] using
      hJ.neg_half_norm_add_star_add_norm (-y)
  exact ⟨_, siegelTransvection_mem_gradedUnipotent hJ hxx hxw hc hd hx hy',
    unitaryGroupOf.val_siegelTransvection hJ hxx hxw hc⟩

end CommRing

/-! ### Rows of unipotent elements and row transvections -/

section RowTransvection

variable [CommRing R] [StarRing R]

/-- **Entries of a product of unipotent elements in adjacent grades.** If `A` and `B` lie in the
unipotent group of the grades, then the entry of `A B` at `(i, j)`, with `i ≠ j` and
`grade i < grade j + 2`, is the sum of the entries of `A` and of `B` there. -/
theorem mul_apply_eq_add_of_mem_gradedUnipotent {A B : unitaryGroupOf (gradedGram X s N)}
    (hA : A ∈ gradedUnipotent X s N) (hB : B ∈ gradedUnipotent X s N) {i j : X ⊕ Fin s}
    (hij : i ≠ j) (h : gradedGrade X s i < gradedGrade X s j + 2) :
    (A * B).val.val i j = A.val.val i j + B.val.val i j := by
  -- `A B - 1 = (A - 1) (B - 1) + (A - 1) + (B - 1)`, and `(A - 1) (B - 1)` raises grades by `2`.
  have h₂ := (mem_gradedUnipotent_iff_raisesDegree.1 hA).mul
    (mem_gradedUnipotent_iff_raisesDegree.1 hB)
  have e : (A * B).val.val = (A.val.val - 1) * (B.val.val - 1) + A.val.val + B.val.val - 1 := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    noncomm_ring
  rw [e, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, h₂.apply_eq_zero (by omega),
    one_apply_ne hij, zero_add, sub_zero]

variable [Invertible (2 : R)] (hJ : (gradedGram X s N).IsHermitian)
  {x : X ⊕ Fin s → R} (hx : ∀ p, gradedGrade X s p ≤ 0 → x p = 0)

omit [StarRing R] [Fintype X] [DecidableEq X] [Invertible (2 : R)] in
/-- A vector `y` on `X`, extended by zero on the string, vanishes in negative grades (stated as
grades `< -0`, the form of the support condition with `d = 0`). -/
private theorem sumElim_zero_eq_zero_of_gradedGrade_neg (y : X → R) :
    ∀ q, gradedGrade X s q < -0 → (-Sum.elim y 0 : X ⊕ Fin s → R) q = 0 := by
  rintro (q | q) hq
  · simp at hq
  · simp

/-- The **row transvection** of `y : X → R` along a vector `x` supported in positive grades: the
Siegel transformation `S(x, -y, -h(y, y) / 2)` of the graded Gram matrix, with `y` extended by zero
on the string. -/
def gradedRowTransvection (y : X → R) : unitaryGroupOf (gradedGram X s N) :=
  unitaryGroupOf.siegelTransvection hJ
    (star_dotProduct_gradedGram_mulVec_eq_zero hx fun q hq ↦ hx q (by omega))
    (star_dotProduct_gradedGram_mulVec_eq_zero hx (sumElim_zero_eq_zero_of_gradedGrade_neg y))
    (hJ.neg_half_norm_add_star_add_norm (-Sum.elim y 0))

/-- The matrix of the row transvection of `y` is the Siegel transformation
`S(x, -y, -h(y, y) / 2)`. -/
theorem val_gradedRowTransvection (y : X → R) :
    (gradedRowTransvection hJ hx y).val.val = (gradedGram X s N).siegelTransvection (starRingEnd R)
      1 x (-Sum.elim y 0) (-(⅟2 * (star (-Sum.elim y 0) ⬝ᵥ gradedGram X s N *ᵥ -Sum.elim y 0))) :=
  unitaryGroupOf.val_siegelTransvection ..

/-- The matrix of the inverse of the row transvection of `y` is the Siegel transformation
`S(x, y, star c)` with `c = -h(y, y) / 2`. -/
theorem val_inv_gradedRowTransvection (y : X → R) :
    ((gradedRowTransvection hJ hx y)⁻¹).val.val = (gradedGram X s N).siegelTransvection
      (starRingEnd R) 1 x (- -Sum.elim y 0)
      (star (-(⅟2 * (star (-Sum.elim y 0) ⬝ᵥ gradedGram X s N *ᵥ -Sum.elim y 0)))) :=
  unitaryGroupOf.val_inv_siegelTransvection ..

/-- The row transvection lies in the unipotent group of the grades. -/
theorem gradedRowTransvection_mem_gradedUnipotent (y : X → R) :
    gradedRowTransvection hJ hx y ∈ gradedUnipotent X s N :=
  siegelTransvection_mem_gradedUnipotent _ _ _ _ le_rfl hx
    (sumElim_zero_eq_zero_of_gradedGrade_neg y)

/-- The entry of the row transvection of `y` in the row of a string index `a` and the column of
`x' ∈ X` is `x a * star (y x')`. -/
theorem gradedRowTransvection_apply_inr_inl (y : X → R) (a : Fin s) (x' : X) :
    (gradedRowTransvection hJ hx y).val.val (.inr a) (.inl x') = x (.inr a) * star (y x') := by
  have hx' (x' : X) : x (.inl x') = 0 := hx _ (by simp)
  simp [val_gradedRowTransvection, siegelTransvection_def, vecMulVec_apply, vecMul,
    dotProduct, Fintype.sum_sum_type, hx', Matrix.one_apply, starRingEnd_apply]

/-- The row transvection depends continuously on `y`. -/
theorem continuous_gradedRowTransvection [TopologicalSpace R] [IsTopologicalRing R]
    [ContinuousStar R] : Continuous (gradedRowTransvection hJ hx) := by
  have h : Continuous fun y : X → R ↦ (Sum.elim y 0 : X ⊕ Fin s → R) :=
    continuous_pi fun i ↦ by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  -- The matrix and its inverse `S(x, y, star c)` are polynomial in `y` and `star y`. The `change`
  -- steps restate the goals of `Units.continuous_iff`, about `Units.val` of the image in `GL`, as
  -- goals about the coercions of the unitary group, to which the two matrix formulas apply.
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · change Continuous fun y ↦ (gradedRowTransvection hJ hx y).val.val
    simp only [val_gradedRowTransvection, siegelTransvection_def, Function.comp_def,
      starRingEnd_apply]
    fun_prop
  · change Continuous fun y ↦ ((gradedRowTransvection hJ hx y)⁻¹).val.val
    simp only [val_inv_gradedRowTransvection, siegelTransvection_def, Function.comp_def,
      starRingEnd_apply]
    fun_prop

end RowTransvection

end TauCeti
