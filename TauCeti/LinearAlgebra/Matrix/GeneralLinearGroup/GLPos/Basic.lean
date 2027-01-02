/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Algebra.Algebra.Units.Real

/-!
# Rescaling a real matrix to determinant one or `±1`

A real matrix `g` of positive determinant and positive size `n` is a positive multiple of the
matrix `((det g) ^ (1 / n))⁻¹ • g`, and that matrix has determinant one. The empty matrix already
has determinant one; in Lean the same formula covers it, since `(0 : ℝ)⁻¹ = 0` makes the scalar `1`.
Positive scalars are central and `x ↦ x ^ (1 / n)` is multiplicative on positive reals, so this
normalization is a monoid homomorphism `Matrix.GLPos.toSL : GLPos n ℝ →* SpecialLinearGroup n ℝ`.
It is a retraction of the inclusion of `SL(n, ℝ)` (`Matrix.SpecialLinearGroup.toSL_toGLPos`). Its
projectivization `Matrix.GLPos.toPSL` to `PSL(n, ℝ)` lifts the projection of `GLPos n ℝ` to
`PGL(n, ℝ)` along the inclusion `PSL(n, ℝ) → PGL(n, ℝ)` (`Matrix.GLPos.toPGL_toPSL`).

An invertible real matrix whose determinant may be negative can still be rescaled by a positive
real number to determinant `±1`
(`Matrix.GeneralLinearGroup.exists_mem_posRealSubgroup_abs_det_mul_eq_one`).

## Main definitions

* `Matrix.GLPos.toSL`: the determinant-one rescaling `GLPos n ℝ →* SpecialLinearGroup n ℝ`.
* `Matrix.GLPos.toPSL`: its projectivization `GLPos n ℝ →* ProjectiveSpecialLinearGroup n ℝ`.

## Main results

* `Matrix.GLPos.toSL_coe_matrix`: the matrix of `toSL g` is `((det g) ^ (1 / n))⁻¹ • g`.
* `Matrix.GeneralLinearGroup.det_pos_of_apply_one_zero_eq_zero_of_div_pos`: an upper-triangular
  real `2 × 2`
  matrix with positive diagonal ratio has positive determinant.
* `Matrix.GeneralLinearGroup.exists_mem_posRealSubgroup_abs_det_mul_eq_one`: a real invertible
  matrix can be scaled by a positive real number to determinant `±1`.
* `Matrix.SpecialLinearGroup.coe_toGLPos`: the embeddings of `SL(n, R)` in `GL(n, R)` through
  `GLPos n R` and by `mapGL` agree. `Matrix.SpecialLinearGroup.coe_toGLPos_eq_toGL` is the same
  statement for `toGL`.
* `Matrix.SpecialLinearGroup.range_toGL_le_GLPos`: `SL(n, R)` is contained in `GLPos n R`.
* `Matrix.GLPos.scalar_mem`: in even size, invertible scalar matrices have positive determinant.
* `Matrix.SpecialLinearGroup.toSL_toGLPos`: a matrix of determinant one is its own rescaling, so
  `toSL` and `toPSL` are onto (`Matrix.GLPos.toSL_surjective`, `Matrix.GLPos.toPSL_surjective`).
* `Matrix.GLPos.toPGL_toPSL`: the class of `toPSL g` in `PGL(n, ℝ)` is the class of `g`.
* `Matrix.SpecialLinearGroup.range_toPGL`: the image of `SL(n, ℝ)` in `PGL(n, ℝ)` is the image of
  `GLPos n ℝ`.

The dimension-two case, where the rescaling is `(√ det g)⁻¹ • g`, is split out of the AINTLIB
`LeanModularForms` port (`LeanModularForms/Modularforms/PSL2Action.lean`,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).
-/

public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace GeneralLinearGroup

/-- An upper-triangular real matrix with positive diagonal ratio has positive determinant. -/
theorem det_pos_of_apply_one_zero_eq_zero_of_div_pos {g : GL (Fin 2) ℝ}
    (hg : g 1 0 = 0) (hpos : 0 < g 0 0 / g 1 1) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero]
  exact mul_pos_iff.mpr (div_pos_iff.mp hpos)

/-- A real invertible matrix can be scaled by a positive real number to determinant `±1`. -/
theorem exists_mem_posRealSubgroup_abs_det_mul_eq_one (y : GL n ℝ) :
    ∃ z ∈ Units.posRealSubgroup (Matrix n n ℝ), |((z * y : GL n ℝ) : Matrix n n ℝ).det| = 1 := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, one_mem _, by simp⟩
  have hd : 0 < |(y : Matrix n n ℝ).det| := abs_pos.2 (det y).ne_zero
  set r : ℝ := |(y : Matrix n n ℝ).det|⁻¹ ^ (Fintype.card n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.2 hd) _
  have hpow : r ^ Fintype.card n = |(y : Matrix n n ℝ).det|⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.2 hd.le) Fintype.card_ne_zero
  refine ⟨Units.map (algebraMap ℝ (Matrix n n ℝ)).toMonoidHom (.mk0 r hr.ne'),
    Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.2 ⟨r, hr, rfl⟩, ?_⟩
  rw [Units.val_mul, det_mul, abs_mul]
  simp [Algebra.algebraMap_eq_smul_one, hpow, hd.ne']

end GeneralLinearGroup

namespace GLPos

/-- The determinant-one rescaling `((det g) ^ (1 / n))⁻¹ • g` of a real matrix `g` of positive
determinant and size `n`, as a monoid homomorphism `GLPos n ℝ →* SpecialLinearGroup n ℝ`. It is
multiplicative because positive scalars are central and `x ↦ x ^ (1 / n)` is multiplicative on
positive reals. For `n = 0` the exponent `(0 : ℝ)⁻¹` is `0`, so the empty matrix is left unchanged,
as it already has determinant one. -/
def toSL : GLPos n ℝ →* SpecialLinearGroup n ℝ where
  toFun g :=
    ⟨(((g : GL n ℝ).det : ℝ) ^ (Fintype.card n : ℝ)⁻¹)⁻¹ • ((g : GL n ℝ) : Matrix n n ℝ), by
      rcases isEmpty_or_nonempty n with hn | hn
      · exact Matrix.det_isEmpty
      have hg : 0 < ((g : GL n ℝ).det : ℝ) := (mem_glpos _).mp g.property
      rw [Matrix.det_smul, inv_pow, Real.rpow_inv_natCast_pow hg.le Fintype.card_ne_zero,
        ← GeneralLinearGroup.val_det_apply, inv_mul_cancel₀ hg.ne']⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext <| by
    have hg : 0 < ((g : GL n ℝ).det : ℝ) := (mem_glpos _).mp g.property
    have hh : 0 < ((h : GL n ℝ).det : ℝ) := (mem_glpos _).mp h.property
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Real.mul_rpow hg.le hh.le, mul_inv]
    exact (smul_mul_smul_comm _ _ _ _).symm

/-- The matrix of `toSL g` is `((det g) ^ (1 / n))⁻¹ • g`. -/
@[simp]
theorem toSL_coe_matrix (g : GLPos n ℝ) :
    ((toSL g : SpecialLinearGroup n ℝ) : Matrix n n ℝ) =
      (((g : GL n ℝ).det : ℝ) ^ (Fintype.card n : ℝ)⁻¹)⁻¹ • ((g : GL n ℝ) : Matrix n n ℝ) :=
  (rfl)

end GLPos

/-- The two embeddings of `SL(n, R)` in `GL(n, R)`, through `GLPos n R` and by `mapGL`, agree. -/
@[simp]
theorem SpecialLinearGroup.coe_toGLPos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : SpecialLinearGroup n R) :
    ((SpecialLinearGroup.toGLPos s : GLPos n R) : GL n R) = SpecialLinearGroup.mapGL R s := by
  ext i j
  simp

/-- `SL(n, R)`, as a subgroup of `GL(n, R)`, is contained in `GLPos n R`. -/
theorem SpecialLinearGroup.range_toGL_le_GLPos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (SpecialLinearGroup.toGL : SpecialLinearGroup n R →* GL n R).range ≤ GLPos n R := by
  rw [SpecialLinearGroup.range_toGL_eq_ker_det, GLPos]
  exact MonoidHom.ker_le_comap _ _

/-- The embedding of `SL(n, R)` in `GL(n, R)` through `GLPos n R` is `toGL`. Not `@[simp]`: the
simp normal form of the left side is `mapGL R s`, by `coe_toGLPos`. -/
theorem SpecialLinearGroup.coe_toGLPos_eq_toGL {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : SpecialLinearGroup n R) :
    ((SpecialLinearGroup.toGLPos s : GLPos n R) : GL n R) = SpecialLinearGroup.toGL s :=
  Units.ext rfl

/-- In even size, invertible scalar matrices have positive determinant. -/
theorem GLPos.scalar_mem {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hn : Even (Fintype.card n)) (a : Rˣ) : GeneralLinearGroup.scalar n a ∈ GLPos n R := by
  rw [mem_glpos, GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val]
  exact hn.pow_pos a.ne_zero

/-- A matrix of determinant one is its own determinant-one rescaling. -/
@[simp]
theorem SpecialLinearGroup.toSL_toGLPos (s : SpecialLinearGroup n ℝ) :
    GLPos.toSL (SpecialLinearGroup.toGLPos s) = s :=
  Subtype.ext (by simp)

namespace GLPos

/-- The determinant-one rescaling is onto, since it fixes the matrices of determinant one. -/
theorem toSL_surjective : Function.Surjective (toSL (n := n)) :=
  fun s ↦ ⟨SpecialLinearGroup.toGLPos s, SpecialLinearGroup.toSL_toGLPos s⟩

/-- The class in `PSL(n, ℝ)` of the determinant-one rescaling of a real matrix of positive
determinant, as a monoid homomorphism. -/
def toPSL : GLPos n ℝ →* ProjectiveSpecialLinearGroup n ℝ :=
  (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup n ℝ))).comp toSL

/-- `toPSL g` is the class of the determinant-one rescaling of `g`. Not `@[simp]`: `simp` should
keep `toPSL g` and simplify its projection to `PGL(n, ℝ)` with `toPGL_toPSL` instead. -/
theorem toPSL_apply (g : GLPos n ℝ) :
    toPSL g = (↑(toSL g) : ProjectiveSpecialLinearGroup n ℝ) :=
  (rfl)

/-- The projectivized determinant-one rescaling is onto. -/
theorem toPSL_surjective : Function.Surjective (toPSL (n := n)) :=
  (QuotientGroup.mk'_surjective _).comp toSL_surjective

/-- The class in `PGL(n, ℝ)` of `toPSL g` is the class of `g`: the rescaling only multiplies `g` by
a nonzero scalar. -/
@[simp]
theorem toPGL_toPSL (g : GLPos n ℝ) :
    ProjectiveSpecialLinearGroup.toPGL (toPSL g) = ProjGenLinGroup.mk (g : GL n ℝ) := by
  have hg : 0 < ((g : GL n ℝ).det : ℝ) := (mem_glpos _).mp g.property
  rw [toPSL_apply, ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff]
  have hr := (Real.rpow_pos_of_pos hg (Fintype.card n : ℝ)⁻¹).ne'
  refine ⟨Units.mk0 _ hr, Units.ext ?_⟩
  rw [GeneralLinearGroup.val_det_apply] at hr
  simp [← Matrix.smul_one_eq_diagonal, smul_smul, mul_inv_cancel₀ hr]

end GLPos

/-- Over `ℝ`, the image of `SL n ℝ` in `PGL(n, ℝ)` consists of the classes of the matrices of
positive determinant. -/
theorem SpecialLinearGroup.range_toPGL :
    Set.range (SpecialLinearGroup.toPGL (n := n) (R := ℝ)) =
      ProjGenLinGroup.mk '' (GLPos n ℝ : Set (GL n ℝ)) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨toGL g, coe_toGLPos_eq_toGL g ▸ (toGLPos g).property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    have h := GLPos.toPGL_toPSL ⟨g, hg⟩
    rw [GLPos.toPSL_apply, ProjectiveSpecialLinearGroup.toPGL_mk] at h
    exact ⟨GLPos.toSL ⟨g, hg⟩, h⟩

end Matrix
