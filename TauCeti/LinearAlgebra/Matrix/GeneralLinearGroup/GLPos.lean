/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Rescaling a real matrix of positive determinant to determinant one

A real matrix `g` of positive determinant and positive size `n` is a positive multiple of the
matrix `((det g) ^ (1 / n))⁻¹ • g`, and that matrix has determinant one. The empty matrix already
has determinant one; in Lean the same formula covers it, since `(0 : ℝ)⁻¹ = 0` makes the scalar `1`.
Positive scalars are central and `x ↦ x ^ (1 / n)` is multiplicative on positive reals, so this
normalization is a monoid homomorphism `glPosToSL : GLPos n ℝ →* SpecialLinearGroup n ℝ`. It is a
retraction of the inclusion of `SL(n, ℝ)` (`glPosToSL_toGLPos`). Its projectivization
`glPosToPSL` to `PSL(n, ℝ)` lifts the projection of `GLPos n ℝ` to `PGL(n, ℝ)` along the inclusion
`PSL(n, ℝ) → PGL(n, ℝ)` (`toPGL_glPosToPSL`).

## Main definitions

* `glPosToSL`: the determinant-one rescaling `GLPos n ℝ →* SpecialLinearGroup n ℝ`.
* `glPosToPSL`: its projectivization `GLPos n ℝ →* ProjectiveSpecialLinearGroup n ℝ`.

## Main results

* `glPosToSL_coe_matrix`: the matrix of `glPosToSL g` is `((det g) ^ (1 / n))⁻¹ • g`.
* `glPosToSL_toGLPos`: a matrix of determinant one is its own rescaling, so `glPosToSL` and
  `glPosToPSL` are onto (`glPosToSL_surjective`, `glPosToPSL_surjective`).
* `toPGL_glPosToPSL`: the class of `glPosToPSL g` in `PGL(n, ℝ)` is the class of `g`.

The dimension-two case, where the rescaling is `(√ det g)⁻¹ • g`, is split out of the AINTLIB
`LeanModularForms` port (`LeanModularForms/Modularforms/PSL2Action.lean`,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).
-/

public section

noncomputable section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant-one rescaling `((det g) ^ (1 / n))⁻¹ • g` of a real matrix `g` of positive
determinant and size `n`, as a monoid homomorphism `GLPos n ℝ →* SpecialLinearGroup n ℝ`. It is
multiplicative because positive scalars are central and `x ↦ x ^ (1 / n)` is multiplicative on
positive reals. For `n = 0` the exponent `(0 : ℝ)⁻¹` is `0`, so the empty matrix is left unchanged,
as it already has determinant one. -/
def glPosToSL : GLPos n ℝ →* SpecialLinearGroup n ℝ where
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

/-- The matrix of `glPosToSL g` is `((det g) ^ (1 / n))⁻¹ • g`. -/
@[simp]
theorem glPosToSL_coe_matrix (g : GLPos n ℝ) :
    ((glPosToSL g : SpecialLinearGroup n ℝ) : Matrix n n ℝ) =
      (((g : GL n ℝ).det : ℝ) ^ (Fintype.card n : ℝ)⁻¹)⁻¹ • ((g : GL n ℝ) : Matrix n n ℝ) :=
  (rfl)

/-- A matrix of determinant one is its own determinant-one rescaling. -/
@[simp]
theorem glPosToSL_toGLPos (s : SpecialLinearGroup n ℝ) :
    glPosToSL (SpecialLinearGroup.toGLPos s) = s :=
  Subtype.ext (by simp)

/-- The determinant-one rescaling is onto, since it fixes the matrices of determinant one. -/
theorem glPosToSL_surjective : Function.Surjective (glPosToSL (n := n)) :=
  fun s ↦ ⟨SpecialLinearGroup.toGLPos s, glPosToSL_toGLPos s⟩

/-- The class in `PSL(n, ℝ)` of the determinant-one rescaling of a real matrix of positive
determinant, as a monoid homomorphism. -/
def glPosToPSL : GLPos n ℝ →* ProjectiveSpecialLinearGroup n ℝ :=
  (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup n ℝ))).comp glPosToSL

/-- `glPosToPSL g` is the class of the determinant-one rescaling of `g`. -/
@[simp]
theorem glPosToPSL_apply (g : GLPos n ℝ) :
    glPosToPSL g = (↑(glPosToSL g) : ProjectiveSpecialLinearGroup n ℝ) :=
  (rfl)

/-- The projectivized determinant-one rescaling is onto. -/
theorem glPosToPSL_surjective : Function.Surjective (glPosToPSL (n := n)) :=
  (QuotientGroup.mk'_surjective _).comp glPosToSL_surjective

/-- The class in `PGL(n, ℝ)` of `glPosToPSL g` is the class of `g`: the rescaling only multiplies
`g` by a nonzero scalar. -/
theorem toPGL_glPosToPSL (g : GLPos n ℝ) :
    ProjectiveSpecialLinearGroup.toPGL (glPosToPSL g) = ProjGenLinGroup.mk (g : GL n ℝ) := by
  have hg : 0 < ((g : GL n ℝ) : Matrix n n ℝ).det := (mem_glpos _).mp g.property
  rw [glPosToPSL_apply, ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff]
  have hr := (Real.rpow_pos_of_pos hg (Fintype.card n : ℝ)⁻¹).ne'
  refine ⟨Units.mk0 _ hr, Units.ext ?_⟩
  simp [← Matrix.smul_one_eq_diagonal, smul_smul, mul_inv_cancel₀ hr]
