/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.BaseChange
public import TauCeti.NumberTheory.Height.Northcott
public import TauCeti.NumberTheory.Height.ProjectiveTuple
import TauCeti.FieldTheory.IntermediateField.Algebraic

/-!
# The absolute height of a point of projective space

Let `F` be a field algebraic over `ℚ`, for instance a number field or an algebraic closure of `ℚ`,
and let `P` be a point of the projective space of `ι → F`. The coordinates of `P` lie in some number
field `K`, and Mathlib's height `Projectivization.mulHeight` of `P` relative to `K`, raised to the
power `1 / [K : ℚ]`, does not depend on `K`. This is the **absolute Weil height** of `P`. It is the
absolute height `TauCeti.absoluteProjectiveTupleHeight` of any vector of homogeneous coordinates.

The field `F` is assumed to be algebraic over `ℚ` because a tuple with a transcendental coordinate
has a junk absolute height, which is not invariant under scaling.

## Main definitions

* `Projectivization.absMulHeight`, `Projectivization.absLogHeight`: the absolute multiplicative and
  logarithmic height of a point of projective space over a field algebraic over `ℚ`.

## Main results

* `Projectivization.absMulHeight_eq_rpow`, `Projectivization.absLogHeight_eq_div`: over a number
  field `K`, the absolute logarithmic height is `h_K(P) / [K : ℚ]`.
* `Projectivization.absMulHeight_mapProjective`, `Projectivization.absLogHeight_mapProjective`:
  invariance under field embeddings.
* `Projectivization.absLogHeight_mk_one`: `h([x : 1]) = h(x)`.
* `Projectivization.instNorthcottAbsLogHeight`: Northcott's theorem over a number field.
* `Projectivization.exists_numberField_mapProjective_eq`: every point is defined over a number
  field containing a given one.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §§3, 5.2.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry* (2006), §1.5.
-/

public section

open Height Module NumberField TauCeti
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {F F' ι : Type*} [Field F] [CharZero F] [Field F'] [CharZero F'] [Finite ι]

section Absolute

variable [Algebra.IsAlgebraic ℚ F] [Algebra.IsAlgebraic ℚ F']

/-- The **absolute multiplicative height** of a point of projective space over a field algebraic
over `ℚ`: the absolute height of any vector of homogeneous coordinates. -/
noncomputable def absMulHeight (P : ℙ F (ι → F)) : ℝ :=
  P.lift (fun x ↦ absoluteProjectiveTupleHeight x.val) fun x y t h ↦ by
    have ht : t ≠ 0 := by
      rintro rfl
      exact x.property (by simpa using h)
    rw [h, absoluteProjectiveTupleHeight_smul _ ht (Algebra.IsAlgebraic.isAlgebraic t)]

/-- The **absolute logarithmic height** of a point of projective space over a field algebraic over
`ℚ`. -/
noncomputable def absLogHeight (P : ℙ F (ι → F)) : ℝ :=
  Real.log P.absMulHeight

@[simp]
theorem absMulHeight_mk {x : ι → F} (hx : x ≠ 0) :
    (mk F x hx).absMulHeight = absoluteProjectiveTupleHeight x :=
  (rfl)

theorem absLogHeight_eq_log_absMulHeight (P : ℙ F (ι → F)) :
    P.absLogHeight = Real.log P.absMulHeight :=
  (rfl)

@[simp]
theorem absLogHeight_mk {x : ι → F} (hx : x ≠ 0) :
    (mk F x hx).absLogHeight = Real.log (absoluteProjectiveTupleHeight x) :=
  (rfl)

theorem one_le_absMulHeight (P : ℙ F (ι → F)) : 1 ≤ P.absMulHeight := by
  induction P using Projectivization.ind with | h x hx =>
  rw [absMulHeight_mk]
  exact one_le_absoluteProjectiveTupleHeight x

theorem absMulHeight_pos (P : ℙ F (ι → F)) : 0 < P.absMulHeight :=
  zero_lt_one.trans_le P.one_le_absMulHeight

theorem absLogHeight_nonneg (P : ℙ F (ι → F)) : 0 ≤ P.absLogHeight :=
  Real.log_nonneg P.one_le_absMulHeight

/-- The absolute multiplicative height is invariant under field embeddings. -/
@[simp]
theorem absMulHeight_mapProjective (σ : F →+* F') (P : ℙ F (ι → F)) :
    (σ.mapProjective P).absMulHeight = P.absMulHeight := by
  induction P using Projectivization.ind with | h x hx =>
  rw [RingHom.mapProjective_mk, absMulHeight_mk, absMulHeight_mk,
    absoluteProjectiveTupleHeight_comp]

/-- The absolute logarithmic height is invariant under field embeddings. -/
@[simp]
theorem absLogHeight_mapProjective (σ : F →+* F') (P : ℙ F (ι → F)) :
    (σ.mapProjective P).absLogHeight = P.absLogHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_mapProjective,
    absLogHeight_eq_log_absMulHeight]

/-- The absolute height of the point `[x : 1]` of the projective line is that of `x`. -/
theorem absMulHeight_mk_one (x : F) :
    (mk F ![x, 1] (by simp)).absMulHeight = absMulHeight₁ x := by
  rw [absMulHeight_mk, absMulHeight₁_eq_absoluteProjectiveTupleHeight]

/-- The absolute logarithmic height of the point `[x : 1]` of the projective line is that of
`x`. -/
theorem absLogHeight_mk_one (x : F) :
    (mk F ![x, 1] (by simp)).absLogHeight = absLogHeight₁ x := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_mk_one, absLogHeight₁]

/-- The point `∞ = [1 : 0]` of the projective line has absolute logarithmic height zero. -/
theorem absLogHeight_mk_one_zero :
    (mk F ![1, 0] (by simp) : ℙ F (Fin 2 → F)).absLogHeight = 0 := by
  have h : (![1, 0] : Fin 2 → F) = ![0, 1] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [absLogHeight_mk, h, absoluteProjectiveTupleHeight_comp_equiv,
    ← absMulHeight₁_eq_absoluteProjectiveTupleHeight, absMulHeight₁_zero, Real.log_one]

end Absolute

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Over a number field `K`, the absolute multiplicative height is the height relative to `K`
raised to the power `1 / [K : ℚ]`. -/
theorem absMulHeight_eq_rpow (P : ℙ K (ι → K)) :
    P.absMulHeight = P.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  induction P using Projectivization.ind with | h x hx =>
  rw [absMulHeight_mk, mulHeight_mk, absoluteProjectiveTupleHeight_eq]

/-- Over a number field `K`, the absolute logarithmic height is the logarithmic height relative to
`K` divided by `[K : ℚ]`. -/
theorem absLogHeight_eq_div (P : ℙ K (ι → K)) :
    P.absLogHeight = P.logHeight / finrank ℚ K := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_eq_rpow, Real.log_rpow P.mulHeight_pos,
    logHeight_eq_log_mulHeight, inv_mul_eq_div]

/-- **Northcott's theorem for the absolute height**: the projective space of `ι → K` over a number
field `K` has only finitely many points of bounded absolute logarithmic height. -/
instance instNorthcottAbsLogHeight : Northcott (absLogHeight (F := K) (ι := ι)) where
  finite_le B := by
    refine (Northcott.finite_le (h := logHeight (K := K) (ι := ι)) (B * finrank ℚ K)).subset
      fun P hP ↦ ?_
    rw [Set.mem_ofPred_eq, absLogHeight_eq_div,
      div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)] at hP
    exact hP

omit [CharZero F] in
/-- Every point of projective space over an algebraic extension `F` of a number field `K` is
defined over a number field between `K` and `F`. -/
theorem exists_numberField_mapProjective_eq [Algebra K F] [Algebra.IsAlgebraic K F]
    (P : ℙ F (ι → F)) :
    ∃ (L : IntermediateField K F) (_ : NumberField L) (Q : ℙ L (ι → L)),
      (algebraMap L F).mapProjective Q = P := by
  induction P using Projectivization.ind with | h x hx =>
  obtain ⟨L, _, y, rfl⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K) x
    fun i ↦ (Algebra.IsAlgebraic.isAlgebraic (x i)).isIntegral
  have : NumberField L := { to_finiteDimensional := Module.Finite.trans K L }
  exact ⟨L, this, mk L y (by rintro rfl; exact hx (by ext; simp)), RingHom.mapProjective_mk ..⟩

end NumberField

end Projectivization
