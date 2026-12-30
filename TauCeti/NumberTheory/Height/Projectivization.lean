/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
public import TauCeti.NumberTheory.Height.ProjectiveTuple
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NormalizedHeight
import TauCeti.NumberTheory.Height.Northcott

/-!
# The absolute height of a point of projective space

Let `F` be a field algebraic over `ℚ`, for instance a number field or an algebraic closure of `ℚ`.
The **absolute logarithmic height** of a point `P` of the projective space of `ι → F` is its
normalized height over `ℚ`, `Projectivization.normalizedHeight ℚ P`. If the coordinates of `P` lie
in a number field `L`, it is Mathlib's height `Projectivization.logHeight` of `P` relative to `L`
divided by `[L : ℚ]`.

This file compares the normalized height over a number field with the relative heights and with the
absolute heights `TauCeti.absoluteProjectiveTupleHeight` of tuples and `NumberField.absLogHeight₁`
of elements, and deduces Northcott's theorem for it.

## Main results

* `Projectivization.normalizedHeight_eq_logHeight_div`: for an extension `L / K` of number fields,
  the normalized height over `K` of a point over `L` is `h_L(P) / [L : K]`.
* `Height.GeneralizedGlobalField.normalizedHeight_rat_eq_log_absoluteProjectiveTupleHeight`: the
  normalized height over `ℚ` of a tuple is the logarithm of its absolute height.
* `Height.GeneralizedGlobalField.normalizedHeight_rat_vecCons_one` and
  `Projectivization.normalizedHeight_rat_mk_one`: `h([x : 1]) = h(x)`.
* `Projectivization.instNorthcottNormalizedHeight`: Northcott's theorem over a number field.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §§3, 5.2.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry* (2006), §1.5.
-/

public section

open Height Module NumberField TauCeti
open scoped LinearAlgebra.Projectivization

variable {ι : Type*} [Finite ι]

namespace Projectivization

section NumberField

variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- For an extension `L / K` of number fields, the normalized height over `K` of a point of
projective space over `L` is its logarithmic height relative to `L` divided by `[L : K]`. -/
theorem normalizedHeight_eq_logHeight_div (P : ℙ L (ι → L)) :
    normalizedHeight K P = P.logHeight / finrank K L := by
  induction P using Projectivization.ind with | h x hx =>
  rw [normalizedHeight_mk, logHeight_mk, eq_div_iff (Nat.cast_ne_zero.mpr finrank_pos.ne'),
    mul_comm, ← GeneralizedGlobalField.normalizedHeight_eq_finrank_mul_of_numberField K L x]
  simpa only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] using
    GeneralizedGlobalField.normalizedHeight_algebraMap_comp L (Ω := L) x

/-- **Northcott's theorem for the normalized height**: for an extension `L / K` of number fields,
the projective space of `ι → L` has only finitely many points of bounded normalized height
over `K`. -/
instance instNorthcottNormalizedHeight :
    Northcott (normalizedHeight K (Ω := L) (ι := ι)) where
  finite_le B := by
    refine (Northcott.finite_le (h := logHeight (K := L) (ι := ι)) (B * finrank K L)).subset
      fun P hP ↦ ?_
    rw [Set.mem_ofPred_eq, normalizedHeight_eq_logHeight_div,
      div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)] at hP
    exact hP

end NumberField

end Projectivization

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

/-- **The normalized height over `ℚ` is the absolute height**: for a tuple `x` over a field
algebraic over `ℚ`, it is the logarithm of `TauCeti.absoluteProjectiveTupleHeight x`. -/
theorem Height.GeneralizedGlobalField.normalizedHeight_rat_eq_log_absoluteProjectiveTupleHeight
    (x : ι → F) : normalizedHeight ℚ x = Real.log (absoluteProjectiveTupleHeight x) := by
  obtain ⟨E, _, y, rfl⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := ℚ) x
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  have : NumberField E := {}
  have hE : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h := normalizedHeight_eq_finrank_mul_of_numberField ℚ E y
  have h' : normalizedHeight E y = logHeight y := by
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] using
      normalizedHeight_algebraMap_comp E (Ω := E) y
  have hy : absoluteProjectiveTupleHeight (E.val ∘ y) = absoluteProjectiveTupleHeight y :=
    absoluteProjectiveTupleHeight_comp (E.val : E →+* F) y
  rw [normalizedHeight_algHom_comp_eq_normalizedHeight, hy]
  refine mul_left_cancel₀ hE ?_
  rw [← h, h', logHeight_eq_finrank_mul_log_absoluteProjectiveTupleHeight]

/-- The normalized height over `ℚ` of the tuple `(x, 1)` is the absolute logarithmic height of
`x`. -/
@[simp]
theorem Height.GeneralizedGlobalField.normalizedHeight_rat_vecCons_one (x : F) :
    normalizedHeight ℚ ![x, 1] = absLogHeight₁ x := by
  rw [normalizedHeight_rat_eq_log_absoluteProjectiveTupleHeight,
    ← absMulHeight₁_eq_absoluteProjectiveTupleHeight, absLogHeight₁]

/-- The absolute logarithmic height of the point `[x : 1]` of the projective line is that of
`x`. -/
theorem Projectivization.normalizedHeight_rat_mk_one (x : F) :
    normalizedHeight ℚ (mk F ![x, 1] (by simp)) = absLogHeight₁ x := by
  simp
