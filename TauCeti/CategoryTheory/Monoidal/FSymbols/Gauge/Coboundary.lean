/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic

/-!
# Gauges that act trivially on F-symbols

Let `η` be a family of units of a commutative semiring `R`, indexed by the labels of fusion rules
`N`, with value `1` at the unit label. Its coboundary is the normalized gauge that multiplies the
fusion space of `a, b, c` by the scalar `η a * η b * (η c)⁻¹`. On both composite fusion spaces with
outer labels `a, b, c, d` it is multiplication by `η a * η b * η c * (η d)⁻¹`, because the
contributions of the internal label cancel. So it changes no F-matrix.

## Main definitions

* `TauCeti.FusionRules.gaugeGroup.coboundary`: the coboundary, as a group homomorphism to the
  normalized gauges.

## Main results

* `TauCeti.FusionRules.gaugeGroup.left_coboundary` and
  `TauCeti.FusionRules.gaugeGroup.right_coboundary`: the action of a coboundary on the left and
  right composite fusion spaces is by the same scalar.
* `TauCeti.FusionRules.gaugeGroup.coboundary_smul_preFSymbols` and
  `TauCeti.FusionRules.gaugeGroup.coboundary_smul_fSymbols`: coboundaries act trivially.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eq. (242), p. 90.
-/

public section

open scoped Kronecker

namespace TauCeti.FusionRules.gaugeGroup

universe u v

variable {ι : Type u} {N : FusionRules ι} {R : Type v} [CommSemiring R]

/-- The **coboundary** of a family `η` of units with `η N.unit = 1`: the normalized gauge that is
multiplication by `η a * η b * (η c)⁻¹` on the fusion space of `a, b, c`. The families are the
elements of the kernel of evaluation at the unit label; a family `η` with `h : η N.unit = 1` gives
the element `⟨η, h⟩`. -/
def coboundary : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker →* N.gaugeGroup R where
  toFun η := ⟨fun a b c ↦ Units.map (Matrix.scalar (Fin (N.N a b c))).toMonoidHom
    (η.val a * η.val b * (η.val c)⁻¹), (mem_gaugeGroup _).mpr fun a ↦ by
      have hη : η.val N.unit = 1 := η.property
      constructor
      · rw [hη, one_mul, mul_inv_cancel, map_one]
      · rw [hη, mul_one, mul_inv_cancel, map_one]⟩
  map_one' := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ by simp
  map_mul' η θ := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    change _ = Units.map (M := R) (Matrix.scalar (Fin (N.N a b c))).toMonoidHom _ *
      Units.map (M := R) (Matrix.scalar (Fin (N.N a b c))).toMonoidHom _
    rw [← map_mul]
    refine congrArg (Units.map (M := R) (Matrix.scalar (Fin (N.N a b c))).toMonoidHom) ?_
    simp only [Subgroup.coe_mul, Pi.mul_apply, mul_inv]
    ac_rfl

variable (η : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker)

/-- The matrices of a coboundary are scalar matrices. -/
theorem coboundary_val_apply (a b c : ι) :
    (coboundary η).val a b c = Units.map (Matrix.scalar (Fin (N.N a b c))).toMonoidHom
      (η.val a * η.val b * (η.val c)⁻¹) := (rfl)

variable [Fintype ι] [DecidableEq ι]

/-- A coboundary acts on the left composite fusion space by a scalar that does not depend on the
internal label. -/
theorem left_coboundary (a b c d : ι) :
    left (coboundary η) a b c d = Units.map (Matrix.scalar (N.Left a b c d)).toMonoidHom
      (η.val a * η.val b * η.val c * (η.val d)⁻¹) := by
  refine Units.ext <| Matrix.ext fun ⟨e, i, j⟩ ⟨e', i', j'⟩ ↦ ?_
  have h : ((η.val a * η.val b * (η.val e)⁻¹ : Rˣ) : R) * ((η.val e * η.val c * (η.val d)⁻¹ : Rˣ)) =
      ((η.val a * η.val b * η.val c * (η.val d)⁻¹ : Rˣ)) := by
    rw [← Units.val_mul]
    congr 1
    calc _ = η.val a * η.val b * ((η.val e)⁻¹ * η.val e) * η.val c * (η.val d)⁻¹ := by ac_rfl
      _ = _ := by rw [inv_mul_cancel, mul_one]
  simp only [Units.val_mul] at h
  rw [left_val]
  obtain rfl | he := eq_or_ne e e'
  · obtain rfl | hi := eq_or_ne i i'
    · obtain rfl | hj := eq_or_ne j j'
      · simpa [coboundary_val_apply] using h
      · simp [coboundary_val_apply, hj]
    · simp [coboundary_val_apply, Matrix.diagonal_apply, hi]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he]
    simp [he]

/-- A coboundary acts on the right composite fusion space by a scalar that does not depend on the
internal label; it is the scalar of `left_coboundary`. -/
theorem right_coboundary (a b c d : ι) :
    right (coboundary η) a b c d = Units.map (Matrix.scalar (N.Right a b c d)).toMonoidHom
      (η.val a * η.val b * η.val c * (η.val d)⁻¹) := by
  refine Units.ext <| Matrix.ext fun ⟨f, k, l⟩ ⟨f', k', l'⟩ ↦ ?_
  have h : ((η.val b * η.val c * (η.val f)⁻¹ : Rˣ) : R) * ((η.val a * η.val f * (η.val d)⁻¹ : Rˣ)) =
      ((η.val a * η.val b * η.val c * (η.val d)⁻¹ : Rˣ)) := by
    rw [← Units.val_mul]
    congr 1
    calc _ = η.val a * η.val b * η.val c * ((η.val f)⁻¹ * η.val f) * (η.val d)⁻¹ := by ac_rfl
      _ = _ := by rw [inv_mul_cancel, mul_one]
  simp only [Units.val_mul] at h
  rw [right_val]
  obtain rfl | hf := eq_or_ne f f'
  · obtain rfl | hk := eq_or_ne k k'
    · obtain rfl | hl := eq_or_ne l l'
      · simpa [coboundary_val_apply] using h
      · simp [coboundary_val_apply, hl]
    · simp [coboundary_val_apply, Matrix.diagonal_apply, hk]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hf]
    simp [hf]

/-- A coboundary changes no family of fusion-coordinate matrices. -/
@[simp]
theorem change_coboundary (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R) :
    change (coboundary η) F = F := by
  funext a b c d
  rw [change_def, left_coboundary, right_coboundary, ← map_inv]
  ext x y
  simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_ofClass, Matrix.scalar_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- **Coboundaries act trivially** on invertible fusion data. -/
@[simp]
theorem coboundary_smul_preFSymbols (P : PreFSymbols R N) : coboundary η • P = P :=
  PreFSymbols.ext <| by rw [smul_preFSymbols_F, change_coboundary]

/-- **Coboundaries act trivially** on F-symbols. -/
@[simp]
theorem coboundary_smul_fSymbols (P : FSymbols R N) : coboundary η • P = P :=
  FSymbols.ext <| by rw [smul_fSymbols_F, change_coboundary]

end TauCeti.FusionRules.gaugeGroup
