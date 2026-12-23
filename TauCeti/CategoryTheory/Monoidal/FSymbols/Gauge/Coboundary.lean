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
    simp only [Subgroup.coe_mul, Pi.mul_apply, mul_inv, ← map_mul]
    congr 1
    ac_rfl

variable (η : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker)

/-- The matrices of a coboundary are scalar matrices. -/
@[simp]
theorem coboundary_val_apply (a b c : ι) :
    (coboundary η).val a b c = Units.map (Matrix.scalar (Fin (N.N a b c))).toMonoidHom
      (η.val a * η.val b * (η.val c)⁻¹) := (rfl)

/-- If `x e * y e` does not depend on `e`, the block diagonal matrix of the Kronecker products of
the scalar matrices `x e` and `y e` is a scalar matrix. -/
private theorem blockDiagonal'_scalar_kronecker_scalar {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m n : κ → Type*} [∀ e, Fintype (m e)] [∀ e, DecidableEq (m e)] [∀ e, Fintype (n e)]
    [∀ e, DecidableEq (n e)] {x y : κ → R} {z : R} (h : ∀ e, x e * y e = z) :
    Matrix.blockDiagonal' (fun e ↦ Matrix.scalar (m e) (x e) ⊗ₖ Matrix.scalar (n e) (y e)) =
      Matrix.scalar (Σ e, m e × n e) z := by
  simp only [Matrix.scalar_apply, Matrix.diagonal_kronecker_diagonal,
    Matrix.blockDiagonal'_diagonal, h]

variable [Fintype ι] [DecidableEq ι]

/-- A coboundary acts on the left composite fusion space by a scalar that does not depend on the
internal label. -/
@[simp]
theorem left_coboundary (a b c d : ι) :
    left (coboundary η) a b c d = Units.map (Matrix.scalar (N.Left a b c d)).toMonoidHom
      (η.val a * η.val b * η.val c * (η.val d)⁻¹) := by
  refine Units.ext <| (left_val _ a b c d).trans ?_
  simp only [coboundary_val_apply]
  refine blockDiagonal'_scalar_kronecker_scalar fun e ↦ ?_
  rw [← Units.val_mul]
  congr 1
  calc _ = η.val a * η.val b * ((η.val e)⁻¹ * η.val e) * η.val c * (η.val d)⁻¹ := by ac_rfl
    _ = _ := by rw [inv_mul_cancel, mul_one]

/-- A coboundary acts on the right composite fusion space by a scalar that does not depend on the
internal label; it is the scalar of `left_coboundary`. -/
@[simp]
theorem right_coboundary (a b c d : ι) :
    right (coboundary η) a b c d = Units.map (Matrix.scalar (N.Right a b c d)).toMonoidHom
      (η.val a * η.val b * η.val c * (η.val d)⁻¹) := by
  refine Units.ext <| (right_val _ a b c d).trans ?_
  simp only [coboundary_val_apply]
  refine blockDiagonal'_scalar_kronecker_scalar fun f ↦ ?_
  rw [← Units.val_mul]
  congr 1
  calc _ = η.val a * η.val b * η.val c * ((η.val f)⁻¹ * η.val f) * (η.val d)⁻¹ := by ac_rfl
    _ = _ := by rw [inv_mul_cancel, mul_one]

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
