/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.TransvectionConjugation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Transvection

/-! # Two-coordinate projective transvection conjugation

Weyl and permutation-swap conjugation transport lower two-coordinate projective transvections
to upper ones. These specializations record the parameter sign, nonidentity for nonzero
parameters, preservation of infinite order, and transport of the rank-two projective root subgroup.
-/

public section
open Matrix
open scoped Pointwise
namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The concrete two-coordinate swap takes a lower transvection to an upper one with parameter
unchanged. -/
theorem lower_projective_transvection_swap (c : R) :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap (1 : Fin 2) 0)))
      (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) c)) =
    ProjGenLinGroup.mk (transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) c) := by
  change ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _ * (ProjGenLinGroup.mk _)⁻¹ = _
  rw [← map_inv, permutationGL_swap_inv]
  simpa only [map_mul] using congrArg ProjGenLinGroup.mk
    (permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap
      (show (1 : Fin 2) ≠ 0 by decide) c)

/-- The Weyl element takes a lower transvection to an upper one with parameter negated. -/
theorem lower_projective_transvection_weyl (c : R) :
    MulAut.conj (ProjGenLinGroup.mk
      (transvectionWeylElement (A := R) (show (1 : Fin 2) ≠ 0 by decide)))
      (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) c)) =
    ProjGenLinGroup.mk (transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (-c)) := by
  change ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _ * (ProjGenLinGroup.mk _)⁻¹ = _
  rw [← map_inv, transvectionWeylElement_inv]
  simpa only [map_mul] using congrArg ProjGenLinGroup.mk
    (transvectionWeylElement_mul_transvectionUnit_mul_inv_self
      (show (1 : Fin 2) ≠ 0 by decide) c)

/-- Nonzero parameters remain nonidentity under the concrete swap, over any commutative ring. -/
theorem lower_projective_transvection_swap_ne_one (c : R) (hc : c ≠ 0) :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap (1 : Fin 2) 0)))
      (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) c)) ≠ 1 := by
  rw [lower_projective_transvection_swap]
  intro h
  apply hc
  apply ProjGenLinGroup.mk_transvection_injective R (show (0 : Fin 2) ≠ 1 by decide)
  change ProjGenLinGroup.mk (GeneralLinearGroup.transvection 0 1
    (show (0 : Fin 2) ≠ 1 by decide) c) = ProjGenLinGroup.mk
      (GeneralLinearGroup.transvection 0 1 (show (0 : Fin 2) ≠ 1 by decide) 0)
  rw [← transvectionUnit_eq_transvection, ← transvectionUnit_eq_transvection]
  simpa only [transvectionUnit_zero, map_one] using h

/-- Native conjugation transports infinite order without a characteristic or field assumption. -/
theorem lower_projective_transvection_swap_not_isOfFinOrder (c : R)
    (hc : ¬ IsOfFinOrder
      (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) c))) :
    ¬ IsOfFinOrder (ProjGenLinGroup.mk
      (transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) c)) := by
  intro h
  apply hc
  let e := MulAut.conj
    (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap (1 : Fin 2) 0)))
  have he := e.symm.toMonoidHom.isOfFinOrder h
  rw [← lower_projective_transvection_swap] at he
  change IsOfFinOrder (e.symm (e
    (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) c)))) at he
  simpa only [MulEquiv.symm_apply_apply] using he

/-- A concrete rank-two root range is transported by the actual swap element. -/
theorem rank_two_projective_root_range_swap :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap (1 : Fin 2) 0))) •
        (transvectionHom (A := R) (show (1 : Fin 2) ≠ 0 by decide)).projectiveImage =
      (transvectionHom (A := R) (show (0 : Fin 2) ≠ 1 by decide)).projectiveImage :=
  transvection_projectiveImage_conj_swap _

end TauCeti
