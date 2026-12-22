/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Transvection.Conjugation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Transvection.Basic

/-! # Two-coordinate projective transvection conjugation

Weyl and permutation-swap conjugation transport lower two-coordinate projective transvections
to upper ones. These specializations record the parameter sign, nonidentity for nonzero
parameters, preservation of infinite order, and transport of the rank-two projective root subgroup.

The ordinary consumers also transport nonidentity and infinite order between any two distinct
coordinates in every finite dimension.
-/

public section
open Matrix
open scoped Pointwise
namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- The coordinate swap exchanges a transvection's two indices and preserves its parameter. -/
@[simp]
theorem projective_transvection_conj_swap (hij : i ≠ j) (c : R) :
    ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j)) *
      ProjGenLinGroup.mk (transvectionUnit hij c) *
        (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j)))⁻¹ =
    ProjGenLinGroup.mk (transvectionUnit hij.symm c) := by
  -- Conjugation is multiplication by the projective class and its inverse; map_inv
  -- and map_mul then reduce the quotient expression to the general-linear formula.
  rw [← map_inv, permutationGL_swap_inv]
  simpa only [map_mul] using congrArg ProjGenLinGroup.mk
    (permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap
      hij c)

/-- The Weyl element exchanges a transvection's two indices and negates its parameter. -/
@[simp]
theorem projective_transvection_conj_weyl (hij : i ≠ j) (c : R) :
    ProjGenLinGroup.mk (transvectionWeylElement (A := R) hij) *
      ProjGenLinGroup.mk (transvectionUnit hij c) *
        (ProjGenLinGroup.mk (transvectionWeylElement (A := R) hij))⁻¹ =
    ProjGenLinGroup.mk (transvectionUnit hij.symm (-c)) := by
  -- Conjugation is multiplication by the projective class and its inverse; map_inv
  -- and map_mul then reduce the quotient expression to the general-linear formula.
  rw [← map_inv, transvectionWeylElement_inv]
  simpa only [map_mul] using congrArg ProjGenLinGroup.mk
    (transvectionWeylElement_mul_transvectionUnit_mul_inv_self
      hij c)

/-- Nonzero parameters remain nonidentity under the concrete swap, over any commutative ring. -/
theorem projective_transvection_conj_swap_ne_one (hij : i ≠ j) (c : R) (hc : c ≠ 0) :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j)))
      (ProjGenLinGroup.mk (transvectionUnit hij c)) ≠ 1 := by
  -- Expand MulAut.conj to the projective product normal form used by the swap simp theorem.
  change ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _ * (ProjGenLinGroup.mk _)⁻¹ ≠ 1
  rw [projective_transvection_conj_swap]
  intro h
  apply hc
  apply ProjGenLinGroup.mk_transvection_injective R hij.symm
  -- The native injectivity theorem is stated using GeneralLinearGroup.transvection.
  -- Express the identity as the class of its zero-parameter transvection.
  change ProjGenLinGroup.mk (GeneralLinearGroup.transvection j i
    hij.symm c) = ProjGenLinGroup.mk
      (GeneralLinearGroup.transvection j i hij.symm 0)
  rw [← transvectionUnit_eq_transvection, ← transvectionUnit_eq_transvection]
  simpa only [transvectionUnit_zero, map_one] using h

/-- Native conjugation transports infinite order without a characteristic or field assumption. -/
theorem not_isOfFinOrder_projective_transvection_symm (hij : i ≠ j) (c : R)
    (hc : ¬ IsOfFinOrder
      (ProjGenLinGroup.mk (transvectionUnit hij c))) :
    ¬ IsOfFinOrder (ProjGenLinGroup.mk
      (transvectionUnit hij.symm c)) := by
  rw [← projective_transvection_conj_swap hij c]
  let e := MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j)))
  exact fun h ↦ hc ((e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).mp h)

-- This direct specialization is a validation example, not a second public API name.
example :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap (1 : Fin 2) 0))) •
        (transvectionHom (A := R) (show (1 : Fin 2) ≠ 0 by decide)).projectiveImage =
      (transvectionHom (A := R) (show (0 : Fin 2) ≠ 1 by decide)).projectiveImage :=
  transvection_projectiveImage_conj_swap _


-- At zero parameter the nonidentity conclusion fails, over the integers in rank two.
example :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := ℤ) (Equiv.swap (1 : Fin 2) 0)))
      (ProjGenLinGroup.mk (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (0 : ℤ))) = 1 := by
  simp [transvectionUnit_zero]

-- Dropping the source-infinite-order hypothesis permits the zero parameter, where both
-- source and target are the identity and have finite order.
example :
    IsOfFinOrder (ProjGenLinGroup.mk
      (transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (0 : ℤ))) ∧
    IsOfFinOrder (ProjGenLinGroup.mk
      (transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (0 : ℤ))) := by
  simp [transvectionUnit_zero]

end TauCeti
