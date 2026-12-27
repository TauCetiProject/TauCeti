/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Unique
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.Data.ZMod.Five
import Mathlib.Algebra.Field.ZMod

/-!
# Diagonal automorphisms of projective special linear groups

Conjugation embeds PGL into the automorphism group of PSL over any field.
A matrix acting trivially gives two lifts of the projective representation of SL
that differ by a character. This character is trivial, so the matrix centralizes
the elementary subgroup and is scalar. Consequently the outer class of a conjugation
determines the determinant class and conversely. In degree two this separates square and
nonsquare determinants.

This is the inner and diagonal part of the automorphism problem for PSL
(see R. Steinberg, *Lectures on Chevalley Groups*, §10, Theorem 30).
-/

public section

open scoped MatrixGroups
open TauCeti (OuterAut)

namespace Matrix.ProjGenLinGroup

open ProjectiveSpecialLinearGroup

variable {n R F : Type*} [Fintype n] [DecidableEq n]

section Ring

variable [CommRing R] [Nonempty n]

/-- The action of PGL on PSL by conjugation inside PGL. -/
noncomputable def conjPSL : PGL(n, R) →* MulAut (ProjectiveSpecialLinearGroup n R) :=
  detExtension.conjAct

/-- The embedding of PSL into PGL intertwines the action with conjugation. -/
@[simp]
theorem toPGL_conjPSL (g : PGL(n, R)) (x : ProjectiveSpecialLinearGroup n R) :
    toPGL (conjPSL g x) = g * toPGL x * g⁻¹ := by
  simpa only [detExtension_inl, conjPSL] using
    (detExtension (n := n) (R := R)).inl_conjAct_comm (e := g) (n := x)

/-- Restricting the action to PSL gives its inner automorphisms. -/
@[simp]
theorem _root_.Matrix.ProjectiveSpecialLinearGroup.conjPSL_toPGL
    (x : ProjectiveSpecialLinearGroup n R) :
    conjPSL (toPGL x) = MulAut.conj x := by
  apply MulEquiv.ext
  intro y
  apply toPGL_injective
  simp [MulAut.conj_apply]

end Ring

variable [Field F] [Nonempty n]

open SpecialLinearGroup (toGL)

/-- PGL acts faithfully on PSL over every field. -/
theorem conjPSL_injective :
    Function.Injective (conjPSL (n := n) (R := F)) := by
  cases subsingleton_or_nontrivial n
  · let := uniqueOfSubsingleton (Classical.arbitrary n)
    exact Function.injective_of_subsingleton _
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨A, rfl⟩ := mk_surjective g
  have hlift : SpecialLinearGroup.toPGL (n := n) (R := F) =
      mk.comp ((MulAut.conj A).toMonoidHom.comp toGL) := by
    apply MonoidHom.ext
    intro x
    have hx := toPGL_conjPSL (mk A) (x : ProjectiveSpecialLinearGroup n F)
    rw [hg, MulAut.one_apply, toPGL_mk] at hx
    change mk (toGL x) = mk (MulAut.conj A (toGL x))
    rwa [MulAut.conj_apply, map_mul, map_mul, map_inv]
  obtain ⟨χ, hχ, -⟩ := MonoidHom.existsUnique_eq_mul_of_comp_eq
    GeneralLinearGroup.scalar_injective GeneralLinearGroup.center_eq_range_scalar.ge
    (ker_mk.trans GeneralLinearGroup.center_eq_range_scalar) hlift
  rw [Subsingleton.elim χ 1] at hχ
  rw [mk_eq_one, ← TauCeti.centralizer_elementarySubgroup]
  apply Subgroup.centralizer_le TauCeti.elementarySubgroup_le_ker_det
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det, Subgroup.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul]
  simpa [MulAut.conj_apply] using hχ x

/-- Conjugation by a projective matrix is inner on PSL precisely when it lifts to SL. -/
theorem outerAut_conjPSL_eq_one_iff (g : PGL(n, F)) :
    (conjPSL g : OuterAut (ProjectiveSpecialLinearGroup n F)) = 1 ↔ g ∈ toPGL.range := by
  rw [OuterAut.mk_eq_one_iff, MonoidHom.mem_range]
  exact exists_congr fun x ↦ by rw [← conjPSL_toPGL, conjPSL_injective.eq_iff]

/-- Two projective matrices induce the same outer automorphism of PSL exactly when their
determinants agree modulo powers of degree the matrix size. -/
theorem outerAut_conjPSL_eq_iff (g k : PGL(n, F)) :
    OuterAut.mk (conjPSL g) = OuterAut.mk (conjPSL k) ↔ detClass g = detClass k := by
  rw [← div_eq_one, ← map_div, ← map_div]
  refine (outerAut_conjPSL_eq_one_iff _).trans ?_
  rw [range_toPGL, ← ker_detClass, MonoidHom.div_mem_ker_iff]

/-- Over any field, a matrix induces an inner automorphism
of PSL₂ exactly when its determinant is a square unit. -/
theorem _root_.Matrix.GeneralLinearGroup.outerAut_conjPSL_mk_eq_one_iff (g : GL (Fin 2) F) :
    (conjPSL (mk g) : OuterAut (PSL(2, F))) = 1 ↔ IsSquare g.det := by
  rw [outerAut_conjPSL_eq_one_iff, range_toPGL, mk_mem_range_toPGL_iff]
  simp [isSquare_iff_exists_sq, eq_comm]

/-- Conjugation by diag(2,1) gives a nontrivial outer class on PSL₂ over the field of five
elements. -/
theorem outerAut_conjPSL_diag_two_ne_one :
    (conjPSL (mk (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime 2 (n := 5) (by decide), 1])) :
      OuterAut (PSL(2, ZMod 5))) ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ne, GeneralLinearGroup.outerAut_conjPSL_mk_eq_one_iff]
  simp only [TauCeti.det_diagGL, Fin.prod_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_one]
  rw [← Units.isSquare_coe_iff, ZMod.coe_unitOfCoprime, ZMod.isSquare_natCast_iff_mod_five]
  decide

end Matrix.ProjGenLinGroup
