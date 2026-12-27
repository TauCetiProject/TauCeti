/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Subgroups
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import TauCeti.Data.ZMod.Five
import Mathlib.Algebra.Field.ZMod

/-!
# Diagonal automorphisms of projective special linear groups

Conjugation embeds PGL into the automorphism group of PSL over a field with perfect SL.
Its kernel, if nontrivial, would contain PSL by the normal subgroup theorem, forcing
PSL to be abelian. Consequently the outer class of a conjugation remembers exactly
the determinant class. In degree two this separates square and nonsquare determinants.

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

private def detExtension : GroupExtension (ProjectiveSpecialLinearGroup n R) PGL(n, R)
    (Rˣ ⧸ (powMonoidHom (α := Rˣ) (Fintype.card n)).range) where
  inl := toPGL
  rightHom := detClass
  inl_injective := toPGL_injective
  range_inl_eq_ker_rightHom := range_toPGL.trans ker_detClass.symm
  rightHom_surjective := detClass_surjective

/-- The action of PGL on PSL by conjugation inside PGL. -/
noncomputable def conjPSL : PGL(n, R) →* MulAut (ProjectiveSpecialLinearGroup n R) :=
  detExtension.conjAct

/-- The embedding of PSL into PGL intertwines the action with conjugation. -/
@[simp]
theorem toPGL_conjPSL (g : PGL(n, R)) (x : ProjectiveSpecialLinearGroup n R) :
    toPGL (conjPSL g x) = g * toPGL x * g⁻¹ :=
  (detExtension (n := n) (R := R)).inl_conjAct_comm

/-- Restricting the action to PSL gives its inner automorphisms. -/
@[simp]
theorem conjPSL_toPGL (x : ProjectiveSpecialLinearGroup n R) :
    conjPSL (toPGL x) = MulAut.conj x := by
  apply MulEquiv.ext
  intro y
  apply toPGL_injective
  simp [MulAut.conj_apply]

end Ring

variable [Field F]

section Perfect

variable [Nontrivial n]

/-- PGL acts faithfully on PSL whenever SL is perfect. -/
theorem conjPSL_injective (h : commutator (SpecialLinearGroup n F) = ⊤) :
    Function.Injective (conjPSL (n := n) (R := F)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine ((Subgroup.normal_iff_eq_bot_or_range_toPGL_le _ h).mp inferInstance).resolve_right
    fun hle ↦ ?_
  have := isSimpleGroup_of_commutator_eq_top h
  have hp : Group.IsPerfect (SpecialLinearGroup n F) := ⟨h⟩
  have hc : (MulAut.conj (G := ProjectiveSpecialLinearGroup n F)).ker = ⊤ := by
    apply top_unique
    intro x _
    rw [MonoidHom.mem_ker, ← conjPSL_toPGL]
    exact hle ⟨x, rfl⟩
  rw [MulAut.ker_conj, ← commutator_eq_bot_iff_center_eq_top,
    Group.IsPerfect.commutator_eq_top] at hc
  exact top_ne_bot hc

/-- Conjugation by a projective matrix is inner on PSL precisely when it lifts to SL. -/
theorem outerAut_conjPSL_eq_one_iff (g : PGL(n, F))
    (h : commutator (SpecialLinearGroup n F) = ⊤) :
    (conjPSL g : OuterAut (ProjectiveSpecialLinearGroup n F)) = 1 ↔ g ∈ toPGL.range := by
  rw [OuterAut.mk_eq_one_iff, MonoidHom.mem_range]
  exact exists_congr fun x ↦ by rw [← conjPSL_toPGL, (conjPSL_injective h).eq_iff]

/-- Two projective matrices induce the same outer automorphism of PSL exactly when their
determinants agree modulo powers of degree the matrix size. -/
theorem outerAut_conjPSL_eq_iff (g k : PGL(n, F))
    (h : commutator (SpecialLinearGroup n F) = ⊤) :
    OuterAut.mk (conjPSL g) = OuterAut.mk (conjPSL k) ↔ detClass g = detClass k := by
  rw [← div_eq_one, ← map_div, ← map_div]
  refine (outerAut_conjPSL_eq_one_iff _ h).trans ?_
  rw [range_toPGL, ← ker_detClass, MonoidHom.mem_ker, map_div, div_eq_one]

end Perfect

/-- Over a finite field of order at least four, a matrix induces an inner automorphism
of PSL₂ exactly when its determinant is a square unit. -/
theorem outerAut_conjPSL_mk_eq_one_iff (g : GL (Fin 2) F) (hF : 4 ≤ Nat.card F) :
    (conjPSL (mk g) : OuterAut (PSL(2, F))) = 1 ↔ IsSquare g.det := by
  rw [outerAut_conjPSL_eq_one_iff _ (SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hF),
    range_toPGL, mk_mem_range_toPGL_iff]
  simp [isSquare_iff_exists_sq, eq_comm]

/-- Conjugation by diag(2,1) gives a nontrivial outer class on PSL₂ over the field of five
elements. -/
theorem outerAut_conjPSL_diag_two_ne_one :
    (conjPSL (mk (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime 2 (n := 5) (by decide), 1])) :
      OuterAut (PSL(2, ZMod 5))) ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ne, outerAut_conjPSL_mk_eq_one_iff _ (by simp [Nat.card_eq_fintype_card])]
  simp only [TauCeti.det_diagGL, Fin.prod_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_one]
  rintro ⟨u, hu⟩
  have hs : IsSquare ((2 : ℕ) : ZMod 5) := ⟨u.val, congrArg Units.val hu⟩
  exact (by decide : ¬ (2 % 5 = 0 ∨ 2 % 5 = 1 ∨ 2 % 5 = 4))
    ((ZMod.isSquare_natCast_iff_mod_five 2).mp hs)

end Matrix.ProjGenLinGroup
