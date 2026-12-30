/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Quadratic multiplication matrices at level three

Over `(a, b) = (0, 0)` in `ZMod 3` — the ramified reduction occurring when `3` divides both `a`
and `b` — the three lower-triangular unipotent matrices `!![1, 0; s, 1]` (`s : ZMod 3`) of
`unipotentPeriodMatrixHom (ZMod 3)` form a subgroup isomorphic to `Multiplicative (ZMod 3)` that
projects bijectively onto the cosets modulo `{±I}` (`unipotentPeriodMatrixQuotientEquivZModThree`).
The whole group consists of the six matrices `!![x, 0; s, x]` of `x + s ω` with `x = ±1`, so a
product over it of a function of the bottom rows `(s, ±1)` has six factors
(`finprod_periodMatrixGroup_zmod_three_of_eq_zero`).

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §§2, 4.
-/

public noncomputable section

open Matrix

namespace QuadraticAlgebra

/-- Injectivity of the composite `Multiplicative (ZMod 3) →* periodMatrixGroup 0 0 ⧸ {±I}`. -/
private theorem unipotentPeriodMatrixHom_mk_injective :
    Function.Injective
      ((QuotientGroup.mk'
          (Subgroup.zpowers (-1 : periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3)))).comp
        (unipotentPeriodMatrixHom (ZMod 3))) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro s hs
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_neg_one_iff] at hs
  rcases hs with h | h
  · have him := congrArg (fun M : periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3) ↦
      ((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0) h
    simp only [coe_unipotentPeriodMatrixHom, OneMemClass.coe_one, Units.val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at him
    exact Multiplicative.toAdd.injective him
  · have him := congrArg (fun M : periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3) ↦
      ((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0) h
    simp only [coe_unipotentPeriodMatrixHom, coe_neg_periodMatrixGroup, Units.val_neg,
      OneMemClass.coe_one, Units.val_one, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero] at him
    exact Multiplicative.toAdd.injective him

/-- Surjectivity of the composite `Multiplicative (ZMod 3) →* periodMatrixGroup 0 0 ⧸ {±I}`. -/
private theorem unipotentPeriodMatrixHom_mk_surjective :
    Function.Surjective
      ((QuotientGroup.mk'
          (Subgroup.zpowers (-1 : periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3)))).comp
        (unipotentPeriodMatrixHom (ZMod 3))) := by
  intro x
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, rfl⟩ := periodUnitMatrixEquiv.surjective M
  have hu : IsUnit u.val.re := by simpa [norm_def, sq] using isUnit_iff_norm_isUnit.mp u.isUnit
  rcases (show ∀ t : ZMod 3, IsUnit t → t = 1 ∨ t = -1 by decide) u.val.re hu with h1 | h1
  · refine ⟨Multiplicative.ofAdd u.val.im, ?_⟩
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    congr 1; apply periodUnitMatrixEquiv.symm.injective; apply Units.ext
    rw [val_periodUnitMatrixEquiv_symm_unipotentPeriodMatrixHom, MulEquiv.symm_apply_apply]
    ext <;> simp [h1]
  · refine ⟨Multiplicative.ofAdd (-u.val.im), ?_⟩
    have hneg : unipotentPeriodMatrixHom (ZMod 3) (Multiplicative.ofAdd (-u.val.im)) =
        -periodUnitMatrixEquiv u := by
      apply periodUnitMatrixEquiv.symm.injective; apply Units.ext
      rw [val_periodUnitMatrixEquiv_symm_unipotentPeriodMatrixHom, ← periodUnitMatrixEquiv_neg,
        MulEquiv.symm_apply_apply]
      ext <;> simp [h1]
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hneg, QuotientGroup.eq,
      Subgroup.mem_zpowers_iff]
    exact ⟨1, by rw [zpow_one, eq_inv_mul_iff_mul_eq]; simp⟩

/-- Over `ZMod 3` with `(a, b) = (0, 0)`, the three lower-triangular unipotent matrices
`!![1, 0; s, 1]` (`s : ZMod 3`) form a complete, irredundant set of coset representatives for
`periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3) ⧸ Subgroup.zpowers (-1)`. -/
def unipotentPeriodMatrixQuotientEquivZModThree :
    Multiplicative (ZMod 3) ≃*
      periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3) ⧸
        Subgroup.zpowers (-1 : periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3)) :=
  MulEquiv.ofBijective ((QuotientGroup.mk' _).comp (unipotentPeriodMatrixHom (ZMod 3)))
    ⟨unipotentPeriodMatrixHom_mk_injective, unipotentPeriodMatrixHom_mk_surjective⟩

/-- `unipotentPeriodMatrixQuotientEquivZModThree` sends `Multiplicative.ofAdd s` to the coset of
`unipotentPeriodMatrixHom (ZMod 3) (Multiplicative.ofAdd s)`. -/
@[simp]
theorem unipotentPeriodMatrixQuotientEquivZModThree_ofAdd (s : ZMod 3) :
    unipotentPeriodMatrixQuotientEquivZModThree (Multiplicative.ofAdd s) =
      (unipotentPeriodMatrixHom (ZMod 3) (Multiplicative.ofAdd s) :
        periodMatrixGroup (0 : ZMod 3) (0 : ZMod 3) ⧸ Subgroup.zpowers (-1)) := by
  rfl

/-- **The ramified case modulo `3`.** If `ω² = 0` modulo `3`, the multiplication-matrix group
consists of the six matrices `!![x, 0; s, x]` of `x + s ω`, with `x = ±1` and `s : ZMod 3`. So a
product over the group of a function of the bottom rows `(s, ±1)` has six factors. -/
theorem finprod_periodMatrixGroup_zmod_three_of_eq_zero {α : Type*} [CommMonoid α]
    {a b : ZMod 3} (ha : a = 0) (hb : b = 0) (f : (Fin 2 → ZMod 3) → α) :
    ∏ᶠ M : periodMatrixGroup a b,
        f (((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1) =
      ∏ s : ZMod 3, f ![s, 1] * f ![s, -1] := by
  subst ha hb
  have hinj : Function.Injective fun M : periodMatrixGroup (0 : ZMod 3) 0 ↦
      ((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 :=
    fun M M' h ↦ periodMatrixGroup.ext (congrFun h 0) (congrFun h 1)
  -- The bottom rows are exactly the rows with nonzero second entry.
  have hrange : Set.range (fun M : periodMatrixGroup (0 : ZMod 3) 0 ↦
      ((M : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1) =
      ((({![0, 1], ![1, 1], ![2, 1], ![0, -1], ![1, -1], ![2, -1]} :
        Finset (Fin 2 → ZMod 3))) : Set (Fin 2 → ZMod 3)) := by
    have key : ∀ r : Fin 2 → ZMod 3, r ∈ ({![0, 1], ![1, 1], ![2, 1], ![0, -1], ![1, -1],
        ![2, -1]} : Finset (Fin 2 → ZMod 3)) ↔ r 1 ≠ 0 := by decide
    ext r
    rw [Finset.mem_coe, key]
    constructor
    · rintro ⟨M, rfl⟩ h
      dsimp only at h
      obtain ⟨h₁, h₂⟩ := mem_periodMatrixGroup_iff.mp M.property
      have hdet := Matrix.isUnits_det_units (M : GL (Fin 2) (ZMod 3))
      rw [Matrix.det_fin_two, h₁, h₂, h] at hdet
      simp at hdet
    · intro hr
      have hu : IsUnit (!![r 1, 0; r 0, r 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det := by
        rw [Matrix.det_fin_two_of, zero_mul, sub_zero,
          (by decide : ∀ t : ZMod 3, t ≠ 0 → t * t = 1) _ hr]
        exact isUnit_one
      refine ⟨⟨Matrix.GeneralLinearGroup.mk'' _ hu, ?_⟩, ?_⟩
      · rw [mem_periodMatrixGroup_iff]
        simp
      · funext j
        fin_cases j <;> simp
  rw [← finprod_mem_range (f := f) hinj, hrange, finprod_mem_coe_finset,
    show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton]
  ac_rfl

end QuadraticAlgebra
