/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.CharZero.Defs
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Endomorphism actions and transfer injectivity for `Ext` and `TotalExt`

In an abelian category `C` with `HasExt.{w} C`, a ring homomorphism `ρ : R →+* End Y` equips
`Extⁿ(X, Y)` and `TotalExt X Y` with `R`-module structures by pulling back Mathlib's `End Y`-action.
When `R` is a characteristic-zero division ring, both groups have unique division. From additivity
of `Ext.mk₀`, we prove transfer injectivity for `Ext` and `TotalExt`: if `ν ≫ α = n • l` with
`n ≠ 0` and precomposition by `l` is injective, then precomposition by `α` is injective under
unique division.

## Main definitions and results

* `CategoryTheory.Abelian.Ext.hasUniqueDiv_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.hasUniqueDiv_of_endHom`: unique division of `Ext` and `TotalExt`
  when a characteristic-zero division ring acts on the target.
* `CategoryTheory.Abelian.Ext.mk₀_nsmul`, `CategoryTheory.Abelian.Ext.precomp_mk₀_comp_eq_nsmul`,
  `CategoryTheory.Abelian.Ext.injective_precomp_of_comp_eq_nsmul`,
  `CategoryTheory.Abelian.Ext.injective_precomp_of_comp_eq_nsmul_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.injective_comp_mk₀_of_comp_eq_nsmul`: transfer injectivity on
  `Ext` and `TotalExt`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, Ch. 3.
* `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`; Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
  (`New.Variety.injective_H_map_of_comp_eq_nsmul`) and `src/Lib/Cohomology/Hodge/CupProduct.lean`
  (`New.Variety.TotalH.smul_eq_comp`, `New.Variety.TotalH.comp_smul`).
-/

public section

open CategoryTheory
universe w v u
namespace CategoryTheory.Abelian
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace Ext
variable {X Y Z Q N' N F : C}

/-- `Ext.mk₀` respects `ℕ`-scalar multiplication. -/
lemma mk₀_nsmul (n : ℕ) (f : X ⟶ Y) : Ext.mk₀.{w} (n • f) = n • Ext.mk₀.{w} f :=
  map_nsmul (Ext.addEquiv₀ (X := X) (Y := Y)).symm n f

/-- If a characteristic-zero division ring acts on `Y`, then `Extⁿ(X, Y)` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) (n : ℕ) : HasUniqueDiv (Ext.{w} X Y n) := by
  let := Module.compHom (Ext.{w} X Y n) ρ
  have : Module.IsTorsionFree k (Ext.{w} X Y n) := .of_smul_eq_zero fun r m h ↦
    or_iff_not_imp_left.mpr fun hr ↦ by rw [← inv_smul_smul₀ hr m, h, smul_zero]
  exact .of_isTorsionFree k _

/-- If `ν ≫ α = n • l`, precomposing with `α` then `ν` equals `n` times precomposing with `l`. -/
lemma precomp_mk₀_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ}
    (h_comp : ν ≫ α = n • l) (m : ℕ) (x : Ext.{w} N F m) :
    (Ext.mk₀ ν).precomp F (zero_add m) ((Ext.mk₀ α).precomp F (zero_add m) x) =
      n • (Ext.mk₀ l).precomp F (zero_add m) x := by
  have h := congrArg (fun f ↦ (Ext.mk₀ f).precomp F (zero_add m) x) h_comp
  rw [Ext.precomp_mk₀_comp, Ext.mk₀_nsmul] at h
  simpa only [Function.comp_apply, AddMonoidHom.comp_apply, Ext.precomp,
    map_nsmul, AddMonoidHom.nsmul_apply] using h

/-- Transfer injectivity for contravariant `Ext` when `Extᵐ(Q, F)` has unique division. -/
lemma injective_precomp_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m)))
    [HasUniqueDiv (Ext.{w} Q F m)] : Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  refine Function.Injective.of_comp (f := (Ext.mk₀ ν).precomp F (zero_add m)) ?_
  have h_fun : ((Ext.mk₀ ν).precomp F (zero_add m)) ∘ ((Ext.mk₀ α).precomp F (zero_add m)) =
      fun x ↦ n • (Ext.mk₀ l).precomp F (zero_add m) x :=
    funext (precomp_mk₀_comp_eq_nsmul h_comp m)
  exact h_fun ▸ (nsmul_right_injective hn).comp hl

/-- Transfer injectivity when a characteristic-zero division ring acts on `F`. -/
lemma injective_precomp_of_comp_eq_nsmul_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End F) {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m))) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have _ := hasUniqueDiv_of_endHom (X := Q) ρ m
  exact injective_precomp_of_comp_eq_nsmul hn h_comp hl

end Ext

namespace TotalExt

variable {X Y Z : C}

/-- If a characteristic-zero division ring acts on `Y`, then `TotalExt X Y` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) : HasUniqueDiv (TotalExt.{w} X Y) := by
  let := Module.compHom (TotalExt.{w} X Y) ρ
  have : Module.IsTorsionFree k (TotalExt.{w} X Y) := .of_smul_eq_zero fun r m h ↦
    or_iff_not_imp_left.mpr fun hr ↦ by rw [← inv_smul_smul₀ hr m, h, smul_zero]
  exact .of_isTorsionFree k _

/-- Transfer injectivity for contravariant `TotalExt`. -/
lemma injective_comp_mk₀_of_comp_eq_nsmul {Q N' N F : C} {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N}
    {n : ℕ} (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} l)))
    [HasUniqueDiv (TotalExt.{w} Q F)] :
    Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} α)) := by
  refine Function.Injective.of_comp (f := TotalExt.comp (Z := F) (TotalExt.mk₀.{w} ν)) ?_
  have h_fun : (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} ν)) ∘
      (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} α)) =
      fun x ↦ n • TotalExt.comp (Z := F) (TotalExt.mk₀.{w} l) x := funext fun x ↦ by
    rw [Function.comp_apply, ← TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀, h_comp, TotalExt.mk₀,
      Ext.mk₀_nsmul, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]
  exact h_fun ▸ (nsmul_right_injective hn).comp hl

end TotalExt

end CategoryTheory.Abelian
