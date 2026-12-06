/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.Torsion.Field
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Endomorphism actions and transfer injectivity for `Ext` and `TotalExt`

In an abelian category `C` with `HasExt.{w} C`, pulling back Mathlib's `End Y`-action along a ring
homomorphism `ρ : k →+* End Y` from a characteristic-zero division ring `k` (via the general lemma
`HasUniqueDiv.of_ringHom`) shows that `Extⁿ(X, Y)` and `TotalExt X Y` have unique division.
Combined with the abstract transfer criterion `Function.Injective.of_comp_eq_nsmul` and additivity
of `Ext.mk₀`, we obtain transfer injectivity for `Ext` and `TotalExt`: if `ν ≫ α = n • l` with
`n ≠ 0` and precomposition by `l` is injective, then precomposition by `α` is injective under
unique division.

## Main results

* `HasUniqueDiv.of_ringHom`: any module over a ring receiving a homomorphism from a
  characteristic-zero division ring has unique division.
* `Function.Injective.of_comp_eq_nsmul`: abstract transfer injectivity when `v (a x) = n • l x`
  with `n ≠ 0`, `l` injective, and unique division on the codomain.
* `CategoryTheory.Abelian.Ext.hasUniqueDiv_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.hasUniqueDiv_of_endHom`: unique division of `Ext` and `TotalExt`
  when a characteristic-zero division ring acts on the target.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_comp_eq_nsmul`: the identity `ν* ∘ α* = n • l*` behind
  the transfer argument on `Ext`.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_injective_of_comp_eq_nsmul`: transfer injectivity on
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

/-- If a characteristic-zero division ring maps into a ring `R` acting on an additive group `M`,
then `M` has unique division. -/
lemma HasUniqueDiv.of_ringHom {k R M : Type*} [DivisionRing k] [CharZero k] [Ring R]
    [AddCommGroup M] [Module R M] (ρ : k →+* R) : HasUniqueDiv M := by
  let := Module.compHom M ρ
  exact .of_isTorsionFree k M

/-- If `v (a x) = n • l x` for all `x` with `n ≠ 0`, `l` injective, and the codomain has unique
division, then `a` is injective. -/
lemma Function.Injective.of_comp_eq_nsmul {A B C : Type*} [AddCommGroup C] [HasUniqueDiv C]
    {a : A → B} {v : B → C} {l : A → C} {n : ℕ} (hn : n ≠ 0) (h : ∀ x, v (a x) = n • l x)
    (hl : Function.Injective l) : Function.Injective a :=
  Function.Injective.of_comp (f := v) <|
    (funext h : v ∘ a = fun x ↦ n • l x) ▸ (nsmul_right_injective hn).comp hl

universe w v u
namespace CategoryTheory.Abelian
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace Ext
variable {X Y N' N Q F : C}

/-- If a characteristic-zero division ring acts on `Y`, then `Extⁿ(X, Y)` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) (n : ℕ) : HasUniqueDiv (Ext.{w} X Y n) :=
  HasUniqueDiv.of_ringHom (R := End Y) ρ

/-- If `ν ≫ α = n • l`, precomposing with `α` then `ν` equals `n` times precomposing with `l`. -/
lemma precomp_mk₀_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ}
    (h_comp : ν ≫ α = n • l) (m : ℕ) (x : Ext.{w} N F m) :
    (Ext.mk₀ ν).precomp F (zero_add m) ((Ext.mk₀ α).precomp F (zero_add m) x) =
      n • (Ext.mk₀ l).precomp F (zero_add m) x := by
  have h : (Ext.mk₀ (ν ≫ α)).precomp F (zero_add m) x =
      (Ext.mk₀ (n • l)).precomp F (zero_add m) x := by rw [h_comp]
  rw [Ext.precomp_mk₀_comp, Function.comp_apply] at h
  rw [h, Ext.mk₀_nsmul]
  exact DFunLike.congr_fun (map_nsmul (Ext.bilinearComp Q N F (h := zero_add m)) n (Ext.mk₀ l)) x

/-- Transfer injectivity for contravariant `Ext` when `Extᵐ(Q, F)` has unique division. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m)))
    [HasUniqueDiv (Ext.{w} Q F m)] : Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) :=
  Function.Injective.of_comp_eq_nsmul hn (precomp_mk₀_comp_eq_nsmul h_comp m) hl

/-- Transfer injectivity when a characteristic-zero division ring acts on `F`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End F) {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m))) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have _ := hasUniqueDiv_of_endHom (X := Q) ρ m
  exact precomp_mk₀_injective_of_comp_eq_nsmul hn h_comp hl

end Ext

namespace TotalExt

variable {X Y : C}

/-- If a characteristic-zero division ring acts on `Y`, then `TotalExt X Y` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) : HasUniqueDiv (TotalExt.{w} X Y) :=
  HasUniqueDiv.of_ringHom (R := End Y) ρ

/-- Transfer injectivity for contravariant `TotalExt`. -/
lemma mk₀_comp_injective_of_comp_eq_nsmul {Q N' N F : C} {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N}
    {n : ℕ} (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} l)))
    [HasUniqueDiv (TotalExt.{w} Q F)] :
    Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} α)) :=
  Function.Injective.of_comp_eq_nsmul (v := TotalExt.comp (Z := F) (TotalExt.mk₀.{w} ν)) hn
    (fun x ↦ by
      rw [← TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀, h_comp, TotalExt.mk₀_nsmul, map_nsmul,
        AddMonoidHom.nsmul_apply]) hl

end TotalExt

end CategoryTheory.Abelian
