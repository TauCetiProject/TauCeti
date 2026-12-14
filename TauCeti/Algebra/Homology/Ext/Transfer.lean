/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Torsion
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.Algebra.Group.Torsion
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Torsion.Field

/-!
# Endomorphism actions and transfer injectivity for `Ext` and `TotalExt`

In an abelian category `C` with `HasExt.{w} C`, pulling back Mathlib's `End Y`-action along a ring
homomorphism `ρ : k →+* End Y` from a characteristic-zero division semiring `k` (via
`HasUniqueDiv.of_ringHom`) shows that `Extⁿ(X, Y)` and `TotalExt X Y` have unique division.
Combined with additivity of `Ext.mk₀`, we obtain transfer injectivity for `Ext` and `TotalExt`:
if `ν ≫ α = n • l`, precomposition by `l` is injective, and `n • ·` is injective on `Extᵐ(N, F)`
(for instance when `(n : R)` is a unit in a semiring `R` acting on `Extᵐ(N, F)`, or under unique
division from an endomorphism action on `F`), then precomposition by `α` is injective.

## Main results

* `CategoryTheory.Abelian.Ext.hasUniqueDiv_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.hasUniqueDiv_of_endHom`: unique division of `Ext` and `TotalExt`
  when a characteristic-zero division semiring acts on the target.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul`: the identity
  `ν* ∘ α* = n • l*` behind the transfer argument on `Ext`.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul_of_isUnit`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_injective_of_comp_eq_nsmul`: transfer injectivity on
  `Ext` and `TotalExt`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Ch. 3.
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
variable {X Y N' N Q F : C}

/-- If a characteristic-zero division semiring acts on `Y`, then `Extⁿ(X, Y)` has unique
division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
    (ρ : k →+* End Y) (n : ℕ) : HasUniqueDiv (Ext.{w} X Y n) :=
  HasUniqueDiv.of_ringHom (R := End Y) ρ

/-- If `ν ≫ α = n • l`, precomposing with `α` then `ν` equals `n` times precomposing with `l`. -/
lemma precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ}
    (h_comp : ν ≫ α = n • l) (m : ℕ) (x : Ext.{w} N F m) :
    (Ext.mk₀ ν).precomp F (zero_add m) ((Ext.mk₀ α).precomp F (zero_add m) x) =
      n • (Ext.mk₀ l).precomp F (zero_add m) x := by
  have h : (Ext.mk₀ (ν ≫ α)).precomp F (zero_add m) x =
      (Ext.mk₀ (n • l)).precomp F (zero_add m) x := by rw [h_comp]
  rw [Ext.precomp_mk₀_comp, Function.comp_apply] at h
  rw [h, Ext.mk₀_nsmul]
  exact Ext.nsmul_comp n (Ext.mk₀ l) x (zero_add m)

/-- Transfer injectivity for contravariant `Ext`: if `ν ≫ α = n • l`, precomposition with `l`
is injective on `Extᵐ(-, F)`, and `n • ·` is injective on `Extᵐ(N, F)`, then precomposition with
`α` is injective on `Extᵐ(-, F)`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m)))
    (hn : Function.Injective (fun x : Ext.{w} N F m ↦ n • x)) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have hcomp :
      ((Ext.mk₀ ν).precomp F (zero_add m)) ∘ ((Ext.mk₀ α).precomp F (zero_add m)) =
        ((Ext.mk₀ l).precomp F (zero_add m)) ∘ (fun x : Ext.{w} N F m ↦ n • x) := by
    funext x
    exact (precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul h_comp m x).trans
      (map_nsmul ((Ext.mk₀ l).precomp F (zero_add m)) n x).symm
  exact Function.Injective.of_comp (hcomp ▸ hl.comp hn)

/-- Module-valued specialization of `precomp_mk₀_injective_of_comp_eq_nsmul`: if `ν ≫ α = n • l`,
precomposition with `l` is injective on `Extᵐ(-, F)`, and `Extᵐ(N, F)` is a module over a semiring
`R` in which `(n : R)` is a unit, then precomposition with `α` is injective on `Extᵐ(-, F)`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul_of_isUnit {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N}
    {n m : ℕ} (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m)))
    (R : Type*) [Semiring R] [Module R (Ext.{w} N F m)] (hn : IsUnit (n : R)) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  refine precomp_mk₀_injective_of_comp_eq_nsmul h_comp hl fun x y hxy ↦
    hn.smul_left_cancel.mp ?_
  rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- Transfer injectivity when a characteristic-zero division semiring acts on `F`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
    (ρ : k →+* End F) {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m))) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have _ := hasUniqueDiv_of_endHom (X := N) ρ m
  exact precomp_mk₀_injective_of_comp_eq_nsmul h_comp hl (nsmul_right_injective hn)

end Ext

namespace TotalExt

variable {X Y : C}

/-- If a characteristic-zero division semiring acts on `Y`, then `TotalExt X Y` has unique
division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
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
