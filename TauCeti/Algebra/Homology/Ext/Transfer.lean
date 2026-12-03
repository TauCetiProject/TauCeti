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
`Extⁿ(X, Y)` and `TotalExt X Y` with `R`-module structures via right Yoneda composition, compatibly
with the Yoneda product. When `R` is a characteristic-zero division ring, both groups have unique
division. From additivity of `Ext.mk₀`, we prove transfer injectivity for `Ext` and `TotalExt`: if
`ν ≫ α = n • l` with `n ≠ 0` and precomposition by `l` is injective, then precomposition by `α` is
injective under unique division.

## Main definitions and results

* `CategoryTheory.Abelian.Ext.moduleOfEndHom`, `CategoryTheory.Abelian.TotalExt.moduleOfEndHom`,
  `CategoryTheory.Abelian.Ext.comp_smul_ofEndHom`,
  `CategoryTheory.Abelian.TotalExt.comp_smul_ofEndHom`,
  `CategoryTheory.Abelian.Ext.hasUniqueDiv_of_endHom`,
  `CategoryTheory.Abelian.TotalExt.hasUniqueDiv_of_endHom`: `R`-module structures induced by
  `ρ : R →+* End Y`, right `R`-linearity of Yoneda products, and unique division.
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

/-- The `R`-module structure on `Extⁿ(X, Y)` induced by `ρ : R →+* End Y` via right composition. -/
@[expose, instance_reducible]
noncomputable def moduleOfEndHom {R : Type*} [Ring R] (ρ : R →+* End Y) {n : ℕ} :
    Module R (Ext.{w} X Y n) where
  smul r x := x.comp (Ext.mk₀ (ρ r).asHom) (add_zero n)
  one_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp [map_one, End.one_asHom]
  mul_smul r s x := by
    dsimp only [HSMul.hSMul, SMul.smul]; simp only [map_mul, End.mul_asHom]
    rw [← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc x (Ext.mk₀ (ρ s).asHom) (Ext.mk₀ (ρ r).asHom) (add_zero n) rfl (add_zero n)]
  smul_zero r := by dsimp only [HSMul.hSMul, SMul.smul]; simp
  smul_add r x y := Ext.add_comp x y _ (add_zero n)
  add_smul r s x := by
    dsimp only [HSMul.hSMul, SMul.smul]; simp only [map_add, End.add_asHom, Ext.mk₀_add]
    exact Ext.comp_add x _ _ (add_zero n)
  zero_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp [map_zero, End.zero_asHom]

/-- Yoneda composition is right `R`-linear for `Ext.moduleOfEndHom ρ`. -/
lemma comp_smul_ofEndHom {R : Type*} [Ring R] (ρ : R →+* End Z) {a b c : ℕ} (r : R)
    (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) (h : a + b = c) :
    let _ := Ext.moduleOfEndHom (X := Y) (n := b) ρ
    let _ := Ext.moduleOfEndHom (X := X) (n := c) ρ
    x.comp (r • y) h = r • (x.comp y h) := by
  subst h
  exact (Ext.comp_assoc x y (Ext.mk₀ (ρ r).asHom) rfl (add_zero b) (add_zero (a + b))).symm

/-- If a characteristic-zero division ring acts on `Y`, then `Extⁿ(X, Y)` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) (n : ℕ) : HasUniqueDiv (Ext.{w} X Y n) := by
  let _ : Module k (Ext.{w} X Y n) := Ext.moduleOfEndHom ρ
  exact ⟨fun m hm x y hxy ↦ by
    simpa only [← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := k).mpr hm), one_smul]
      using congrArg ((m : k)⁻¹ • ·) hxy⟩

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

/-- The `R`-module structure on `TotalExt X Y` induced by `ρ : R →+* End Y`. -/
@[expose, instance_reducible]
noncomputable def moduleOfEndHom {R : Type*} [Ring R] (ρ : R →+* End Y) :
    Module R (TotalExt.{w} X Y) where
  smul r x := TotalExt.comp x (TotalExt.mk₀ (ρ r).asHom)
  one_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp [map_one, End.one_asHom]
  mul_smul r s x := by
    dsimp only [HSMul.hSMul, SMul.smul]
    simp only [map_mul, End.mul_asHom, ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc]
  smul_zero r := by dsimp only [HSMul.hSMul, SMul.smul]; simp
  smul_add r x y := by dsimp only [HSMul.hSMul, SMul.smul]; simp
  add_smul r s x := by
    dsimp only [HSMul.hSMul, SMul.smul]; simp [TotalExt.mk₀, End.add_asHom, Ext.mk₀_add]
  zero_smul x := by dsimp only [HSMul.hSMul, SMul.smul]; simp [TotalExt.mk₀, End.zero_asHom]

/-- Yoneda composition on `TotalExt` is right `R`-linear for `TotalExt.moduleOfEndHom ρ`. -/
lemma comp_smul_ofEndHom {R : Type*} [Ring R] (ρ : R →+* End Z) (r : R)
    (x : TotalExt.{w} X Y) (y : TotalExt.{w} Y Z) :
    let _ := TotalExt.moduleOfEndHom (X := Y) ρ
    let _ := TotalExt.moduleOfEndHom (X := X) ρ
    TotalExt.comp x (r • y) = r • TotalExt.comp x y :=
  (TotalExt.comp_assoc x y (TotalExt.mk₀ (ρ r).asHom)).symm

/-- If a characteristic-zero division ring acts on `Y`, then `TotalExt X Y` has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionRing k] [CharZero k]
    (ρ : k →+* End Y) : HasUniqueDiv (TotalExt.{w} X Y) := by
  let _ : Module k (TotalExt.{w} X Y) := TotalExt.moduleOfEndHom ρ
  exact ⟨fun m hm x y hxy ↦ by
    simpa only [← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := k).mpr hm), one_smul]
      using congrArg ((m : k)⁻¹ • ·) hxy⟩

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
