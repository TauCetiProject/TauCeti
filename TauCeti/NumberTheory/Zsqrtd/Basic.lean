/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Basic facts about `ℤ√d`: the basis over `ℤ`, conjugation and ring maps

As an additive group `ℤ√d` is free of rank two, with basis `1` and `√d`, so it is not cyclic.

The file also records elementary facts about conjugation `a + b√d ↦ a - b√d` and ring maps out
of `ℤ√d`, and that `2` is not a unit of `ℤ√d`.

## Main definitions

* `Zsqrtd.basis`: the basis `1`, `√d` of `ℤ√d` over `ℤ`, with coordinates the real and imaginary
  parts; it makes `ℤ√d` a free and finite `ℤ`-module.

## Main results

* `Zsqrtd.not_isAddCyclic`: `ℤ√d` is not an additively cyclic group.
* `Zsqrtd.eq_or_eq_comp_starRingEnd`: two ring maps from `ℤ√d` to a commutative ring without
  zero divisors agree up to conjugation.
* `Zsqrtd.comp_starRingEnd_ne`: if `2 ≠ 0` and `d ≠ 0` in a commutative ring without zero
  divisors, no ring map from `ℤ√d` to it is invariant under conjugation.
* `Zsqrtd.span_two_ne_top`: `2` is not a unit of `ℤ√d`.
-/

public section

namespace Zsqrtd

/-- The basis `1`, `√d` of `ℤ√d` over `ℤ`: the coordinates of `x` are `x.re` and `x.im`. -/
noncomputable def basis (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  .ofEquivFun
    { toFun x := ![x.re, x.im]
      invFun v := ⟨v 0, v 1⟩
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' n x := by ext i; fin_cases i <;> simp
      left_inv x := by ext <;> simp
      right_inv v := by ext i; fin_cases i <;> simp }

variable {d : ℤ}

@[simp]
theorem basis_repr_apply_zero (x : ℤ√d) : (basis d).repr x 0 = x.re := by
  simp [basis]

@[simp]
theorem basis_repr_apply_one (x : ℤ√d) : (basis d).repr x 1 = x.im := by
  simp [basis]

@[simp]
theorem basis_zero : basis d 0 = 1 := by
  ext <;> simp [basis]

@[simp]
theorem basis_one : basis d 1 = sqrtd := by
  ext <;> simp [basis]

instance instModuleFree : Module.Free ℤ (ℤ√d) := .of_basis (basis d)

instance instModuleFinite : Module.Finite ℤ (ℤ√d) := .of_basis (basis d)

/-! ### Conjugation and ring maps out of `ℤ√d` -/

/-- Conjugation sends `√d` to `-√d`. -/
@[simp]
theorem star_sqrtd : star (sqrtd : ℤ√d) = -sqrtd := by
  ext <;> simp

section RingHom

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- Two ring maps from `ℤ√d` to a commutative ring without zero divisors agree up to conjugation:
they send `√d` to square roots of `d`, which agree up to sign. -/
theorem eq_or_eq_comp_starRingEnd (f g : ℤ√d →+* R) :
    g = f ∨ g = f.comp (starRingEnd (ℤ√d)) := by
  have h : g sqrtd * g sqrtd = f sqrtd * f sqrtd := by simp only [← map_mul, dmuld, map_intCast]
  refine (mul_self_eq_mul_self_iff.1 h).imp (hom_ext g f) fun h ↦ hom_ext _ _ ?_
  simp [h, starRingEnd_apply]

/-- If `2 ≠ 0` and `d ≠ 0` in a commutative ring without zero divisors, then no ring map from
`ℤ√d` to it is invariant under conjugation. -/
theorem comp_starRingEnd_ne (h2 : (2 : R) ≠ 0) (hd : (d : R) ≠ 0) (f : ℤ√d →+* R) :
    f.comp (starRingEnd (ℤ√d)) ≠ f := by
  intro h
  -- `f √d = -f √d` and `2 ≠ 0` give `f √d = 0`, so `d = f (√d * √d) = 0`
  have hf : f sqrtd = 0 := by
    simpa [starRingEnd_apply, neg_eq_iff_add_eq_zero, ← two_mul, h2] using congr($h sqrtd)
  exact hd <| by
    simpa only [map_mul, hf, mul_zero, map_intCast] using congr(f $(dmuld (d := d))).symm

end RingHom

/-- `2` is not a unit of `ℤ√d`: the real part of `2 z` is even. -/
theorem span_two_ne_top : Ideal.span {(2 : ℤ√d)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  rintro ⟨u, hu⟩
  have hre := congrArg re u.val_inv
  simp only [hu, re_mul, re_ofNat, im_ofNat, Nat.cast_ofNat, mul_zero, zero_mul, add_zero,
    re_one] at hre
  omega

/-- **`ℤ√d` is not a cyclic group.** As an additive group `ℤ√d` is free of rank two, with basis
`1` and `√d`. -/
theorem not_isAddCyclic {d : ℤ} : ¬IsAddCyclic (ℤ√d) := by
  intro h
  -- `1 = a • g` and `√d = b • g` for a generator `g` give `b • 1 = a • √d`, whose imaginary part
  -- forces `a = 0`, and then `1 = 0 • g = 0`
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := ℤ√d)
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg 1)
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg sqrtd)
  have hab : b • (1 : ℤ√d) = a • sqrtd := by
    rw [← ha, ← hb, smul_smul, smul_smul, mul_comm]
  have him : 0 = a := by simpa using congrArg im hab
  rw [← him, zero_smul] at ha
  exact zero_ne_one ha

end Zsqrtd
