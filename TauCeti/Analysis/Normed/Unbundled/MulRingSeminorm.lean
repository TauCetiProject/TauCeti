/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Algebra.UniformRing

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.Ring.IsPowMul

/-!
# Pulling back and completing multiplicative seminorms

The composite `p ∘ f` of a multiplicative seminorm `p` on `S` with a ring homomorphism
`f : R →+* S` is a multiplicative seminorm on `R`, `MulRingSeminorm.comp p f`. This is the
multiplicative analogue of Mathlib's `AddGroupSeminorm.comp`, and it is how a ring homomorphism
acts contravariantly on spaces of multiplicative seminorms such as Berkovich spectra.

A uniformly continuous multiplicative seminorm on a uniform ring extends by continuity to a
multiplicative seminorm on the completion, `MulRingSeminorm.completion`, since the seminorm laws
are closed conditions and the ring is dense in its completion.

The functions underlying multiplicative seminorms are described by their equations
(`MulRingSeminorm.range_coe`) and form a closed subset of `R → ℝ`
(`MulRingSeminorm.isClosed_range_coe`), the closedness behind the compactness of Berkovich
spectra.

Every multiplicative ring seminorm can be viewed as a `RingSeminorm`
(`MulRingSeminorm.toRingSeminorm`), is power-multiplicative (`MulRingSeminorm.isPowMul`), and
vanishes on nilpotent elements (`MulRingSeminorm.eq_zero_of_isNilpotent`).

Upper bounds at a unit and at its inverse determine the value at the unit
(`TauCeti.apply_eq_of_apply_le_of_apply_inv_le`). Two multiplicative seminorms that have the
same value `c < 1` at a unit are separated by comparisons of an element with a unit
(`TauCeti.exists_isUnit_apply_lt_apply_lt`).
-/

public section

open UniformSpace

namespace MulRingSeminorm

section comp

variable {R S T : Type*} [NonAssocRing R] [NonAssocRing S] [NonAssocRing T]

/-- The composite of a multiplicative seminorm on `S` with a ring homomorphism `R →+* S`. -/
def comp (p : MulRingSeminorm S) (f : R →+* S) : MulRingSeminorm R where
  __ := p.toAddGroupSeminorm.comp f.toAddMonoidHom
  map_one' := by simp
  map_mul' x y := by simp

@[simp]
theorem comp_apply (p : MulRingSeminorm S) (f : R →+* S) (x : R) : p.comp f x = p (f x) :=
  (rfl)

@[simp]
theorem comp_id (p : MulRingSeminorm S) : p.comp (RingHom.id S) = p :=
  ext fun _ => rfl

theorem comp_comp (p : MulRingSeminorm T) (g : S →+* T) (f : R →+* S) :
    p.comp (g.comp f) = (p.comp g).comp f :=
  ext fun _ => rfl

end comp

section completion

variable {R : Type*} [Ring R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]

/-- The extension by continuity of a uniformly continuous multiplicative seminorm on a uniform
ring to its completion. -/
noncomputable def completion (p : MulRingSeminorm R) (hp : UniformContinuous p) :
    MulRingSeminorm (Completion R) where
  toFun := Completion.extension p
  map_zero' := by rw [← Completion.coe_zero, Completion.extension_coe hp, map_zero]
  add_le' a b := by
    induction a, b using Completion.induction_on₂ with
    | hp =>
      exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      simpa only [← Completion.coe_add, Completion.extension_coe hp] using map_add_le_add p a b
  neg' a := by
    induction a using Completion.induction_on with
    | hp =>
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => simp only [← Completion.coe_neg, Completion.extension_coe hp, map_neg_eq_map]
  map_one' := by rw [← Completion.coe_one, Completion.extension_coe hp, map_one]
  map_mul' a b := by
    induction a, b using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => simp only [← Completion.coe_mul, Completion.extension_coe hp, map_mul]

theorem coe_completion (p : MulRingSeminorm R) (hp : UniformContinuous p) :
    ⇑(p.completion hp) = Completion.extension p :=
  (rfl)

@[simp]
theorem completion_coe (p : MulRingSeminorm R) (hp : UniformContinuous p) (a : R) :
    p.completion hp a = p a := by
  rw [coe_completion, Completion.extension_coe hp]

theorem continuous_completion (p : MulRingSeminorm R) (hp : UniformContinuous p) :
    Continuous (p.completion hp) := by
  rw [coe_completion]
  exact Completion.continuous_extension

end completion

section NonAssocRing

variable {R : Type*} [NonAssocRing R]

open Set in
/-- The functions `R → ℝ` underlying multiplicative seminorms are those with `v 0 = 0`,
`v 1 = 1`, `v (a * b) = v a * v b`, `v (a + b) ≤ v a + v b` and `v (-a) = v a`. -/
theorem range_coe : range (fun p : MulRingSeminorm R => (p : R → ℝ)) =
    {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ a b, v (a * b) = v a * v b) ∧
      (∀ a b, v (a + b) ≤ v a + v b) ∧ ∀ a, v (-a) = v a} := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨map_zero p, map_one p, map_mul p, map_add_le_add p, map_neg_eq_map p⟩
  · rintro ⟨h0, h1, hmul, hadd, hneg⟩
    let p : MulRingSeminorm R :=
      { toFun := v
        map_zero' := h0
        add_le' := hadd
        neg' := hneg
        map_one' := h1
        map_mul' := hmul }
    exact ⟨p, rfl⟩

open Set in
/-- The functions underlying multiplicative seminorms form a closed subset of `R → ℝ` for the
topology of pointwise convergence. -/
theorem isClosed_range_coe : IsClosed (range (fun p : MulRingSeminorm R => (p : R → ℝ))) := by
  rw [range_coe]
  simp only [ofPred_and, ofPred_forall]
  refine .inter (isClosed_eq (by fun_prop) (by fun_prop)) <|
    .inter (isClosed_eq (by fun_prop) (by fun_prop)) <|
    .inter (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (by fun_prop) (by fun_prop)) <|
    .inter (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (by fun_prop) (by fun_prop)) <|
    isClosed_iInter fun a => isClosed_eq (by fun_prop) (by fun_prop)

/-- View a multiplicative ring seminorm as a `RingSeminorm`. -/
def toRingSeminorm (α : MulRingSeminorm R) : RingSeminorm R where
  __ := α.toAddGroupSeminorm
  mul_le' a b := (map_mul α a b).le

end NonAssocRing

section Ring

variable {R : Type*} [Ring R]

@[simp]
theorem coe_toRingSeminorm (α : MulRingSeminorm R) : ⇑α.toRingSeminorm = ⇑α :=
  (rfl)

/-- Every multiplicative ring seminorm is power-multiplicative. -/
theorem isPowMul (α : MulRingSeminorm R) : IsPowMul α :=
  MulHomClass.isPowMul α

/-- Every multiplicative ring seminorm vanishes on nilpotent elements. -/
theorem eq_zero_of_isNilpotent (α : MulRingSeminorm R) {x : R} (hx : IsNilpotent x) : α x = 0 :=
  α.isPowMul.eq_zero_of_isNilpotent (map_zero α) hx

end Ring

end MulRingSeminorm

namespace TauCeti

variable {R F : Type*} [Ring R] [FunLike F R ℝ] [MulRingSeminormClass F R ℝ]

/-- A multiplicative seminorm that is at most `c` at a unit and at most `c⁻¹` at its inverse has the
value `c` at the unit. -/
theorem apply_eq_of_apply_le_of_apply_inv_le (x : F) {u : Rˣ} {c : ℝ}
    (h : x (u : R) ≤ c) (h' : x ((u⁻¹ : Rˣ) : R) ≤ c⁻¹) : x (u : R) = c := by
  have hpos : 0 < x (u : R) := (apply_nonneg x _).lt_of_ne' (u.isUnit.map x).ne_zero
  refine h.antisymm ((inv_le_inv₀ hpos (hpos.trans_le h)).mp ?_)
  simpa only [map_units_inv] using h'

/-- Suppose that a unit has the same value `c < 1` under two multiplicative seminorms `x` and `y`.
If `x a < y a`, then some `b` and some unit `v` satisfy `x b < x v` and `y v < y b`. -/
theorem exists_isUnit_apply_lt_apply_lt {x y : F} {u a : R} {c : ℝ} (hu : IsUnit u)
    (hc : c < 1) (hx : x u = c) (hy : y u = c) (h : x a < y a) :
    ∃ b v : R, IsUnit v ∧ x b < x v ∧ y v < y b := by
  have hc₀ : 0 < c := hx ▸ (apply_nonneg x u).lt_of_ne' (hu.map x).ne_zero
  obtain ⟨u, rfl⟩ := hu
  have hpow (z : F) (hz : z (u : R) = c) (m : ℤ) : z ((u ^ m : Rˣ) : R) = c ^ m := by
    simpa using Units.map_val_zpow (g := z) (v := Units.mk0 c hc₀.ne') hz m
  obtain ⟨n, m, -, hl, hr⟩ := TauCeti.exists_pow_lt_zpow_lt_pow (apply_nonneg x a) h hc₀ hc
  exact ⟨a ^ n, (u ^ m : Rˣ), (u ^ m).isUnit, by rwa [map_pow, hpow x hx],
    by rwa [map_pow, hpow y hy]⟩

end TauCeti
