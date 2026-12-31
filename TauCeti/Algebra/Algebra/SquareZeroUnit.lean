/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import TauCeti.Algebra.Algebra.IdempotentCut
import Mathlib.Tactic.Abel

/-!
# The units `1 + t n` attached to an element of square zero

Let `A` be an algebra over `R` and let `n ∈ A` satisfy `n * n = 0`. Then `1 + t n` is a unit of `A`
with inverse `1 - t n`, and `t ↦ 1 + t n` is a homomorphism from the additive group of `R` to the
unit group of `A`. For a matrix algebra or a quaternion algebra these are unipotent one-parameter
subgroups.

## Main definitions

* `Units.oneAddSMul`: the homomorphism `t ↦ 1 + t n`.

## Main results

* `Units.map_oneAddSMul`: its compatibility with a semilinear ring homomorphism.
* `IsIdempotentElem.unitsMap_cut_oneAddSMul`: the cut of `1 + t n` along an idempotent `e` of `R` is
  `1 + (e t) n`.
-/

public section

namespace Units

variable (R : Type*) {A : Type*} [Semiring R] [Ring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {n : A}

/-- For an element `n` of square zero, the homomorphism `t ↦ 1 + t n` from the additive group of `R`
to the units of `A`. -/
def oneAddSMul (hn : n * n = 0) : Multiplicative R →* Aˣ where
  toFun t :=
    { val := 1 + t.toAdd • n
      inv := 1 - t.toAdd • n
      val_inv := by simp [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hn]
      inv_val := by simp [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, hn] }
  map_one' := by ext; simp
  map_mul' s t := by
    ext
    simp [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hn, add_smul, add_assoc]

variable {R}

@[simp]
theorem coe_oneAddSMul (hn : n * n = 0) (t : Multiplicative R) :
    (oneAddSMul R hn t : A) = 1 + t.toAdd • n := (rfl)

@[simp]
theorem coe_inv_oneAddSMul (hn : n * n = 0) (t : Multiplicative R) :
    ((oneAddSMul R hn t)⁻¹ : Aˣ).val = 1 - t.toAdd • n := (rfl)

/-- A ring homomorphism `f` that is semilinear over `φ` carries the unit `1 + t n` to
`1 + φ(t) f(n)`. -/
theorem map_oneAddSMul {S B : Type*} [Semiring S] [Ring B] [Module S B] [IsScalarTower S B B]
    [SMulCommClass S B B] (hn : n * n = 0) (f : A →+* B) (hfn : f n * f n = 0) {φ : R → S}
    (hf : ∀ (r : R) (x : A), f (r • x) = φ r • f x) (t : Multiplicative R) :
    Units.map f.toMonoidHom (oneAddSMul R hn t) = oneAddSMul S hfn (.ofAdd (φ t.toAdd)) := by
  ext
  simp [hf]

end Units

/-- The cut of `1 + t n` along an idempotent scalar `e` is `1 + (e t) n`. -/
theorem IsIdempotentElem.unitsMap_cut_oneAddSMul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {e : R} (he : IsIdempotentElem e) {n : A} (hn : n * n = 0) (t : Multiplicative R) :
    Units.map he.cut (Units.oneAddSMul R hn t) = Units.oneAddSMul R hn (.ofAdd (e * t.toAdd)) := by
  ext
  simp only [Units.coe_map, Units.coe_oneAddSMul, IsIdempotentElem.cut_apply, smul_add, sub_smul,
    one_smul, mul_smul, toAdd_ofAdd]
  abel
