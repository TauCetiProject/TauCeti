/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Rpow
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed

/-!
# The roots of a seminorm on an algebra over a residue field

Let `O` be a local ring whose residue field is finite with `q` elements, and let `f` be a ring
seminorm on `A`. This file defines the ring seminorm `f ^ (1 / qⁿ)`. If `f` is power-multiplicative,
then the `qⁿ`-th power map of `A` is isometric from `f` to `f ^ (1 / qⁿ)`. If `A` is an `O`-algebra
in which the maximal ideal of `O` vanishes, then this power map is the `n`-th iterate of the
Frobenius `TauCeti.IsLocalRing.frobeniusAlgHom`.

## Main definition

* `TauCeti.IsLocalRing.rootSeminorm`: the seminorm `f ^ (1 / qⁿ)`.

## Main results

* `TauCeti.IsLocalRing.isPowMul_rootSeminorm`: it is power-multiplicative if `f` is.
* `TauCeti.IsLocalRing.rootSeminorm_pow`,
  `TauCeti.IsLocalRing.rootSeminorm_frobeniusAlgHom_pow`: the `qⁿ`-th power map is isometric.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
  {A : Type*} {F : Type*} [FunLike F A ℝ] {f : F}

local notation "q" => Nat.card (ResidueField O)

section NonUnitalRing

variable [NonUnitalRing A] [RingSeminormClass F A ℝ]

variable (O f) in
/-- The seminorm `f ^ (1 / qⁿ)`, where `q` is the cardinality of the residue field of `O`. -/
noncomputable def rootSeminorm (n : ℕ) : RingSeminorm A :=
  (RingSeminorm.ofClass f).rpow (p := ((q ^ n : ℕ) : ℝ)⁻¹)
    ⟨inv_pos.2 (Nat.cast_pos.2 (pow_pos Nat.card_pos n)),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ Nat.card_pos))⟩

theorem rootSeminorm_apply (n : ℕ) (a : A) :
    rootSeminorm O f n a = f a ^ ((q ^ n : ℕ) : ℝ)⁻¹ := by
  rw [rootSeminorm, RingSeminorm.rpow_apply, RingSeminorm.coe_ofClass]

/-- The seminorm `f ^ (1 / qⁿ)` has the same order on `A` as `f`. -/
@[simp]
theorem rootSeminorm_le_rootSeminorm_iff {n : ℕ} {a b : A} :
    rootSeminorm O f n a ≤ rootSeminorm O f n b ↔ f a ≤ f b := by
  rw [rootSeminorm, RingSeminorm.rpow_le_rpow_iff, RingSeminorm.coe_ofClass]

end NonUnitalRing

section Ring

variable [Ring A] [RingSeminormClass F A ℝ] (hpow : IsPowMul f)

include hpow in
/-- The seminorm `f ^ (1 / qⁿ)` is power-multiplicative if `f` is. -/
theorem isPowMul_rootSeminorm (n : ℕ) : IsPowMul (rootSeminorm O f n) :=
  IsPowMul.ringSeminormRpow (f := RingSeminorm.ofClass f) (by rwa [RingSeminorm.coe_ofClass]) _

include hpow in
/-- The `qⁿ`-th power map is isometric from `f` to `f ^ (1 / qⁿ)`. -/
theorem rootSeminorm_pow (n : ℕ) (a : A) : rootSeminorm O f n (a ^ q ^ n) = f a := by
  rw [rootSeminorm, IsPowMul.ringSeminormRpow_inv_natCast_pow (by rwa [RingSeminorm.coe_ofClass]),
    RingSeminorm.coe_ofClass]

end Ring

variable [CommRing A] [RingSeminormClass F A ℝ] (hpow : IsPowMul f) [Algebra O A]

include hpow in
/-- The `n`-th iterate of the Frobenius of `A` is isometric from `f` to `f ^ (1 / qⁿ)`. -/
theorem rootSeminorm_frobeniusAlgHom_pow (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A))
    (n : ℕ) (a : A) : rootSeminorm O f n ((frobeniusAlgHom h ^ n) a) = f a := by
  rw [frobeniusAlgHom_pow_apply, rootSeminorm_pow hpow]

end TauCeti.IsLocalRing
