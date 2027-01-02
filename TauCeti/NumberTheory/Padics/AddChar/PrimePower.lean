/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Continuous lifts of finite additive characters

Reduction modulo a power of `p` lifts finite additive characters to continuous tests on the
p-adic integers. The lift and its frequency shifts are compatible with residue reduction.
-/

public noncomputable section

open PadicInt

namespace AddChar

variable {p n : ℕ} [Fact p.Prime] {M : Type*} [Monoid M] [TopologicalSpace M]

/-- Pull back a finite additive character along reduction modulo `p ^ n`. -/
def primePowerAddChar (e : AddChar (ZMod (p ^ n)) M) : C(ℤ_[p], M) :=
  ⟨fun x ↦ e (toZModPow n x), (continuous_of_discreteTopology (f := e)).comp
    (continuous_toZModPow n)⟩

@[simp]
theorem primePowerAddChar_apply (e : AddChar (ZMod (p ^ n)) M) (x : ℤ_[p]) :
    e.primePowerAddChar x = e (toZModPow n x) := (rfl)

@[simp]
theorem primePowerAddChar_one : (1 : AddChar (ZMod (p ^ n)) M).primePowerAddChar = 1 := by
  ext x
  simp

/-- The lift sends products of additive characters to pointwise products. -/
@[simp]
theorem primePowerAddChar_mul {S : Type*} [CommMonoid S] [TopologicalSpace S] [ContinuousMul S]
    (e e' : AddChar (ZMod (p ^ n)) S) :
    (e * e').primePowerAddChar = e.primePowerAddChar * e'.primePowerAddChar := by
  ext x
  simp

/-- A continuous coefficient homomorphism commutes with the additive lift. -/
theorem primePowerAddChar_compAddChar {N : Type*} [Monoid N] [TopologicalSpace N]
    (e : AddChar (ZMod (p ^ n)) M) (φ : M →* N) (hφ : Continuous φ) :
    (φ.compAddChar e).primePowerAddChar = (⟨φ, hφ⟩ : C(M, N)).comp e.primePowerAddChar := by
  ext x
  simp [MonoidHom.coe_compAddChar]

/-- Pulling an additive character back to a higher residue level gives the same test. -/
@[simp]
theorem primePowerAddChar_comp_castHom {m : ℕ} (h : m ≤ n) (e : AddChar (ZMod (p ^ m)) M) :
    (e.compAddMonoidHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) :
      ZMod (p ^ n) →+ ZMod (p ^ m))).primePowerAddChar = e.primePowerAddChar := by
  ext x
  simp [ZMod.castHom_apply, cast_toZModPow m n h]

/-- Increasing the residue level of a shifted additive character reduces its frequency
to the original level. -/
@[simp]
theorem primePowerAddChar_mulShift_comp_castHom {m : ℕ} {S : Type*} [CommMonoid S]
    [TopologicalSpace S] (h : m ≤ n) (e : AddChar (ZMod (p ^ m)) S) (c : ZMod (p ^ n)) :
    ((e.compAddMonoidHom
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) : ZMod (p ^ n) →+ ZMod (p ^ m))).mulShift
        c).primePowerAddChar = (e.mulShift (ZMod.cast c)).primePowerAddChar := by
  ext x
  simp [ZMod.castHom_apply, ZMod.cast_mul (pow_dvd_pow p h), cast_toZModPow m n h]

end AddChar
