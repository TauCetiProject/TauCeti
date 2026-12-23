/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Map
import Mathlib.Tactic.LinearCombination

/-!
# Gauge equivalence of rank-one infinitesimal difference systems

A unit `g` over the dual numbers carries `1 + a ε` to `1 + b ε` if and only if its scalar
part is invariant and its logarithmic first-order part solves an additive difference equation.
For existence one may always take the scalar part to be one.
-/

public section

open scoped DualNumber
open TrivSqZeroExt TauCeti

namespace AlgHom

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]

/-- Two infinitesimal units are gauge equivalent precisely when the difference of the
parameters is an additive coboundary. -/
theorem exists_dualNumberMap_mul_eq_mul_iff (σ : S →ₐ[R] S) (a b : S) :
    (∃ g : S[ε], IsUnit g ∧ σ.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) ↔
      ∃ x : S, σ x - x = b - a := by
  constructor
  · rintro ⟨g, hu, h⟩
    have he := congrArg TrivSqZeroExt.fst h
    have hd := congrArg TrivSqZeroExt.snd h
    simp only [fst_mul, dualNumberMap_fst, coe_dualNumberUnit, fst_add, fst_one, fst_inr,
      add_zero, one_mul, mul_one] at he
    simp only [DualNumber.snd_mul, dualNumberMap_fst, dualNumberMap_snd, coe_dualNumberUnit,
      fst_add, fst_one, fst_inr, snd_add, snd_one, snd_inr, he, add_zero, zero_add,
      one_mul, mul_one] at hd
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_isUnit_fst.mp hu)
    have hσ : σ y = y := by
      apply (isUnit_iff_isUnit_fst.mp hu).mul_left_cancel
      rw [hy, ← he, ← map_mul, hy, map_one]
    refine ⟨g.snd * y, ?_⟩
    rw [map_mul, hσ, ← sub_mul, show σ g.snd - g.snd = (b - a) * g.fst by
      linear_combination hd, mul_assoc, hy, mul_one]
  · rintro ⟨x, hx⟩
    refine ⟨_, (dualNumberUnit x).isUnit, ?_⟩
    apply TrivSqZeroExt.ext
    · simp [coe_dualNumberUnit]
    · simp [coe_dualNumberUnit]
      linear_combination hx

end AlgHom
