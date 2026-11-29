/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Algebra.QuadraticAlgebra.Int

/-!
# Maximality of quadratic orders

The theorem `TauCeti.QuadraticOrder.toSubalgebra_eq_integralClosure_iff` characterizes the
quadratic order of discriminant `D ≡ 0, 1 mod 4` as the integral closure exactly when `D`
is fundamental. It transports Mathlib's `QuadraticAlgebra.Int.isIntegralClosure_iff` through
the rational change of generator `TauCeti.QuadraticOrder.algEquivRat`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section

open QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- The concrete order `ℤ[(D + √D)/2]` is the integral closure of `ℤ` in the rational
quadratic algebra exactly when `D` is a fundamental discriminant. -/
@[simp] theorem toSubalgebra_eq_integralClosure_iff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    toSubalgebra D hD = integralClosure ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) ↔
      Int.IsFundamentalDiscr D := by
  let e := (algEquivRat D hD).restrictScalars ℤ
  let f := baseChange ℚ ((D - D ^ 2) / 4) D
  have hrange : f.range.map e.toAlgHom = toSubalgebra D hD := by
    rw [← AlgHom.range_comp, algEquivRat_comp_baseChange D hD, range_lift]
  have hf (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
      f z = algebraMap (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)
        (QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) z := by
    rw [← AlgHom.coe_toRingHom, coe_baseChange]
    ext
    · rw [re_mapRingHom_apply, QuadraticAlgebra.Int.re_algebraMap, eq_intCast]
    · rw [im_mapRingHom_apply, QuadraticAlgebra.Int.im_algebraMap, eq_intCast]
  have hclosure : f.range = integralClosure ℤ _ ↔ Int.IsFundamentalDiscr D := by
    have h := QuadraticAlgebra.Int.isIntegralClosure_iff (a := (D - D ^ 2) / 4) (b := D)
    rw [parameter_discr D hD] at h
    rw [← h, isIntegralClosure_iff, SetLike.ext_iff]
    simp only [AlgHom.mem_range, mem_integralClosure_iff, hf]
    exact forall_congr' fun _ ↦ iff_comm
  rw [← hclosure, ← hrange, ← integralClosure_map_algEquiv e]
  exact (Subalgebra.map_injective (f := e.toAlgHom) e.injective).eq_iff

end TauCeti.QuadraticOrder
