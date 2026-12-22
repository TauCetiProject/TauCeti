/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Cubic.Basic

/-!
# Reduction of integral cubics modulo `n`

The reduction of an integral cubic `P` modulo `n` is `P.map (Int.castRingHom (ZMod n))`.

## Main results

* `Cubic.map_intCast_zmod_eq_zero_iff`: the reduction modulo `n` is zero exactly when `n` divides
  each coefficient.
* `Cubic.map_intCast_zmod_eq_of_dvd`: if `m ∣ n`, the reduction modulo `n` determines the
  reduction modulo `m`.
-/

public section

namespace Cubic

/-- An integral cubic reduces to zero modulo `n` exactly when `n` divides each coefficient. -/
theorem map_intCast_zmod_eq_zero_iff (P : Cubic ℤ) (n : ℕ) :
    P.map (Int.castRingHom (ZMod n)) = 0 ↔
      (n : ℤ) ∣ P.a ∧ (n : ℤ) ∣ P.b ∧ (n : ℤ) ∣ P.c ∧ (n : ℤ) ∣ P.d := by
  rw [Cubic.ext_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd P.a n).and
    ((ZMod.intCast_zmod_eq_zero_iff_dvd P.b n).and
      ((ZMod.intCast_zmod_eq_zero_iff_dvd P.c n).and
        (ZMod.intCast_zmod_eq_zero_iff_dvd P.d n)))

/-- If `m ∣ n`, two integral cubics with the same reduction modulo `n` have the same reduction
modulo `m`. -/
theorem map_intCast_zmod_eq_of_dvd {m n : ℕ} (hmn : m ∣ n) {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod n)) = Q.map (Int.castRingHom (ZMod n))) :
    P.map (Int.castRingHom (ZMod m)) = Q.map (Int.castRingHom (ZMod m)) := by
  rw [← RingHom.ext_int ((ZMod.castHom hmn (ZMod m)).comp (Int.castRingHom (ZMod n)))
    (Int.castRingHom (ZMod m)), ← map_map, h, map_map]

end Cubic
