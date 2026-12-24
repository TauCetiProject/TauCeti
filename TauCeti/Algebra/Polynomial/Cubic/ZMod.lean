/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Data.ZMod.MulCastHom

/-!
# Reduction of integral cubics modulo `n`

The reduction of an integral cubic `P` modulo `n` is `P.map (Int.castRingHom (ZMod n))`.

## Main results

* `Cubic.map_intCast_zmod_eq_zero_iff`: the reduction modulo `n` is zero exactly when `n` divides
  each coefficient.
* `Cubic.map_intCast_zmod_eq_of_dvd`: if `m ∣ n`, the reduction modulo `n` determines the
  reduction modulo `m`.
* `Cubic.map_castHom_map_intCast`: reducing modulo `n` and then modulo `m ∣ n` is reducing
  modulo `m`.
* `Cubic.ncard_setOf_map_castHom_eq`: for `n = m * k` and `k ≠ 0`, `m⁴` cubics modulo `n` reduce
  to each cubic modulo `k`.
* `Cubic.ncard_setOf_map_castHom_eq_and_a_ne_zero`: over a cubic modulo `k` with leading
  coefficient zero, `(m - 1) m³` of them have a nonzero leading coefficient modulo `n`.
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

/-- Reducing an integral cubic modulo `n` and then modulo `m ∣ n` reduces it modulo `m`. -/
theorem map_castHom_map_intCast {m n : ℕ} (hmn : m ∣ n) (P : Cubic ℤ) :
    (P.map (Int.castRingHom (ZMod n))).map (ZMod.castHom hmn (ZMod m)) =
      P.map (Int.castRingHom (ZMod m)) := by
  rw [map_map, RingHom.ext_int ((ZMod.castHom hmn (ZMod m)).comp _) (Int.castRingHom _)]

/-- For `n = m * k` and `k ≠ 0`, each cubic modulo `k` is the reduction of `m⁴` cubics modulo
`n`: each coefficient has `m` lifts. -/
theorem ncard_setOf_map_castHom_eq {m n k : ℕ} (h : m * k = n) (hk : k ≠ 0)
    (Q : Cubic (ZMod k)) :
    {P : Cubic (ZMod n) | P.map (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) = Q}.ncard =
      m ^ 4 := by
  have hc := ncard_setOf_mem
    {x : ZMod n | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.a}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.b}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.c}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.d}
  simp only [ZMod.ncard_setOf_castHom_eq k h hk, Set.mem_ofPred_eq] at hc
  rw [show m ^ 4 = m * m * m * m by ring, ← hc]
  congr 1
  ext P
  simp [Cubic.ext_iff, map_a, map_b, map_c, map_d]

/-- For `n = m * k` and `k ≠ 0`, over a cubic modulo `k` with leading coefficient zero lie
`(m - 1) m³` cubics modulo `n` with a nonzero leading coefficient. -/
theorem ncard_setOf_map_castHom_eq_and_a_ne_zero {m n k : ℕ} (h : m * k = n)
    (hk : k ≠ 0) {Q : Cubic (ZMod k)} (hQ : Q.a = 0) :
    {P : Cubic (ZMod n) |
      P.map (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) = Q ∧ P.a ≠ 0}.ncard =
      (m - 1) * m ^ 3 := by
  have hA : ({x : ZMod n | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = 0} \ {0}).ncard =
      m - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (by simp), ZMod.ncard_setOf_castHom_eq k h hk]
  have hc := ncard_setOf_mem
    ({x : ZMod n | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = 0} \ {0})
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.b}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.c}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.d}
  rw [hA, ZMod.ncard_setOf_castHom_eq k h hk, ZMod.ncard_setOf_castHom_eq k h hk,
    ZMod.ncard_setOf_castHom_eq k h hk] at hc
  rw [show (m - 1) * m ^ 3 = (m - 1) * m * m * m by ring, ← hc]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Cubic.ext_iff, map_a, map_b, map_c, map_d, hQ, Set.mem_sdiff,
    Set.mem_singleton_iff]
  tauto

end Cubic
