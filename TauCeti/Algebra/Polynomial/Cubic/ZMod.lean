/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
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
* `Cubic.ncard_setOf_map_castHom_eq`: for `n = m * k` and `k ≠ 0`, the set of cubics modulo `n`
  reducing to a given cubic modulo `k` has `Set.ncard` equal to `m⁴`; for `m ≠ 0` it has `m⁴`
  elements.
* `Cubic.ncard_setOf_map_castHom_eq_and_a_ne_zero`: over a cubic modulo `k` with leading
  coefficient zero, those with a nonzero leading coefficient modulo `n` have `Set.ncard` equal to
  `(m - 1) m³`; for `m ≠ 0` there are `(m - 1) m³` of them.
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

/-- Reducing an integral cubic modulo `n` and then modulo `m ∣ n` reduces it modulo `m`. The
priority puts this simplification before `Cubic.map_map`, which would leave a composite
homomorphism. -/
@[simp high]
theorem map_castHom_map_intCast {m n : ℕ} (hmn : m ∣ n) (P : Cubic ℤ) :
    (P.map (Int.castRingHom (ZMod n))).map (ZMod.castHom hmn (ZMod m)) =
      P.map (Int.castRingHom (ZMod m)) := by
  rw [map_map, RingHom.ext_int ((ZMod.castHom hmn (ZMod m)).comp _) (Int.castRingHom _)]

/-- Lifts of a cubic `Q` from `ZMod k` to `ZMod n`, for `n = m * k` and `k ≠ 0`, whose leading
coefficient lies in a prescribed set `A` of lifts of `Q.a`: the other three coefficients
contribute `m³`. -/
private theorem ncard_setOf_map_castHom_eq_and_a_mem {m n k : ℕ} (h : m * k = n) (hk : k ≠ 0)
    {Q : Cubic (ZMod k)} {A : Set (ZMod n)}
    (hA : ∀ x ∈ A, ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.a) :
    {P : Cubic (ZMod n) |
      P.map (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) = Q ∧ P.a ∈ A}.ncard =
      A.ncard * m ^ 3 := by
  have hc := ncard_setOf_mem A
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.b}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.c}
    {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.d}
  simp only [ZMod.ncard_setOf_castHom_eq k h hk] at hc
  rw [show A.ncard * m ^ 3 = A.ncard * m * m * m by ring, ← hc]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Cubic.ext_iff, map_a, map_b, map_c, map_d]
  exact ⟨fun ⟨⟨_, h'⟩, ha⟩ ↦ ⟨ha, h'⟩, fun ⟨ha, h'⟩ ↦ ⟨⟨hA _ ha, h'⟩, ha⟩⟩

/-- For `n = m * k` and `k ≠ 0`, the set of cubics modulo `n` reducing to a given cubic modulo `k`
has `Set.ncard` equal to `m⁴`, each coefficient contributing a factor `m`. For `m ≠ 0` there are
therefore exactly `m⁴` lifts; for `m = 0` there are infinitely many and both sides are `0`. -/
theorem ncard_setOf_map_castHom_eq {m n k : ℕ} (h : m * k = n) (hk : k ≠ 0)
    (Q : Cubic (ZMod k)) :
    {P : Cubic (ZMod n) | P.map (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) = Q}.ncard =
      m ^ 4 := by
  have hc := ncard_setOf_map_castHom_eq_and_a_mem h hk (Q := Q)
    (A := {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = Q.a}) fun _ hx ↦ hx
  rw [ZMod.ncard_setOf_castHom_eq k h hk, ← pow_succ'] at hc
  rw [← hc]
  congr 1
  ext P
  exact ⟨fun hP ↦ ⟨hP, congrArg Cubic.a hP⟩, fun hP ↦ hP.1⟩

/-- For `n = m * k` and `k ≠ 0`, the set of cubics modulo `n` with a nonzero leading coefficient
that reduce to a given cubic modulo `k` with leading coefficient zero has `Set.ncard` equal to
`(m - 1) m³`. For `m ≠ 0` there are therefore exactly `(m - 1) m³` such lifts; for `m = 0` there
are infinitely many and both sides are `0`. -/
theorem ncard_setOf_map_castHom_eq_and_a_ne_zero {m n k : ℕ} (h : m * k = n)
    (hk : k ≠ 0) {Q : Cubic (ZMod k)} (hQ : Q.a = 0) :
    {P : Cubic (ZMod n) |
      P.map (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) = Q ∧ P.a ≠ 0}.ncard =
      (m - 1) * m ^ 3 := by
  have hc := ncard_setOf_map_castHom_eq_and_a_mem h hk (Q := Q)
    (A := {x | ZMod.castHom (Dvd.intro_left m h) (ZMod k) x = 0} \ {0})
    fun _ hx ↦ hx.1.trans hQ.symm
  rw [Set.ncard_sdiff_singleton_of_mem (by simp), ZMod.ncard_setOf_castHom_eq k h hk] at hc
  rw [← hc]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hP, ha⟩ ↦ ⟨hP, (congrArg Cubic.a hP).trans hQ, ha⟩, fun ⟨hP, _, ha⟩ ↦ ⟨hP, ha⟩⟩

end Cubic
