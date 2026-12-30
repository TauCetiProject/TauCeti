/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.DeltaRing.Division
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Checks for division by a distinguished element

In `ℤ` with `p = d = 2`, the relation `2 * 1 = 2` gives `λ₀ = 1` and `R₀ = 1`, and the first
relation reads `1 ^ 2 = (-2 + 2 ^ 2 * 1) * δ 1 + 1`, with `δ 1 = 0`.

For an oriented prism `(A, (d))` the hypotheses on `d` hold. If `z ∈ A` has `δ z = 0`, then an
element `a` of a `δ`-ring under `A` with `d a = z ^ n` satisfies
`(δᵘ a) ^ p = (-p + d ^ (p ^ (u + 1)) λ_u) δᵘ⁺¹ a`, without remainder. This is the relation in the
prismatic envelope of `(A, (d, z ^ n))`.
-/

open TauCeti.DeltaRing

namespace TauCeti.Examples

/-- `λ₀ = 1` and `R₀ = 1` for the relation `2 * 1 = 2`, and the first relation holds. -/
example : divUnit 2 (2 : ℤ) 0 = 1 ∧ divRemainder 2 (2 : ℤ) (1 : ℤ) 2 0 = 1 ∧
    divRelation 2 (2 : ℤ) (1 : ℤ) 2 0 = 0 := by
  have h : Ring.inverse (-1 : ℤ) = -1 := by simpa using Ring.inverse_unit (-1 : ℤˣ)
  simp [divRelation_def, delta_int_two, h]

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B]
  [DeltaRing p B] [Algebra A B] {P : Prism p A} (d : P.Orientation)

/-- The generators of the `δ`-stable ideal of `d x = r` over an oriented prism. -/
example (hB : IsDeltaMap p (algebraMap A B)) (x r : B) :
    deltaStabilization p (Ideal.span {d.gen • x - r}) =
      Ideal.span (insert (d.gen • x - r) (Set.range (divRelation p d.gen x r))) :=
  deltaStabilization_span_singleton_smul_sub hB d.isDistinguished
    (P.ideal_le_jacobson d.gen_mem) P.natCast_mem_jacobson x r

/-- If `d a = z ^ n` with `δ z = 0`, then all remainders vanish. -/
example (hB : IsDeltaMap p (algebraMap A B)) {z : A} (hz : delta p z = 0) (n : ℕ) {a : B}
    (ha : d.gen • a = algebraMap A B (z ^ n)) (u : ℕ) :
    (delta p)^[u] a ^ p =
      (-(p : A) + d.gen ^ p ^ (u + 1) * divUnit p d.gen u) • (delta p)^[u + 1] a := by
  rw [iterate_delta_pow_eq hB d.isDistinguished (P.ideal_le_jacobson d.gen_mem)
    P.natCast_mem_jacobson ha, divRemainder_eq_zero _ _ (by
      rw [← hB.map_delta, delta_pow_eq_zero hz, map_zero]), add_zero]

end TauCeti.Examples
