/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Basic

/-!
# Regression examples: joins, prefix codes and the continuity criterion

The join of the constant streams `0` and `1` is the parity stream. Prefix codes of different
lengths differ, even for the zero stream. The map sending the zero stream to `0` and every other
stream to `1` is not continuous. The map `x ↦ (n ↦ x (x 0))` is continuous, and the prefix length
the criterion needs at `x` is `max 1 (x 0 + 1)`: that length determines the output and no shorter
one does, so no single length serves every input. The shift and the coordinatewise maps
`x ↦ (n ↦ g (x n))` are continuous.
-/

public section

open TauCeti.TypeTwo

namespace TauCeti.Examples.TypeTwo

-- The join of the constant streams `0` and `1` is the parity stream.
example : join (fun _ => 0) (fun _ => 1) = (· % 2) := by
  funext i
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp
  · rw [join_two_mul_add_one]
    omega

-- The prefix code of length zero is the code of the empty list.
example (x : ℕ → ℕ) : prefixCode x 0 = Encodable.encode ([] : List ℕ) := by
  rw [prefixCode_def, PiNat.res_zero]

-- Prefixes of different lengths have different codes, even of the zero stream.
example : prefixCode (fun _ => 0) 1 ≠ prefixCode (fun _ => 0) 2 := fun h =>
  absurd (eq_and_mem_cylinder_of_prefixCode_eq h).1 (by decide)

open Classical in
/-- The zero test is not continuous: every cylinder around the zero stream contains a nonzero
stream. -/
theorem not_continuous_zeroTest :
    ¬ Continuous fun x : ℕ → ℕ => if x = 0 then (fun _ => 0 : ℕ → ℕ) else fun _ => 1 := by
  rw [continuous_iff_forall_exists_cylinder]
  intro h
  obtain ⟨m, hm⟩ := h 0 0
  have hy : (fun i => if i < m then 0 else 1 : ℕ → ℕ) ∈ PiNat.cylinder 0 m :=
    PiNat.mem_cylinder_iff.2 fun i hi => by simp [hi]
  have hne : (fun i => if i < m then 0 else 1 : ℕ → ℕ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 m
  simpa [hne] using hm _ hy

-- The map `x ↦ (n ↦ x (x 0))` is continuous: at `x` it needs the prefix of length
-- `max 1 (x 0 + 1)`.
example : Continuous fun (x : ℕ → ℕ) (_ : ℕ) => x (x 0) := by
  refine continuous_iff_forall_exists_cylinder.2 fun x _ => ⟨max 1 (x 0 + 1), fun y hy => ?_⟩
  have h := PiNat.mem_cylinder_iff.1 hy
  have h0 : y 0 = x 0 := h 0 (by omega)
  rw [h0, h (x 0) (by omega)]

-- The length `max 1 (x 0 + 1)` is the least that determines the output at `x`.
example (x : ℕ → ℕ) :
    IsLeast {m | ∀ y ∈ PiNat.cylinder x m, y (y 0) = x (x 0)} (max 1 (x 0 + 1)) := by
  refine ⟨fun y hy => ?_, fun m hm => not_lt.1 fun hlt => ?_⟩
  · have h := PiNat.mem_cylinder_iff.1 hy
    rw [h 0 (by omega), h (x 0) (by omega)]
  · by_cases h0 : x 0 = 0
    · -- the empty prefix allows the constant stream `1`
      have := hm (fun _ => 1) (PiNat.mem_cylinder_iff.2 fun i hi => by omega)
      simp [h0] at this
    · -- a prefix of length at most `x 0` allows a change at `x 0`
      have := hm (Function.update x (x 0) (x (x 0) + 1))
        (PiNat.mem_cylinder_iff.2 fun i hi => Function.update_of_ne (by omega) _ _)
      rw [Function.update_of_ne (Ne.symm h0), Function.update_self] at this
      omega

-- No single prefix length serves every input of `x ↦ (n ↦ x (x 0))`.
example : ¬ ∃ m, ∀ (x : ℕ → ℕ), ∀ y ∈ PiNat.cylinder x m, y (y 0) = x (x 0) := by
  rintro ⟨m, hm⟩
  let x : ℕ → ℕ := fun i => if i = 0 then m else 0
  have := hm x (fun i => if i < m then x i else 1)
    (PiNat.mem_cylinder_iff.2 fun i hi => by simp [hi])
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [x] at this
  · simp [x, hpos, hpos.ne'] at this

-- The shift is continuous.
example : Continuous fun (x : ℕ → ℕ) (n : ℕ) => x (n + 1) :=
  continuous_iff_forall_exists_cylinder.2 fun _ n =>
    ⟨n + 2, fun _ hy => PiNat.mem_cylinder_iff.1 hy (n + 1) (by omega)⟩

-- The coordinatewise maps are continuous.
example (g : ℕ → ℕ) : Continuous fun (x : ℕ → ℕ) (n : ℕ) => g (x n) :=
  continuous_iff_forall_exists_cylinder.2 fun _ n =>
    ⟨n + 1, fun _ hy => congrArg g (PiNat.mem_cylinder_iff.1 hy n (by omega))⟩

end TauCeti.Examples.TypeTwo
