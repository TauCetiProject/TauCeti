/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Subrings of a `ZMod n`-algebra are subalgebras

Every element of `ZMod n` is the image of an integer, so in a `ZMod n`-algebra `A` the image of
`ZMod n` consists of integer multiples of `1`, and every subring of `A` is a `ZMod n`-subalgebra.
This is the analogue for `ZMod n` of Mathlib's `subalgebraOfSubring`, which treats `ℤ`.

## Main definitions

* `Subring.toZModSubalgebra`: a subring of a `ZMod n`-algebra, as a `ZMod n`-subalgebra.

## Main results

* `Subring.toSubring_toZModSubalgebra`: its underlying subring is the original subring.
* `Subring.mem_toZModSubalgebra`: it has the same elements.
-/

public section

namespace Subring

variable {n : ℕ} {A : Type*} [Ring A] [Algebra (ZMod n) A]

variable (n) in
/-- A subring of a `ZMod n`-algebra, as a `ZMod n`-subalgebra: it contains the image of every
integer, hence of every element of `ZMod n`. -/
def toZModSubalgebra (S : Subring A) : Subalgebra (ZMod n) A :=
  { S with
    algebraMap_mem' r := by
      rw [← ZMod.intCast_zmod_cast r, map_intCast]
      exact intCast_mem S _ }

@[simp]
theorem toSubring_toZModSubalgebra (S : Subring A) : (S.toZModSubalgebra n).toSubring = S :=
  (rfl)

@[simp]
theorem mem_toZModSubalgebra {S : Subring A} {x : A} : x ∈ S.toZModSubalgebra n ↔ x ∈ S :=
  (Iff.rfl)

end Subring
