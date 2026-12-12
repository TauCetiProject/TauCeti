/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.StraightLine

/-!
# Examples of straight-line words

Repeated squaring is the standard example of a word that is short as a straight-line program and
long as a word: `k + 1` registers hold a generator and its first `k` iterated squares, and the
last of them denotes a word with `2 ^ k` letters. The program has `k` multiplication instructions,
so evaluating each register once uses `k` multiplications.

A five-register program in two generators exercises all three instructions and a register that is
used twice; its value and its expansion are computed at a literal register number.
-/

public section

namespace TauCeti.Examples.StraightLine

variable {G : Type*}

/-- The program whose registers are a generator and its first `k` iterated squares: register `0`
is the generator, and each later register is the square of the one before it. -/
def squaring : (k : ℕ) → StraightLineProgram Unit (k + 1)
  | 0 => .snoc .nil (.gen ())
  | k + 1 => .snoc (squaring k) (.mul (Fin.last k) (Fin.last k))

/-- The last register of the squaring program is the `2 ^ k`-th power of the generator. This holds
in any monoid equipped with an `Inv` instance, which evaluation requires. The choice of inversion
is irrelevant, as the program has no inverse instruction. -/
theorem eval_squaring_last [Monoid G] [Inv G] (k : ℕ) (f : Unit → G) :
    (squaring k).eval f (Fin.last k) = f () ^ 2 ^ k := by
  induction k with
  | zero => simp [squaring, StraightLineProgram.eval_snoc_apply]
  | succ k ih => simp [squaring, ih, ← pow_add, pow_succ, Nat.mul_two]

/-- The word denoted by the last register of the squaring program has `2 ^ k` letters, while the
program has `k + 1` registers. -/
theorem length_expand_squaring_last (k : ℕ) :
    ((squaring k).expand (Fin.last k)).length = 2 ^ k := by
  induction k with
  | zero => simp [squaring, StraightLineProgram.expand_snoc_apply]
  | succ k ih => simp [squaring, ih, pow_succ, Nat.mul_two]

/-- The registers `a`, `b`, `a * b`, `(a * b)⁻¹` and `(a * b)⁻¹ * (a * b)⁻¹` in two generators.
The fourth register is used twice by the fifth. -/
def inverseSquare : StraightLineProgram (Fin 2) 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.gen 0)) (.gen 1)) (.mul 0 1)) (.inv 2)) (.mul 3 3)

-- The value of the last register, in the order of multiplication. A multiplication and an
-- inversion are all that the computation uses.
example [Mul G] [Inv G] (f : Fin 2 → G) :
    inverseSquare.eval f 4 = (f 0 * f 1)⁻¹ * (f 0 * f 1)⁻¹ := by
  simp [inverseSquare, StraightLineProgram.eval_snoc_apply]

-- The word of the last register repeats the word of the register it uses twice.
example :
    inverseSquare.expand 4 =
      .mul (.inv (.mul (.gen 0) (.gen 1))) (.inv (.mul (.gen 0) (.gen 1))) := by
  simp [inverseSquare, StraightLineProgram.expand_snoc_apply]

end TauCeti.Examples.StraightLine
