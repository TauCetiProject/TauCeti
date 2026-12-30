/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.Data.Fintype.EquivFin

/-!
# Powers of a closed path

A closed path `p : Quiver.Path a a` can be concatenated with itself, so it has powers
`p.loopPow n`, the path that runs around `p` exactly `n` times. Their lengths are the multiples
`n * p.length` of the length of `p`, so a *nontrivial* closed path has pairwise distinct powers
and the type of closed paths at `a` is infinite.

That last statement is what arguments of the form *an oriented cycle makes something infinite*
rest on. In `TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths` it is what turns finiteness
of the path space into acyclicity, and through the path basis it is what makes the path algebra
of a quiver with an oriented cycle infinite-dimensional. Conversely, a cyclic family of arrows
indexed by `Fin m` (`m ≠ 0`) concatenates into a closed path of length `m`.

## Main definitions

* `Quiver.Path.loopPow`: the `n`-th power of a closed path, `p` concatenated with itself `n`
  times; the empty concatenation is `Quiver.Path.nil`.
* `Quiver.Path.IsPrimitiveLoop`: a loop that is not a proper power.

## Main results

* `Quiver.Path.length_loopPow`: the `n`-th power of `p` has length `n * p.length`, and
  `Quiver.Path.loopPow_add` adds exponents, which is what makes `loopPow` a power.
* `Quiver.Path.exists_isPrimitiveLoop_eq_loopPow`: every nonempty closed path is a positive
  power of a primitive loop based at the same vertex.
* `Quiver.Path.loopPow_injective`: the powers of a closed path of positive length are pairwise
  distinct.
* `Quiver.Path.infinite_of_ne_nil`: **a nontrivial closed path forces infinitely many closed
  paths**, and `Quiver.Path.eq_nil_of_finite` is the contrapositive: at a vertex carrying finitely
  many closed paths, the trivial path is the only one.
* `TauCeti.exists_path_length_eq_of_step`: iterating a `Fin m`-indexed family of arrows around a
  cycle produces a closed path of length `m` at `u 0`.

## Implementation notes

The powers are stated for a closed path rather than for a general `p : Quiver.Path a b`, since
concatenating `p` with itself is what needs `a = b`. They are not packaged as a `Monoid` structure
on `Quiver.Path a a`: nothing here needs one, and it would put a multiplication on a type whose
elements already compose partially, as arbitrary paths.
-/

public section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V] {a b : V}

/-- The `n`-th power of a closed path: `p` concatenated with itself `n` times, with the empty
concatenation the trivial path. -/
def loopPow (p : Quiver.Path a a) : ℕ → Quiver.Path a a
  | 0 => Quiver.Path.nil
  | n + 1 => (p.loopPow n).comp p

@[simp]
theorem loopPow_zero (p : Quiver.Path a a) : p.loopPow 0 = Quiver.Path.nil :=
  (rfl)

/-- **One more turn around `p` is one more concatenation**, the recursion `loopPow` is defined
by. -/
@[simp]
theorem loopPow_succ (p : Quiver.Path a a) (n : ℕ) :
    p.loopPow (n + 1) = (p.loopPow n).comp p :=
  (rfl)

/-- Traversing a closed path once gives the path itself. -/
-- Prefer this direct normalization to expanding loopPow_succ at one.
@[simp high]
theorem loopPow_one (p : Quiver.Path a a) : p.loopPow 1 = p := by
  simp only [loopPow_succ, loopPow_zero, nil_comp]

/-- **Every power of the trivial path is trivial**: running around a path of no arrows changes
nothing. -/
@[simp]
theorem nil_loopPow (n : ℕ) :
    (Quiver.Path.nil : Quiver.Path a a).loopPow n = Quiver.Path.nil := by
  induction n <;> simp [*]

/-- **The `n`-th power of a closed path has length `n * p.length`**: each of the `n` turns
contributes the arrows of `p` once. -/
@[simp]
theorem length_loopPow (p : Quiver.Path a a) (n : ℕ) :
    (p.loopPow n).length = n * p.length := by
  induction n <;> simp [*, Nat.add_mul]

/-- Each turn around a closed path contributes its weight once. -/
@[simp]
theorem addWeight_loopPow {M : Type*} [AddMonoid M]
    (p : Quiver.Path a a) (w : ∀ {i j : V}, (i ⟶ j) → M) (n : ℕ) :
    (p.loopPow n).addWeight w = n • p.addWeight w := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, succ_nsmul]

/-- **The powers of a closed path add exponents.** With `Quiver.Path.loopPow_zero` this says that
`n ↦ p.loopPow n` is a monoid homomorphism from `(ℕ, +)` into the closed paths at `a` under
concatenation. -/
theorem loopPow_add (p : Quiver.Path a a) (m n : ℕ) :
    p.loopPow (m + n) = (p.loopPow m).comp (p.loopPow n) := by
  induction n <;> simp [← Nat.add_assoc, *]

/-- Repeating a block of `m` turns `n` times gives `m * n` turns. -/
theorem loopPow_mul (p : Path a a) (m n : ℕ) :
    p.loopPow (m * n) = (p.loopPow m).loopPow n := by
  induction n with
  | zero => rw [Nat.mul_zero, loopPow_zero, loopPow_zero]
  | succ n ih => rw [Nat.mul_succ, loopPow_add, ih, loopPow_succ]

/-- Moving the initial segment of a loop past a power changes the base point. -/
theorem loopPow_comp_rotate (p : Path a b) (q : Path b a) (n : ℕ) :
    ((p.comp q).loopPow n).comp p = p.comp ((q.comp p).loopPow n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [loopPow_succ, loopPow_succ, comp_assoc, comp_assoc, ← comp_assoc _ p, ih,
      comp_assoc]

/-- A power after a change of base point occurs within one extra turn. -/
theorem loopPow_rotate_succ (p : Path a b) (q : Path b a) (n : ℕ) :
    (p.comp q).loopPow (n + 1) = p.comp (((q.comp p).loopPow n).comp q) := by
  rw [loopPow_succ, ← comp_assoc, loopPow_comp_rotate, comp_assoc]

/-- The extra turn in the recursion can also be taken first. -/
theorem loopPow_succ_left (p : Path a a) (n : ℕ) :
    p.loopPow (n + 1) = p.comp (p.loopPow n) := by
  rw [Nat.add_comm, loopPow_add, loopPow_one]

/-- Reverse each copy of a closed path. -/
@[simp]
theorem reverse_loopPow [HasReverse V] (p : Path a a) (n : ℕ) :
    (p.loopPow n).reverse = p.reverse.loopPow n := by
  induction n with
  | zero => simp [Path.reverse]
  | succ n ih => rw [loopPow_succ, reverse_comp, ih, loopPow_succ_left]

/-- **The powers of a closed path of positive length are pairwise distinct**, because their
lengths are the distinct multiples of `p.length`. -/
theorem loopPow_injective {p : Quiver.Path a a} (hp : 0 < p.length) :
    Function.Injective p.loopPow := fun _ _ hmn =>
  Nat.eq_of_mul_eq_mul_right hp (by simpa using congrArg Quiver.Path.length hmn)

/-- **A nontrivial closed path forces infinitely many closed paths**, namely its powers. -/
theorem infinite_of_ne_nil {p : Quiver.Path a a} (hp : p ≠ Quiver.Path.nil) :
    Infinite (Quiver.Path a a) :=
  Infinite.of_injective _ <| Quiver.Path.loopPow_injective <|
    Nat.pos_of_ne_zero fun h => hp (p.eq_nil_of_length_zero h)

/-- **Finitely many closed paths at a vertex leave only the trivial one**, the contrapositive of
`Quiver.Path.infinite_of_ne_nil`. -/
theorem eq_nil_of_finite [Finite (Quiver.Path a a)] (p : Quiver.Path a a) :
    p = Quiver.Path.nil := by
  by_contra hp
  exact (Quiver.Path.infinite_of_ne_nil hp).false

/-- A primitive loop admits no expression as a power of exponent at least two. -/
def IsPrimitiveLoop (x : Path a a) : Prop :=
  ∀ (r : Path a a) (n : ℕ), x ≠ r.loopPow (n + 2)

theorem isPrimitiveLoop_iff {x : Path a a} :
    IsPrimitiveLoop x ↔ ∀ (r : Path a a) (n : ℕ), x ≠ r.loopPow (n + 2) := Iff.rfl

theorem IsPrimitiveLoop.length_ne_zero {x : Path a a} (hx : IsPrimitiveLoop x) :
    x.length ≠ 0 := by
  intro he
  obtain rfl := x.eq_nil_of_length_zero he
  exact hx .nil 0 (nil_loopPow _).symm

/-- The empty path is a power of itself, so it is not primitive. -/
@[simp]
theorem not_isPrimitiveLoop_nil : ¬ IsPrimitiveLoop (Path.nil : Path a a) :=
  fun h => h.length_ne_zero rfl

/-- Every nonempty closed path is a positive power of a primitive loop at its base point. -/
theorem exists_isPrimitiveLoop_eq_loopPow {p : Path a a} (hp : p.length ≠ 0) :
    ∃ (q : Path a a) (n : ℕ), q.IsPrimitiveLoop ∧ p = q.loopPow (n + 1) := by
  induction hl : p.length using Nat.strong_induction_on generalizing p with
  | ind l ih =>
    by_cases h : p.IsPrimitiveLoop
    · exact ⟨p, 0, h, (loopPow_one p).symm⟩
    rw [isPrimitiveLoop_iff] at h
    push Not at h
    obtain ⟨q, n, rfl⟩ := h
    have hq : q.length ≠ 0 := by
      intro he
      apply hp
      rw [length_loopPow, he, Nat.mul_zero]
    have hlt : q.length < l := by
      rw [length_loopPow, Nat.add_mul, Nat.two_mul] at hl
      omega
    obtain ⟨r, m, hr, rfl⟩ := ih _ hlt hq rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero (n + 1)))
    exact ⟨r, k, hr, by rw [← loopPow_mul, hk]⟩

/-- Reversing a primitive loop gives a primitive loop. -/
theorem IsPrimitiveLoop.reverse [HasInvolutiveReverse V] {x : Path a a}
    (hx : IsPrimitiveLoop x) : IsPrimitiveLoop x.reverse := by
  intro r n he
  apply hx r.reverse n
  simpa only [reverse_reverse, reverse_loopPow] using congrArg Path.reverse he

/-- Reversal preserves and reflects primitivity. -/
@[simp]
theorem isPrimitiveLoop_reverse_iff [HasInvolutiveReverse V] {x : Path a a} :
    IsPrimitiveLoop x.reverse ↔ IsPrimitiveLoop x :=
  ⟨fun h => by simpa only [reverse_reverse] using h.reverse, IsPrimitiveLoop.reverse⟩

end Quiver.Path

namespace Prefunctor

/-- Mapping a closed path along a prefunctor commutes with taking loop powers. -/
@[simp]
theorem mapPath_loopPow {V W : Type*} [Quiver V] [Quiver W]
    (F : V ⥤q W) {a : V} (p : Quiver.Path a a) (n : ℕ) :
    F.mapPath (p.loopPow n) = (F.mapPath p).loopPow n := by
  induction n with
  | zero => simp only [Quiver.Path.loopPow_zero, mapPath_nil]
  | succ n ih => simp only [Quiver.Path.loopPow_succ, mapPath_comp, ih]

end Prefunctor

namespace TauCeti

universe u v

/-- Iterating a family of arrows `u r ⟶ u (r + 1)` around `Fin m` yields a closed path of length
`m` at `u 0`. -/
theorem exists_path_length_eq_of_step {Q : Type u} [_root_.Quiver.{v} Q] {m : ℕ} [NeZero m]
    (u : Fin m → Q) (step : ∀ r : Fin m, u r ⟶ u (r + 1)) :
    ∃ p : _root_.Quiver.Path (u 0) (u 0), p.length = m := by
  let f (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  have hf0 : f 0 = 0 := Fin.ext (by simp [f])
  have hfm : f m = 0 := Fin.ext (by simp [f])
  have hfsucc (n : ℕ) : f (n + 1) = f n + 1 := Fin.ext (by simp [f, Fin.val_add])
  have walk : ∀ n : ℕ, ∃ p : _root_.Quiver.Path (u 0) (u (f n)), p.length = n := by
    intro n
    induction n with
    | zero =>
      rw [hf0]
      exact ⟨_root_.Quiver.Path.nil, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      have key_step : ∀ r : Fin m, r = f n + 1 → (u (f n) ⟶ u r) := by
        rintro _ rfl
        exact step (f n)
      exact ⟨p.cons (key_step (f (n + 1)) (hfsucc n)),
        by rw [_root_.Quiver.Path.length_cons, hp]⟩
  obtain ⟨p, hp⟩ := walk m
  have key_end : ∀ r : Fin m, r = 0 → ∀ p : _root_.Quiver.Path (u 0) (u r), p.length = m →
      ∃ q : _root_.Quiver.Path (u 0) (u 0), q.length = m := by
    rintro _ rfl p hp
    exact ⟨p, hp⟩
  exact key_end (f m) hfm p hp

end TauCeti
