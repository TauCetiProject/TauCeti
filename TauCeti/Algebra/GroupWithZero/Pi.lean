/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Group.Action.Defs

/-!
# Products of `MulZeroClass`, `MulZeroOneClass`, and `MonoidWithZero` families

This file supplements `Mathlib.Algebra.GroupWithZero.Pi` with orthogonality, idempotence, and
non-zero-divisor lemmas in a dependent product `∀ k, α k`:

* `Pi.single_mul_single_of_ne`: the product of elements supported at distinct coordinates vanishes.
* `Pi.smul_single_one`: `b • Pi.single i 1 = Pi.single i b`, the analogue of
  `Finsupp.smul_single_one`.
* `Pi.single_mul_single_comp`: the point indicator of a function from its restrictions to a cover.
* `Pi.single_mul_single_prod`: the coordinate tensor `p ↦ x p.1 * y p.2` of two point indicators
  is a point indicator.
* `Pi.mem_nonZeroDivisors_iff`: an element of `∀ k, α k` is a non-zero-divisor if and only if
  every coordinate is a non-zero-divisor.
* `IsIdempotentElem.piSingle`, `IsIdempotentElem.piSingle_iff`, `IsIdempotentElem.piSingle_one`:
  `Pi.single i a` is idempotent if and only if `a` is idempotent, and in particular `Pi.single i 1`
  is idempotent in any product of `MulZeroOneClass`es.
-/

public section

namespace Pi

variable {ι : Type*} {α : ι → Type*}

/-- In a product of `MulZeroClass`es, multiplying two elements supported at distinct coordinates
`i ≠ j` yields zero. -/
@[simp]
theorem single_mul_single_of_ne [DecidableEq ι] [∀ k, MulZeroClass (α k)] {i j : ι} (h : i ≠ j)
    (a : α i) (b : α j) :
    (Pi.single i a : ∀ k, α k) * Pi.single j b = 0 := by
  rw [← Pi.single_mul_left, Pi.single_eq_of_ne h, mul_zero, Pi.single_zero]

/-- Scaling the single-coordinate unit `Pi.single i 1` by `b` gives `Pi.single i b`; this is the
`Pi` analogue of `Finsupp.smul_single_one`. -/
@[simp]
theorem smul_single_one [DecidableEq ι] {R : Type*} [MulZeroOneClass R] (i : ι) (b : R) :
    b • (Pi.single i 1 : ι → R) = Pi.single i b := by
  ext j
  rcases eq_or_ne j i with rfl | h <;> simp [*, smul_eq_mul]

/-- Point indicators of two restrictions multiply to the indicator of the original function
when the two index maps jointly cover the domain. -/
theorem single_mul_single_comp {R M j j₁ j₂ : Type*} [MulZeroOneClass M]
    [DecidableEq (j → R)] [DecidableEq (j₁ → R)] [DecidableEq (j₂ → R)] {l : j₁ → j} {r : j₂ → j}
    (hcover : ∀ k, (∃ a, l a = k) ∨ (∃ b, r b = k)) (x : j → R) :
    (fun y ↦ (Pi.single (x ∘ l) 1 : (j₁ → R) → M) (y ∘ l) *
      (Pi.single (x ∘ r) 1 : (j₂ → R) → M) (y ∘ r)) =
      (Pi.single x 1 : (j → R) → M) := by
  funext y
  have hy : y = x ↔ y ∘ l = x ∘ l ∧ y ∘ r = x ∘ r := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · intro ⟨hl, hr⟩
      funext k
      rcases hcover k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact congrFun hl k
      · exact congrFun hr k
  by_cases hl : y ∘ l = x ∘ l <;> by_cases hr : y ∘ r = x ∘ r <;>
    simp [Pi.single_apply, hy, hl, hr]

/-- The coordinate tensor `p ↦ x p.1 * y p.2` of two vectors supported at `i` and `j` is supported
at `(i, j)`. -/
theorem single_mul_single_prod {R m n : Type*} [MulZeroClass R] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    (fun p : m × n ↦ (Pi.single i a : m → R) p.1 * (Pi.single j b : n → R) p.2) =
      Pi.single (i, j) (a * b) := by
  ext ⟨i', j'⟩
  simp only [Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- An element of a dependent product of `MonoidWithZero`s is a non-zero-divisor if and only if
every coordinate is a non-zero-divisor. -/
theorem mem_nonZeroDivisors_iff [∀ k, MonoidWithZero (α k)] {f : ∀ k, α k} :
    f ∈ nonZeroDivisors (∀ k, α k) ↔ ∀ k, f k ∈ nonZeroDivisors (α k) := by
  classical
  refine ⟨fun hf k ↦ _root_.mem_nonZeroDivisors_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun hf ↦ _root_.mem_nonZeroDivisors_iff.mpr
      ⟨fun x hx ↦ funext fun k ↦
        (_root_.mem_nonZeroDivisors_iff.mp (hf k)).1 (x k) (congrFun hx k),
       fun x hx ↦ funext fun k ↦
        (_root_.mem_nonZeroDivisors_iff.mp (hf k)).2 (x k) (congrFun hx k)⟩⟩
  · have h0 : f * Pi.single k x = 0 := by rw [← Pi.single_mul_right, hx, Pi.single_zero]
    simpa using congrFun ((_root_.mem_nonZeroDivisors_iff.mp hf).1 _ h0) k
  · have h0 : Pi.single k x * f = 0 := by rw [← Pi.single_mul_left, hx, Pi.single_zero]
    simpa using congrFun ((_root_.mem_nonZeroDivisors_iff.mp hf).2 _ h0) k

end Pi

namespace IsIdempotentElem

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]

/-- In a product of `MulZeroClass`es, `Pi.single i a` is idempotent whenever `a` is idempotent. -/
theorem piSingle [∀ k, MulZeroClass (α k)] (i : ι) {a : α i} (ha : IsIdempotentElem a) :
    IsIdempotentElem (Pi.single i a : ∀ k, α k) :=
  ha.map (MulHom.single i)

/-- In a product of `MulZeroClass`es, `Pi.single i a` is idempotent if and only if `a` is
idempotent. -/
theorem piSingle_iff [∀ k, MulZeroClass (α k)] (i : ι) {a : α i} :
    IsIdempotentElem (Pi.single i a : ∀ k, α k) ↔ IsIdempotentElem a :=
  ⟨fun h ↦ by simpa [IsIdempotentElem] using congrFun h.eq i, fun h ↦ h.piSingle i⟩

/-- In a product of `MulZeroOneClass`es, the single-coordinate unit `Pi.single i 1` is
idempotent. -/
theorem piSingle_one [∀ k, MulZeroOneClass (α k)] (i : ι) :
    IsIdempotentElem (Pi.single i (1 : α i) : ∀ k, α k) :=
  IsIdempotentElem.one.piSingle i

end IsIdempotentElem
