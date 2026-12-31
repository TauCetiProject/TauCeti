/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeMonoid.Basic
public import TauCeti.Algebra.GroupWithZero.Weight

/-!
# The pointed monoid of the coordinate axes

For a type `ι` let `Π_ι = {0, 1} ∪ {xᵢⁿ : i ∈ ι, n ≥ 1}` be the commutative monoid with zero in
which `xᵢ xⱼ = 0` for `i ≠ j`. Its pointed monoid algebra is
`k[xᵢ : i ∈ ι] / (xᵢ xⱼ : i ≠ j)`. For nonempty `ι` this is the coordinate ring of the union of the
coordinate axes in affine space, and for empty `ι` it is `k`, the coordinate ring of a point.

A homomorphism of monoids with zero from `Π_ι` to `M₀` is a family of elements of `M₀` whose
products in pairs are zero. The nonzero elements of `Π_ι` are graded by words in the letters `ι`:
the word of `xᵢⁿ` is the letter `i` repeated `n` times. Words multiply in nonzero products, and the
only nonzero element with the empty word is `1`.

## Main definitions

* `TauCeti.CoordinateAxesMonoid ι`: the monoid with zero `Π_ι`.
* `TauCeti.CoordinateAxesMonoid.X i`: the coordinate `xᵢ`.
* `TauCeti.CoordinateAxesMonoid.lift`: the homomorphism given by a family with `f i * f j = 0` for
  `i ≠ j`.
* `TauCeti.CoordinateAxesMonoid.word`: the grading by words, a weight with values in the free
  additive monoid on `ι`.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.2.
-/

public section

namespace TauCeti

/-- The pointed monoid `Π_ι = {0, 1} ∪ {xᵢⁿ : i ∈ ι, n ≥ 1}` of the coordinate axes, with
`xᵢ xⱼ = 0` for `i ≠ j`. The constructors are the normal forms of its elements; use `0`, `1` and the
powers of `CoordinateAxesMonoid.X i` instead. -/
inductive CoordinateAxesMonoid (ι : Type*) : Type _
  /-- The zero element. -/
  | zero
  /-- The unit. -/
  | one
  /-- The element `xᵢ ^ (n + 1)`. -/
  | powSucc (i : ι) (n : ℕ)
  deriving DecidableEq

namespace CoordinateAxesMonoid

variable {ι : Type*}

instance : Zero (CoordinateAxesMonoid ι) := ⟨zero⟩

instance : One (CoordinateAxesMonoid ι) := ⟨one⟩

-- The next two lemmas are not simp lemmas: they would rewrite the left-hand sides of the generated
-- simp lemmas on `sizeOf` of the constructors.
/-- The constructor `zero` is the zero element. -/
theorem zero_eq : (zero : CoordinateAxesMonoid ι) = 0 := (rfl)

/-- The constructor `one` is the unit. -/
theorem one_eq : (one : CoordinateAxesMonoid ι) = 1 := (rfl)

private theorem powSucc_ne_zero (i : ι) (n : ℕ) : powSucc i n ≠ 0 := nofun

instance : Nontrivial (CoordinateAxesMonoid ι) :=
  ⟨0, 1, nofun⟩

/-- The coordinate `xᵢ` of the `i`-th axis. -/
def X (i : ι) : CoordinateAxesMonoid ι :=
  powSucc i 0

/-- A coordinate is not zero. -/
@[simp]
theorem X_ne_zero (i : ι) : X i ≠ 0 :=
  powSucc_ne_zero i 0

/-- A coordinate is not `1`. -/
@[simp]
theorem X_ne_one (i : ι) : X i ≠ 1 :=
  nofun

/-- Different axes have different coordinates. -/
theorem X_injective : Function.Injective (X : ι → CoordinateAxesMonoid ι) :=
  fun _ _ h ↦ (powSucc.inj h).1

/-- Two coordinates are equal exactly when they belong to the same axis. -/
@[simp]
theorem X_inj {i j : ι} : X i = X j ↔ i = j :=
  X_injective.eq_iff

variable [DecidableEq ι]

/-- The multiplication on normal forms; use the notation `*` instead. -/
protected def mul : CoordinateAxesMonoid ι → CoordinateAxesMonoid ι → CoordinateAxesMonoid ι
  | zero, _ => zero
  | one, b => b
  | powSucc _ _, zero => zero
  | powSucc i m, one => powSucc i m
  | powSucc i m, powSucc j n => if i = j then powSucc i (m + n + 1) else zero

instance : Mul (CoordinateAxesMonoid ι) := ⟨CoordinateAxesMonoid.mul⟩

private theorem powSucc_mul_powSucc (i j : ι) (m n : ℕ) :
    powSucc i m * powSucc j n = if i = j then powSucc i (m + n + 1) else 0 := rfl

instance : MulZeroOneClass (CoordinateAxesMonoid ι) where
  zero_mul _ := by rfl
  mul_zero a := by cases a <;> rfl
  one_mul _ := by rfl
  mul_one a := by cases a <;> rfl

instance : CommMonoidWithZero (CoordinateAxesMonoid ι) where
  zero_mul := zero_mul
  mul_zero := mul_zero
  one_mul := one_mul
  mul_one := mul_one
  mul_comm a b := by
    rcases a with _ | _ | ⟨i, m⟩ <;> rcases b with _ | _ | ⟨j, n⟩ <;>
      simp only [zero_eq, one_eq, zero_mul, mul_zero, one_mul, mul_one, powSucc_mul_powSucc]
    case powSucc.powSucc => grind
  mul_assoc a b c := by
    rcases a with _ | _ | ⟨i, l⟩ <;> rcases b with _ | _ | ⟨j, m⟩ <;>
      rcases c with _ | _ | ⟨k, n⟩ <;>
      simp only [zero_eq, one_eq, zero_mul, mul_zero, one_mul, mul_one, powSucc_mul_powSucc]
    case powSucc.powSucc.powSucc =>
      split_ifs <;> grind [powSucc_mul_powSucc, zero_mul, mul_zero]

/-- The constructor `powSucc i n` is a positive power of a coordinate. -/
@[simp]
theorem powSucc_eq (i : ι) (n : ℕ) : powSucc i n = X i ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, X]
  | succ n ih =>
    rw [pow_succ, ← ih, X, powSucc_mul_powSucc, ite_eq_left rfl, add_zero]

/-- Every element of `Π_ι` is `0`, `1` or a positive power of a coordinate. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ind {motive : CoordinateAxesMonoid ι → Prop} (zero : motive 0) (one : motive 1)
    (X_pow_succ : ∀ i n, motive (X i ^ (n + 1))) (a : CoordinateAxesMonoid ι) : motive a := by
  rcases a with _ | _ | ⟨i, n⟩
  · exact zero
  · exact one
  · rw [powSucc_eq]
    exact X_pow_succ i n

/-- Positive powers of coordinates are equal only if the coordinates and the exponents are. -/
@[simp]
theorem X_pow_succ_eq_X_pow_succ_iff {i j : ι} {m n : ℕ} :
    X i ^ (m + 1) = X j ^ (n + 1) ↔ i = j ∧ m = n := by
  rw [← powSucc_eq, ← powSucc_eq, powSucc.injEq]

/-- A positive power of a coordinate is not `1`. -/
@[simp]
theorem X_pow_succ_ne_one (i : ι) (n : ℕ) : X i ^ (n + 1) ≠ 1 := by
  rw [← powSucc_eq]
  exact nofun

/-- The product of two different coordinates is zero. -/
@[simp]
theorem X_mul_X_of_ne {i j : ι} (h : i ≠ j) : X i * X j = 0 := by
  rw [X, X, powSucc_mul_powSucc, ite_eq_right h]

/-- A power of a coordinate is not zero. -/
@[simp]
theorem X_pow_ne_zero (i : ι) (n : ℕ) : X i ^ n ≠ 0 := by
  cases n with
  | zero => rw [pow_zero]; exact one_ne_zero
  | succ n => rw [← powSucc_eq]; exact powSucc_ne_zero i n

/-- The product of two positive powers of coordinates. -/
theorem X_pow_succ_mul_X_pow_succ (i j : ι) (m n : ℕ) :
    X i ^ (m + 1) * X j ^ (n + 1) = if i = j then X i ^ (m + n + 2) else 0 := by
  rw [← powSucc_eq, ← powSucc_eq, powSucc_mul_powSucc, powSucc_eq]

/-- An element other than `0` and `1` is a positive power of a coordinate. -/
theorem exists_eq_X_pow_succ {a : CoordinateAxesMonoid ι} (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    ∃ i n, a = X i ^ (n + 1) := by
  cases a with
  | zero => exact absurd rfl h₀
  | one => exact absurd rfl h₁
  | X_pow_succ i n => exact ⟨i, n, rfl⟩

section Lift

variable {M₀ : Type*} [MonoidWithZero M₀]

/-- Homomorphisms out of `Π_ι` are determined by their values at the coordinates. -/
@[ext]
theorem hom_ext {f g : CoordinateAxesMonoid ι →*₀ M₀} (h : ∀ i, f (X i) = g (X i)) : f = g := by
  ext a
  cases a with
  | zero => simp
  | one => simp
  | X_pow_succ i n => simp [h]

/-- The underlying function of `lift`. -/
private def liftFun (f : ι → M₀) : CoordinateAxesMonoid ι → M₀
  | zero => 0
  | one => 1
  | powSucc i n => f i ^ (n + 1)

/-- The homomorphism of monoids with zero `Π_ι → M₀` which sends `xᵢ` to `f i`, for a family `f`
with `f i * f j = 0` for `i ≠ j`. -/
def lift (f : ι → M₀) (h : ∀ i j, i ≠ j → f i * f j = 0) : CoordinateAxesMonoid ι →*₀ M₀ where
  toFun := liftFun f
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    have h₀ : liftFun f 0 = 0 := rfl
    have h₁ : liftFun f 1 = 1 := rfl
    rcases a with _ | _ | ⟨i, m⟩ <;> rcases b with _ | _ | ⟨j, n⟩ <;>
      simp only [zero_eq, one_eq, h₀, h₁, zero_mul, mul_zero, one_mul, mul_one, powSucc_mul_powSucc]
    case powSucc.powSucc =>
      split_ifs with hij
      · subst hij
        simp only [liftFun, ← pow_add]
        congr 1
        omega
      · rw [h₀, liftFun, liftFun, pow_succ, pow_succ', mul_assoc, ← mul_assoc (f i), h i j hij,
          zero_mul, mul_zero]

@[simp]
theorem lift_X (f : ι → M₀) (h : ∀ i j, i ≠ j → f i * f j = 0) (i : ι) :
    lift f h (X i) = f i :=
  -- `X i` is by definition the normal form of `xᵢ ^ 1`.
  pow_one (f i)

end Lift

section Word

/-- The word of a normal form: the letter `i` repeated `n` times for `xᵢⁿ`. -/
private def wordFun : CoordinateAxesMonoid ι → FreeAddMonoid ι
  | zero => 0
  | one => 0
  | powSucc i n => (n + 1) • FreeAddMonoid.of i

/-- **The grading of `Π_ι` by words.** The word of `xᵢⁿ` is the letter `i` repeated `n` times. -/
def word : PointedMonoidWeight (CoordinateAxesMonoid ι) (FreeAddMonoid ι) where
  toFun := wordFun
  map_zero' := rfl
  map_one' := rfl
  map_mul' {a b} hab := by
    have h₁ : wordFun (1 : CoordinateAxesMonoid ι) = 0 := rfl
    rcases a with _ | _ | ⟨i, m⟩ <;> rcases b with _ | _ | ⟨j, n⟩ <;>
      simp only [zero_eq, one_eq, h₁, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
        ne_eq, not_true_eq_false, powSucc_mul_powSucc] at hab ⊢
    case powSucc.powSucc =>
      split_ifs with hij
      · subst hij
        simp only [wordFun, ← add_nsmul]
        congr 1
        omega
      · exact absurd (ite_eq_right hij) hab

/-- The word of a power of a coordinate. -/
@[simp]
theorem word_X_pow (i : ι) (n : ℕ) : word (X i ^ n) = n • FreeAddMonoid.of i := by
  cases n with
  | zero => simp
  | succ n =>
    -- This is the definition of `word` on normal forms.
    rw [← powSucc_eq]
    rfl

/-- The word of a coordinate. -/
@[simp]
theorem word_X (i : ι) : word (X i) = FreeAddMonoid.of i := by
  rw [← one_nsmul (FreeAddMonoid.of i), ← word_X_pow, pow_one]

/-- The value of a homomorphism at an element depends only on its values at the coordinates which
occur in the word of the element. -/
theorem map_congr_of_mem_word {M₀ : Type*} [MonoidWithZero M₀] {f g : CoordinateAxesMonoid ι →*₀ M₀}
    {a : CoordinateAxesMonoid ι} (h : ∀ i ∈ (word a).toList, f (X i) = g (X i)) : f a = g a := by
  cases a with
  | zero => simp
  | one => simp
  | X_pow_succ i n => simp [h i (by simp)]

/-- A homomorphism which sends a coordinate to zero also sends the elements to zero whose word
contains this coordinate. -/
theorem map_eq_zero_of_mem_word {M₀ : Type*} [MonoidWithZero M₀] {f : CoordinateAxesMonoid ι →*₀ M₀}
    {a : CoordinateAxesMonoid ι} {i : ι} (hi : i ∈ (word a).toList) (h : f (X i) = 0) :
    f a = 0 := by
  cases a with
  | zero => simp
  | one => simp at hi
  | X_pow_succ j n =>
    obtain rfl : i = j := by simpa [List.mem_replicate] using hi
    simp [h]

/-- The only nonzero element with the empty word is `1`. -/
theorem word_eq_zero_iff {a : CoordinateAxesMonoid ι} (ha : a ≠ 0) : word a = 0 ↔ a = 1 := by
  cases a with
  | zero => exact absurd rfl ha
  | one => simp
  | X_pow_succ i n =>
    have h : word (X i ^ (n + 1)) ≠ 0 := fun h ↦ by
      simpa using congrArg FreeAddMonoid.toList h
    refine iff_of_false h fun h' ↦ h ?_
    rw [h', PointedMonoidWeight.map_one]

/-- A product is nonzero exactly when its factors are nonzero and the letters in the word of the one
are equal to those in the word of the other. -/
theorem mul_ne_zero_iff_forall_mem_word {a b : CoordinateAxesMonoid ι} :
    a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ ∀ i ∈ (word a).toList, ∀ j ∈ (word b).toList, i = j := by
  cases a <;> cases b <;> simp [X_pow_succ_mul_X_pow_succ, List.mem_replicate]

/-- An element whose product with the coordinate `xᵢ` is nonzero is a power of `xᵢ`. -/
theorem exists_eq_X_pow_of_X_mul_ne_zero {i : ι} {y : CoordinateAxesMonoid ι} (h : X i * y ≠ 0) :
    ∃ n, y = X i ^ n := by
  by_cases hy : y = 1
  · exact ⟨0, by rw [hy, pow_zero]⟩
  obtain ⟨k, n, rfl⟩ := exists_eq_X_pow_succ (right_ne_zero_of_mul h) hy
  obtain rfl : i = k := (mul_ne_zero_iff_forall_mem_word.1 h).2.2 i (by simp) k (by simp)
  exact ⟨n + 1, rfl⟩

/-- If the products of consecutive factors of `a * (b * c)` are nonzero and the middle factor is not
`1`, then the product is nonzero. -/
theorem mul_mul_ne_zero {a b c : CoordinateAxesMonoid ι} (hab : a * b ≠ 0) (hb : b ≠ 1)
    (hbc : b * c ≠ 0) : a * (b * c) ≠ 0 := by
  obtain ⟨i, n, rfl⟩ := exists_eq_X_pow_succ (right_ne_zero_of_mul hab) hb
  have hi : i ∈ (word (X i ^ (n + 1))).toList := by simp
  have hab' := (mul_ne_zero_iff_forall_mem_word.1 hab).2.2
  have hbc' := (mul_ne_zero_iff_forall_mem_word.1 hbc).2.2
  refine mul_ne_zero_iff_forall_mem_word.2 ⟨left_ne_zero_of_mul hab, hbc, fun j hj k hk ↦ ?_⟩
  rw [word.map_mul hbc, FreeAddMonoid.toList_add, List.mem_append] at hk
  exact hk.elim (hab' j hj k) fun hk ↦ (hab' j hj i hi).trans (hbc' i hi k hk)

end Word

end CoordinateAxesMonoid

end TauCeti
