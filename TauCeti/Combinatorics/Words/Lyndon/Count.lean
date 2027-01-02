/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Words.Lyndon.Extension
import TauCeti.Combinatorics.Words.Necklace
import TauCeti.Data.List.Commutation
import TauCeti.Data.List.Rotate.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The number of Lyndon words

For `n ≥ 1`, the words of length `n` over a finite linearly ordered alphabet are exactly the
rotations `(ℓ ^ (n / |ℓ|)).rotate i`, over the Lyndon words `ℓ` whose length divides `n` and the
positions `0 ≤ i < |ℓ|`, each word arising once. Counting both sides gives

`∑_{d ∣ n} d · L(d) = |α| ^ n`,

where `L(d)` is the number of Lyndon words of length `d`. The same count restricts to the words
with any property that is invariant under rotation and under taking nonzero powers, such as a
cyclic chain condition.

## Main results

* `List.lyndonRotationEquiv`: the bijection between pairs of a Lyndon word whose length divides
  `n` and a position in it, and the words of length `n`.
* `List.sum_divisors_mul_card_isLyndon_and`: for such a property `P`, `∑_{d ∣ n} d · L_P(d)` is
  the number of words of length `n` with `P`, where `L_P(d)` counts the Lyndon words of length `d`
  with `P`.
* `List.sum_divisors_mul_card_isLyndon`: `∑_{d ∣ n} d · L(d) = |α| ^ n` for `n ≥ 1`.
* `List.natCast_mul_card_isLyndon_eq_sum_moebius`: `n · L(n) = ∑_{d ∣ n} μ(d) |α| ^ (n / d)`.
* `Int.sum_divisors_moebius_mul_natCast_pow_nonneg`: `0 ≤ ∑_{d ∣ n} μ(d) a ^ (n / d)` for
  natural `a`.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Exercise 6.1.34(c), (e).
-/

public section

open scoped ArithmeticFunction.Moebius

namespace List

variable {α : Type*} [LinearOrder α]

/-- The Lyndon words of length `d`. -/
abbrev LyndonOfLength (α : Type*) [LinearOrder α] (d : ℕ) : Type _ :=
  {l : List α // l.length = d ∧ l.IsLyndon}

/-- The power `(ℓ ^ (n / d)).rotate i` of a Lyndon word `ℓ` of length `d ∣ n`, rotated by `i`,
as a word of length `n`. -/
def lyndonRotation (n : ℕ) (p : Σ d : n.divisors, LyndonOfLength α d × Fin d) :
    {w : List α // w.length = n} :=
  ⟨((replicate (n / p.fst) p.snd.fst.val).flatten).rotate p.snd.snd, by
    obtain ⟨⟨d, hd⟩, ⟨l, hl, -⟩, i⟩ := p
    simp [hl, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]⟩

/-- The word `lyndonRotation n (d, ℓ, i)` is the power `ℓ ^ (n / d)` rotated by `i`. -/
@[simp]
theorem coe_lyndonRotation (n : ℕ) (p : Σ d : n.divisors, LyndonOfLength α d × Fin d) :
    (lyndonRotation n p : List α) =
      ((replicate (n / p.fst) p.snd.fst.val).flatten).rotate p.snd.snd :=
  (rfl)

/-- Distinct pairs of a Lyndon word and a position give distinct rotated powers. -/
theorem lyndonRotation_injective (n : ℕ) :
    Function.Injective (lyndonRotation (α := α) n) := by
  rintro ⟨⟨d, hd⟩, ⟨l, hld, hl⟩, i⟩ ⟨⟨d', hd'⟩, ⟨l', hld', hl'⟩, i'⟩ h
  simp only [lyndonRotation, Subtype.mk.injEq, rotate_flatten_replicate] at h
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  -- the rotated roots are primitive with a common nonzero power, so they are equal
  have hrot : l.rotate i = l'.rotate i' :=
    eq_of_flatten_replicate_eq (fun u m hm h ↦ hl.not_exists_rotate_eq_flatten_replicate i
      ⟨u, m, hm, h⟩) (fun u m hm h ↦ hl'.not_exists_rotate_eq_flatten_replicate i'
      ⟨u, m, hm, h⟩) hq h
  -- two Lyndon words in the same rotation class are equal
  have hll' : l = l' := hl.eq_of_isRotated hl' <|
    ((IsRotated.forall l i).symm.trans (hrot ▸ IsRotated.forall l' i'))
  subst hll'
  obtain rfl : d = d' := hld.symm.trans hld'
  -- a primitive word has distinct rotations by positions below its length
  have hii : (i : ℕ) ≡ i' [MOD l.length] :=
    (rotate_eq_rotate_iff_modEq hl.not_exists_eq_flatten_replicate).mp hrot
  have hi : (i : ℕ) = i' := by
    rw [hld] at hii
    exact Nat.ModEq.eq_of_lt_of_lt hii i.isLt i'.isLt
  rw [Fin.ext hi]

/-- For `n ≠ 0`, every word of length `n` is a rotation of a power of a Lyndon word. -/
theorem lyndonRotation_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (lyndonRotation (α := α) n) := by
  rintro ⟨w, rfl⟩
  have hw : w ≠ [] := by rintro rfl; exact hn rfl
  obtain ⟨l, i, hl, hdvd, hi, hwl⟩ := exists_isLyndon_rotate_flatten_replicate hw
  exact ⟨⟨⟨l.length, Nat.mem_divisors.mpr ⟨hdvd, hn⟩⟩, ⟨l, rfl, hl⟩, ⟨i, hi⟩⟩,
    Subtype.ext hwl.symm⟩

/-- **Words as rotations of powers of Lyndon words.** For `n ≠ 0`, the pairs of a Lyndon word `ℓ`
whose length `d` divides `n` and a position `i < d` correspond bijectively to the words of
length `n`, via `(ℓ, i) ↦ (ℓ ^ (n / d)).rotate i`. -/
noncomputable def lyndonRotationEquiv {n : ℕ} (hn : n ≠ 0) :
    (Σ d : n.divisors, LyndonOfLength α d × Fin d) ≃ {w : List α // w.length = n} :=
  Equiv.ofBijective _ ⟨lyndonRotation_injective n, lyndonRotation_surjective hn⟩

/-- The bijection `lyndonRotationEquiv` acts as `lyndonRotation`. -/
@[simp]
theorem lyndonRotationEquiv_apply {n : ℕ} (hn : n ≠ 0)
    (p : Σ d : n.divisors, LyndonOfLength α d × Fin d) :
    lyndonRotationEquiv hn p = lyndonRotation n p :=
  (rfl)

/-- Words of length `d` given as functions `Fin d → α` that are Lyndon words correspond to
Lyndon words of length `d`. -/
def lyndonOfLengthEquivFun (d : ℕ) :
    {w : Fin d → α // (ofFn w).IsLyndon} ≃ LyndonOfLength α d where
  toFun w := ⟨ofFn w.val, length_ofFn, w.property⟩
  invFun l := ⟨fun i ↦ l.val[i.val]'(i.isLt.trans_eq l.property.1.symm), by
    convert l.property.2
    exact ext_getElem (by simp [l.property.1]) (by simp)⟩
  left_inv w := by
    ext i
    simp
  right_inv l := Subtype.ext <| ext_getElem (by simp [l.property.1]) (by simp)

/-- The Lyndon word corresponding to `w : Fin d → α` is `List.ofFn w`. -/
@[simp]
theorem coe_lyndonOfLengthEquivFun_apply {d : ℕ} (w : {w : Fin d → α // (ofFn w).IsLyndon}) :
    (lyndonOfLengthEquivFun d w : List α) = ofFn w.val :=
  (rfl)

/-- The function `Fin d → α` corresponding to a Lyndon word of length `d` reads off its
letters. -/
@[simp]
theorem lyndonOfLengthEquivFun_symm_apply_apply {d : ℕ} (l : LyndonOfLength α d) (i : Fin d) :
    ((lyndonOfLengthEquivFun d).symm l).val i =
      l.val[i.val]'(i.isLt.trans_eq l.property.1.symm) :=
  (rfl)

/-- Over an infinite alphabet there are infinitely many Lyndon words of each positive length.
In length one every letter is a Lyndon word. In length `m + 1`, fix a letter `a`: either
infinitely many letters `b > a` give the distinct Lyndon words `aᵐb`, or infinitely many letters
`b < a` give the Lyndon words `bᵐa`, which are distinct when `m ≥ 1`. -/
theorem infinite_lyndonOfLength [Infinite α] {d : ℕ} (hd : 0 < d) :
    Infinite (LyndonOfLength α d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by lia⟩
  have hA {a b : α} (hab : a < b) (m : ℕ) : (replicate m a ++ [b]).IsLyndon := by
    simpa using (isLyndon_singleton a).flatten_replicate_append_take_append_singleton m
      (i := 0) (by simp) (by simpa using hab)
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have hU : (Set.Iic a ∪ Set.Ioi a).Infinite := by
    rw [Set.Iic_union_Ioi]
    exact Set.infinite_univ
  rcases Set.infinite_union.mp hU with hI | hI
  · have hI' : (Set.Iio a).Infinite := fun h ↦ hI (Set.insert_Iio (a := a) ▸ h.insert a)
    have := hI'.to_subtype
    rcases m with _ | m
    · exact Infinite.of_injective
        (fun b : α ↦ (⟨[b], rfl, isLyndon_singleton b⟩ : LyndonOfLength α (0 + 1)))
        fun b b' h ↦ by simpa using congrArg Subtype.val h
    · exact Infinite.of_injective
        (fun b : Set.Iio a ↦
          (⟨replicate (m + 1) b.val ++ [a], by simp, hA b.property _⟩ :
            LyndonOfLength α (m + 1 + 1)))
        fun b b' h ↦ Subtype.ext <| by
          simpa [replicate_succ] using congrArg head? (congrArg Subtype.val h)
  · have := hI.to_subtype
    exact Infinite.of_injective
      (fun b : Set.Ioi a ↦
        (⟨replicate m a ++ [b.val], by simp, hA b.property m⟩ : LyndonOfLength α (m + 1)))
      fun b b' h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- **Lyndon words with a cyclic property.** Let `P` be a property of words that is invariant
under rotation and under taking nonzero powers, such as a cyclic chain condition. For `n ≥ 1`, over
a finite linearly ordered alphabet `α`, the numbers `L_P(d)` of Lyndon words of length `d` with
property `P` satisfy `∑_{d ∣ n} d · L_P(d) = A_P(n)`, where `A_P(n)` is the number of words of
length `n` with property `P`. Since Lyndon words represent the rotation classes of primitive
words, `L_P(d)` is the number of necklaces of length and period `d` with property `P`. -/
theorem sum_divisors_mul_card_isLyndon_and [Finite α] (P : List α → Prop)
    (hrot : ∀ l k, P (l.rotate k) ↔ P l)
    (hpow : ∀ l k, k ≠ 0 → (P (replicate k l).flatten ↔ P l)) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * Nat.card {w : Fin d → α // (ofFn w).IsLyndon ∧ P (ofFn w)} =
      Nat.card {w : Fin n → α // P (ofFn w)} := by
  -- pairs of a Lyndon word with `P` and a position, as functions and as lists
  let e₁ : (Σ d : n.divisors, {w : Fin d → α // (ofFn w).IsLyndon ∧ P (ofFn w)} × Fin d) ≃
      {p : Σ d : n.divisors, LyndonOfLength α d × Fin d // P p.2.1.val} :=
    (Equiv.sigmaCongrRight fun d : n.divisors ↦
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun w : Fin d → α ↦ (ofFn w).IsLyndon)
        (fun w ↦ P (ofFn w))).symm.trans
        ((lyndonOfLengthEquivFun (α := α) d).subtypeEquiv (q := fun l ↦ P l.val)
          fun _ ↦ Iff.rfl)).prodCongr (Equiv.refl (Fin d))).trans
    { toFun p := ⟨⟨p.1, p.2.1.val, p.2.2⟩, p.2.1.property⟩
      invFun p := ⟨p.val.1, ⟨p.val.2.1, p.property⟩, p.val.2.2⟩ }
  -- the rotated power `(ℓ ^ (n / d)).rotate i` has `P` exactly when `ℓ` has
  let e₂ : {p : Σ d : n.divisors, LyndonOfLength α d × Fin d // P p.2.1.val} ≃
      {w : {w : List α // w.length = n} // P w.val} :=
    (lyndonRotationEquiv hn.ne').subtypeEquiv fun p ↦ by
      obtain ⟨⟨d, hd⟩, ⟨l, hl, -⟩, i⟩ := p
      rw [lyndonRotationEquiv_apply, coe_lyndonRotation, hrot,
        hpow _ _ (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne']
  -- a word of length `n` with `P` is the word of its tuple of letters
  -- (`List.Vector α n` is by definition the subtype of the lists of length `n`)
  let e₃ : {w : {w : List α // w.length = n} // P w.val} ≃ {w : Fin n → α // P (ofFn w)} :=
    ((Equiv.vectorEquivFin α n).symm.subtypeEquiv
      (q := fun w : {w : List α // w.length = n} ↦ P w.val) fun w ↦
        iff_of_eq (congrArg P (List.Vector.toList_ofFn w).symm)).symm
  rw [← Finset.sum_coe_sort n.divisors, ← Nat.card_congr (e₁.trans (e₂.trans e₃)),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, mul_comm]

/-- **The number of Lyndon words.** For `n ≥ 1`, over a linearly ordered alphabet `α`,
the numbers `L(d)` of Lyndon words of length `d` satisfy `∑_{d ∣ n} d · L(d) = |α| ^ n`.
See `natCast_mul_card_isLyndon_eq_sum_moebius` for the formula for `L(n)`.
For an infinite alphabet both sides are `0`, as `Nat.card` is `0` on infinite types. -/
theorem sum_divisors_mul_card_isLyndon {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * Nat.card {w : Fin d → α // (ofFn w).IsLyndon} =
      Nat.card α ^ n := by
  rcases finite_or_infinite α with hα | hα
  swap
  · rw [Nat.card_eq_zero_of_infinite (α := α), zero_pow hn.ne']
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have := infinite_lyndonOfLength (α := α) (Nat.pos_of_mem_divisors hd)
    have := (lyndonOfLengthEquivFun (α := α) d).infinite_iff.mpr this
    rw [Nat.card_eq_zero_of_infinite, mul_zero]
  simpa [Nat.card_fun] using
    sum_divisors_mul_card_isLyndon_and (α := α) (fun _ ↦ True) (by simp) (by simp) hn

/-- **Möbius formula for the number of Lyndon words.** Over a linearly ordered alphabet `α`,
`n · L(n) = ∑_{d ∣ n} μ(d) |α| ^ (n / d)`, where `L(n)` is the number of Lyndon words of
length `n`. -/
theorem natCast_mul_card_isLyndon_eq_sum_moebius (n : ℕ) :
    (n : ℤ) * Nat.card {w : Fin n → α // (ofFn w).IsLyndon} =
      ∑ d ∈ n.divisors, μ d * (Nat.card α : ℤ) ^ (n / d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d ↦ (d : ℤ) * Nat.card {w : Fin d → α // (ofFn w).IsLyndon})
    (g := fun m ↦ (Nat.card α : ℤ) ^ m)).1
    (fun m hm ↦ by exact_mod_cast sum_divisors_mul_card_isLyndon (α := α) hm) n hn
  simp only [Int.cast_id] at this
  rw [← this, Nat.sum_divisorsAntidiagonal (fun a b ↦ μ a * (Nat.card α : ℤ) ^ b)]

/-- The roadmap form, over the alphabet `Fin k`: `∑_{d ∣ n} d · L(k, d) = kⁿ`. -/
example (k n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * Nat.card {w : Fin d → Fin k // IsLyndon (ofFn w)} = k ^ n := by
  simpa using sum_divisors_mul_card_isLyndon (α := Fin k) hn

end List

/-- The necklace sum `∑_{d ∣ n} μ(d) a ^ (n / d)` is nonnegative for every natural number `a`,
since it is `n` times the number of Lyndon words of length `n` over `a` letters. -/
theorem Int.sum_divisors_moebius_mul_natCast_pow_nonneg (a n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, μ d * (a : ℤ) ^ (n / d) := by
  have h := List.natCast_mul_card_isLyndon_eq_sum_moebius (α := Fin a) n
  rw [Nat.card_fin] at h
  rw [← h]
  positivity
