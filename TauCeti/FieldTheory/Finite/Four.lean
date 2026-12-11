/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.LinearCombination

/-!
# The four elements of a field of order four

A root `ω` of `X² + X + 1` labels the four elements as `0, 1, ω, ω²`.
The explicit enumeration supports finite calculations over this alphabet without choosing
another model of the field. In a field of order four the roots are exactly the elements other
than `0` and `1`. Such a root is a cube root of unity, a field of order four has characteristic
two, and squaring exchanges the two roots. In any commutative ring without zero divisors, `ω` and
`ω²` are the only roots (`sq_add_self_add_one_eq_zero_iff_eq_or_eq_sq`).

Additively, a field of four elements is the Klein four-group: `zmodTwoProdAddEquiv` sends
`(a, b) : ZMod 2 × ZMod 2` to `a + bω`, so that the three nonzero elements `1, ω, ω²` correspond
to `(1, 0)`, `(0, 1)` and `(1, 1)`. The absolute trace to the prime field is `z ↦ z + z²`.

A ring with four elements is a field as soon as it has an element `x` such that `x` and `1 - x`
are units (`isField_of_natCard_eq_four`).
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- A field of order four has characteristic two. -/
theorem two_eq_zero_of_natCard_eq_four (hF : Nat.card F = 4) : (2 : F) = 0 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite F
  let := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hF : _ = 2 ^ 2)
  exact CharTwo.two_eq_zero

omit [Finite F] in
/-- In a field of order four, the roots of `X² + X + 1` are exactly the elements other than zero
and one. -/
@[simp]
theorem sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four (hF : Nat.card F = 4) {ω : F} :
    ω ^ 2 + ω + 1 = 0 ↔ ω ≠ 0 ∧ ω ≠ 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun hω ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · rintro rfl
    simp at hω
  · rintro rfl
    exact one_ne_zero (by linear_combination hω - two_eq_zero_of_natCard_eq_four hF)
  let := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hF
  have hpow : ω ^ 3 = 1 := by simpa [hcard] using FiniteField.pow_card_sub_one_eq_one ω h0
  have hmul : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination hpow
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

/-- In any commutative semiring, the square of a root of `X² + X + 1` is again a root. -/
theorem sq_sq_add_sq_add_one_eq_zero {R : Type*} [CommSemiring R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  -- `(ω ^ 2 + 1) * (ω ^ 2 + ω + 1) = ((ω ^ 2) ^ 2 + ω ^ 2 + 1) + ω * (ω ^ 2 + ω + 1)`
  have h : (ω ^ 2 + 1) * (ω ^ 2 + ω + 1) =
      ((ω ^ 2) ^ 2 + ω ^ 2 + 1) + ω * (ω ^ 2 + ω + 1) := by ring
  rw [hω] at h
  simpa using h.symm

/-- A root of `X² + X + 1` is a cube root of unity. -/
theorem pow_three_eq_one_of_sq_add_self_add_one_eq_zero {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- In a commutative ring without zero divisors, the roots of `X² + X + 1` are a root `ω` and its
square, since `X² + X + 1 = (X - ω)(X - ω²)`. -/
theorem sq_add_self_add_one_eq_zero_iff_eq_or_eq_sq {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {x : R} : x ^ 2 + x + 1 = 0 ↔ x = ω ∨ x = ω ^ 2 := by
  have h : x ^ 2 + x + 1 = (x - ω) * (x - ω ^ 2) := by linear_combination (x + 1 - ω) * hω
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

omit [Finite F] in
/-- Every field of order four contains a root of `X² + X + 1`. -/
theorem exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four (hF : Nat.card F = 4) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hF
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1} : Finset F)) (t := Finset.univ) (by simp [hcard])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  exact ⟨ω, (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mpr hω⟩

/-! ### The additive group of a field of order four -/

/-- The additive homomorphism `ℤ/2 → F` sending `1` to `x`. -/
private noncomputable def zmodTwoHom (hF : Nat.card F = 4) (x : F) : ZMod 2 →+ F :=
  ZMod.lift 2 ⟨zmultiplesHom F x, by simp [two_eq_zero_of_natCard_eq_four hF]⟩

omit [Finite F] in
private theorem zmodTwoHom_apply (hF : Nat.card F = 4) (x : F) (a : ZMod 2) :
    zmodTwoHom hF x a = (a.val : F) * x := by
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hcases a with rfl | rfl
  · rw [map_zero, ZMod.val_zero, Nat.cast_zero, zero_mul]
  · rw [zmodTwoHom, ← Int.cast_one, ZMod.lift_coe, Int.cast_one, ZMod.val_one, Nat.cast_one,
      one_mul]
    exact one_zsmul x

/-- **A field of order four is additively the Klein four-group**: given a root `ω` of
`X² + X + 1`, the pair `(a, b)` of residues modulo two corresponds to `a + bω`. -/
noncomputable def zmodTwoProdAddEquiv (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : ZMod 2 × ZMod 2 ≃+ F := by
  refine AddEquiv.ofBijective ((zmodTwoHom hF 1).coprod (zmodTwoHom hF ω)) ?_
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, by simp [hF]⟩
  have h0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  obtain ⟨a, b⟩ := x
  simp only [AddMonoidHom.coprod_apply, zmodTwoHom_apply] at hx
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
      mul_one, add_zero, zero_add, one_ne_zero] at hx
  · rfl
  · exact absurd hx h0
  · exact absurd (by linear_combination hω - ω * hx) (one_ne_zero (α := F))

/-- The additive identification sends `(a, b)` to `a + bω`, using the canonical
representatives of `a` and `b`. -/
theorem zmodTwoProdAddEquiv_apply (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2) :
    zmodTwoProdAddEquiv hF hω (a, b) = (a.val : F) + (b.val : F) * ω := by
  rw [zmodTwoProdAddEquiv, AddEquiv.ofBijective_apply, AddMonoidHom.coprod_apply,
    zmodTwoHom_apply, zmodTwoHom_apply, mul_one]

/-- The additive identification sends the first generator to `1`. -/
@[simp]
theorem zmodTwoProdAddEquiv_apply_one_zero (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : zmodTwoProdAddEquiv hF hω (1, 0) = 1 := by
  rw [zmodTwoProdAddEquiv_apply, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
    zero_mul, add_zero]

/-- The additive identification sends the second generator to `ω`. -/
@[simp]
theorem zmodTwoProdAddEquiv_apply_zero_one (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : zmodTwoProdAddEquiv hF hω (0, 1) = ω := by
  rw [zmodTwoProdAddEquiv_apply, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_add]

/-- The additive identification sends the diagonal generator to `ω²`. -/
@[simp]
theorem zmodTwoProdAddEquiv_apply_one_one (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : zmodTwoProdAddEquiv hF hω (1, 1) = ω ^ 2 := by
  rw [zmodTwoProdAddEquiv_apply, ZMod.val_one, Nat.cast_one, one_mul]
  linear_combination hω - ω ^ 2 * two_eq_zero_of_natCard_eq_four hF

/-- The inverse additive identification sends `1` to the first generator. -/
@[simp]
theorem zmodTwoProdAddEquiv_symm_one (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : (zmodTwoProdAddEquiv hF hω).symm 1 = (1, 0) :=
  (AddEquiv.symm_apply_eq _).mpr (zmodTwoProdAddEquiv_apply_one_zero hF hω).symm

/-- The inverse additive identification sends `ω` to the second generator. -/
@[simp]
theorem zmodTwoProdAddEquiv_symm_root (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : (zmodTwoProdAddEquiv hF hω).symm ω = (0, 1) :=
  (AddEquiv.symm_apply_eq _).mpr (zmodTwoProdAddEquiv_apply_zero_one hF hω).symm

/-- The inverse additive identification sends `ω²` to the diagonal generator. -/
@[simp]
theorem zmodTwoProdAddEquiv_symm_root_sq (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : (zmodTwoProdAddEquiv hF hω).symm (ω ^ 2) = (1, 1) :=
  (AddEquiv.symm_apply_eq _).mpr (zmodTwoProdAddEquiv_apply_one_one hF hω).symm

/-- Label a field of four elements by `0, 1, ω, ω²`, in that order. -/
noncomputable def finFourEquiv (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : Fin 4 ≃ F :=
  (Equiv.ofBijective ![(0, 0), (1, 0), (0, 1), (1, 1)] (by decide)).trans
    (zmodTwoProdAddEquiv hF hω).toEquiv

/-- The four-element labelling evaluates to the displayed tuple. -/
@[simp]
theorem finFourEquiv_apply (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 4) :
    finFourEquiv hF hω i = ![0, 1, ω, ω ^ 2] i := by
  fin_cases i <;> simp [finFourEquiv]

/-- **Every unit of a field of four elements is a power of `ω²`.** Labelling the field as
`0, 1, ω, ω²` by `finFourEquiv`, the unit with label `i` is `(ω²)ᵏ` for the exponent `k = 0, 2, 1`
displayed at positions `1, 2, 3`. -/
theorem sq_pow_finFourEquiv_symm (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (a : Fˣ) : (ω ^ 2) ^ ![0, 0, 2, 1] ((finFourEquiv hF hω).symm a) = a := by
  have h3 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  obtain ⟨i, hi⟩ := (finFourEquiv hF hω).surjective a
  rw [← hi, Equiv.symm_apply_apply, finFourEquiv_apply]
  rw [finFourEquiv_apply] at hi
  fin_cases i
  · exact absurd hi.symm (by simp)
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    linear_combination ω * h3
  · simp

omit [Finite F] in
/-- The four elements of a field of order four, labelled by a root of `X² + X + 1`. -/
theorem univ_eq_zero_one_root_sq [Fintype F] [DecidableEq F] (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) : Finset.univ = {0, 1, ω, ω ^ 2} := by
  have hfin : Finset.univ (α := Fin 4) = {0, 1, 2, 3} := by decide
  rw [← Finset.map_univ_equiv (finFourEquiv hF hω), hfin]
  simp [finFourEquiv_apply]

omit [Finite F] in
/-- The absolute trace of a field of order four to its prime field is `z ↦ z + z²`. -/
theorem algebraMap_trace_eq_add_sq_of_natCard_eq_four [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    (z : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F z) = z + z ^ 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite F
  have hfinrank : Module.finrank (ZMod 2) F = 2 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hF] at hcard
    exact Nat.pow_right_injective le_rfl (hcard.symm.trans (by norm_num))
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfinrank, Nat.card_zmod]
  simp [Finset.sum_range_succ]

/-! ### Rings with four elements -/

/-- A ring with four elements is a field if it has an element `x` such that `x` and `1 - x` are
units: its elements are then `0`, `1`, `x` and `1 - x`. -/
theorem isField_of_natCard_eq_four {A : Type*} [Ring A] (hA : Nat.card A = 4) {x : A}
    (hx : IsUnit x) (hx1 : IsUnit (1 - x)) : IsField A := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  have := Fintype.ofFinite A
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hA]; norm_num)
  have hA' : Fintype.card A = 4 := by rw [← Nat.card_eq_fintype_card, hA]
  have hx0 : x ≠ 0 := hx.ne_zero
  have hxne : x ≠ 1 := fun h ↦ hx1.ne_zero (by rw [h, sub_self])
  have hv0 : 1 - x ≠ 0 := hx1.ne_zero
  have hv1 : 1 - x ≠ 1 := fun h ↦ hx0 (by rwa [sub_eq_self] at h)
  -- If `x = 1 - x`, then `2` is a unit with inverse `x`, while `2 * 2 = 4 = 0`.
  have hne : x ≠ 1 - x := fun h ↦ by
    have h4 := Nat.cast_card_eq_zero A
    rw [hA', Nat.cast_ofNat] at h4
    have h2 : IsUnit (2 : A) :=
      ⟨⟨2, x, by rw [two_mul]; nth_rw 2 [h]; abel, by rw [mul_two]; nth_rw 2 [h]; abel⟩, rfl⟩
    have h22 : IsUnit ((2 : A) * 2) := h2.mul h2
    rw [(by norm_num : (2 : A) * 2 = 4), h4] at h22
    exact not_isUnit_zero h22
  have hS : ({0, 1, x, 1 - x} : Finset A) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hv0.symm]),
      Finset.card_insert_of_notMem (by simp [hxne.symm, hv1.symm]), Finset.card_pair hne, hA']
  have hmem (y : A) : y = 0 ∨ y = 1 ∨ y = x ∨ y = 1 - x := by
    have hy : y ∈ ({0, 1, x, 1 - x} : Finset A) := hS ▸ Finset.mem_univ y
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
  refine ⟨⟨0, 1, zero_ne_one⟩, fun a b ↦ ?_, fun {y} hy ↦ ?_⟩
  · -- The four elements are polynomials in `x`, so they commute.
    rcases hmem a with rfl | rfl | rfl | rfl <;> rcases hmem b with rfl | rfl | rfl | rfl <;>
      simp [mul_sub, sub_mul]
  · rcases hmem y with rfl | rfl | rfl | rfl
    exacts [absurd rfl hy, ⟨1, mul_one 1⟩, hx.exists_right_inv, hx1.exists_right_inv]

end TauCeti
