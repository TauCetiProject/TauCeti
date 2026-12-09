/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The determinant constraint on sign vectors

Let `ψ = ⊞ᵢ ψᵢ` be a parameter whose summands `ψᵢ`, indexed by a finite type `I`, are
pairwise non-isomorphic irreducible self-dual representations of dimension `d i` and of the
parity of the dual group (the discrete, multiplicity-free case). Its centralizer is then a sign
group `(ℤ/2)^I`: the sign `s i` acts by `(-1) ^ s i` on the `i`-th summand. When the dual group
is special orthogonal, a sign vector must also satisfy the determinant-one constraint
`∏ᵢ ((-1) ^ s i) ^ d i = 1`. Written additively this is the vanishing of the weighted parity
`∑ᵢ d i * s i` in `ZMod 2`, so the admissible sign vectors form the kernel
`determinantSignKernel d` of a linear form on `I → ZMod 2`. The component group of the
parameter is obtained from this kernel by quotienting by the image of the centre; the constraint
is imposed *before* that quotient.

## Main results

* `mem_determinantSignKernel_iff`: membership is the weighted-sum equation
  `∑ i, (d i : ZMod 2) * s i = 0`.
* `mem_determinantSignKernel_iff_prod_uzpow_eq_one`: the same condition written
  multiplicatively, `∏ i, ((-1 : ℤˣ) ^ s i) ^ d i = 1`.
* `determinantSignKernel_eq_top_iff`: the kernel is the whole sign group exactly when every
  `d i` is even.
* `determinantSignKernel_eq_bot_iff`: the kernel is zero exactly when there is at most one
  summand and every summand has odd dimension.
* `determinantSignKernel_eq_determinantSignKernel_iff`: the kernel depends exactly on the
  dimensions modulo `2`.
* `one_mem_determinantSignKernel_iff`: the all-ones sign vector, the image of the central
  element `-1`, satisfies the constraint exactly when the total dimension is even.
* `index_determinantSignKernel` and `card_determinantSignKernel`: when some dimension is odd
  the kernel has index `2`, hence `2 ^ (#I - 1)` elements.

## References

* J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, §1.4, (1.4.8)–(1.4.9).
-/

namespace TauCeti

variable {I : Type*} [Fintype I]

/-- The additive subgroup of sign vectors `s : I → ZMod 2` satisfying the determinant-one
constraint `∑ i, d i * s i = 0` for summands of dimensions `d`. Through `s i ↦ (-1) ^ s i` this
is the constraint `∏ i, ((-1) ^ s i) ^ d i = 1` on the centralizer of an orthogonal parameter,
imposed before quotienting by the centre. -/
public def determinantSignKernel (d : I → ℕ) : AddSubgroup (I → ZMod 2) :=
  (Fintype.linearCombination (ZMod 2) fun i ↦ (d i : ZMod 2)).toAddMonoidHom.ker

/-- A sign vector satisfies the determinant constraint exactly when its weighted parity
`∑ i, d i * s i` vanishes in `ZMod 2`. -/
@[simp] public theorem mem_determinantSignKernel_iff {d : I → ℕ} {s : I → ZMod 2} :
    s ∈ determinantSignKernel d ↔ ∑ i, (d i : ZMod 2) * s i = 0 := by
  simp [determinantSignKernel, Fintype.linearCombination_apply, mul_comm]

/-- The determinant constraint in multiplicative form: through `s i ↦ (-1) ^ s i`, a sign
vector lies in `determinantSignKernel d` exactly when `∏ i, ((-1) ^ s i) ^ d i = 1`. -/
public theorem mem_determinantSignKernel_iff_prod_uzpow_eq_one {d : I → ℕ}
    {s : I → ZMod 2} :
    s ∈ determinantSignKernel d ↔ ∏ i, ((-1 : ℤˣ) ^ s i) ^ d i = 1 := by
  simp only [mem_determinantSignKernel_iff, ← uzpow_natCast (R := ZMod 2), ← uzpow_mul,
    Finset.prod_uzpow_eq_uzpow_sum, neg_one_uzpow_eq_one_iff, mul_comm]

/-- The `i`-th basis sign vector satisfies the determinant constraint exactly when the `i`-th
summand has even dimension. -/
public theorem single_mem_determinantSignKernel_iff [DecidableEq I] {d : I → ℕ}
    {i : I} : Pi.single i 1 ∈ determinantSignKernel d ↔ Even (d i) := by
  simp [Pi.single_apply, ZMod.natCast_eq_zero_iff_even]

/-- The determinant constraint is vacuous, so every sign vector is admissible, exactly when every
summand has even dimension. -/
public theorem determinantSignKernel_eq_top_iff {d : I → ℕ} :
    determinantSignKernel d = ⊤ ↔ ∀ i, Even (d i) := by
  classical
  refine ⟨fun h i ↦ single_mem_determinantSignKernel_iff.1 (h ▸ AddSubgroup.mem_top _),
    fun h ↦ eq_top_iff.2 fun s _ ↦ ?_⟩
  simp [ZMod.natCast_eq_zero_iff_even.2 (h _)]

/-- Only the zero sign vector satisfies the determinant constraint exactly when there is at most
one summand and every summand has odd dimension. In particular a single odd-dimensional summand
has trivial kernel. -/
public theorem determinantSignKernel_eq_bot_iff {d : I → ℕ} :
    determinantSignKernel d = ⊥ ↔ Subsingleton I ∧ ∀ i, Odd (d i) := by
  classical
  constructor
  · intro h
    have hodd : ∀ i, Odd (d i) := fun i ↦ by
      by_contra hi
      have hmem : Pi.single i (1 : ZMod 2) ∈ determinantSignKernel d :=
        single_mem_determinantSignKernel_iff.2 (Nat.not_odd_iff_even.1 hi)
      rw [h, AddSubgroup.mem_bot] at hmem
      simpa using congr_fun hmem i
    refine ⟨⟨fun i j ↦ ?_⟩, hodd⟩
    by_contra hij
    have hmem : Pi.single i (1 : ZMod 2) + Pi.single j 1 ∈ determinantSignKernel d := by
      suffices (d i : ZMod 2) + d j = 0 by
        simpa [Pi.single_apply, Finset.sum_add_distrib, mul_add]
      rw [ZMod.natCast_eq_one_iff_odd.2 (hodd i), ZMod.natCast_eq_one_iff_odd.2 (hodd j)]
      decide
    rw [h, AddSubgroup.mem_bot] at hmem
    simpa [Pi.single_apply, hij] using congr_fun hmem i
  · rintro ⟨_, hodd⟩
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun s hs ↦ funext fun j ↦ ?_
    rw [mem_determinantSignKernel_iff, Fintype.sum_subsingleton _ j,
      ZMod.natCast_eq_one_iff_odd.2 (hodd j), one_mul] at hs
    exact hs

/-- The determinant constraint depends exactly on the dimensions modulo `2`. -/
public theorem determinantSignKernel_eq_determinantSignKernel_iff {d d' : I → ℕ} :
    determinantSignKernel d = determinantSignKernel d' ↔ ∀ i, d i ≡ d' i [MOD 2] := by
  classical
  constructor
  · intro h i
    have hi := single_mem_determinantSignKernel_iff (d := d) (i := i)
    rw [h, single_mem_determinantSignKernel_iff, Nat.even_iff, Nat.even_iff] at hi
    unfold Nat.ModEq
    omega
  · intro h
    ext s
    simp only [mem_determinantSignKernel_iff, (ZMod.natCast_eq_natCast_iff _ _ _).2 (h _)]

/-- The all-ones sign vector, the image of the central element `-1`, satisfies the determinant
constraint exactly when the total dimension `∑ i, d i` is even. -/
public theorem one_mem_determinantSignKernel_iff {d : I → ℕ} :
    1 ∈ determinantSignKernel d ↔ Even (∑ i, d i) := by
  simp [← ZMod.natCast_eq_zero_iff_even]

/-- If some summand has odd dimension, the determinant constraint cuts out a subgroup of
index `2`. -/
public theorem index_determinantSignKernel {d : I → ℕ} {i : I} (hi : Odd (d i)) :
    (determinantSignKernel d).index = 2 := by
  classical
  have hf : (Fintype.linearCombination (ZMod 2) fun i ↦ (d i : ZMod 2)).toAddMonoidHom.range =
      ⊤ := AddMonoidHom.range_eq_top.2 fun z ↦ ⟨Pi.single i z, by
    simp [Fintype.linearCombination_apply_single, ZMod.natCast_eq_one_iff_odd.2 hi]⟩
  rw [determinantSignKernel, AddSubgroup.index_ker, hf, AddSubgroup.card_top, Nat.card_zmod]

/-- If some summand has odd dimension, exactly `2 ^ (#I - 1)` sign vectors satisfy the
determinant constraint. -/
public theorem card_determinantSignKernel {d : I → ℕ} {i : I} (hi : Odd (d i)) :
    Nat.card (determinantSignKernel d) = 2 ^ (Fintype.card I - 1) := by
  have h := AddSubgroup.card_mul_index (determinantSignKernel d)
  rw [index_determinantSignKernel hi, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := I)] at h
  rw [← Nat.pow_div (Fintype.card_pos_iff.2 ⟨i⟩) two_pos, pow_one, ← h,
    Nat.mul_div_cancel _ two_pos]

end TauCeti
