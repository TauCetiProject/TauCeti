/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Applying `ZMod.finEquiv`

Mathlib defines `ZMod.finEquiv : Fin n ≃+* ZMod n` for `[NeZero n]` and states nothing about
applying it. This file states the two evaluation rules as `@[simp]` lemmas, so that an argument
indexed by `Fin n` rewrites into `ZMod n` arithmetic instead of being unfolded at each use.
Through `ZMod.finEquiv`, for `n > 0`, a sum or product over the residues modulo `n` of a
function of the least nonnegative representative is a sum or product over `range n`.

## Main results

* `ZMod.finEquiv_apply`: `ZMod.finEquiv n j` is the natural cast of `j.val`.
* `ZMod.finEquiv_symm_apply_val`: the canonical `Fin n` representative
  `(ZMod.finEquiv n).symm z` of `z : ZMod n` has natural value `z.val`.
* `ZMod.prod_val_eq_prod_range`, `ZMod.sum_val_eq_sum_range`: multiplying or summing a function
  of the representatives over `range n`.
* `ZMod.prod_val_sub_eq_prod_range`, `ZMod.sum_val_sub_eq_sum_range`: the same for the
  representatives of a shift `x - c`.
* `TauCeti.prod_eq_prod_range_zmod_vadd`, `TauCeti.sum_eq_sum_range_zmod_vadd`: a product or sum
  over a torsor `ι` under `ZMod n`, such as `ZMod n` itself, read along `i ↦ i +ᵥ i₀` from a base
  point `i₀` as a product or sum over `range n`.
* `TauCeti.eq_of_forall_vadd_one_eq`: a function on a `ZMod n`-torsor invariant under shifting by
  `1` is constant.
* `TauCeti.exists_forall_vadd_one_eq_add`: a zero-sum family on a finite `ZMod n`-torsor has a
  cyclic antiderivative.
* `TauCeti.mulModEquiv`: multiplication by `d` modulo `p` as a permutation of `Fin p`, for `d`
  coprime to `p`, with its evaluation rule `TauCeti.mulModEquiv_apply_val`. These take a modulus
  rather than a `ZMod` value, so they are not dot notation on `ZMod` and live in `TauCeti`.
-/

public section

namespace ZMod

open Fin.CommRing in
/-- **Applying `ZMod.finEquiv` is the natural cast.** `ZMod.finEquiv n j` is the image of `j.val`
under `Nat.cast`.

Mathlib defines `finEquiv` and states no evaluation rule for it in either direction, so this is
the lemma a `Fin n`-indexed statement rewrites through to reach `ZMod n`. -/
@[simp]
lemma finEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
  -- Through stated lemmas rather than defeq: `map_natCast` moves the cast of `j.val` back across
  -- the ring hom, and `Fin.cast_val_eq_self` recognises it as `j`. So the proof does not depend
  -- on `finEquiv` being defined by cases on `n`. `Fin.instCommRing` is scoped
  -- (`Mathlib/Data/ZMod/Defs.lean`), hence the `open Fin.CommRing in` above.
  rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]

/-- **The canonical `Fin n` representative of `z : ZMod n` has natural value `z.val`.** The
representative is `(ZMod.finEquiv n).symm z`. This is the companion of `finEquiv_apply`, and the
form needed to index by `Fin n` an element obtained by solving in `ZMod n`. -/
@[simp]
lemma finEquiv_symm_apply_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (((ZMod.finEquiv n).symm z : Fin n) : ℕ) = z.val := by
  -- Through the stated rules rather than the `ZMod (k+1) = Fin (k+1)` reduction: the
  -- representative is below `n`, so it is the `val` of its own cast, which `finEquiv_apply`
  -- identifies with `finEquiv` applied to it, that is with `z`.
  rw [← ZMod.val_natCast_of_lt ((ZMod.finEquiv n).symm z).isLt, ← finEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- **Multiplying over the representatives.** For `n > 0`, a function of the least nonnegative
representative multiplied over the residues modulo `n` is its product over `range n`. -/
@[to_additive /-- **Summing over the representatives.** For `n > 0`, a function of the least
nonnegative representative summed over the residues modulo `n` is its sum over `range n`. -/]
theorem prod_val_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M) :
    ∏ x : ZMod n, f x.val = ∏ i ∈ Finset.range n, f i := by
  rw [Finset.prod_range, ← (finEquiv n).symm.toEquiv.prod_comp]
  simp

/-- **Multiplying over shifted representatives.** For `n > 0`, a function of the representative
of `x - c` multiplied over the residues modulo `n` is its product over `range n`. -/
@[to_additive /-- **Summing over shifted representatives.** For `n > 0`, a function of the
representative of `x - c` summed over the residues modulo `n` is its sum over `range n`. -/]
theorem prod_val_sub_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M)
    (c : ZMod n) : ∏ x : ZMod n, f (x - c).val = ∏ i ∈ Finset.range n, f i := by
  simpa only [Equiv.subRight_apply] using
    ((Equiv.subRight c).prod_comp fun x ↦ f x.val).trans (prod_val_eq_prod_range f)

end ZMod

namespace TauCeti

/-- **Multiplying around a cycle from a base point.** For `n > 0`, the product of `f` over a
torsor `ι` under `ZMod n` is its product along `i ↦ i +ᵥ i₀` over `range n`, for any base point
`i₀`. For `ι = ZMod n` this reads `∏ j, f j = ∏ i ∈ range n, f (i + i₀)`. -/
@[to_additive /-- **Summing around a cycle from a base point.** For `n > 0`, the sum of `f` over
a torsor `ι` under `ZMod n` is its sum along `i ↦ i +ᵥ i₀` over `range n`, for any base point
`i₀`. For `ι = ZMod n` this reads `∑ j, f j = ∑ i ∈ range n, f (i + i₀)`. -/]
theorem prod_eq_prod_range_zmod_vadd {n : ℕ} {ι M : Type*} [CommMonoid M] [NeZero n]
    [AddTorsor (ZMod n) ι] [Fintype ι] (f : ι → M) (i₀ : ι) :
    ∏ j : ι, f j = ∏ i ∈ Finset.range n, f ((i : ZMod n) +ᵥ i₀) := by
  rw [← (Equiv.vaddConst i₀).prod_comp, ← ZMod.prod_val_eq_prod_range]
  simp only [Equiv.coe_vaddConst, ZMod.natCast_zmod_val]

/-- A function on a `ZMod n`-torsor that is invariant under shifting by `1` is constant. -/
theorem eq_of_forall_vadd_one_eq {n : ℕ} {ι α : Type*} [AddTorsor (ZMod n) ι]
    {f : ι → α} (hf : ∀ j : ι, f ((1 : ZMod n) +ᵥ j) = f j) (i₀ i₁ : ι) :
    f i₁ = f i₀ := by
  cases n with
  | zero =>
    have hpos : ∀ k : ℕ, f ((k : ZMod 0) +ᵥ i₀) = f i₀ := fun k ↦ by
      induction k with
      | zero => rw [Nat.cast_zero, zero_vadd]
      | succ k ih => rw [Nat.cast_succ, add_comm (k : ZMod 0) 1, ← vadd_vadd, hf, ih]
    have hneg : ∀ k : ℕ, f (-(k : ZMod 0) +ᵥ i₀) = f i₀ := fun k ↦ by
      induction k with
      | zero => rw [Nat.cast_zero, neg_zero, zero_vadd]
      | succ k ih =>
        rw [Nat.cast_succ, neg_add, add_comm (-(k : ZMod 0)) (-1), ← vadd_vadd,
          ← hf ((-1 : ZMod 0) +ᵥ (-(k : ZMod 0) +ᵥ i₀)), vadd_neg_vadd, ih]
    rw [← vsub_vadd i₁ i₀]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (i₁ -ᵥ i₀)
    · rw [show (i₁ -ᵥ i₀ : ZMod 0) = (k : ZMod 0) from hk, hpos]
    · rw [show (i₁ -ᵥ i₀ : ZMod 0) = -(k : ZMod 0) from hk, hneg]
  | succ m =>
    have hnat : ∀ k : ℕ, f ((k : ZMod (m + 1)) +ᵥ i₀) = f i₀ := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, zero_vadd]
      | succ k ih =>
        rw [Nat.cast_succ, add_comm (k : ZMod (m + 1)) 1, ← vadd_vadd, hf]
        exact ih
    rw [← vsub_vadd i₁ i₀, ← ZMod.natCast_zmod_val (i₁ -ᵥ i₀)]
    exact hnat _

/-- Given a family `g : ι → M` on a finite `ZMod n`-torsor with `∑ j, g j = 0`, there is a
cyclic antiderivative `z : ι → M` satisfying `z ((1 : ZMod n) +ᵥ j) = z j + g j` for every `j`. -/
theorem exists_forall_vadd_one_eq_add {n : ℕ} {ι M : Type*} [AddCommMonoid M]
    [AddTorsor (ZMod n) ι] [Fintype ι] {g : ι → M} (hg : ∑ j : ι, g j = 0) :
    ∃ z : ι → M, ∀ j : ι, z ((1 : ZMod n) +ᵥ j) = z j + g j := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have : NeZero n := ⟨by
    rintro rfl
    have := Finite.of_equiv ι (Equiv.vaddConst i₀).symm
    exact not_finite (ZMod 0)⟩
  by_cases hn : n = 1
  · subst hn
    refine ⟨fun _ ↦ 0, fun j ↦ ?_⟩
    have hj : g j = 0 := by
      have hsum := sum_eq_sum_range_zmod_vadd g j
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_vadd] at hsum
      rw [← hsum, hg]
    simp [hj]
  · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    let z : ι → M := fun j ↦ ∑ k ∈ Finset.range (j -ᵥ i₀).val, g ((k : ZMod n) +ᵥ i₀)
    refine ⟨z, fun j ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x : ZMod n, x +ᵥ i₀ = j := ⟨j -ᵥ i₀, vsub_vadd j i₀⟩
    simp only [z, vadd_vadd, vadd_vsub]
    by_cases hlt : x.val + 1 < n
    · rw [add_comm, ZMod.val_add, ZMod.val_one n, Nat.mod_eq_of_lt hlt, Finset.sum_range_succ,
        ZMod.natCast_zmod_val]
    · have heq : x.val + 1 = n := by have := x.val_lt; omega
      rw [add_comm, ZMod.val_add, ZMod.val_one n, heq, Nat.mod_self, Finset.range_zero,
        Finset.sum_empty]
      have hfull : (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀) = 0 := by
        calc
          (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀)
              = ∑ k ∈ Finset.range (x.val + 1), g ((k : ZMod n) +ᵥ i₀) := by
            rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
          _ = ∑ k ∈ Finset.range n, g ((k : ZMod n) +ᵥ i₀) := by rw [heq]
          _ = 0 := by rw [← sum_eq_sum_range_zmod_vadd g i₀, hg]
      exact hfull.symm

/-- **Multiplication by a unit permutes the residues**: for `d` coprime to `p`, the map
`b ↦ d b mod p` is a permutation of `Fin p`. It is multiplication by the unit
`ZMod.unitOfCoprime d hdp` of `ZMod p`, read through `ZMod.finEquiv`. -/
noncomputable def mulModEquiv (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) :
    Fin p ≃ Fin p :=
  (ZMod.finEquiv p).toEquiv.trans <|
    (Units.mulLeft (ZMod.unitOfCoprime d hdp)).trans (ZMod.finEquiv p).toEquiv.symm

/-- **The value of `TauCeti.mulModEquiv`**: it sends `b` to the residue `d b mod p`. -/
@[simp]
lemma mulModEquiv_apply_val (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) (b : Fin p) :
    (mulModEquiv p hdp b : ℕ) = d * (b : ℕ) % p := by
  simp [mulModEquiv, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast]

end TauCeti
