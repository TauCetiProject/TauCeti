/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import TauCeti.LowDimTopology.Plumbing.IntersectionForm

/-!
# Characteristic covectors of a plumbing lattice

This file adds the characteristic-covector parity condition for the integral lattice attached
to a plumbing graph. For a plumbing graph `P`, a covector `k : V → ℤ` is characteristic when its
value on each basis sphere is congruent modulo two to the sphere's self-intersection, namely
`P.weight v`.

This is the parity condition used in Némethi's lattice homology: the chain groups are indexed by
lattice points together with characteristic covectors, and the weight functions are built from these
covectors and the plumbing intersection form.

## Main definitions

* `TauCeti.PlumbingGraph.IsCharacteristicVector`: the vertex-wise parity condition
  `k v ≡ P.weight v [ZMOD 2]`.
* `TauCeti.PlumbingGraph.characteristicVectors`: the subtype of characteristic covectors.
* `TauCeti.PlumbingGraph.canonicalCharacteristic`: the canonical covector satisfying the
  adjunction coordinates `K(E_v) + E_v · E_v = -2`.
* `TauCeti.PlumbingGraph.conjugate`: spin^c conjugation, negating a characteristic covector.
* `TauCeti.PlumbingGraph.addTwoMulEquiv k`: every characteristic covector is `k + 2 x` for exactly
  one integral covector `x`.

## Main results

* `TauCeti.PlumbingGraph.isCharacteristicVector_iff_intersection_single`: the parity condition
  can be read from the self-pairing of each basis vector.
* `TauCeti.PlumbingGraph.isCharacteristicVector_iff_forall_modEq_intersectionForm`: the
  characteristic condition against every lattice vector.
* Characteristic covectors are stable under adding twice an integral covector, and the
  difference of two characteristic covectors is pointwise even.
* `TauCeti.PlumbingGraph.conjugate_conjugate`: spin^c conjugation is an involution.

## References

The characteristic-covector convention follows Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), after Ozsváth--Szabó,
[arXiv:math/0203265](https://arxiv.org/abs/math/0203265).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} (P : PlumbingGraph V)

/-- A covector of the plumbing lattice is characteristic when its value on every basis sphere is
congruent modulo two to that sphere's self-intersection. For the plumbing basis this is the
usual condition `k(v) ≡ v · v (mod 2)`, since `v · v = P.weight v`. -/
def IsCharacteristicVector (k : V → ℤ) : Prop :=
  ∀ v : V, k v ≡ P.weight v [ZMOD 2]

/-- The subtype of characteristic covectors of the plumbing lattice. -/
abbrev characteristicVectors :=
  { k : V → ℤ // P.IsCharacteristicVector k }

/-- Characteristic covectors are exactly the covectors satisfying the vertex-wise parity
condition. This is a `_def`-style restatement: it is not a `@[simp]` lemma, so that the
per-instance characteristic lemmas (such as `isCharacteristicVector_canonicalCharacteristic`)
keep their `IsCharacteristicVector` head for `simp` to match; it is exposed to `grind` for
unfolding the predicate. -/
@[grind =]
theorem isCharacteristicVector_iff (k : V → ℤ) :
    P.IsCharacteristicVector k ↔ ∀ v : V, k v ≡ P.weight v [ZMOD 2] :=
  Iff.rfl

/-- The canonical characteristic covector, in the plumbing convention
`K(E_v) + E_v · E_v = -2`. Since `E_v · E_v = P.weight v`, its coordinate at `v` is
`-P.weight v - 2`. The body is not part of the interface: use `canonicalCharacteristic_apply`
for its coordinates and the characteristic/adjunction lemmas below. -/
def canonicalCharacteristic : V → ℤ :=
  fun v => -P.weight v - 2

/-- The canonical characteristic covector has coordinates `-P.weight v - 2`. -/
@[simp]
theorem canonicalCharacteristic_apply (v : V) :
    P.canonicalCharacteristic v = -P.weight v - 2 := by
  simp only [canonicalCharacteristic]

/-- If every plumbing framing is `-2`, the canonical characteristic covector is zero. -/
theorem canonicalCharacteristic_eq_zero_of_weight_eq_neg_two
    (hweight : ∀ v : V, P.weight v = -2) : P.canonicalCharacteristic = 0 := by
  funext v
  rw [P.canonicalCharacteristic_apply, hweight]
  simp

/-- The canonical covector is characteristic. -/
@[simp, grind .]
theorem isCharacteristicVector_canonicalCharacteristic :
    P.IsCharacteristicVector P.canonicalCharacteristic := by
  intro v
  rw [canonicalCharacteristic_apply]
  exact Int.modEq_iff_dvd.mpr ⟨P.weight v + 1, by ring⟩

section Form

variable [DecidableEq V] [Fintype V]

-- This is the `p = 2` case of `ZMod.pow_card`, but that lemma lives in
-- `Mathlib.FieldTheory.Finite.Basic`, whose import closure (finite fields, Galois theory) is far
-- wider than the elementary parity this file needs; `ZMod 2` has two elements, so `decide` proves
-- it outright.
private theorem zmod_two_sq (a : ZMod 2) : a ^ 2 = a := by
  revert a; decide

omit [DecidableEq V] in
private theorem adjacency_sum_cast_zmod_two_eq_zero (x : V → ℤ) :
    (∑ i, ∑ j, ((if P.toSimpleGraph.Adj i j then x i * x j else 0 : ℤ) : ZMod 2)) = 0 := by
  classical
  let f : {p : V × V // P.toSimpleGraph.Adj p.1 p.2} → ZMod 2 :=
    fun p => (x p.val.1 : ZMod 2) * (x p.val.2 : ZMod 2)
  -- Reindex the iterated sum over `i` then `j` as a single sum over the pair `(i, j) : V × V`.
  have hpair :
      (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then
          (x i : ZMod 2) * (x j : ZMod 2) else 0) =
        ∑ p : V × V, if P.toSimpleGraph.Adj p.1 p.2 then
          (x p.1 : ZMod 2) * (x p.2 : ZMod 2) else 0 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  -- Drop the `if` by restricting to the subtype of adjacent pairs, identifying the sum with `∑ f`.
  have hsum :
      (∑ i, ∑ j, ((if P.toSimpleGraph.Adj i j then x i * x j else 0 : ℤ) : ZMod 2)) =
        ∑ p, f p := by
    simp only [Int.cast_ite, Int.cast_mul, Int.cast_zero]
    rw [hpair, ← Finset.sum_filter]
    rw [Finset.sum_subtype
      (s := (Finset.univ : Finset (V × V)).filter fun p => P.toSimpleGraph.Adj p.1 p.2)]
    intro p
    simp
  rw [hsum]
  -- Adjacency is symmetric, so `(i, j) ↦ (j, i)` is a fixed-point-free involution on adjacent
  -- pairs; it pairs `f` with itself, and `a + a = 0` in `ZMod 2`.
  exact Finset.sum_involution (s := Finset.univ) (f := f)
    (fun p _ => ⟨(p.val.2, p.val.1), p.property.symm⟩)
    (fun p _ => by
      dsimp [f]
      rw [mul_comm]
      exact CharTwo.add_self_eq_zero _)
    (fun p _ _ h => by
      exact p.property.ne (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2)
    (fun _ _ => Finset.mem_univ _) (fun p _ => by
      ext <;> rfl)

/-- Characteristicness can be read from the self-pairing of the plumbing basis vectors. -/
theorem isCharacteristicVector_iff_intersection_single (k : V → ℤ) :
    P.IsCharacteristicVector k ↔
      ∀ v : V, k v ≡ P.intersectionForm (Pi.single v 1) (Pi.single v 1) [ZMOD 2] := by
  constructor
  · intro hk v
    simpa using hk v
  · intro hk v
    simpa using hk v

/-- A covector is characteristic exactly when its evaluation on every lattice vector is congruent
modulo two to that vector's self-pairing under the plumbing intersection form. -/
theorem isCharacteristicVector_iff_forall_modEq_intersectionForm (k : V → ℤ) :
    P.IsCharacteristicVector k ↔
      ∀ x : V → ℤ, (∑ v, k v * x v) ≡ P.intersectionForm x x [ZMOD 2] := by
  constructor
  · intro hk x
    apply (ZMod.intCast_eq_intCast_iff (∑ v, k v * x v) (P.intersectionForm x x) 2).mp
    rw [P.intersectionForm_self x]
    simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_pow]
    rw [adjacency_sum_cast_zmod_two_eq_zero]
    simp only [add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hkz : (k v : ZMod 2) = P.weight v :=
      (ZMod.intCast_eq_intCast_iff (k v) (P.weight v) 2).mpr (hk v)
    rw [hkz, zmod_two_sq]
  · intro h v
    have hv := h (Pi.single v (1 : ℤ) : V → ℤ)
    simp only [Pi.single_apply] at hv
    simpa using hv

/-- The canonical characteristic covector satisfies the adjunction coordinate equation
`K(E_v) + E_v · E_v = -2`. -/
theorem canonicalCharacteristic_apply_add_intersection_single (v : V) :
    P.canonicalCharacteristic v +
      P.intersectionForm (Pi.single v 1) (Pi.single v 1) = -2 := by
  rw [canonicalCharacteristic_apply, intersectionForm_single, intersectionMatrix_diag]
  ring

end Form

/-- Adding an even-valued covector preserves characteristicness. -/
theorem IsCharacteristicVector.add_of_forall_even {k l : V → ℤ}
    (hk : P.IsCharacteristicVector k) (hl : ∀ v : V, Even (l v)) :
    P.IsCharacteristicVector fun v => k v + l v := by
  intro v
  simpa using (hk v).add (Int.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (hl v)))

/-- Adding twice an integral covector preserves characteristicness. -/
theorem IsCharacteristicVector.add_two_mul {k l : V → ℤ}
    (hk : P.IsCharacteristicVector k) : P.IsCharacteristicVector fun v => k v + 2 * l v :=
  PlumbingGraph.IsCharacteristicVector.add_of_forall_even (P := P) hk fun v =>
    even_iff_two_dvd.mpr ⟨l v, by ring_nf⟩

/-- Negating a characteristic covector preserves characteristicness. -/
theorem IsCharacteristicVector.neg {k : V → ℤ}
    (hk : P.IsCharacteristicVector k) : P.IsCharacteristicVector fun v => -k v := by
  intro v
  have hweight : -P.weight v ≡ P.weight v [ZMOD 2] :=
    Int.modEq_iff_dvd.mpr ⟨P.weight v, by ring⟩
  exact (hk v).neg.trans hweight

/-- Spin^c conjugation on characteristic covectors: negate the covector. Characteristicness is
preserved because `-1 ≡ 1 [ZMOD 2]` (see `IsCharacteristicVector.neg`), so this is a well-defined
involution of `characteristicVectors`. On the level of spin^c structures it is the conjugation
involution. -/
def conjugate (k : P.characteristicVectors) : P.characteristicVectors :=
  ⟨-k.val, k.property.neg⟩

/-- The conjugate covector is the pointwise negation of the original. -/
@[simp]
theorem conjugate_val (k : P.characteristicVectors) : (P.conjugate k).val = -k.val :=
  (rfl)

/-- Spin^c conjugation is an involution. -/
@[simp]
theorem conjugate_conjugate (k : P.characteristicVectors) :
    P.conjugate (P.conjugate k) = k :=
  Subtype.ext (by simp)

/-- The pointwise difference of two characteristic covectors is even. -/
theorem IsCharacteristicVector.even_sub {k l : V → ℤ}
    (hk : P.IsCharacteristicVector k) (hl : P.IsCharacteristicVector l) (v : V) :
    Even (k v - l v) := by
  have hmod : k v - l v ≡ 0 [ZMOD 2] := by
    simpa using (hk v).sub (hl v)
  exact even_iff_two_dvd.mpr (Int.modEq_zero_iff_dvd.mp hmod)

/-- The pointwise difference of two characteristic covectors is congruent to zero modulo two. -/
theorem IsCharacteristicVector.sub_modEq_zero {k l : V → ℤ}
    (hk : P.IsCharacteristicVector k) (hl : P.IsCharacteristicVector l) (v : V) :
    k v - l v ≡ 0 [ZMOD 2] := by
  simpa using (hk v).sub (hl v)

/-- A covector obtained from the canonical characteristic covector by adding twice another
covector is characteristic. -/
theorem isCharacteristicVector_canonical_add_two_mul (l : V → ℤ) :
    P.IsCharacteristicVector fun v => P.canonicalCharacteristic v + 2 * l v :=
  P.isCharacteristicVector_canonicalCharacteristic.add_two_mul

/-- A characteristic covector differs from the canonical characteristic covector by an
even-valued covector. -/
theorem IsCharacteristicVector.even_sub_canonical {k : V → ℤ}
    (hk : P.IsCharacteristicVector k) (v : V) :
    Even (k v - P.canonicalCharacteristic v) :=
  PlumbingGraph.IsCharacteristicVector.even_sub (P := P) hk
    P.isCharacteristicVector_canonicalCharacteristic v

/-- The characteristic covector `k + 2 * x`, the shift of `k` by twice an arbitrary lattice
point `x`. -/
def addTwoMul (k : P.characteristicVectors) (x : V → ℤ) : P.characteristicVectors :=
  ⟨fun v => k.val v + 2 * x v, k.property.add_two_mul⟩

/-- The value of the shifted covector `k + 2 * x`. -/
@[simp]
theorem addTwoMul_val (k : P.characteristicVectors) (x : V → ℤ) :
    (P.addTwoMul k x).val = fun v => k.val v + 2 * x v :=
  (rfl)

/-- Shifting by `2 * 0` does nothing. -/
@[simp]
theorem addTwoMul_zero (k : P.characteristicVectors) : P.addTwoMul k 0 = k := by
  ext v
  simp

/-- Shifts compose by addition: shifting `k + 2 * x` by `2 * y` gives `k + 2 * (x + y)`. -/
@[simp]
theorem addTwoMul_addTwoMul (k : P.characteristicVectors) (x y : V → ℤ) :
    P.addTwoMul (P.addTwoMul k x) y = P.addTwoMul k (x + y) := by
  ext v
  simp only [addTwoMul_val, Pi.add_apply]
  ring

/-- Half the difference `(l - k) / 2` of two characteristic covectors, an integral covector since
the difference is even. -/
def halfSub (l k : P.characteristicVectors) : V → ℤ :=
  fun v => (l.val v - k.val v) / 2

/-- The value of `halfSub`. -/
theorem halfSub_apply (l k : P.characteristicVectors) (v : V) :
    P.halfSub l k v = (l.val v - k.val v) / 2 :=
  (rfl)

/-- Two characteristic covectors differ by twice their half difference. -/
@[simp]
theorem addTwoMul_halfSub (l k : P.characteristicVectors) : P.addTwoMul k (P.halfSub l k) = l := by
  ext v
  have h := Int.mul_ediv_cancel' (even_iff_two_dvd.mp
    (PlumbingGraph.IsCharacteristicVector.even_sub (P := P) l.property k.property v))
  simp only [addTwoMul_val, halfSub_apply, h]
  ring

/-- The half difference of `k + 2 * x` and `k` is `x`. -/
@[simp]
theorem halfSub_addTwoMul (k : P.characteristicVectors) (x : V → ℤ) :
    P.halfSub (P.addTwoMul k x) k = x := by
  ext v
  simp [halfSub_apply]

/-- The characteristic covectors are the shifts `k + 2 * x` of any one of them `k`, each for exactly
one integral covector `x`, namely the half difference with `k`. -/
def addTwoMulEquiv (k : P.characteristicVectors) : (V → ℤ) ≃ P.characteristicVectors where
  toFun := P.addTwoMul k
  invFun l := P.halfSub l k
  left_inv := P.halfSub_addTwoMul k
  right_inv l := P.addTwoMul_halfSub l k

@[simp]
theorem addTwoMulEquiv_apply (k : P.characteristicVectors) (x : V → ℤ) :
    P.addTwoMulEquiv k x = P.addTwoMul k x :=
  (rfl)

@[simp]
theorem addTwoMulEquiv_symm_apply (k l : P.characteristicVectors) :
    (P.addTwoMulEquiv k).symm l = P.halfSub l k :=
  (rfl)

end PlumbingGraph

end TauCeti
