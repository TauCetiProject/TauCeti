/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic

/-!
# The length of an element of minimal displacement in the Iwahori–Weyl group of `GL_n`

The Iwahori–Weyl group `ℤ ^ n ⋊ S_n` of `GL_n` acts on `ℚ ^ n` by affine transformations. Suppose
that `w` moves a point `y` of the closed fundamental alcove `y 0 ≥ y 1 ≥ ⋯ ≥ y 0 - 1` by a vector
`ν` which is fixed by the linear part `τ` of `w`. Then `y` is a point of minimal displacement of
`w`, and `ν` is conjugate to the Newton point of `w`. This file computes the length of `w`:
`ℓ(w) = d + ⟨2ρ, ν_w⟩`, where `ν_w` is the dominant Newton point and `d` is the following number.

Let `M` be the centralizer of `ν`, that is the Levi subgroup with entries at the positions `(i, j)`
with `ν i = ν j`. The point `y` defines a parahoric subgroup of `M`, and the image of the upper
triangular Iwahori subgroup in its reductive quotient is a Borel subgroup. The positions of the
entries of this Borel subgroup form the set `TauCeti.GeneralLinear.borelPairs y ν`. The number `d`
counts the elements of this set which `τ` does not map into the set. It is the length of the element
which `w` induces in the Weyl group of the reductive quotient, twisted by an automorphism.

For the proof, `ℓ(w)` is a sum over all positions `(i, j)`. The contribution of `(i, j)` is
`max (ν i - ν j) 0`, up to a correction by the values of affine roots at `y`. If `ν i ≠ ν j`, these
corrections cancel in the sum over the orbits of `τ`. If `ν i = ν j`, then the contribution is `1`
for the pairs counted by `d` and `0` for the others.

## Main definitions

* `TauCeti.GeneralLinear.borelPairs`: the positions of the entries of the Borel subgroup.

## Main results

* `TauCeti.GeneralLinear.iwahoriWeylLength_eq_card_add_sum` and
  `TauCeti.GeneralLinear.iwahoriWeylLength_eq_card_add_toLinearMap_dominantNewtonPoint`: the length
  is `d + ∑ max (ν i - ν j) 0`, which is `d + ⟨2ρ, ν_w⟩`.
* `TauCeti.GeneralLinear.toLinearMap_twoWeylVector_dominantNewtonPoint_eq_sum`: the pairing
  `⟨2ρ, ν_w⟩` in terms of `ν`.
* `TauCeti.GeneralLinear.ite_lt_le_ite_add_sub_of_lt`: `w` is a `P`-alcove element for the parabolic
  subgroup defined by `ν`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §3 and Theorem 4.8.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, for the points of minimal displacement and the length formula.
-/

public section

open Equiv RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ} {y ν : Fin n → ℚ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

/-- The set of the pairs `(i, j)` with `ν i = ν j` and `y j - y i = 1` if `j < i`, or `y j = y i` if
`i ≤ j`. For a point `y` of the closed fundamental alcove these are the positions of the entries of
a Borel subgroup: the image of the upper triangular Iwahori subgroup in the reductive quotient of
the parahoric subgroup which `y` defines in the centralizer of `ν`. -/
def borelPairs (y ν : Fin n → ℚ) : Finset (Fin n × Fin n) :=
  {q | ν q.1 = ν q.2 ∧ y q.2 - y q.1 = if q.2 < q.1 then 1 else 0}

/-- Membership in `borelPairs y ν`. -/
@[simp]
theorem mem_borelPairs {i j : Fin n} : (i, j) ∈ borelPairs y ν ↔
    ν i = ν j ∧ y j - y i = if j < i then 1 else 0 := by
  simp [borelPairs]

/-- The diagonal positions belong to `borelPairs y ν`. -/
theorem mk_self_mem_borelPairs (i : Fin n) : (i, i) ∈ borelPairs y ν := by simp

/-- For a point `y` of the closed fundamental alcove, the affine function `y ↦ y i - y j`, increased
by `1` if `j < i`, has a value in the interval `[0, 1]`. -/
theorem ite_sub_sub_mem_Icc (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1) (i j : Fin n) :
    (if j < i then 1 else 0) - (y j - y i) ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc]
  split_ifs with h
  · exact ⟨by linarith [hy' j i], by linarith [hy h.le]⟩
  · exact ⟨by linarith [hy (not_lt.1 h)], by linarith [hy' i j]⟩

/-- **Elements of minimal displacement are `P`-alcove elements.** Let `y` be a point of the closed
fundamental alcove, and suppose that `w`, with linear part `τ`, moves the coordinate `τ i` of `y` by
`ν i` for every `i`. If `τ` fixes `ν`, this says that `w` moves `y` by the vector `ν`. If
`ν i < ν j`, then conjugation by the lift of `w` maps the part of the upper triangular Iwahori
subgroup at the position `(i, j)` into the Iwahori subgroup. In terms of valuations: the entries of
the Iwahori subgroup have valuation at least `1` below the diagonal and at least `0` elsewhere, and
conjugation multiplies the entry at `(i, j)` by an element of valuation
`w.left (τ j) - w.left (τ i)`. For `ν` fixed by `τ`, this is the condition for a `P`-alcove element
with the parabolic subgroup `P` defined by `ν`. -/
theorem ite_lt_le_ite_add_sub_of_lt (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
    (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i) {i j : Fin n}
    (hij : ν i < ν j) :
    (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd := by
  have h₁ := (ite_sub_sub_mem_Icc hy hy' i j).1
  have h₂ := (ite_sub_sub_mem_Icc hy hy' (w.right i) (w.right j)).2
  have h₃ : (((if w.right j < w.right i then 1 else 0) - 1 : ℤ) : ℚ) <
      ((if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd : ℤ) := by
    push_cast
    linarith [hw i, hw j]
  exact Int.sub_one_lt_iff.1 (mod_cast h₃)

section Length

variable [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
  {y ν : Fin (n + 1) → ℚ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- The length of `w` as a sum over all pairs `(i, j)`. -/
private theorem iwahoriWeylLength_eq_sum_sum :
    (diagonalRootBase.{u} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) =
      ∑ q : Fin (n + 1) × Fin (n + 1),
        ((if w.right q.2 < w.right q.1 then 1 else 0) - (if q.2 < q.1 then 1 else 0) -
          ((w.left (w.right q.2)).toAdd - (w.left (w.right q.1)).toAdd)).toNat := by
  rw [iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv]
  refine Finset.sum_of_injOn (fun p ↦ (w.right.symm p.val.2.down, w.right.symm p.val.1.down))
    ?_ (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · rintro ⟨⟨⟨a⟩, ⟨b⟩⟩, h⟩ - ⟨⟨⟨c⟩, ⟨d⟩⟩, h'⟩ - hq
    simpa [and_comm] using hq
  · rintro ⟨i, j⟩ - hij
    obtain rfl : i = j := by
      by_contra h
      exact hij ⟨⟨(.up (w.right j), .up (w.right i)), by simpa using Ne.symm h⟩, by simp⟩
    simp
  · rintro ⟨⟨⟨a⟩, ⟨b⟩⟩, h⟩ -
    have hab : a ≠ b := by simpa using h
    have := w.right.symm.injective.ne hab
    simp only [apply_symm_apply]
    congr 1
    split_ifs <;> omega

variable (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

/-- The value at `y` of the affine root of the position `q`. It lies in the interval `[0, 1]`. -/
private def gap (y : Fin (n + 1) → ℚ) (q : Fin (n + 1) × Fin (n + 1)) : ℚ :=
  (if q.2 < q.1 then 1 else 0) - (y q.2 - y q.1)

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
include hy hy' in
private theorem gap_mem_Icc (q) : gap y q ∈ Set.Icc 0 1 := by
  exact ite_sub_sub_mem_Icc hy hy' q.1 q.2

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
include hy hy' hw hν in
/-- The contribution of the pair `(i, j)` to the length of `w`. The terms with `gap` cancel in the
sum over all pairs. -/
private theorem toNat_eq_ite_add_max (i j : Fin (n + 1)) :
    (((if w.right j < w.right i then 1 else 0) - (if j < i then 1 else 0) -
        ((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd) : ℤ).toNat : ℚ) =
      (if (i, j) ∈ borelPairs y ν ∧ (w.right i, w.right j) ∉ borelPairs y ν then 1 else 0) +
      ((if ν j < ν i then gap y (w.right i, w.right j) else 0) -
        (if ν j < ν i then gap y (i, j) else 0)) + max (ν i - ν j) 0 := by
  set f : ℤ := (if w.right j < w.right i then 1 else 0) - (if j < i then 1 else 0) -
    ((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd) with hf
  have hfg : (f : ℚ) = gap y (w.right i, w.right j) - gap y (i, j) + (ν i - ν j) := by
    simp only [hf, gap]
    push_cast
    linarith [hw i, hw j]
  obtain ⟨h₁, h₁'⟩ := gap_mem_Icc hy hy' (i, j)
  obtain ⟨h₂, h₂'⟩ := gap_mem_Icc hy hy' (w.right i, w.right j)
  have hmem (i j) : (i, j) ∈ borelPairs y ν ↔ ν i = ν j ∧ gap y (i, j) = 0 := by
    rw [mem_borelPairs, gap, sub_eq_zero, eq_comm (a := y j - y i)]
  simp only [hmem, hν]
  rcases lt_trichotomy (ν j) (ν i) with h | h | h
  · have hf0 : 0 ≤ f := Int.lt_add_one_iff.1 (mod_cast (by linarith : (0 : ℚ) < f + 1))
    have : (f.toNat : ℚ) = f := mod_cast Int.toNat_of_nonneg hf0
    rw [this, hfg, max_eq_left (by linarith)]
    simp [h, h.ne']
  · rw [h, sub_self, add_zero] at hfg
    have hf1 : f ≤ 1 := mod_cast (by linarith : (f : ℚ) ≤ 1)
    simp only [h, lt_irrefl, ite_false, sub_self, max_self, add_zero, true_and]
    split_ifs with hg
    · have h0 : 0 < f := mod_cast (by
        rw [hfg, hg.1, sub_zero]; exact h₂.lt_of_ne' hg.2 : (0 : ℚ) < f)
      simp [le_antisymm hf1 h0]
    · have h0 : f ≤ 0 := not_lt.1 fun h0 ↦ by
        have h1 : (f : ℚ) = 1 := mod_cast le_antisymm hf1 h0
        exact hg ⟨by linarith, by linarith⟩
      simp [Int.toNat_of_nonpos h0]
  · have hf0 : f ≤ 0 := Int.lt_add_one_iff.1 (mod_cast (by linarith : (f : ℚ) < 0 + 1))
    rw [Int.toNat_of_nonpos hf0, max_eq_right (by linarith)]
    simp [h.ne, h.not_gt]

include hy hy' hw hν in
/-- **The length of an element of minimal displacement**, in terms of the displacement. Let `w` move
a point `y` of the closed fundamental alcove by a vector `ν` fixed by the linear part `τ` of `w`.
Then the length of `w` is the sum of the numbers `max (ν i - ν j) 0` over all `i` and `j`, plus the
number of the pairs in `borelPairs y ν` which `τ` does not map into this set. -/
theorem iwahoriWeylLength_eq_card_add_sum :
    ((diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) : ℚ) =
      {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∉ borelPairs y ν}.card +
      ∑ q : Fin (n + 1) × Fin (n + 1), max (ν q.1 - ν q.2) 0 := by
  have hsum : ∑ q : Fin (n + 1) × Fin (n + 1),
      (if ν q.2 < ν q.1 then gap y (w.right q.1, w.right q.2) else 0) =
      ∑ q : Fin (n + 1) × Fin (n + 1), if ν q.2 < ν q.1 then gap y q else 0 :=
    Fintype.sum_equiv (w.right.prodCongr w.right) _ _ fun q ↦ by simp [hν, Prod.map]
  rw [iwahoriWeylLength_eq_sum_sum, Nat.cast_sum,
    Finset.sum_congr rfl fun q _ ↦ toNat_eq_ite_add_max hy hy' hw hν q.1 q.2,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self,
    add_zero, Finset.sum_boole, ← Finset.filter_filter]
  simp

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
include hw hν in
/-- The power `w ^ m` moves `y` by `m ν`, and its linear part fixes `ν`. -/
private theorem add_toAdd_left_pow (m : ℕ) : (∀ i, ν ((w ^ m).right i) = ν i) ∧
    ∀ i, y i + ((w ^ m).left ((w ^ m).right i)).toAdd = y ((w ^ m).right i) + m * ν i := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨fun i ↦ by rw [pow_succ', SemidirectProduct.mul_right, Perm.mul_apply, hν, ih.1],
      fun i ↦ ?_⟩
    have h₁ := ih.2 i
    have h₂ := hw ((w ^ m).right i)
    rw [ih.1] at h₂
    have h₃ : ((w ^ (m + 1)).left ((w ^ (m + 1)).right i)).toAdd =
        (w.left (w.right ((w ^ m).right i))).toAdd + ((w ^ m).left ((w ^ m).right i)).toAdd := by
      rw [pow_succ', SemidirectProduct.mul_right, SemidirectProduct.mul_left]
      simp [-SemidirectProduct.pow_right, -SemidirectProduct.pow_left]
    rw [h₃, pow_succ', SemidirectProduct.mul_right, Perm.mul_apply]
    push_cast
    linarith

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
include hw hν in
/-- **The dominant Newton point of an element with a displacement fixed by its linear part.** Let
`w` move some point `y` by a vector `ν` fixed by the linear part of `w`. Then the pairing of the
dominant Newton point of `w` with the sum `2ρ` of the positive roots is the sum of the numbers
`max (ν i - ν j) 0` over all `i` and `j`. -/
theorem toLinearMap_twoWeylVector_dominantNewtonPoint_eq_sum :
    ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ).toLinearMap
        (twoWeylVector ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ)
          ((diagonalRootBase.{u} n).baseChange ℚ))
        ((diagonalRootBase.{u} n).dominantNewtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w)) =
      ∑ q : Fin (n + 1) × Fin (n + 1), max (ν q.1 - ν q.2) 0 := by
  classical
  have := (diagonalRootDatum.{u} (n + 1)).finite_weylGroup_of_base (diagonalRootBase.{u} n)
  obtain ⟨m, x, h⟩ := exists_isNormTranslation (P := diagonalRootDatum.{u} (n + 1))
    (σ := .id _) (w := diagonalExtendedAffineWeylGroupMulEquiv _ w) (by simp)
  have hm : (0 : ℚ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero)
  have hl := (diagonalRootBase.{u} n).iwahoriWeylLength_twistedNorm_of_isNormTranslation h
  have hx := twistedNorm_eq_cocharacterTranslation h
  rw [MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ rfl, ← map_pow] at hl hx
  have hr : (w ^ m).right = 1 := by
    have : w ^ m = .inl fun i ↦ .ofAdd (x (.up i)) := by
      refine (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)).injective ?_
      simp only [hx, diagonalExtendedAffineWeylGroupMulEquiv_inl, toAdd_ofAdd, ULift.up_down]
    rw [this, SemidirectProduct.right_inl]
  obtain ⟨-, hwm⟩ := add_toAdd_left_pow hw hν m
  -- the permutation of `w ^ m` is trivial, so `w ^ m` moves the point `0` by `m ν`, and no pair
  -- contributes to the first term of its length
  rw [iwahoriWeylLength_eq_card_add_sum (w := w ^ m) (y := 0) (ν := fun i ↦ m * ν i)
    antitone_const (by simp) (fun i ↦ by simpa [hr] using hwm i) (by simp [hr])] at hl
  refine mul_left_cancel₀ hm.ne' (hl.symm.trans ?_)
  rw [Finset.mul_sum, Finset.filter_eq_empty_iff.2 (by simp [hr])]
  simp [mul_max_of_nonneg _ _ hm.le, mul_sub]

include hy hy' hw hν in
/-- **The length of an element of minimal displacement.** Let `w` move a point `y` of the closed
fundamental alcove by a vector `ν` fixed by the linear part `τ` of `w`. Then the length of `w` is
the pairing `⟨2ρ, ν_w⟩` of its dominant Newton point with the sum of the positive roots, plus the
number of the pairs in `borelPairs y ν` which `τ` does not map into this set. -/
theorem iwahoriWeylLength_eq_card_add_toLinearMap_dominantNewtonPoint :
    ((diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) : ℚ) =
      {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∉ borelPairs y ν}.card +
      ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ).toLinearMap
        (twoWeylVector ((diagonalRootDatum.{u} (n + 1)).baseChange ℚ)
          ((diagonalRootBase.{u} n).baseChange ℚ))
        ((diagonalRootBase.{u} n).dominantNewtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w)) := by
  rw [toLinearMap_twoWeylVector_dominantNewtonPoint_eq_sum hw hν,
    iwahoriWeylLength_eq_card_add_sum hy hy' hw hν]

end Length

end TauCeti.GeneralLinear
