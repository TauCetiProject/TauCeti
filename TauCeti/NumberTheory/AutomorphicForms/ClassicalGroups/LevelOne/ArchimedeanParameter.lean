/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AutomorphicForms.ClassicalGroups.LevelOne.Weights
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.LocalFactors

/-!
# Archimedean parameters with a regular weight vector

An element `U` of the real Weil representation ring `K∞`
(`TauCeti.ClassFieldTheory.RealWeilRepRing`) on which `-1 ∈ ℂˣ` acts by a scalar has its doubled
weights all of one parity, so sorting them in decreasing order gives a symmetric weight vector
`TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector` in `W_m`
(`TauCeti.ModularForm.ClassicalWeightVector`). This is how the archimedean parameter of a level-one
algebraic cuspidal representation is recorded in Chenevier–Taïbi.

The weights forget the split of the zero weight between the trivial character `1` and the sign
character `e`, and so do not determine `U` in general: `3 · 1` and `1 + 2e` have determinant one
and three zero weights. The main result of this file is that they do determine an effective `U` of
determinant one as soon as its weight vector is regular
(`TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq_of_isRegular`). Indeed, the
nonzero weights determine the coefficients of the `I_w`, and regularity allows the zero weight at
most once, or twice when the dimension is divisible by four. A single zero weight is `1` or `e`,
told apart by the determinant. A double zero weight is `2 · 1`, `1 + e` or `2e`, and when all
weights are integral and the dimension is divisible by four, only `1 + e = I₀` has determinant one.
The determinant enters through `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_one_iff`.

## Main definitions

* `TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector`: the weight vector of a parameter on
  which `-1` acts by a scalar.

## Main results

* `TauCeti.ClassFieldTheory.RealWeilRepRing.doubledWeights_weightVector`: the weight vector
  records the doubled weights; it is the only weight vector that does
  (`TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector_eq_iff`).
* `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq`: effective parameters of
  determinant one with the same doubled weights are equal when `0` is a doubled weight at most
  once, or exactly twice with integral weights in dimension divisible by four.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq_of_isRegular`: effective
  parameters of determinant one with the same regular weight vector are equal.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over `ℤ` and
  level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §1.2 and §2.2.
-/

public noncomputable section

open LaurentPolynomial TauCeti.ModularForm

namespace TauCeti.ClassFieldTheory.RealWeilRepRing

/-! ### The weight vector -/

/-- The doubled weights in decreasing order. -/
private def sortedDoubledWeights (x : RealWeilRepRing) : List ℤ :=
  (doubledWeights x).sort (· ≥ ·)

private theorem length_sortedDoubledWeights (x : RealWeilRepRing) :
    (sortedDoubledWeights x).length = (doubledWeights x).card :=
  Multiset.length_sort _

private theorem mem_sortedDoubledWeights {x : RealWeilRepRing} {k : ℤ} :
    k ∈ sortedDoubledWeights x ↔ k ∈ doubledWeights x :=
  Multiset.mem_sort _

private theorem pairwise_sortedDoubledWeights (x : RealWeilRepRing) :
    (sortedDoubledWeights x).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- Negating and reversing the sorted doubled weights gives them back, since the doubled weights
are symmetric under negation. -/
private theorem reverse_map_neg_sortedDoubledWeights (x : RealWeilRepRing) :
    ((sortedDoubledWeights x).map Neg.neg).reverse = sortedDoubledWeights x := by
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ (pairwise_sortedDoubledWeights x) ?_
  · simpa [List.pairwise_reverse, List.pairwise_map] using pairwise_sortedDoubledWeights x
  · rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, ← Multiset.map_coe, sortedDoubledWeights,
      Multiset.sort_eq, map_neg_doubledWeights]

/-- The sorted doubled weights at mirror positions are opposite. -/
private theorem getElem_sortedDoubledWeights_eq_neg (x : RealWeilRepRing) {i j : ℕ}
    (hi : i < (sortedDoubledWeights x).length) (hj : j < (sortedDoubledWeights x).length)
    (hij : i + j + 1 = (sortedDoubledWeights x).length) :
    (sortedDoubledWeights x)[i] = -(sortedDoubledWeights x)[j] := by
  obtain rfl : j = (sortedDoubledWeights x).length - 1 - i := by omega
  rw [List.getElem_of_eq (reverse_map_neg_sortedDoubledWeights x).symm hi, List.getElem_reverse,
    List.getElem_map]
  simp

/-- The doubled weights in decreasing order, indexed by `Fin m` for `m` their number. -/
private def sortedCoords (x : RealWeilRepRing) (i : Fin (doubledWeights x).card) : ℤ :=
  (sortedDoubledWeights x).get (i.cast (length_sortedDoubledWeights x).symm)

private theorem antitone_sortedCoords (x : RealWeilRepRing) : Antitone (sortedCoords x) :=
  fun _ _ hij ↦ (pairwise_sortedDoubledWeights x).rel_get_of_le (Fin.cast_le_cast _ |>.2 hij)

private theorem sortedCoords_rev (x : RealWeilRepRing) (i : Fin (doubledWeights x).card) :
    sortedCoords x i.rev = -sortedCoords x i :=
  getElem_sortedDoubledWeights_eq_neg x _ _ (by
    simp only [Fin.val_rev, length_sortedDoubledWeights]
    omega)

private theorem ofFn_sortedCoords (x : RealWeilRepRing) :
    List.ofFn (sortedCoords x) = sortedDoubledWeights x :=
  List.ext_getElem (by simp [length_sortedDoubledWeights]) fun _ _ _ ↦ by simp [sortedCoords]

private theorem sortedCoords_mem (x : RealWeilRepRing) (i : Fin (doubledWeights x).card) :
    sortedCoords x i ∈ doubledWeights x :=
  mem_sortedDoubledWeights.1 (List.getElem_mem _)

/-- The weight vector of a parameter on which `-1` acts by a scalar: its doubled weights in
decreasing order. It lies in `W_m` for `m` the number of doubled weights, which for a genuine
representation is its dimension (`card_doubledWeights`). -/
def weightVector (x : RealWeilRepRing) (hx : x.IsNegOneScalar) :
    ClassicalWeightVector (doubledWeights x).card :=
  .ofDoubledCoords (sortedCoords x) (antitone_sortedCoords x) (sortedCoords_rev x)
    fun i j ↦ isNegOneScalar_iff.1 hx _ (sortedCoords_mem x i) _ (sortedCoords_mem x j)

/-- The weight vector records the doubled weights. -/
@[simp]
theorem doubledWeights_weightVector (x : RealWeilRepRing) (hx : x.IsNegOneScalar) :
    (x.weightVector hx).doubledWeights = doubledWeights x := by
  rw [weightVector, ClassicalWeightVector.doubledWeights_def,
    ClassicalWeightVector.doubledCoords_ofDoubledCoords, Fin.univ_val_map, ofFn_sortedCoords,
    sortedDoubledWeights, Multiset.sort_eq]

/-- The weight vector is the only weight vector recording the doubled weights. -/
theorem weightVector_eq_iff {x : RealWeilRepRing} (hx : x.IsNegOneScalar)
    {w : ClassicalWeightVector (doubledWeights x).card} :
    x.weightVector hx = w ↔ w.doubledWeights = doubledWeights x :=
  ⟨by rintro rfl; exact doubledWeights_weightVector x hx, fun h ↦
    ClassicalWeightVector.doubledWeights_injective
      ((doubledWeights_weightVector x hx).trans h.symm)⟩

/-- If the doubled weights of `x` are those of a weight vector, then `-1` acts on `x` by a
scalar. -/
theorem isNegOneScalar_of_doubledWeights_eq {x : RealWeilRepRing} {m : ℕ}
    {w : ClassicalWeightVector m} (h : doubledWeights x = w.doubledWeights) :
    x.IsNegOneScalar := by
  rw [isNegOneScalar_iff, h]
  intro k hk l hl
  obtain ⟨i, rfl⟩ := ClassicalWeightVector.mem_doubledWeights.1 hk
  obtain ⟨j, rfl⟩ := ClassicalWeightVector.mem_doubledWeights.1 hl
  exact w.modEq_two i j

/-! ### Reconstruction from the weights -/

/-- On a genuine representation whose doubled weights are all even, `-1 ∈ ℂˣ` acts trivially:
its trace is the dimension. -/
private theorem eval₂_neg_one_eq_dim {x : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (h : ∀ k ∈ doubledWeights x, Even k) :
    eval₂ (RingHom.id ℤ) (-1) (character x).1 = dim x := by
  rw [dim_apply, ← Algebra.algebraMap_self, eval₂_eq_smeval, eval₂_eq_smeval, smeval_eq_sum,
    smeval_eq_sum]
  refine Finsupp.sum_congr fun k hk ↦ ?_
  have hk : Even k := h k <| mem_doubledWeights.2 <|
    (coeff_character_fst_nonneg hx k).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hk))
  simp [hk.neg_one_zpow]

/-- The trace of `j` on a genuine representation is at most the multiplicity of the doubled
weight `0` in absolute value: it is the coefficient of `1` minus that of `e`. -/
private theorem abs_character_snd_le {x : RealWeilRepRing} (hx : x ∈ effectiveCone) :
    |(character x).2| ≤ (character x).1.coeff 0 := by
  have h1 := basis_repr_one x ▸ mem_effectiveCone_iff.1 hx .one
  have h2 := basis_repr_sign x ▸ mem_effectiveCone_iff.1 hx .sign
  rw [abs_le]
  omega

/-- Effective parameters of determinant one with the same doubled weights are equal, provided
`0` is a doubled weight at most once, or exactly twice with `-1` acting by a scalar and the
dimension divisible by four. Neither proviso can be dropped: `3 · 1` and `1 + 2e` have three zero
weights; `2 · 1` and `2e` have two in dimension two; and `2 · 1 + I₁` and `2e + I₁` have two in
dimension four, with `-1` not acting by a scalar. -/
theorem eq_of_doubledWeights_eq {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (hdx : det x = 1) (hdy : det y = 1)
    (h : doubledWeights x = doubledWeights y)
    (h0 : (doubledWeights x).count 0 ≤ 1 ∨
      ((doubledWeights x).count 0 = 2 ∧ x.IsNegOneScalar ∧ 4 ∣ (doubledWeights x).card)) :
    x = y := by
  -- The weights determine the character on the circle, so only the traces of `j` can differ.
  have hf := character_fst_eq_of_doubledWeights_eq hx hy h
  refine character_injective (Prod.ext hf ?_)
  have hbx := abs_character_snd_le hx
  have hby := abs_character_snd_le hy
  have hx0 := count_doubledWeights_of_mem_effectiveCone hx 0
  have hdim : dim x = dim y := by rw [dim_apply, dim_apply, hf]
  rw [det_eq_one_iff] at hdx hdy
  rw [hf, hdim] at hdx
  rw [hf] at hbx hx0
  rw [abs_le] at hbx hby
  rcases h0 with h0 | ⟨h0, hs, h4⟩
  · -- The traces of `j` are congruent mod `4` and differ by at most `2`.
    omega
  · -- All weights are even, so `-1` acts trivially and both traces of `j` vanish.
    have hev : ∀ k ∈ doubledWeights x, Even k := fun k hk ↦
      Int.even_iff.2 (isNegOneScalar_iff.1 hs k hk 0 (Multiset.count_pos.1 (by omega)))
    have htr := eval₂_neg_one_eq_dim hx hev
    have hm := card_doubledWeights hx
    rw [hf, hdim] at htr
    rw [hdim] at hm
    omega

/-- Effective parameters of determinant one with the same regular weight vector are equal: a
regular weight vector determines the parameter. This is the case of `eq_of_doubledWeights_eq`
for the weight vector `x.weightVector hx` (`doubledWeights_weightVector`). Regularity cannot be
dropped: `3 · 1` and `1 + 2e` have the nonregular weight vector `(0, 0, 0)`. -/
theorem eq_of_doubledWeights_eq_of_isRegular {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (hdx : det x = 1) (hdy : det y = 1) {m : ℕ}
    {w : ClassicalWeightVector m} (hw : w.IsRegular) (hxw : doubledWeights x = w.doubledWeights)
    (hyw : doubledWeights y = w.doubledWeights) : x = y := by
  refine eq_of_doubledWeights_eq hx hy hdx hdy (hxw.trans hyw.symm) ?_
  rw [hxw, ClassicalWeightVector.card_doubledWeights]
  by_cases h4 : 4 ∣ m
  · rcases (hw.count_zero_doubledWeights_le_two).lt_or_eq with h | h
    · exact .inl (by omega)
    · exact .inr ⟨h, isNegOneScalar_of_doubledWeights_eq hxw, h4⟩
  · exact .inl (hw.count_zero_doubledWeights_le_one h4)

/-! ### Examples -/

-- `1 + e + I₂ = I₀ + I₂` has the regular weight vector `(1, 0, 0, -1)`, of doubled coordinates
-- `(2, 0, 0, -2)`, and determinant one.
example : doubledWeights (1 + sign + ind 2) = {2, 0, 0, -2} ∧ det (1 + sign + ind 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [doubledWeights_add (add_mem one_mem_effectiveCone sign_mem_effectiveCone)
      (ind_mem_effectiveCone 2), doubledWeights_add one_mem_effectiveCone sign_mem_effectiveCone]
    simp only [doubledWeights_one, doubledWeights_sign, doubledWeights_ind]
    decide
  · rw [AddChar.map_add_eq_mul, det_one_add_sign, det_ind_of_even even_two, sign_mul_self]

-- Without regularity the weights do not determine the parameter: `3 · 1` and `1 + 2e` have
-- determinant one and the three doubled weights `0, 0, 0`.
example : det (3 • 1) = 1 ∧ det (1 + 2 • sign) = 1 ∧
    doubledWeights (3 • 1) = doubledWeights (1 + 2 • sign) ∧
    (3 • 1 : RealWeilRepRing) ≠ 1 + 2 • sign := by
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_nsmul_eq_pow, det_one, one_pow]
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_one, det_sign, sign_sq, one_mul]
  · rw [doubledWeights_nsmul 1, doubledWeights_add one_mem_effectiveCone
      (nsmul_mem sign_mem_effectiveCone 2), doubledWeights_nsmul sign]
    simp only [doubledWeights_one, doubledWeights_sign]
    decide
  · have := congrArg (fun x ↦ (character x).2) h
    simp only [map_add, map_nsmul, map_one, character_sign, Prod.snd_add, Prod.smul_snd,
      Prod.snd_one] at this
    norm_num at this

-- Without `-1` acting by a scalar, two zero weights in dimension four do not determine the
-- parameter: `2 · 1 + I₁` and `2e + I₁` have determinant one and the doubled weights
-- `1, 0, 0, -1`.
example : det (2 • 1 + ind 1) = 1 ∧ det (2 • sign + ind 1) = 1 ∧
    doubledWeights (2 • 1 + ind 1) = doubledWeights (2 • sign + ind 1) ∧
    ¬ (2 • 1 + ind 1 : RealWeilRepRing).IsNegOneScalar ∧
    (2 • 1 + ind 1 : RealWeilRepRing) ≠ 2 • sign + ind 1 := by
  have h1 : doubledWeights (2 • 1 + ind 1) = {0, 0, 1, -1} := by
    rw [doubledWeights_add (nsmul_mem one_mem_effectiveCone 2) (ind_mem_effectiveCone 1),
      doubledWeights_nsmul 1, doubledWeights_one, doubledWeights_ind]
    decide
  refine ⟨?_, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_one, det_ind_of_odd odd_one,
      one_pow, one_mul]
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_sign, det_ind_of_odd odd_one,
      sign_sq, one_mul]
  · rw [h1, doubledWeights_add (nsmul_mem sign_mem_effectiveCone 2) (ind_mem_effectiveCone 1),
      doubledWeights_nsmul sign, doubledWeights_sign, doubledWeights_ind]
    decide
  · rw [isNegOneScalar_iff, h1] at h
    exact absurd (h 0 (by decide) 1 (by decide)) (by decide)
  · have := congrArg (fun x ↦ (character x).2) h
    simp only [map_add, map_nsmul, map_one, character_sign, character_ind, Prod.snd_add,
      Prod.smul_snd, Prod.snd_one] at this
    norm_num at this

end TauCeti.ClassFieldTheory.RealWeilRepRing
