/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Digit
public import TauCeti.Dynamics.Ergodic.GaussMap.Word
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Irrational
import TauCeti.NumberTheory.Real.Irrational
import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Cylinders of the Gauss map

For a finite word `w` of natural numbers, the Gauss cylinder `TauCeti.gaussCylinder w` is the set
of irrational `x ∈ (0, 1)` whose first `w.length` digits `Real.gaussDigit x i` are the letters of
`w`. The empty word gives the irrational points of `(0, 1)`, a Borel set of full Lebesgue and
full Gauss measure that the Gauss map sends into itself. Rational points are excluded from every
cylinder, so no choice of half-open rational endpoints is made.

For a word of positive letters, the inverse word `TauCeti.gaussInverseWord w` maps the irrational
points of `(0, 1)` bijectively onto the cylinder of `w`, with inverse the iterate of the Gauss map
`w.length` times. The cylinder is the set of irrational points strictly between `v_w 0` and
`v_w 1`, and its Lebesgue measure is `|v_w 1 - v_w 0|`, which is positive. Cylinders are the
generating partitions behind the ergodicity of the Gauss map and the metric laws of continued
fraction digits.

## Main definitions

* `TauCeti.gaussCylinder`: the irrational points of `(0, 1)` whose first digits are a given word.

## Main statements

* `TauCeti.mem_gaussCylinder_iff_map_range_gaussDigit`: an irrational point of `(0, 1)` lies in
  the cylinder of `w` exactly when the word of its first `w.length` digits is `w`.
* `TauCeti.mem_gaussCylinder_map_range_gaussDigit`, `TauCeti.pairwiseDisjoint_gaussCylinder`:
  the cylinders of the words of length `n` partition the irrational points of `(0, 1)`.
* `TauCeti.gaussCylinder_nil`: the cylinder of the empty word is the set of irrational points of
  `(0, 1)`.
* `TauCeti.gaussCylinder_cons`: the cylinder of `a :: w` is the set of irrational points of
  `(0, 1)` with digit `0` equal to `a` and with Gauss image in the cylinder of `w`.
* `TauCeti.gaussCylinder_append`, `TauCeti.gaussCylinder_append_subset`: the cylinder of `u ++ w`
  is the set of points of the cylinder of `u` whose image under the iterate of the Gauss map
  `u.length` times lies in the cylinder of `w`; in particular it lies in the cylinder of `u`.
* `TauCeti.measurableSet_gaussCylinder`: cylinders are Borel sets.
* `TauCeti.gaussCylinder_eq_empty_of_zero_mem`, `TauCeti.forall_pos_or_gaussCylinder_eq_empty`:
  a word containing `0` has empty cylinder, so every word either has positive letters or has
  empty cylinder.
* `TauCeti.mapsTo_gaussMap_gaussCylinder_nil`, `TauCeti.volume_gaussCylinder_nil`,
  `TauCeti.gaussMeasure_gaussCylinder_nil`: the irrational points of `(0, 1)` are mapped into
  themselves by the Gauss map, and have Lebesgue and Gauss measure one.
* `TauCeti.volume_gaussCylinder_nil_inter`: removing the rational points of a set does not change
  its Lebesgue measure on `(0, 1)`.
* `TauCeti.bijOn_gaussInverseWord`: for a word of positive letters, the inverse word maps the
  irrational points of `(0, 1)` bijectively onto the cylinder.
* `TauCeti.gaussInverseWord_iterate_gaussMap`, `TauCeti.iterate_gaussMap_gaussInverseWord`: the
  inverse of this bijection is the iterate of the Gauss map `w.length` times.
* `TauCeti.gaussCylinder_inter_preimage_eq_image_gaussInverseWord`: the points of the cylinder
  whose image under this iterate lies in `B` are the images of the irrational points of
  `B ∩ (0, 1)` under the inverse word.
* `TauCeti.gaussCylinder_eq_inter_uIoo`: for a word of positive letters, the cylinder is the set
  of irrational points strictly between `v_w 0` and `v_w 1`.
* `TauCeti.volume_gaussCylinder`, `TauCeti.volume_gaussCylinder_pos`,
  `TauCeti.gaussMeasure_gaussCylinder_pos`: the Lebesgue measure of the cylinder of a word of
  positive letters is `|v_w 1 - v_w 0|`, and its Lebesgue and Gauss measures are positive.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
-/

public section

open MeasureTheory Set Real

namespace TauCeti

/-- The Gauss cylinder of a word `w`: the irrational points `x ∈ (0, 1)` whose digit `i` is the
letter `w[i]` for each `i < w.length`. Digit `0` is the first partial quotient of `x`. -/
def gaussCylinder (w : List ℕ) : Set ℝ :=
  {x | x ∈ Ioo 0 1 ∧ Irrational x ∧ ∀ i (hi : i < w.length), gaussDigit x i = w[i]}

/-- Membership in a Gauss cylinder. -/
@[simp]
theorem mem_gaussCylinder {w : List ℕ} {x : ℝ} :
    x ∈ gaussCylinder w ↔
      x ∈ Ioo 0 1 ∧ Irrational x ∧ ∀ i (hi : i < w.length), gaussDigit x i = w[i] := by
  rw [gaussCylinder, mem_ofPred_eq]

/-- A point lies in the cylinder of `w` if and only if it is an irrational point of `(0, 1)` and
the word of its first `w.length` digits is `w`. -/
theorem mem_gaussCylinder_iff_map_range_gaussDigit {w : List ℕ} {x : ℝ} :
    x ∈ gaussCylinder w ↔
      x ∈ gaussCylinder [] ∧ (List.range w.length).map (gaussDigit x) = w := by
  simp [List.ext_getElem_iff, and_assoc]

/-- An irrational point of `(0, 1)` lies in the cylinder of the word of its first `n` digits. -/
theorem mem_gaussCylinder_map_range_gaussDigit {x : ℝ} (hx : x ∈ gaussCylinder []) (n : ℕ) :
    x ∈ gaussCylinder ((List.range n).map x.gaussDigit) :=
  mem_gaussCylinder_iff_map_range_gaussDigit.2 ⟨hx, by rw [List.length_map, List.length_range]⟩

/-- Cylinders of distinct words of the same length are disjoint. -/
theorem pairwiseDisjoint_gaussCylinder (n : ℕ) :
    {w : List ℕ | w.length = n}.PairwiseDisjoint gaussCylinder := by
  intro u hu w hw hne
  refine Set.disjoint_left.2 fun x hxu hxw => hne ?_
  rw [mem_gaussCylinder_iff_map_range_gaussDigit] at hxu hxw
  rw [← hxu.2, ← hxw.2, hu, hw]

/-- The cylinder of the empty word is the set of irrational points of `(0, 1)`. -/
theorem gaussCylinder_nil : gaussCylinder [] = Ioo 0 1 ∩ {x | Irrational x} := by
  ext x
  simp

/-- Every cylinder is contained in the cylinder of the empty word. -/
theorem gaussCylinder_subset_nil (w : List ℕ) : gaussCylinder w ⊆ gaussCylinder [] :=
  fun _ hx => ⟨hx.1, hx.2.1, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The Gauss map sends irrational points of `(0, 1)` to irrational points of `(0, 1)`. -/
theorem mapsTo_gaussMap_gaussCylinder_nil :
    MapsTo gaussMap (gaussCylinder []) (gaussCylinder []) := by
  intro x hx
  rw [gaussCylinder_nil] at hx ⊢
  have hT := hx.2.gaussMap
  exact ⟨⟨(gaussMap_mem_Ico x).1.lt_of_ne hT.ne_zero.symm, (gaussMap_mem_Ico x).2⟩, hT⟩

/-- **Cylinders of a prepended letter.** The cylinder of `a :: w` is the set of irrational points
of `(0, 1)` whose digit `0` is `a` and whose Gauss image lies in the cylinder of `w`. -/
theorem gaussCylinder_cons (a : ℕ) (w : List ℕ) :
    gaussCylinder (a :: w) =
      gaussCylinder [] ∩ {x | gaussDigit x 0 = a} ∩ gaussMap ⁻¹' gaussCylinder w := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  constructor
  · intro hx
    have hD : x ∈ gaussCylinder [] := gaussCylinder_subset_nil _ hx
    refine ⟨⟨hD, hx.2.2 0 (Nat.succ_pos _)⟩, mapsTo_gaussMap_gaussCylinder_nil hD |>.1,
      mapsTo_gaussMap_gaussCylinder_nil hD |>.2.1, fun i hi => ?_⟩
    rw [gaussDigit_gaussMap]
    exact hx.2.2 (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨⟨hD, h0⟩, -, -, hT⟩
    refine ⟨hD.1, hD.2.1, fun i hi => ?_⟩
    cases i with
    | zero => exact h0
    | succ i =>
      rw [← gaussDigit_gaussMap]
      exact hT i (Nat.lt_of_succ_lt_succ hi)

/-- **Cylinders of a concatenation.** The cylinder of `u ++ w` is the set of points of the
cylinder of `u` whose image under the iterate of the Gauss map `u.length` times lies in the
cylinder of `w`. -/
theorem gaussCylinder_append (u w : List ℕ) :
    gaussCylinder (u ++ w) = gaussCylinder u ∩ (gaussMap^[u.length]) ⁻¹' gaussCylinder w := by
  induction u with
  | nil =>
    rw [List.nil_append, List.length_nil, Function.iterate_zero, preimage_id,
      inter_eq_right.2 (gaussCylinder_subset_nil w)]
  | cons a u ih =>
    rw [List.cons_append, gaussCylinder_cons, ih, gaussCylinder_cons, List.length_cons,
      Function.iterate_succ, preimage_comp, preimage_inter]
    simp only [inter_assoc]

/-- The cylinder of `u ++ w` is contained in the cylinder of its prefix `u`. -/
theorem gaussCylinder_append_subset (u w : List ℕ) : gaussCylinder (u ++ w) ⊆ gaussCylinder u := by
  rw [gaussCylinder_append]
  exact inter_subset_left

/-- Every Gauss cylinder is a Borel set. -/
@[measurability]
theorem measurableSet_gaussCylinder (w : List ℕ) : MeasurableSet (gaussCylinder w) := by
  have hD : MeasurableSet (gaussCylinder []) := by
    rw [gaussCylinder_nil, ← compl_compl {x : ℝ | Irrational x}, compl_setOf_irrational]
    exact measurableSet_Ioo.inter (countable_range _).measurableSet.compl
  induction w with
  | nil => exact hD
  | cons a w ih =>
    rw [gaussCylinder_cons]
    exact (hD.inter
      (measurableSet_eq_fun (measurable_gaussDigit 0) measurable_const)).inter
      (measurable_gaussMap ih)

/-- A word containing the letter `0` has empty cylinder. -/
theorem gaussCylinder_eq_empty_of_zero_mem {w : List ℕ} (h : 0 ∈ w) : gaussCylinder w = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem h
  have hpos := hx.2.1.gaussDigit_pos hx.1.1.le hx.1.2.le i
  rw [hx.2.2 i hi, hwi] at hpos
  exact lt_irrefl 0 hpos

/-- Every word either has positive letters or has empty cylinder. -/
theorem forall_pos_or_gaussCylinder_eq_empty (w : List ℕ) :
    (∀ a ∈ w, 0 < a) ∨ gaussCylinder w = ∅ := by
  by_cases h0 : 0 ∈ w
  · exact Or.inr (gaussCylinder_eq_empty_of_zero_mem h0)
  · exact Or.inl fun a ha => Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)

/-! ### Inverse words and cylinders -/

/-- For a word of positive letters, the inverse word maps the irrational points of `(0, 1)` into
the cylinder of the word. -/
theorem mapsTo_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    MapsTo (gaussInverseWord w) (gaussCylinder []) (gaussCylinder w) := by
  induction w with
  | nil => simpa using mapsTo_id _
  | cons a w ih =>
    intro y hy
    have hz := ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) hy
    have hzD := gaussCylinder_subset_nil w hz
    have hzI : gaussInverseWord w y ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hzD.1
    have hI := mapsTo_gaussInverseWord_Ioo hw hy.1
    rw [gaussInverseWord_cons] at hI
    rw [gaussInverseWord_cons, gaussCylinder_cons]
    refine ⟨⟨?_, gaussDigit_inv_natCast_add_zero a hzI⟩, ?_⟩
    · rw [gaussCylinder_nil]
      exact ⟨hI, (hzD.2.1.natCast_add a).inv⟩
    · rw [mem_preimage, ← Int.cast_natCast, gaussMap_inv_intCast_add _ hzI]
      exact hz

/-- On the cylinder of `w`, the inverse word undoes the iterate of the Gauss map `w.length`
times. -/
theorem gaussInverseWord_iterate_gaussMap {w : List ℕ} {x : ℝ} (hx : x ∈ gaussCylinder w) :
    gaussInverseWord w ((gaussMap^[w.length]) x) = x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [gaussCylinder_cons] at hx
    obtain ⟨⟨hD, h0⟩, hT⟩ := hx
    rw [List.length_cons, Function.iterate_succ_apply, gaussInverseWord_cons, ih hT, ← h0,
      ← inv_eq_gaussDigit_zero_add_gaussMap hD.1.1.le, inv_inv]

/-- For a word of positive letters, the iterate of the Gauss map `w.length` times undoes the
inverse word on `(0, 1)`. -/
theorem iterate_gaussMap_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ}
    (hy : y ∈ Ioo 0 1) : (gaussMap^[w.length]) (gaussInverseWord w y) = y := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    rw [List.length_cons, Function.iterate_succ_apply, gaussInverseWord_cons, ← Int.cast_natCast,
      gaussMap_inv_intCast_add _ (Ioo_subset_Ico_self (mapsTo_gaussInverseWord_Ioo hw' hy)),
      ih hw']

/-- **Inverse words parametrize cylinders.** For a word of positive letters, the inverse word
maps the irrational points of `(0, 1)` bijectively onto the cylinder of the word. -/
theorem bijOn_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    BijOn (gaussInverseWord w) (gaussCylinder []) (gaussCylinder w) :=
  ⟨mapsTo_gaussInverseWord hw, (gaussInverseWord_injective w).injOn, fun _ hx =>
    ⟨_, mapsTo_gaussMap_gaussCylinder_nil.iterate _ (gaussCylinder_subset_nil w hx),
      gaussInverseWord_iterate_gaussMap hx⟩⟩

/-- For a word of positive letters, the points of the cylinder whose image under the iterate of
the Gauss map `w.length` times lies in `B` are the images under the inverse word of the irrational
points of `B ∩ (0, 1)`. -/
theorem gaussCylinder_inter_preimage_eq_image_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    (B : Set ℝ) :
    gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B =
      gaussInverseWord w '' (gaussCylinder [] ∩ B) := by
  have hinv : LeftInvOn (gaussMap^[w.length]) (gaussInverseWord w) (gaussCylinder []) :=
    fun y hy => iterate_gaussMap_gaussInverseWord hw hy.1
  rw [inter_comm (gaussCylinder []), hinv.image_inter', (bijOn_gaussInverseWord hw).image_eq,
    inter_comm]

/-- **Cylinders are cut out by intervals.** For a word of positive letters, the cylinder of the
word is the set of irrational points strictly between `v_w 0` and `v_w 1`. -/
theorem gaussCylinder_eq_inter_uIoo {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    gaussCylinder w =
      gaussCylinder [] ∩ uIoo (gaussInverseWord w 0) (gaussInverseWord w 1) := by
  induction w with
  | nil => simp [inter_eq_left.2 (show gaussCylinder [] ⊆ Ioo 0 1 from fun _ hx => hx.1)]
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have hp := mapsTo_gaussInverseWord_Icc hw' (left_mem_Icc.2 zero_le_one)
    have hq := mapsTo_gaussInverseWord_Icc hw' (right_mem_Icc.2 zero_le_one)
    have hapos : (0 : ℝ) < a := Nat.cast_pos.2 ha
    -- The branch `y ↦ (a + y)⁻¹` reverses the order between its positive values.
    have hbranch (y : ℝ) :
        ((a : ℝ) + y)⁻¹ ∈ uIoo ((a : ℝ) + gaussInverseWord w 0)⁻¹
          ((a : ℝ) + gaussInverseWord w 1)⁻¹ ↔
          y ∈ uIoo (gaussInverseWord w 0) (gaussInverseWord w 1) := by
      rw [inv_mem_uIoo_inv_iff (by linarith [hp.1]) (by linarith [hq.1]), mem_uIoo, mem_uIoo]
      simp only [add_lt_add_iff_left]
    rw [gaussCylinder_cons, ih hw', gaussInverseWord_cons, gaussInverseWord_cons]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨⟨hD, h0⟩, -, hTI⟩
      refine ⟨hD, ?_⟩
      have hx : x = ((a : ℝ) + gaussMap x)⁻¹ := by
        rw [← h0, ← inv_eq_gaussDigit_zero_add_gaussMap hD.1.1.le, inv_inv]
      rw [hx]
      exact (hbranch _).2 hTI
    · rintro ⟨hD, hI⟩
      -- Write `x = (a + y)⁻¹` with `y = x⁻¹ - a`.
      obtain ⟨y, rfl⟩ : ∃ y : ℝ, x = ((a : ℝ) + y)⁻¹ :=
        ⟨x⁻¹ - a, by rw [add_sub_cancel, inv_inv]⟩
      have hyI := (hbranch _).1 hI
      have hyIco : y ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (uIoo_subset_Ioo hp hq hyI)
      refine ⟨⟨hD, gaussDigit_inv_natCast_add_zero a hyIco⟩,
        mapsTo_gaussMap_gaussCylinder_nil hD, ?_⟩
      rw [← Int.cast_natCast, gaussMap_inv_intCast_add _ hyIco]
      exact hyI

/-- For a word of positive letters, the Lebesgue measure of its cylinder is
`|v_w 1 - v_w 0|`. -/
theorem volume_gaussCylinder {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    volume (gaussCylinder w) =
      ENNReal.ofReal |gaussInverseWord w 1 - gaussInverseWord w 0| := by
  have hp := mapsTo_gaussInverseWord_Icc hw (left_mem_Icc.2 zero_le_one)
  have hq := mapsTo_gaussInverseWord_Icc hw (right_mem_Icc.2 zero_le_one)
  have hsub : uIoo (gaussInverseWord w 0) (gaussInverseWord w 1) ⊆ Ioo 0 1 :=
    uIoo_subset_Ioo hp hq
  rw [gaussCylinder_eq_inter_uIoo hw, gaussCylinder_nil, inter_right_comm,
    inter_eq_right.2 hsub, measure_inter_conull, Real.volume_uIoo]
  rw [compl_setOf_irrational]
  exact (countable_range _).measure_zero _

/-- The Lebesgue measure of the irrational points of `(0, 1)` is one. -/
theorem volume_gaussCylinder_nil : volume (gaussCylinder []) = 1 := by
  simp [volume_gaussCylinder (w := []) (by simp)]

/-- Removing the rational points does not change Lebesgue measure: the irrational points of `s`
in `(0, 1)` have the Lebesgue measure of `s` restricted to `(0, 1)`. -/
theorem volume_gaussCylinder_nil_inter (s : Set ℝ) :
    volume (gaussCylinder [] ∩ s) = volume.restrict (Ioo 0 1) s := by
  rw [gaussCylinder_nil, Measure.restrict_apply' measurableSet_Ioo, inter_right_comm,
    measure_inter_conull (Measure.measure_compl_setOf_irrational volume), inter_comm]

/-- The Gauss measure of the irrational points of `(0, 1)` is one. -/
theorem gaussMeasure_gaussCylinder_nil : gaussMeasure (gaussCylinder []) = 1 := by
  refine (prob_compl_eq_zero_iff (measurableSet_gaussCylinder [])).1
    (gaussMeasure_absolutelyContinuous ?_)
  -- Inside `(0, 1]`, the complement has Lebesgue measure `1 - 1 = 0`.
  have hsub : gaussCylinder [] ⊆ Ioc 0 1 := fun _ hx => Ioo_subset_Ioc_self hx.1
  rw [Measure.restrict_apply' measurableSet_Ioc, ← sdiff_eq_compl_inter,
    measure_sdiff hsub (measurableSet_gaussCylinder []).nullMeasurableSet
      (volume_gaussCylinder_nil ▸ ENNReal.one_ne_top), volume_gaussCylinder_nil, Real.volume_Ioc]
  simp

/-- The cylinder of a word of positive letters has positive Lebesgue measure. -/
theorem volume_gaussCylinder_pos {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    0 < volume (gaussCylinder w) := by
  rw [volume_gaussCylinder hw, ENNReal.ofReal_pos, abs_pos, sub_ne_zero]
  exact (gaussInverseWord_injective w).ne one_ne_zero

/-- The cylinder of a word of positive letters has positive Gauss measure. -/
theorem gaussMeasure_gaussCylinder_pos {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    0 < gaussMeasure (gaussCylinder w) := by
  refine pos_iff_ne_zero.2 fun h => (volume_gaussCylinder_pos hw).ne' ?_
  have h' := absolutelyContinuous_gaussMeasure h
  rwa [Measure.restrict_apply' measurableSet_Ioc,
    inter_eq_left.2 fun _ hx => Ioo_subset_Ioc_self (gaussCylinder_subset_nil w hx).1] at h'

/-! ### Examples -/

example : gaussCylinder [0] = ∅ :=
  gaussCylinder_eq_empty_of_zero_mem List.mem_cons_self

example : gaussCylinder [1] = gaussCylinder [] ∩ Ioo (1 / 2) 1 := by
  rw [gaussCylinder_eq_inter_uIoo (by simp), uIoo_of_ge (by norm_num)]
  norm_num

example : gaussCylinder [1, 2] = gaussCylinder [] ∩ Ioo (2 / 3) (3 / 4) := by
  rw [gaussCylinder_eq_inter_uIoo (by simp), uIoo_of_le (by norm_num)]
  norm_num

/-- Reversing a word changes its cylinder. -/
example : gaussCylinder [2, 1] = gaussCylinder [] ∩ Ioo (1 / 3) (2 / 5) := by
  rw [gaussCylinder_eq_inter_uIoo (by simp), uIoo_of_le (by norm_num)]
  norm_num

end TauCeti
