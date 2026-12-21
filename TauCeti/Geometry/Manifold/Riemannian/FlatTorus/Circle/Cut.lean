/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Circle.Basic
public import TauCeti.Topology.MetricSpace.CyclicDistanceCut
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.PartialProd

/-!
# The distance cuts of the flat circle and their winding numbers

The free loop space of a compact Riemannian manifold `Q` is approximated by Abouzaid's distance
cuts `𝓛ⁿQ = {q ∈ Qⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δᵢ}` (`TauCeti.cyclicDistanceCut`), the vertices of closed
broken geodesics. This file determines the path components of these cuts for the flat circle
`S¹ = ℝ / ℤ` (`TauCeti.FlatTorus 1`), when every cut-off is nonnegative and less than
`1 / 2`.

Write `π : ℝ → S¹` for the projection (`TauCeti.FlatTorus.circleMk`). Since the distance of `S¹`
is the distance of `ℝ` up to translations by integers
(`TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`), a tuple `q` of the cut lifts to a tuple
`y` of reals with `π ∘ y = q`, each `yᵢ` within `δᵢ` of the preceding `yᵢ₋₁` for `i ≠ 0`, and
`y₀ + k` within `δ₀` of the last `yₙ` for some integer `k`: the lifts of winding number `k`
(`TauCeti.FlatTorus.cyclicDistanceCutLifts`). The integer `k` is the total displacement of the
closed polygon through `q`, its **winding number**
(`TauCeti.FlatTorus.cyclicDistanceCutWinding`). When every `δᵢ < 1 / 2` it does not depend on the
lift, since two lifts of one point differ by an integer, and the displacements `yᵢ - yᵢ₋₁` of two
lifts of `q` differ by an integer of absolute value less than `1`
(`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`).

The lifts of winding number `k` form a convex set, so the tuples of winding number `k` are joined
in the cut. Conversely, the tuples of winding number `k` form the image of a compact set of lifts,
normalized by `y₀ ∈ [0, 1]`, so the winding number is continuous on the cut. When every `δᵢ` is
moreover nonnegative, the winding number `k` occurs exactly when `|k| ≤ ∑ᵢ δᵢ`, the integers
reachable by `n + 1` steps of lengths `δᵢ`. Hence, when `0 ≤ δᵢ < 1 / 2` for every `i`:

* two tuples of the cut are joined in the cut exactly when they have the same winding number
  (`TauCeti.FlatTorus.joinedIn_cyclicDistanceCut_iff`, which needs only `δᵢ < 1 / 2`);
* the path components of the cut correspond to the integers `k` with `|k| ≤ ∑ᵢ δᵢ`
  (`TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`).

So when moreover `∑ᵢ δᵢ < 1`, for instance with a single vertex, the only winding number is `0`
and the cut has a single path component. Repeating the first vertex of a tuple keeps its winding
number (`TauCeti.FlatTorus.cyclicDistanceCutWinding_cyclicDistanceCutRepeatFirst`), so the
components of winding number `k` of the successive cuts of the approximation map to each other
(`TauCeti.FlatTorus.cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map`).

## Main definitions

* `TauCeti.FlatTorus.cyclicDistanceCutLifts δ k`: the tuples of reals lifting tuples of the cut,
  with winding number `k`.
* `TauCeti.FlatTorus.cyclicDistanceCutWinding δ`: the winding number of a tuple of the cut.

## Main results

* `TauCeti.FlatTorus.exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts`: when every
  `δᵢ < 1 / 2`, two lifts of one tuple differ by a constant integer.
* `TauCeti.FlatTorus.isCompact_cyclicDistanceCutLifts_inter`,
  `TauCeti.FlatTorus.image_cyclicDistanceCutLifts_inter`: the lifts of winding number `k` with
  first vertex in `[0, 1]` form a compact set, with the same image in the cut as all lifts of
  winding number `k`.
* `TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`: when every `δᵢ < 1 / 2`, the winding
  number is the integer `k` of any lift.
* `TauCeti.FlatTorus.continuous_cyclicDistanceCutWinding`: when every `δᵢ < 1 / 2`, it is
  continuous on the cut.
* `TauCeti.FlatTorus.joinedIn_cyclicDistanceCut_iff`: when every `δᵢ < 1 / 2`, two tuples of the
  cut are joined in the cut exactly when they have the same winding number.
* `TauCeti.FlatTorus.mem_pathComponent_iff_cyclicDistanceCutWinding_eq`: the same, for the path
  components of the cut as a space.
* `TauCeti.FlatTorus.exists_cyclicDistanceCutWinding_eq_iff`: when `0 ≤ δᵢ < 1 / 2` for every
  `i`, the winding number `k` occurs exactly when `|k| ≤ ∑ᵢ δᵢ`.
* `TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`: when `0 ≤ δᵢ < 1 / 2` for every `i`,
  the path components of the cut are indexed by these integers.
* `TauCeti.FlatTorus.cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map`: the maps of the
  sequence of cuts `𝓛ⁿS¹ → 𝓛ⁿ⁺ᵏS¹`, which repeat the first vertex, keep the winding number.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

noncomputable section

open Function Metric Set

namespace TauCeti.FlatTorus

/-! ### Lifts of tuples of the cut -/

variable {m : ℕ} (δ : Fin (m + 1) → ℝ)

/-- **The lifts of winding number `k`** of tuples of the distance cut of the flat circle: the
tuples `y` of reals with `|yᵢ - yᵢ₋₁| ≤ δᵢ` for every `i ≠ 0`, and `|y₀ + k - yₙ| ≤ δ₀` for the
closing step from the last vertex `yₙ = y₀₋₁` back to `y₀ + k`. -/
def cyclicDistanceCutLifts (k : ℤ) : Set (Fin (m + 1) → ℝ) :=
  {y | ∀ i, |y i - y (i - 1) + if i = 0 then (k : ℝ) else 0| ≤ δ i}

variable {δ}

@[simp]
theorem mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ} :
    y ∈ cyclicDistanceCutLifts δ k ↔
      ∀ i, |y i - y (i - 1) + if i = 0 then (k : ℝ) else 0| ≤ δ i :=
  Iff.rfl

/-- Membership in the lifts of winding number `k`, step by step: the closing step
`|y₀ - yₙ + k| ≤ δ₀` and the steps `|y_{j+1} - y_j| ≤ δ_{j+1}`. -/
theorem mem_cyclicDistanceCutLifts_iff_zero_and_succ {k : ℤ} {y : Fin (m + 1) → ℝ} :
    y ∈ cyclicDistanceCutLifts δ k ↔
      |y 0 - y (Fin.last m) + k| ≤ δ 0 ∧ ∀ j : Fin m, |y j.succ - y j.castSucc| ≤ δ j.succ := by
  simp only [mem_cyclicDistanceCutLifts, Fin.forall_fin_succ, ↓reduceIte, Fin.zero_sub_one_eq_last,
    Fin.succ_ne_zero, add_zero, Fin.succ_sub_one_eq_castSucc]

/-- The difference of a lift of winding number `k` with cut-offs `δ` from a lift of winding number
`k'` with cut-offs `δ'` is a lift of winding number `k' - k` with cut-offs `δ' + δ`. -/
theorem sub_mem_cyclicDistanceCutLifts {δ' : Fin (m + 1) → ℝ} {k k' : ℤ}
    {y y' : Fin (m + 1) → ℝ} (hy : y ∈ cyclicDistanceCutLifts δ k)
    (hy' : y' ∈ cyclicDistanceCutLifts δ' k') :
    y' - y ∈ cyclicDistanceCutLifts (δ' + δ) (k' - k) := fun i ↦ by
  have h : (y' - y) i - (y' - y) (i - 1) + (if i = 0 then ((k' - k : ℤ) : ℝ) else 0) =
      (y' i - y' (i - 1) + if i = 0 then (k' : ℝ) else 0) -
        (y i - y (i - 1) + if i = 0 then (k : ℝ) else 0) := by
    split_ifs <;> push_cast [Pi.sub_apply] <;> ring
  rw [h, Pi.add_apply]
  exact (abs_sub _ _).trans (add_le_add (hy' i) (hy i))

variable (δ) in
theorem convex_cyclicDistanceCutLifts (k : ℤ) : Convex ℝ (cyclicDistanceCutLifts δ k) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_cyclicDistanceCutLifts] at hy hy' ⊢
  intro i
  set c : ℝ := if i = 0 then (k : ℝ) else 0
  have h : (a • y + b • y') i - (a • y + b • y') (i - 1) + c =
      a * (y i - y (i - 1) + c) + b * (y' i - y' (i - 1) + c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hab.symm
  rw [h]
  calc _ ≤ |a * (y i - y (i - 1) + c)| + |b * (y' i - y' (i - 1) + c)| := abs_add_le _ _
    _ = a * |y i - y (i - 1) + c| + b * |y' i - y' (i - 1) + c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * δ i + b * δ i :=
      add_le_add (mul_le_mul_of_nonneg_left (hy i) ha) (mul_le_mul_of_nonneg_left (hy' i) hb)
    _ = δ i := by rw [← add_mul, hab, one_mul]

variable (δ) in
theorem isClosed_cyclicDistanceCutLifts (k : ℤ) : IsClosed (cyclicDistanceCutLifts δ k) := by
  simp only [cyclicDistanceCutLifts, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

/-- Translating a lift keeps its winding number. -/
theorem add_const_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) (c : ℝ) :
    (fun i ↦ y i + c) ∈ cyclicDistanceCutLifts δ k := fun i ↦ by
  simpa only [add_sub_add_right_eq_sub] using hy i

/-- **Lifts project into the cut.** -/
theorem circleMk_comp_mem_cyclicDistanceCut {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) : circleMk ∘ y ∈ cyclicDistanceCut δ :=
    mem_cyclicDistanceCut.2 fun i ↦ by
  -- The closing step `y₀₋₁ ↦ y₀` is read on the translate `y₀₋₁ - k` of the last vertex.
  have h : circleMk (y (i - 1)) = circleMk (y (i - 1) - if i = 0 then (k : ℝ) else 0) := by
    split_ifs
    · rw [circleMk_sub_intCast]
    · rw [sub_zero]
  rw [comp_apply, comp_apply, h]
  refine (dist_circleMk_circleMk_le _ _).trans (le_of_eq_of_le ?_ (hy i))
  rw [sub_sub_eq_add_sub, add_sub_right_comm]

/-- **Every tuple of the cut lifts**, with some winding number. -/
theorem exists_mem_cyclicDistanceCutLifts {q : Fin (m + 1) → FlatTorus 1}
    (hq : q ∈ cyclicDistanceCut δ) :
    ∃ k : ℤ, ∃ y ∈ cyclicDistanceCutLifts δ k, circleMk ∘ y = q := by
  choose g hg hgd using exists_circleMk_eq_and_abs_sub_eq
  obtain ⟨y₀, hy₀⟩ := circleMk_surjective (q 0)
  -- Lift the vertices one after the other, each at the least distance from the preceding lift.
  let y : Fin (m + 1) → ℝ := fun i ↦
    Fin.induction (motive := fun _ ↦ ℝ) y₀ (fun j yj ↦ g yj (q j.succ)) i
  have hy0 : y 0 = y₀ := Fin.induction_zero _ _
  have hysucc (j : Fin m) : y j.succ = g (y j.castSucc) (q j.succ) := Fin.induction_succ _ _ _
  have hyq : circleMk ∘ y = q := funext fun i ↦ Fin.cases (by rw [comp_apply, hy0, hy₀])
    (fun j ↦ by rw [comp_apply, hysucc, hg]) i
  -- The closing step lands on a lift of `q₀`, which is `y₀ + k` for an integer `k`.
  obtain ⟨k, hk⟩ := circleMk_eq_circleMk_iff.1
    ((hg (y (Fin.last m)) (q 0)).trans (congrFun hyq 0).symm)
  refine ⟨k, y, mem_cyclicDistanceCutLifts_iff_zero_and_succ.2 ⟨?_, fun j ↦ ?_⟩, hyq⟩
  · have h := mem_cyclicDistanceCut.1 hq 0
    rw [Fin.zero_sub_one_eq_last, dist_comm, ← congrFun hyq (Fin.last m), comp_apply,
      ← hgd (y (Fin.last m)) (q 0), hk] at h
    convert h using 2
    ring
  · have h := mem_cyclicDistanceCut.1 hq j.succ
    rw [Fin.succ_sub_one_eq_castSucc, dist_comm, ← congrFun hyq j.castSucc, comp_apply] at h
    rwa [hysucc, hgd]

/-- **Two lifts of one tuple differ by a constant integer**, when every cut-off is less than
`1 / 2`: if `y` and `y'` are lifts of the same tuple of the cut, of any winding numbers, then
`y' = y + n` for a single integer `n`. -/
theorem exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts (hδ : ∀ i, δ i < 1 / 2)
    {k k' : ℤ} {y y' : Fin (m + 1) → ℝ} (hy : y ∈ cyclicDistanceCutLifts δ k)
    (hy' : y' ∈ cyclicDistanceCutLifts δ k') (h : circleMk ∘ y = circleMk ∘ y') :
    ∃ n : ℤ, ∀ i, y' i = y i + n := by
  -- The two lifts differ by integers `nᵢ`.
  choose n hn using fun i ↦ circleMk_eq_circleMk_iff.1 (congrFun h i).symm
  -- They form a lift of winding number `k' - k` with cut-offs `2 δᵢ < 1`, whose steps
  -- `n_{j+1} - n_j` are integers of absolute value `< 1`, so vanish.
  have hyn : y' - y = fun i ↦ (n i : ℝ) := funext fun i ↦ by rw [Pi.sub_apply, hn i]; ring
  have hmem := sub_mem_cyclicDistanceCutLifts hy hy'
  rw [hyn, mem_cyclicDistanceCutLifts_iff_zero_and_succ] at hmem
  have hn0 (i : Fin (m + 1)) : n i = n 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hz : |((n j.succ - n j.castSucc : ℤ) : ℝ)| < 1 := by
        have := hmem.2 j
        push_cast at this ⊢
        rw [Pi.add_apply] at this
        linarith [hδ j.succ]
      have := Int.abs_lt_one_iff.1 (by exact_mod_cast hz)
      omega
  exact ⟨n 0, fun i ↦ by rw [hn i, hn0 i]⟩

/-- **The winding number of a lift is determined by the tuple it lifts**, when every cut-off is
less than `1 / 2`. -/
theorem eq_of_mem_cyclicDistanceCutLifts_of_circleMk_comp_eq (hδ : ∀ i, δ i < 1 / 2)
    {k k' : ℤ} {y y' : Fin (m + 1) → ℝ} (hy : y ∈ cyclicDistanceCutLifts δ k)
    (hy' : y' ∈ cyclicDistanceCutLifts δ k') (h : circleMk ∘ y = circleMk ∘ y') : k = k' := by
  obtain ⟨n, hn⟩ := exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts hδ hy hy' h
  -- The closing step of the lift `y' - y` of winding number `k' - k` is `k' - k`, of absolute
  -- value at most `2 δ₀ < 1`.
  have hmem := (mem_cyclicDistanceCutLifts_iff_zero_and_succ.1
    (sub_mem_cyclicDistanceCutLifts hy hy')).1
  simp only [Pi.sub_apply, Pi.add_apply, hn, add_sub_cancel_left, sub_self, zero_add] at hmem
  have hz : |((k' - k : ℤ) : ℝ)| < 1 := by linarith [hδ 0]
  have := Int.abs_lt_one_iff.1 (by exact_mod_cast hz)
  omega

/-- The winding number of a lift is bounded by the sum of the cut-offs: it is the sum of the
displacements `yᵢ - yᵢ₋₁ (+ k)`, of absolute values at most `δᵢ`. -/
theorem abs_le_sum_of_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) : |(k : ℝ)| ≤ ∑ i, δ i := by
  have hshift : ∑ i, y (i - 1) = ∑ i, y i := Equiv.sum_comp (Equiv.subRight (1 : Fin (m + 1))) y
  have hsum : ∑ i, (y i - y (i - 1) + if i = 0 then (k : ℝ) else 0) = k := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, zero_add,
      Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1)), ite_eq_left (Finset.mem_univ _)]
  rw [← hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hy i)

/-- The vertices of a lift stay within `m ∑ᵢ |δᵢ|` of the first one. -/
private theorem abs_sub_zero_le_of_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) (i : Fin (m + 1)) :
    |y i - y 0| ≤ m * ∑ j, |δ j| := by
  have hB (j : Fin (m + 1)) : δ j ≤ ∑ j, |δ j| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (δ j)) (Finset.mem_univ j))
  have hB0 : 0 ≤ ∑ j, |δ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (δ j)
  suffices h : |y i - y 0| ≤ (i : ℕ) * ∑ j, |δ j| from
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt) hB0)
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hj := (mem_cyclicDistanceCutLifts_iff_zero_and_succ.1 hy).2 j
    calc |y j.succ - y 0| ≤ |y j.succ - y j.castSucc| + |y j.castSucc - y 0| :=
          abs_sub_le _ _ _
      _ ≤ ∑ j, |δ j| + (j.castSucc : ℕ) * ∑ j, |δ j| := add_le_add (hj.trans (hB _)) ih
      _ = (j.succ : ℕ) * ∑ j, |δ j| := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring

variable (δ) in
/-- The lifts of winding number `k` whose first vertex lies in `[0, 1]` form a compact set: the
other vertices stay within `m ∑ᵢ |δᵢ|` of the first. -/
theorem isCompact_cyclicDistanceCutLifts_inter (k : ℤ) :
    IsCompact (cyclicDistanceCutLifts δ k ∩ {y | y 0 ∈ Icc (0 : ℝ) 1}) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_cyclicDistanceCutLifts δ k).inter
      (isClosed_Icc.preimage (continuous_apply 0)))
    ((isBounded_closedBall (x := 0) (r := 1 + m * ∑ j, |δ j|)).subset fun y hy ↦ ?_)
  rw [mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have h0 : |y 0| ≤ 1 := abs_le.2 ⟨by linarith [hy.2.1], hy.2.2⟩
  linarith [abs_sub_abs_le_abs_sub (y i) (y 0),
    abs_sub_zero_le_of_mem_cyclicDistanceCutLifts hy.1 i]

variable (δ) in
/-- **Every tuple with a lift of winding number `k` has one whose first vertex lies in
`[0, 1]`**: translating a lift by the integer `-⌊y₀⌋` keeps its winding number and its image. -/
theorem image_cyclicDistanceCutLifts_inter (k : ℤ) :
    (circleMk ∘ ·) '' (cyclicDistanceCutLifts δ k ∩ {y | y 0 ∈ Icc (0 : ℝ) 1}) =
      (circleMk ∘ ·) '' cyclicDistanceCutLifts δ k := by
  refine Subset.antisymm (image_mono inter_subset_left) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨fun i ↦ y i + (-⌊y 0⌋ : ℤ), ⟨add_const_mem_cyclicDistanceCutLifts hy _, ?_⟩, ?_⟩
  · simp only [Int.cast_neg, mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [Int.floor_le (y 0), Int.lt_floor_add_one (y 0)]
  · funext i
    simp only [comp_apply, circleMk_add_intCast]

/-- The tuples of the cut with a lift of winding number `k` form a closed set: they are the images
of the compact set of lifts with `y₀ ∈ [0, 1]`. -/
private theorem isClosed_image_cyclicDistanceCutLifts (k : ℤ) :
    IsClosed ((circleMk ∘ ·) '' cyclicDistanceCutLifts δ k) := by
  rw [← image_cyclicDistanceCutLifts_inter δ k]
  exact ((isCompact_cyclicDistanceCutLifts_inter δ k).image (by fun_prop)).isClosed

/-! ### The winding number -/

/-- **The winding number of a tuple of the distance cut** of the flat circle: the integer `k` of
a lift of winding number `k` (`TauCeti.FlatTorus.cyclicDistanceCutLifts`), the total displacement
of the closed polygon through the tuple. It is well defined when every cut-off is less than
`1 / 2` (`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`). -/
def cyclicDistanceCutWinding (q : cyclicDistanceCut (X := FlatTorus 1) δ) : ℤ :=
  (exists_mem_cyclicDistanceCutLifts q.property).choose

theorem exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding
    (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    ∃ y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q), circleMk ∘ y = q :=
  (exists_mem_cyclicDistanceCutLifts q.property).choose_spec

/-- **The winding number is the integer of any lift**, when every cut-off is less than `1 / 2`. -/
theorem cyclicDistanceCutWinding_eq_iff (hδ : ∀ i, δ i < 1 / 2)
    {q : cyclicDistanceCut (X := FlatTorus 1) δ} {k : ℤ} :
    cyclicDistanceCutWinding q = k ↔ ∃ y ∈ cyclicDistanceCutLifts δ k, circleMk ∘ y = q := by
  obtain ⟨y, hy, hyq⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  refine ⟨fun h ↦ h ▸ ⟨y, hy, hyq⟩, fun ⟨y', hy', hy'q⟩ ↦ ?_⟩
  exact eq_of_mem_cyclicDistanceCutLifts_of_circleMk_comp_eq hδ hy hy' (hyq.trans hy'q.symm)

/-- The winding number of a tuple of the cut is bounded by the sum of the cut-offs. -/
theorem abs_cyclicDistanceCutWinding_le (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    |(cyclicDistanceCutWinding q : ℝ)| ≤ ∑ i, δ i :=
  let ⟨_, hy, _⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  abs_le_sum_of_mem_cyclicDistanceCutLifts hy

/-- **The winding number is continuous on the cut**, when every cut-off is less than `1 / 2`: the
tuples of any other winding number form finitely many closed sets. -/
theorem continuous_cyclicDistanceCutWinding (hδ : ∀ i, δ i < 1 / 2) :
    Continuous (cyclicDistanceCutWinding (δ := δ)) := by
  refine continuous_discrete_rng.2 fun k ↦ ?_
  have hfin : {k' : ℤ | k' ≠ k ∧ |(k' : ℝ)| ≤ ∑ i, δ i}.Finite := by
    refine (finite_Icc (-⌈∑ i, δ i⌉) ⌈∑ i, δ i⌉).subset fun k' hk' ↦ ?_
    have h := (abs_le.1 hk'.2)
    constructor
    · rw [neg_le, ← Int.cast_le (R := ℝ), Int.cast_neg]
      exact (neg_le.1 h.1).trans (Int.le_ceil _)
    · rw [← Int.cast_le (R := ℝ)]
      exact h.2.trans (Int.le_ceil _)
  have hset : (cyclicDistanceCutWinding (δ := δ) ⁻¹' {k})ᶜ =
      ⋃ k' ∈ {k' : ℤ | k' ≠ k ∧ |(k' : ℝ)| ≤ ∑ i, δ i},
        Subtype.val ⁻¹' ((circleMk ∘ ·) '' cyclicDistanceCutLifts δ k') := by
    ext q
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      mem_image, exists_prop]
    constructor
    · intro hq
      exact ⟨_, ⟨hq, abs_cyclicDistanceCutWinding_le q⟩,
        exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q⟩
    · rintro ⟨k', ⟨hk', -⟩, hq⟩
      rwa [(cyclicDistanceCutWinding_eq_iff hδ).2 hq]
  rw [← isClosed_compl_iff, hset]
  exact hfin.isClosed_biUnion fun k' _ ↦
    (isClosed_image_cyclicDistanceCutLifts k').preimage continuous_subtypeVal

/-- **Two tuples of the cut are joined in the cut exactly when they have the same winding
number**, when every cut-off is less than `1 / 2`. -/
theorem joinedIn_cyclicDistanceCut_iff (hδ : ∀ i, δ i < 1 / 2) {q q' : Fin (m + 1) → FlatTorus 1}
    (hq : q ∈ cyclicDistanceCut δ) (hq' : q' ∈ cyclicDistanceCut δ) :
    JoinedIn (cyclicDistanceCut δ) q q' ↔
      cyclicDistanceCutWinding ⟨q, hq⟩ = cyclicDistanceCutWinding ⟨q', hq'⟩ := by
  constructor
  · -- The winding number is constant along a path in the cut.
    intro h
    obtain ⟨p⟩ := (joinedIn_iff_joined hq hq').1 h
    have := ((continuous_cyclicDistanceCutWinding hδ).comp
      p.continuous).isConst_of_preconnectedSpace 0 1
    simpa only [comp_apply, Path.source, Path.target] using this
  · -- Tuples of equal winding number are joined through the convex set of lifts.
    intro h
    obtain ⟨y, hy, rfl⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding ⟨q, hq⟩
    obtain ⟨y', hy', hy'q⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding ⟨q', hq'⟩
    rw [← h] at hy'
    simp only at hy'q
    rw [← hy'q]
    refine (((convex_cyclicDistanceCutLifts δ _).isPathConnected ⟨y, hy⟩).joinedIn y hy y'
      hy').map (f := (circleMk ∘ ·)) (by fun_prop) |>.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact circleMk_comp_mem_cyclicDistanceCut hz

/-- **The path component of a tuple of the cut consists of the tuples of the same winding
number**, when every cut-off is less than `1 / 2`. -/
theorem mem_pathComponent_iff_cyclicDistanceCutWinding_eq (hδ : ∀ i, δ i < 1 / 2)
    {q x : cyclicDistanceCut (X := FlatTorus 1) δ} :
    x ∈ pathComponent q ↔ cyclicDistanceCutWinding x = cyclicDistanceCutWinding q :=
  (joinedIn_iff_joined q.property x.property).symm.trans <|
    (joinedIn_cyclicDistanceCut_iff hδ q.property x.property).trans eq_comm

/-! ### The winding numbers that occur -/

/-- **The winding numbers that occur** are the integers `k` with `|k| ≤ ∑ᵢ δᵢ`, when the cut-offs
are nonnegative and less than `1 / 2`. -/
theorem exists_cyclicDistanceCutWinding_eq_iff (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2)
    (k : ℤ) :
    (∃ q : cyclicDistanceCut (X := FlatTorus 1) δ, cyclicDistanceCutWinding q = k) ↔
      |(k : ℝ)| ≤ ∑ i, δ i := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ abs_cyclicDistanceCutWinding_le q, fun hk ↦ ?_⟩
  -- Every step of the lift is the fraction `k / ∑ δ` of its cut-off, of absolute value `≤ 1`.
  have hS : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ ↦ hδ0 i
  have hkS : |(k : ℝ) / ∑ i, δ i| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hS]
    exact div_le_one_of_le₀ hk hS
  have hstep (i : Fin (m + 1)) : |(k : ℝ) / (∑ i, δ i) * δ i| ≤ δ i := by
    rw [abs_mul, abs_of_nonneg (hδ0 i)]
    exact mul_le_of_le_one_left (hδ0 i) hkS
  -- If `∑ δ = 0`, then `k = 0`, so `k / ∑ δ * ∑ δ = k` in every case.
  have hkSS : (k : ℝ) / (∑ i, δ i) * ∑ i, δ i = k := by
    rcases hS.eq_or_lt with hS0 | hS0
    · have hk0 : (k : ℝ) = 0 := abs_nonpos_iff.1 (hS0 ▸ hk)
      rw [hk0, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ hS0.ne'
  -- The lift climbs by the fraction `k / ∑ δ` of the partial sums `∑_{0 < l ≤ i} δ_l`.
  let y : Fin (m + 1) → ℝ := fun i ↦ k / (∑ i, δ i) * Fin.partialSum (fun j ↦ δ j.succ) i
  have hlast : Fin.partialSum (fun j ↦ δ j.succ) (Fin.last m) = ∑ i, δ i - δ 0 := by
    rw [Fin.partialSum_last, Fin.sum_univ_succ (f := δ), add_sub_cancel_left]
  have hy : y ∈ cyclicDistanceCutLifts δ k := by
    refine mem_cyclicDistanceCutLifts_iff_zero_and_succ.2 ⟨?_, fun j ↦ ?_⟩
    · convert hstep 0 using 2
      simp only [y, Fin.partialSum_zero, hlast]
      linear_combination -hkSS
    · convert hstep j.succ using 2
      simp only [y, Fin.partialSum_succ]
      ring
  exact ⟨⟨_, circleMk_comp_mem_cyclicDistanceCut hy⟩,
    (cyclicDistanceCutWinding_eq_iff hδ).2 ⟨y, hy, rfl⟩⟩

/-- The winding number of a path component of the cut. -/
private def zerothHomotopyWinding (hδ : ∀ i, δ i < 1 / 2) :
    ZerothHomotopy (cyclicDistanceCut (X := FlatTorus 1) δ) → {k : ℤ // |(k : ℝ)| ≤ ∑ i, δ i} :=
  ZerothHomotopy.lift (fun q ↦ ⟨cyclicDistanceCutWinding q, abs_cyclicDistanceCutWinding_le q⟩)
    fun q q' p ↦ Subtype.ext <| (joinedIn_cyclicDistanceCut_iff hδ q.property q'.property).1 <|
      (joinedIn_iff_joined q.property q'.property).2 ⟨p⟩

private theorem bijective_zerothHomotopyWinding (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2) :
    Bijective (zerothHomotopyWinding hδ) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · induction a with | mk q =>
    induction b with | mk q' =>
    simp only [zerothHomotopyWinding, ZerothHomotopy.lift_mk, Subtype.mk.injEq] at hab
    exact ZerothHomotopy.sound ((joinedIn_iff_joined q.property q'.property).1
      ((joinedIn_cyclicDistanceCut_iff hδ q.property q'.property).2 hab)).somePath
  · obtain ⟨q, hq⟩ := (exists_cyclicDistanceCutWinding_eq_iff hδ0 hδ k).2 hk
    exact ⟨ZerothHomotopy.mk q, Subtype.ext hq⟩

/-- **The path components of the distance cut of the flat circle** are indexed by the winding
numbers `k` with `|k| ≤ ∑ᵢ δᵢ`, when the cut-offs are nonnegative and less than `1 / 2`. -/
def cyclicDistanceCutZerothHomotopyEquiv (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2) :
    ZerothHomotopy (cyclicDistanceCut (X := FlatTorus 1) δ) ≃
      {k : ℤ // |(k : ℝ)| ≤ ∑ i, δ i} :=
  Equiv.ofBijective _ (bijective_zerothHomotopyWinding hδ0 hδ)

@[simp]
theorem cyclicDistanceCutZerothHomotopyEquiv_mk (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2)
    (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    (cyclicDistanceCutZerothHomotopyEquiv hδ0 hδ (ZerothHomotopy.mk q) : ℤ) =
      cyclicDistanceCutWinding q := by
  rw [cyclicDistanceCutZerothHomotopyEquiv, Equiv.ofBijective_apply, zerothHomotopyWinding,
    ZerothHomotopy.lift_mk]

/-! ### Repeating the first vertex keeps the winding number -/

section RepeatFirst

variable {δ' : Fin (m + 2) → ℝ}

/-- Repeating the first vertex of a lift of winding number `k` gives a lift of winding number `k`,
for cut-offs with `δ 0 ≤ δ' 0`, `0 ≤ δ' 1` and `δ i ≤ δ' (i + 1)` for every `i ≠ 0`. -/
theorem cons_mem_cyclicDistanceCutLifts (h₀ : δ 0 ≤ δ' 0) (h₁ : 0 ≤ δ' 1)
    (h : ∀ i : Fin m, δ i.succ ≤ δ' i.succ.succ) {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) :
    (Fin.cons (y 0) y : Fin (m + 2) → ℝ) ∈ cyclicDistanceCutLifts δ' k := by
  rw [mem_cyclicDistanceCutLifts_iff_zero_and_succ] at hy ⊢
  refine ⟨?_, fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j⟩
  · rw [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    exact hy.1.trans h₀
  · rw [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, sub_self, abs_zero,
      Fin.succ_zero_eq_one]
    exact h₁
  · rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
    exact (hy.2 i).trans (h i)

/-- **Repeating the first vertex keeps the winding number**, when every new cut-off is less than
`1 / 2`. -/
theorem cyclicDistanceCutWinding_cyclicDistanceCutRepeatFirst (hδ' : ∀ i, δ' i < 1 / 2)
    (h₀ : δ 0 ≤ δ' 0) (h₁ : 0 ≤ δ' 1) (h : ∀ i : Fin m, δ i.succ ≤ δ' i.succ.succ)
    (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    cyclicDistanceCutWinding (cyclicDistanceCutRepeatFirst h₀ h₁ h q) =
      cyclicDistanceCutWinding q := by
  obtain ⟨y, hy, hyq⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  refine (cyclicDistanceCutWinding_eq_iff hδ').2
    ⟨_, cons_mem_cyclicDistanceCutLifts h₀ h₁ h hy, ?_⟩
  have h0 : circleMk (y 0) = q.val 0 := congrFun hyq 0
  rw [coe_cyclicDistanceCutRepeatFirst_apply, Fin.comp_cons, hyq, h0]

end RepeatFirst

open CategoryTheory in
/-- **The maps of the sequence of distance cuts keep the winding number**, when every cut-off is
less than `1 / 2`: they repeat the first vertex. -/
theorem cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map {δ : (n : ℕ) → Fin (n + 1) → ℝ}
    (h0 : 0 ≤ δ 0 0) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) (hhalf : ∀ n i, δ n i < 1 / 2)
    {n m : ℕ} (f : n ⟶ m)
    (q : cyclicDistanceCut (X := FlatTorus 1) (δ n)) :
    cyclicDistanceCutWinding (((cyclicDistanceCutFunctor (FlatTorus 1) h0 hδ).map f).hom q) =
      cyclicDistanceCutWinding q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right n k))]
  clear f
  induction k with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right n 0)) (𝟙 n), CategoryTheory.Functor.map_id,
      TopCat.hom_id, ContinuousMap.id_apply]
  | succ k ih =>
    -- The map to the stage `n + k + 1` is the map to the stage `n + k` followed by `ιⁿ⁺ᵏ`.
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right n (k + 1)))
      (homOfLE (Nat.le_add_right n k) ≫ homOfLE (Nat.le_add_right (n + k) 1)),
      Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply,
      cyclicDistanceCutFunctor_map_homOfLE_succ _ h0 hδ (n + k) (hδ (n + k) 0 0)
        (h0.trans (cutoff_le_of_forall_le_succ_of_lt hδ (n + k).succ_pos 0 1))
        fun i ↦ hδ (n + k) i.succ i.succ.succ,
      cyclicDistanceCutWinding_cyclicDistanceCutRepeatFirst (hhalf _), ih]

end TauCeti.FlatTorus
