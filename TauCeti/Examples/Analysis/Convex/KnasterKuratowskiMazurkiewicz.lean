/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.KnasterKuratowskiMazurkiewicz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Examples: the hypotheses of the intersection theorems are needed

The lemma of Knaster, Kuratowski and Mazurkiewicz (`TauCeti.knaster_kuratowski_mazurkiewicz`),
Fan's form of it (`TauCeti.fan_kkm`) and Ky Fan's minimax inequality
(`TauCeti.kyFan_minimax_inequality`) fail on the real line when certain hypotheses are dropped:

* Closed sets are needed in the lemma: the points `0, 1` with `F 0 = [0, 1/2)` and
  `F 1 = [1/2, 1]` satisfy the covering hypothesis, and `F 0 ∩ F 1 = ∅`.
* A nonempty index type is needed in the lemma: the convex hull of no points is empty.
* A compact set is needed in Fan's form: the closed sets `F n = [n, ∞)` indexed by the natural
  numbers satisfy the covering hypothesis and have no common point.
* Quasiconcavity is needed in Ky Fan's inequality: on `K = [0, 1]`, the continuous function
  `f x y = |x - y|` vanishes on the diagonal, and no `y ∈ K` has `f x y ≤ 0` for all `x ∈ K`.
* Lower semicontinuity is needed in Ky Fan's inequality: on `K = [0, 1]`, let `T y = 1` for
  `y ≤ 1/2` and `T y = 0` otherwise. Then `f x y = (y - T y)² - (x - T y)²` is concave in `x` and
  vanishes on the diagonal, while `f (T y) y = (y - T y)² > 0` for every `y ∈ K`, since `T` has no
  fixed point.
* Compactness is needed in Ky Fan's inequality: on `K = [0, ∞)`, the function `f x y = x - y` is
  continuous, increasing in `x` and zero on the diagonal, and `f (y + 1) y = 1`.

## Main results

* `TauCeti.not_forall_exists_forall_mem_of_convexHull_image_subset`: closedness is needed in the
  lemma of Knaster, Kuratowski and Mazurkiewicz.
* `TauCeti.not_forall_exists_forall_mem_of_isClosed_of_convexHull_image_subset`: a nonempty index
  type is needed there.
* `TauCeti.not_forall_iInter_nonempty_of_isClosed_of_convexHull_subset`: compactness is needed in
  Fan's form.
* `TauCeti.not_forall_exists_forall_nonpos_of_lowerSemicontinuousOn`: quasiconcavity is needed in
  Ky Fan's inequality.
* `TauCeti.not_forall_exists_forall_nonpos_of_quasiconcaveOn`: lower semicontinuity is needed
  there.
* `TauCeti.not_forall_exists_forall_nonpos_of_lowerSemicontinuousOn_of_quasiconcaveOn`:
  compactness is needed there.

## References

* Kim C. Border, *Fixed point theory*, lecture notes, Caltech: Theorem 2.1 and Corollaries 2.3
  and 2.5 (p. 5).
* K. Fan, *A minimax inequality and applications*, in *Inequalities III*, Academic Press, 1972,
  103–113.
-/

public section

open Set

namespace TauCeti

/-- **Closed sets are needed in the lemma of Knaster, Kuratowski and Mazurkiewicz.** The points
`a 0 = 0` and `a 1 = 1` of `ℝ` with `F 0 = [0, 1/2)` and `F 1 = [1/2, 1]` satisfy the covering
hypothesis of `TauCeti.knaster_kuratowski_mazurkiewicz`, but no point lies in both sets; here
`F 0` is not closed. -/
theorem not_forall_exists_forall_mem_of_convexHull_image_subset :
    ¬ ∀ (a : Fin 2 → ℝ) (F : Fin 2 → Set ℝ),
      (∀ A : Set (Fin 2), convexHull ℝ (a '' A) ⊆ ⋃ i ∈ A, F i) →
        ∃ x ∈ convexHull ℝ (range a), ∀ i, x ∈ F i := by
  intro h
  let a : Fin 2 → ℝ := ![0, 1]
  -- If the index `i` is missing from `A`, the hull of `a '' A` is at most the other point.
  have hmiss (A : Set (Fin 2)) (i : Fin 2) (hi : i ∉ A) {y : ℝ}
      (hy : y ∈ convexHull ℝ (a '' A)) : y = a (1 - i) := by
    refine mem_singleton_iff.1 (convexHull_min ?_ (convex_singleton (a (1 - i))) hy)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hrange (A : Set (Fin 2)) {y : ℝ} (hy : y ∈ convexHull ℝ (a '' A)) : y ∈ Icc 0 1 := by
    refine convexHull_min ?_ (convex_Icc 0 1) hy
    rintro _ ⟨j, -, rfl⟩
    fin_cases j <;> simp [a]
  obtain ⟨x, -, hx⟩ := h a ![Ico 0 (1 / 2), Icc (1 / 2) 1] fun A y hy ↦ by
    have hy01 := hrange A hy
    rw [mem_iUnion₂]
    rcases lt_or_ge y (1 / 2) with hy2 | hy2
    · by_cases h0 : (0 : Fin 2) ∈ A
      · exact ⟨0, h0, by simpa using ⟨hy01.1, by linarith⟩⟩
      · have := hmiss A 0 h0 hy
        simp [a] at this
        linarith
    · by_cases h1 : (1 : Fin 2) ∈ A
      · exact ⟨1, h1, by simpa using ⟨by linarith, hy01.2⟩⟩
      · have := hmiss A 1 h1 hy
        simp [a] at this
        linarith
  have h0 := hx 0
  have h1 := hx 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ico, mem_Icc] at h0 h1
  linarith [h0.2, h1.1]

/-- **A nonempty index type is needed in the lemma of Knaster, Kuratowski and Mazurkiewicz.**
For an empty index type the closedness and covering hypotheses of
`TauCeti.knaster_kuratowski_mazurkiewicz` hold, but the convex hull of no points is empty. -/
theorem not_forall_exists_forall_mem_of_isClosed_of_convexHull_image_subset :
    ¬ ∀ (ι : Type) [Finite ι] (a : ι → ℝ) (F : ι → Set ℝ), (∀ i, IsClosed (F i)) →
      (∀ A : Set ι, convexHull ℝ (a '' A) ⊆ ⋃ i ∈ A, F i) →
        ∃ x ∈ convexHull ℝ (range a), ∀ i, x ∈ F i := by
  intro h
  obtain ⟨x, hx, -⟩ := h Empty Empty.elim Empty.elim (fun i ↦ i.elim) fun A ↦ by
    simp [eq_empty_of_isEmpty A]
  simp [range_eq_empty] at hx

/-- **A compact set is needed in Fan's form of the lemma of Knaster, Kuratowski and
Mazurkiewicz.** The closed half-lines `F n = [n, ∞)`, indexed by the natural numbers in `ℝ`,
satisfy the covering hypothesis of `TauCeti.fan_kkm`, since the convex hull of finitely many
natural numbers lies above the least of them; but they have no common point, and none of them is
compact. -/
theorem not_forall_iInter_nonempty_of_isClosed_of_convexHull_subset :
    ¬ ∀ (X : Set ℝ) (F : ℝ → Set ℝ), (∀ x ∈ X, IsClosed (F x)) →
      (∀ t ⊆ X, t.Finite → convexHull ℝ t ⊆ ⋃ x ∈ t, F x) → (⋂ x ∈ X, F x).Nonempty := by
  intro h
  obtain ⟨y, hy⟩ := h (range ((↑) : ℕ → ℝ)) Ici (fun _ _ ↦ isClosed_Ici) fun t _ htf y hy ↦ by
    have htne : t.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨y, hy⟩
    obtain ⟨m, hm, hmin⟩ := exists_min_image t id htf htne
    exact mem_iUnion₂.2 ⟨m, hm, convexHull_min (fun x hx ↦ mem_Ici.2 (hmin x hx)) (convex_Ici m) hy⟩
  obtain ⟨n, hn⟩ := exists_nat_gt y
  exact (mem_Ici.1 (mem_iInter₂.1 hy n ⟨n, rfl⟩)).not_gt hn

/-- **Quasiconcavity is needed in Ky Fan's minimax inequality.** On `[0, 1]`, the function
`f x y = |x - y|` is continuous in `y` and vanishes on the diagonal, but no `y ∈ [0, 1]` has
`f x y ≤ 0` for every `x ∈ [0, 1]`; it is not quasiconcave in `x`, as
`TauCeti.kyFan_minimax_inequality` requires. -/
theorem not_forall_exists_forall_nonpos_of_lowerSemicontinuousOn :
    ¬ ∀ f : ℝ → ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, LowerSemicontinuousOn (f x) (Icc 0 1)) →
      (∀ x ∈ Icc (0 : ℝ) 1, f x x ≤ 0) → ∃ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, f x y ≤ 0 := by
  intro h
  obtain ⟨y, -, hle⟩ := h (fun x y ↦ |x - y|)
    (fun x _ ↦ (continuous_const.sub continuous_id).abs.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ ↦ by simp)
  -- The farther endpoint of `[0, 1]` is at distance at least `1 / 2` from `y`.
  rcases le_or_gt y (1 / 2) with hy2 | hy2
  · have := hle 1 (right_mem_Icc.2 zero_le_one)
    rw [abs_nonpos_iff] at this
    linarith
  · have := hle 0 (left_mem_Icc.2 zero_le_one)
    rw [abs_nonpos_iff] at this
    linarith

/-- **Lower semicontinuity is needed in Ky Fan's minimax inequality.** On `[0, 1]`, let `T y = 1`
for `y ≤ 1/2` and `T y = 0` otherwise. The function `f x y = (y - T y)² - (x - T y)²` is concave,
hence quasiconcave, in `x` and vanishes on the diagonal, but `f (T y) y = (y - T y)² > 0` for every
`y ∈ [0, 1]`, since `T` has no fixed point. For `x > 1/2` (e.g. `x = 1`), `f x` is not lower
semicontinuous at `y = 1/2`, as `TauCeti.kyFan_minimax_inequality` requires. -/
theorem not_forall_exists_forall_nonpos_of_quasiconcaveOn :
    ¬ ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ Icc (0 : ℝ) 1, QuasiconcaveOn ℝ (Icc 0 1) fun x ↦ f x y) →
      (∀ x ∈ Icc (0 : ℝ) 1, f x x ≤ 0) → ∃ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, f x y ≤ 0 := by
  intro h
  let T : ℝ → ℝ := fun y ↦ if y ≤ 1 / 2 then 1 else 0
  have hT (y : ℝ) : T y ∈ Icc (0 : ℝ) 1 := by
    simp only [T]
    split_ifs <;> simp
  obtain ⟨y, -, hle⟩ := h (fun x y ↦ (y - T y) ^ 2 - (x - T y) ^ 2) (fun y _ ↦ by
      refine ConcaveOn.quasiconcaveOn ⟨convex_Icc 0 1, fun x _ z _ a b ha hb hab ↦ ?_⟩
      obtain rfl : b = 1 - a := by linarith
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - z)])
    (fun x _ ↦ by simp)
  -- Testing at `x = T y` forces `y = T y`.
  have hsq : (y - T y) ^ 2 = 0 := by nlinarith [hle (T y) (hT y), sq_nonneg (y - T y)]
  have hy : y = T y := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
  simp only [T] at hy
  split_ifs at hy with h2 <;> linarith

/-- **Compactness is needed in Ky Fan's minimax inequality.** On the closed half-line
`K = [0, ∞)`, the function `f x y = x - y` is continuous in `y`, increasing and so quasiconcave in
`x`, and zero on the diagonal, but `f (y + 1) y = 1 > 0` for every `y ∈ K`. Here `K` is nonempty
and convex but not compact, as `TauCeti.kyFan_minimax_inequality` requires. -/
theorem not_forall_exists_forall_nonpos_of_lowerSemicontinuousOn_of_quasiconcaveOn :
    ¬ ∀ (K : Set ℝ) (f : ℝ → ℝ → ℝ), K.Nonempty → (∀ x ∈ K, LowerSemicontinuousOn (f x) K) →
      (∀ y ∈ K, QuasiconcaveOn ℝ K fun x ↦ f x y) → (∀ x ∈ K, f x x ≤ 0) →
        ∃ y ∈ K, ∀ x ∈ K, f x y ≤ 0 := by
  intro h
  obtain ⟨y, hy, hle⟩ := h (Ici 0) (fun x y ↦ x - y) nonempty_Ici
    (fun x _ ↦ (continuous_const.sub continuous_id).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ MonotoneOn.quasiconcaveOn (fun _ _ _ _ hxz ↦ by simpa using hxz) (convex_Ici 0))
    (fun x _ ↦ by simp)
  have := hle (y + 1) (mem_Ici.2 (by linarith [mem_Ici.1 hy]))
  linarith

end TauCeti
