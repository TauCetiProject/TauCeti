/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Combinatorics.Enumerative.StarsAndBars

/-!
# Enumeration of plane forests

This module counts unlabelled plane forests with a prescribed number of trees and vertices: for
`r ≤ n`, `n` times the number of forests of `r` trees with `n` vertices is
`r * Nat.choose (2 * n - r - 1) (n - 1)`.

The proof is a double count of the pairs `(w, i)` of a word `w` of length `n` with
`w.sum + r = n` and an index `i < n` such that `w.rotate i` is a forest code for `r`. The cycle
lemma `List.card_filter_isForestCode_rotate` gives `r` such indices for each word; it counts
indices, not distinct rotated words. Rotating back identifies the pairs with the pairs (forest
code, index), so each code is counted `n` times, and codes are the degree words of forests by
`List.isForestCode_iff_existsUnique`. Stars and bars (`List.card_length_sum_eq_choose`) counts
the words. The double count holds for words restricted by any predicate invariant under rotation,
such as a prescribed number of vertices with each number of children.

## Main results

* `TauCeti.PlaneForest.mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate`: the
  double count, restricted by a rotation-invariant predicate on degree words.
* `TauCeti.PlaneForest.mul_card_planeForest_size_eq_mul_card_length_sum`: the double count.
* `TauCeti.PlaneForest.mul_card_planeForest_size`: the number of plane forests of `r` trees with
  `n` vertices.

## References

* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006):
  the cycle lemma, Lemma 6.1, p. 123; the coding of forests by walks, Lemma 6.3, p. 128; and the
  number of plane forests of `k` trees with `n` vertices, (6.27), p. 131.
-/
public section

namespace TauCeti.PlaneForest

private lemma forestCountFiniteWords (r n : ℕ) (P : List ℕ → Prop) :
    Finite {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} := by
  classical
  let f : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} → (Fin n → Fin (n + 1)) :=
    fun w i ↦ ⟨w.val[i.val]'(w.property.1.symm ▸ i.isLt), by
      have hle : w.val[i.val]'(w.property.1.symm ▸ i.isLt) ≤ w.val.sum :=
        List.le_sum_of_mem (List.getElem_mem _)
      omega⟩
  apply Finite.of_injective f
  intro w v h
  apply Subtype.ext
  apply List.ext_getElem (by rw [w.property.1, v.property.1])
  intro i hiw _hiv
  have hi : i < n := by omega
  have hfun := congrArg Fin.val (congrFun h ⟨i, hi⟩)
  simpa only [f, Fin.val_mk] using hfun

private def forestCountRotateEquiv {r n : ℕ} (P : List ℕ → Prop)
    (hP : ∀ w i, P (w.rotate i) ↔ P w) :
    {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
        (p.1.val.rotate p.2).IsForestCode r} ≃
      {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} × Fin n where
  toFun p :=
    ⟨⟨p.val.1.val.rotate p.val.2, by
      refine ⟨?_, p.property, (hP _ _).2 p.val.1.property.2.2⟩
      simpa only [List.length_rotate] using p.val.1.property.1⟩, p.val.2⟩
  invFun q :=
    ⟨⟨⟨q.1.val.rotate (n - q.2.val), by
      refine ⟨?_, ?_, (hP _ _).2 q.1.property.2.2⟩
      · simpa only [List.length_rotate] using q.1.property.1
      · rw [(List.rotate_perm _ _).sum_eq, q.1.property.2.1.sum_add_eq_length,
          q.1.property.1]⟩, q.2⟩, by
        dsimp only
        rw [List.rotate_rotate, Nat.sub_add_cancel q.2.isLt.le,
          (congrArg (List.rotate q.1.val) q.1.property.1.symm).trans (List.rotate_length _)]
        exact q.1.property.2.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [List.rotate_rotate, Nat.add_sub_of_le p.val.2.isLt.le]
      exact (congrArg (List.rotate p.val.1.val) p.val.1.property.1.symm).trans
        (List.rotate_length _)
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [List.rotate_rotate, Nat.sub_add_cancel q.2.isLt.le]
      exact (congrArg (List.rotate q.1.val) q.1.property.1.symm).trans
        (List.rotate_length _)
    · rfl

private def forestCountCodeEquiv {r n : ℕ} (P : List ℕ → Prop) :
    {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} ≃
      {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} where
  toFun c := ⟨c.val.toPlaneForest, by
    have hc := c.property.2.1
    refine ⟨hc.length_toPlaneForest, ?_, ?_⟩
    · rw [← PlaneForest.length_degrees, hc.degrees_toPlaneForest, c.property.1]
    · rw [hc.degrees_toPlaneForest]
      exact c.property.2.2⟩
  invFun f := ⟨f.val.degrees, by
    refine ⟨?_, ?_, f.property.2.2⟩
    · rw [PlaneForest.length_degrees, f.property.2.1]
    · simpa only [f.property.1] using f.val.isForestCode_degrees⟩
  left_inv c := Subtype.ext c.property.2.1.degrees_toPlaneForest
  right_inv f := Subtype.ext (PlaneForest.toPlaneForest_degrees f.val)

/-- The rotation double count, refined by a predicate on degree words that is invariant under
rotation. The index `i < n` is counted even when different indices give the same rotated word.
No positivity or size hypothesis is needed; at `n = 0` both sides vanish. -/
theorem mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate {r n : ℕ}
    (P : List ℕ → Prop) (hP : ∀ w i, P (w.rotate i) ↔ P w) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} =
      r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} := by
  classical
  let _ : Finite {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} :=
    forestCountFiniteWords r n P
  let _ := Fintype.ofFinite {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w}
  have hrot :
      Nat.card {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
          (p.1.val.rotate p.2).IsForestCode r} =
        n * Nat.card {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} := by
    calc
      _ = Nat.card ({c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} × Fin n) :=
        Nat.card_congr (forestCountRotateEquiv P hP)
      _ = _ := by rw [Nat.card_prod, Nat.card_fin, Nat.mul_comm]
  have hcycle :
      Nat.card {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
          (p.1.val.rotate p.2).IsForestCode r} =
        r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} := by
    calc
      _ = Nat.card (Σ w : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w},
          {i : Fin n // (w.val.rotate i).IsForestCode r}) :=
        Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype _)
      _ = ∑ w : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w},
          Nat.card {i : Fin n // (w.val.rotate i).IsForestCode r} := Nat.card_sigma
      _ = ∑ _w : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w}, r := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
          Finset.sum_filter, Fin.sum_univ_eq_sum_range
            (fun i : ℕ ↦ if (w.val.rotate i).IsForestCode r then 1 else 0) n,
          ← Finset.sum_filter,
          ← Finset.card_eq_sum_ones]
        have h := List.card_filter_isForestCode_rotate
          (by rw [w.property.1]; exact w.property.2.1)
        rw [w.property.1] at h
        exact h
      _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  have hforest :
      Nat.card {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} =
        Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} :=
    Nat.card_congr (forestCountCodeEquiv P)
  rw [← hforest, ← hrot]
  exact hcycle

/-- Forests of `r` trees with `n` vertices are related to degree words of length `n` and sum
`n - r` by the rotation double count. This unconditional form includes `r = 0` and `n = 0`. -/
theorem mul_card_planeForest_size_eq_mul_card_length_sum (r n : ℕ) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
      r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n} := by
  simpa only [and_true] using
    mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate (r := r) (n := n)
      (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)

/-- There are `(r / n) * C(2 * n - r - 1, n - 1)` plane forests of `r` trees with `n` vertices,
in the multiplied form which avoids division and casts. At `r = 0` both sides vanish; `r ≤ n`
is necessary for the binomial expression when `r > 0`. -/
theorem mul_card_planeForest_size {r n : ℕ} (hrn : r ≤ n) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
      r * Nat.choose (2 * n - r - 1) (n - 1) := by
  rw [mul_card_planeForest_size_eq_mul_card_length_sum]
  congr 1
  calc
    _ = Nat.card {w : List ℕ // w.length = n ∧ w.sum = n - r} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun w ↦ by
        constructor <;> rintro ⟨hl, hs⟩ <;> exact ⟨hl, by omega⟩
    _ = Nat.choose (n + (n - r) - 1) (n - r) := List.card_length_sum_eq_choose n (n - r)
    _ = Nat.choose (2 * n - r - 1) (n - r) := by congr 2; omega
    _ = Nat.choose (2 * n - r - 1) (n - 1) := by
      apply Nat.choose_symm_of_eq_add
      omega

end TauCeti.PlaneForest
