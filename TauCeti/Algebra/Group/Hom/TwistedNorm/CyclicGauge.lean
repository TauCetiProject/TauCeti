/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Normalizing a cyclic tuple by a based gauge

Let `σ` be an endomorphism of a group `H`. A tuple `b : Fin (n + 1) → H` is gauged by
`g : Fin (n + 1) → H` to the tuple `i ↦ g i * b i * (σ (g (i + 1)))⁻¹`, where the index `i + 1`
wraps around from the last position to the first. This file shows that a unique gauge with
`g 0 = 1` brings `b` to the tuple whose first entry is the ordered product
`b 0 * σ (b 1) * ⋯ * σ^n (b n)` and whose other entries are `1`.

## Main results

* `MonoidHom.existsUnique_cyclicGauge`: for each tuple `b` there is exactly one gauge `g` with
  `g 0 = 1` that brings `b` to `(N, 1, …, 1)`, where `N` is the ordered twisted product of `b`.

This is the first part of the elimination of `d - 1` factors by `σ`-conjugation in the cycle of
`d` factors of a restriction of scalars. The compatibility with homomorphisms that intertwine
two endomorphisms is not proved here.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

namespace MonoidHom

/-- The right fold `x₀ * σ (x₁ * σ (x₂ * ⋯))` of a family is the ordered product of the terms
`σ^[i] (x i)`. -/
private theorem foldr_ofFn_eq {M : Type*} [Monoid M] (σ : M →* M) {n : ℕ} (b : Fin n → M) :
    (List.ofFn b).foldr (fun x acc => x * σ acc) 1 =
      (List.ofFn fun i : Fin n => (⇑σ)^[(i : ℕ)] (b i)).prod := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.foldr_nil, List.prod_nil]
  | succ n ih =>
    simp only [List.ofFn_succ, List.foldr_cons, List.prod_cons]
    rw [ih, map_list_prod, List.map_ofFn]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ, Function.comp_def,
      Function.iterate_succ_apply']

/-- In `Fin (n + 1)`, the successor of the last index is `0`. -/
private theorem add_one_eq_zero_of_val_eq {n : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) = n) :
    j + 1 = 0 := by
  have hj' : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; exact hj)
  rw [hj', Fin.last_add_one]

/-- The value of the successor in `Fin (n + 1)`. -/
private theorem val_add_one_eq {n : ℕ} (j : Fin (n + 1)) :
    ((j + 1 : Fin (n + 1)) : ℕ) = if (j : ℕ) = n then 0 else (j : ℕ) + 1 := by
  by_cases hj : (j : ℕ) = n
  · rw [ite_eq_left hj, add_one_eq_zero_of_val_eq j hj, Fin.val_zero]
  · rw [ite_eq_right hj]
    exact Fin.val_add_one_of_lt
      (Fin.lt_def.2 (by rw [Fin.val_last]; have := j.isLt; omega))

/-- The twisted products `T k` of the entries of `b` from the index `k` on. -/
private theorem exists_tail {M : Type*} [Monoid M] (σ : M →* M) {n : ℕ} (b : Fin (n + 1) → M) :
    ∃ T : ℕ → M, T ((0 : Fin (n + 1)) : ℕ) =
        (List.ofFn fun k : Fin (n + 1) => (⇑σ)^[(k : ℕ)] (b k)).prod ∧
      (∀ j : Fin (n + 1), T j = b j * σ (T ((j : ℕ) + 1))) ∧ T (n + 1) = 1 := by
  refine ⟨fun k => ((List.ofFn b).drop k).foldr (fun x acc => x * σ acc) 1, ?_, ?_, ?_⟩
  · simp only [Fin.val_zero, List.drop_zero]
    exact foldr_ofFn_eq σ b
  · intro j
    have hj : (j : ℕ) < (List.ofFn b).length := by rw [List.length_ofFn]; exact j.isLt
    simp only [List.drop_eq_getElem_cons hj, List.foldr_cons, List.getElem_ofFn, Fin.eta]
  · have h : (List.ofFn b).drop (n + 1) = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq List.length_ofFn)
    simp only [h, List.foldr_nil]

variable {H : Type*} [Group H]

/-- Two gauges of `b` with the same first entry and the same gauged tuple are equal. -/
private theorem eq_of_cyclicGauge (σ : H →* H) {n : ℕ} (b c : Fin (n + 1) → H)
    {g g' : Fin (n + 1) → H} (h0 : g' 0 = g 0)
    (hg : ∀ i, g i * b i * (σ (g (i + 1)))⁻¹ = c i)
    (hg' : ∀ i, g' i * b i * (σ (g' (i + 1)))⁻¹ = c i) : g' = g := by
  -- The gauge at `j` is determined by the gauge at `j + 1`.
  have key : ∀ j : Fin (n + 1), g' (j + 1) = g (j + 1) → g' j = g j := by
    intro j h
    have e : g' j * b j * (σ (g' (j + 1)))⁻¹ = g j * b j * (σ (g (j + 1)))⁻¹ := by
      rw [hg' j, hg j]
    rw [h] at e
    exact mul_right_cancel (mul_right_cancel e)
  have hall : ∀ m : ℕ, ∀ j : Fin (n + 1), n - (j : ℕ) ≤ m → g' j = g j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      apply key
      have hj' : (j : ℕ) = n := by have := j.isLt; omega
      rw [add_one_eq_zero_of_val_eq j hj', h0]
    | succ m ih =>
      intro j hj
      apply key
      by_cases hjn : (j : ℕ) = n
      · rw [add_one_eq_zero_of_val_eq j hjn, h0]
      · apply ih
        rw [val_add_one_eq j, ite_eq_right hjn]
        have := j.isLt
        omega
  funext j
  exact hall (n - (j : ℕ)) j (Nat.le_refl _)

/-- Let `σ` be an endomorphism of a group `H` and `b : Fin (n + 1) → H`. There is exactly one
`g : Fin (n + 1) → H` with `g 0 = 1` such that `g i * b i * (σ (g (i + 1)))⁻¹` is the ordered
product `b 0 * σ (b 1) * ⋯ * σ^n (b n)` for `i = 0` and is `1` for every other `i`. Here
`i + 1` is taken in `Fin (n + 1)`, so that the last index is followed by `0`. -/
theorem existsUnique_cyclicGauge (σ : H →* H) {n : ℕ} (b : Fin (n + 1) → H) :
    ∃! g : Fin (n + 1) → H, g 0 = 1 ∧ ∀ i, g i * b i * (σ (g (i + 1)))⁻¹ =
      if i = 0 then (List.ofFn fun k : Fin (n + 1) => (⇑σ)^[(k : ℕ)] (b k)).prod else 1 := by
  obtain ⟨T, hT0, hTs, hTn⟩ := exists_tail σ b
  -- The gauge is `1` at `0` and the inverse of `T` elsewhere.
  obtain ⟨g, hg⟩ : ∃ g : Fin (n + 1) → H, ∀ i, g i = if i = 0 then 1 else (T (i : ℕ))⁻¹ :=
    ⟨fun i => if i = 0 then 1 else (T (i : ℕ))⁻¹, fun _ => rfl⟩
  have hg0 : g 0 = 1 := by rw [hg, ite_eq_left rfl]
  have hgne : ∀ i, i ≠ 0 → g i = (T (i : ℕ))⁻¹ := fun i hi => by rw [hg, ite_eq_right hi]
  have hgs : ∀ j : Fin (n + 1), g (j + 1) = (T ((j : ℕ) + 1))⁻¹ := by
    intro j
    by_cases hj : (j : ℕ) = n
    · rw [add_one_eq_zero_of_val_eq j hj, hg0, hj, hTn, inv_one]
    · have hne : (j + 1 : Fin (n + 1)) ≠ 0 := by
        intro h
        have h2 := congrArg Fin.val h
        rw [val_add_one_eq j, ite_eq_right hj] at h2
        simp at h2
      rw [hgne _ hne, val_add_one_eq j, ite_eq_right hj]
  have hgauge : ∀ i : Fin (n + 1), g i * b i * (σ (g (i + 1)))⁻¹ =
      if i = 0 then (List.ofFn fun k : Fin (n + 1) => (⇑σ)^[(k : ℕ)] (b k)).prod else 1 := by
    intro i
    rw [hgs i, map_inv, inv_inv]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, hg0, one_mul, ← hT0, hTs 0]
    · rw [ite_eq_right hi, hgne i hi, hTs i, mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel]
  refine ⟨g, ⟨hg0, hgauge⟩, ?_⟩
  rintro g' ⟨hg0', hgauge'⟩
  exact eq_of_cyclicGauge σ b _ (hg0'.trans hg0.symm) hgauge hgauge'

end MonoidHom
