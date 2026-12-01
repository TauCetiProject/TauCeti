/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The edge-isoperimetric inequality on the Boolean cube

The edges of the cube `ι → ZMod 2` join `x` to `x + Pi.single i 1`. This file proves that a set
`A` of points of the cube contains few edges: the number of pairs `(x, i)` with `x ∈ A` and
`x + Pi.single i 1 ∈ A` is at most `#A * logb 2 #A`. Equivalently, the number of pairs `(x, i)`
with `x ∈ A` and `x + Pi.single i 1 ∉ A`, the edge boundary of `A` counted from inside, is at
least `#A * (n - logb 2 #A)` where `n = Fintype.card ι`. Both bounds are attained by subcubes.

For a sign-valued function `f`, the influence of a coordinate `i` is twice the density of the
points `x` with `f x = -1` and `f (x + Pi.single i 1) = 1` (`TauCeti.influence_eq_two_mul_dens`),
so the total influence is `2 * 2 ^ (-n)` times the edge boundary of `{x | f x = -1}`. The boundary
bound becomes the edge-isoperimetric inequality `2 α logb 2 α⁻¹ ≤ totalInfluence f`, where `α` is
the density of `{x | f x = -1}`. For `α ≤ 1 / 2` this improves on the Poincaré inequality
`variance f ≤ totalInfluence f`, which gives `4 α (1 - α)` on the left; for `α > 1 / 2`, apply it
to `-f` instead.

## Main results

* `TauCeti.sum_card_filter_add_single_mem_le_card_mul_logb`: a set `A` of points of the cube
  contains at most `#A * logb 2 #A` pairs `(x, i)` with both `x` and `x + Pi.single i 1` in `A`.
* `TauCeti.card_mul_sub_logb_le_sum_card_filter_add_single_notMem`: the edge boundary of `A` has
  at least `#A * (n - logb 2 #A)` elements.
* `TauCeti.two_mul_dens_mul_logb_inv_le_totalInfluence`: the edge-isoperimetric inequality
  `2 α logb 2 α⁻¹ ≤ totalInfluence f` for a sign-valued `f`.

## Implementation notes

The edge bound is proved on the fixed cube `ι → ZMod 2` by induction on a set `s` of coordinates:
the pairs `(x, i)` with `i ∈ s` are counted against `∑ x ∈ A, logb 2 #F`, where `F` is the set of
points of `A` that agree with `x` outside `s`. Adding a coordinate `j` merges the fibres of `x` and
of `x + Pi.single j 1`, of sizes `a` and `b`; the new edges in direction `j` number at most
`min a b` on each side, and `min 1 (b / a) ≤ logb 2 (1 + b / a)` pays for them point by point.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 2.3, Theorem 2.39 (the edge-isoperimetric inequality).
* L. H. Harper, *Optimal assignments of numbers to vertices*, J. Soc. Indust. Appl. Math. 12
  (1964).
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fibres of a set of points along a set of coordinates -/

/-- The points of `A` that agree with `x` at every coordinate outside `s`. -/
private def cubeFiber (A : Finset (ι → ZMod 2)) (s : Finset ι) (x : ι → ZMod 2) :
    Finset (ι → ZMod 2) :=
  {y ∈ A | ∀ i ∉ s, y i = x i}

private lemma mem_cubeFiber {A : Finset (ι → ZMod 2)} {s : Finset ι} {x y : ι → ZMod 2} :
    y ∈ cubeFiber A s x ↔ y ∈ A ∧ ∀ i ∉ s, y i = x i :=
  mem_filter

private lemma self_mem_cubeFiber {A : Finset (ι → ZMod 2)} (s : Finset ι) {x : ι → ZMod 2}
    (hx : x ∈ A) : x ∈ cubeFiber A s x :=
  mem_cubeFiber.2 ⟨hx, fun _ _ ↦ rfl⟩

private lemma cubeFiber_eq_of_mem {A : Finset (ι → ZMod 2)} {s : Finset ι}
    {x y : ι → ZMod 2} (hy : y ∈ cubeFiber A s x) : cubeFiber A s y = cubeFiber A s x := by
  ext z
  simp only [mem_cubeFiber] at hy ⊢
  exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [hy.2 i hi]

private lemma cubeFiber_univ (A : Finset (ι → ZMod 2)) (x : ι → ZMod 2) :
    cubeFiber A univ x = A :=
  filter_true_of_mem fun _ _ i hi ↦ absurd (mem_univ i) hi

/-- Averaging a function over the fibre of each point of `A` does not change its sum over `A`. -/
private lemma sum_sum_cubeFiber_div_card (A : Finset (ι → ZMod 2)) (s : Finset ι)
    (g : (ι → ZMod 2) → ℝ) :
    ∑ x ∈ A, (∑ y ∈ cubeFiber A s x, g y) / #(cubeFiber A s x) = ∑ x ∈ A, g x := by
  calc ∑ x ∈ A, (∑ y ∈ cubeFiber A s x, g y) / #(cubeFiber A s x)
      = ∑ x ∈ A, ∑ y ∈ cubeFiber A s x, g y / #(cubeFiber A s y) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_div]
        exact sum_congr rfl fun y hy ↦ by rw [cubeFiber_eq_of_mem hy]
    _ = ∑ y ∈ A, ∑ _ ∈ cubeFiber A s y, g y / #(cubeFiber A s y) := by
        refine sum_comm' fun x y ↦ ?_
        simp only [mem_cubeFiber]
        exact ⟨fun ⟨hx, hy, h⟩ ↦ ⟨⟨hx, fun i hi ↦ (h i hi).symm⟩, hy⟩,
          fun ⟨⟨hx, h⟩, hy⟩ ↦ ⟨hx, hy, fun i hi ↦ (h i hi).symm⟩⟩
    _ = ∑ y ∈ A, g y := by
        refine sum_congr rfl fun y hy ↦ ?_
        have : (#(cubeFiber A s y) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨y, self_mem_cubeFiber s hy⟩)
        rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ this]

/-- Freeing one more coordinate `j` merges the fibres of `x` and of `x + Pi.single j 1`. -/
private lemma card_cubeFiber_insert (A : Finset (ι → ZMod 2)) {s : Finset ι} {j : ι}
    (hj : j ∉ s) (x : ι → ZMod 2) :
    #(cubeFiber A (insert j s) x) =
      #(cubeFiber A s x) + #(cubeFiber A s (x + Pi.single j 1)) := by
  have h2 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
  rw [← card_union_of_disjoint]
  · congr 1
    ext y
    simp only [mem_union, mem_cubeFiber, mem_insert, not_or, Pi.add_apply, and_imp]
    constructor
    · rintro ⟨hy, h⟩
      by_cases hyj : y j = x j
      · refine Or.inl ⟨hy, fun i hi ↦ ?_⟩
        by_cases hij : i = j
        · exact hij ▸ hyj
        · exact h i hij hi
      · refine Or.inr ⟨hy, fun i hi ↦ ?_⟩
        by_cases hij : i = j
        · subst hij
          simpa using h2 _ _ hyj
        · simpa [Pi.single_apply, hij] using h i hij hi
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩) <;> refine ⟨hy, fun i hij hi ↦ ?_⟩
      · exact h i hi
      · simpa [Pi.single_apply, hij] using h i hi
  · refine disjoint_left.2 fun y hy hy' ↦ ?_
    have h₁ := (mem_cubeFiber.1 hy).2 j hj
    have h₂ := (mem_cubeFiber.1 hy').2 j hj
    simp_all

/-- The chord bound `min 1 t ≤ logb 2 (1 + t)` for `0 ≤ t`: on `[0, 1]` the concave function
`t ↦ logb 2 (1 + t)` lies above its chord from `(0, 0)` to `(1, 1)`, and it is at least `1` for
`t ≥ 1`. -/
private lemma min_one_le_logb_two_one_add {t : ℝ} (ht : 0 ≤ t) : min 1 t ≤ logb 2 (1 + t) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, logb, le_div_iff₀ (log_pos one_lt_two)]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos)
      (sub_nonneg.2 h) ht (sub_add_cancel 1 t)
    simp only [log_one, smul_eq_mul, mul_zero, zero_add, mul_one] at this
    convert this using 2
    ring
  · rw [min_eq_left h]
    exact (logb_self_eq_one one_lt_two).symm.le.trans
      (logb_le_logb_of_le one_lt_two two_pos (by linarith))

/-- The edges in a new direction `j` are paid for by the growth of the fibres. -/
private lemma card_filter_add_single_mem_le_sum_logb_sub (A : Finset (ι → ZMod 2))
    {s : Finset ι} {j : ι} (hj : j ∉ s) :
    (#{x ∈ A | x + Pi.single j 1 ∈ A} : ℝ) ≤
      ∑ x ∈ A, (logb 2 #(cubeFiber A (insert j s) x) - logb 2 #(cubeFiber A s x)) := by
  set e : ι → ZMod 2 := Pi.single j 1
  have hle (x : ι → ZMod 2) :
      #{y ∈ cubeFiber A s x | y + e ∈ A} ≤ #(cubeFiber A s (x + e)) := by
    refine card_le_card_of_injOn (· + e) (fun y hy ↦ ?_) fun y _ z _ h ↦ add_right_cancel h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_cubeFiber] at hy ⊢
    exact ⟨hy.2, fun i hi ↦ by simp [hy.1.2 i hi]⟩
  calc (#{x ∈ A | x + e ∈ A} : ℝ) = ∑ x ∈ A, if x + e ∈ A then (1 : ℝ) else 0 := by
        rw [sum_boole]
    _ = ∑ x ∈ A, (∑ y ∈ cubeFiber A s x, if y + e ∈ A then (1 : ℝ) else 0) /
          #(cubeFiber A s x) :=
        (sum_sum_cubeFiber_div_card A s _).symm
    _ ≤ _ := sum_le_sum fun x hx ↦ ?_
  have hpos : (0 : ℝ) < #(cubeFiber A s x) :=
    Nat.cast_pos.2 (card_pos.2 ⟨x, self_mem_cubeFiber s hx⟩)
  rw [sum_boole, card_cubeFiber_insert A hj, Nat.cast_add]
  set a : ℝ := (#(cubeFiber A s x) : ℝ)
  set b : ℝ := (#(cubeFiber A s (x + e)) : ℝ)
  -- Each point of the fibre of `x` pays `min 1 (b / a) ≤ logb 2 (1 + b / a)` for its new edges.
  rw [← logb_div (by positivity) hpos.ne', add_div, div_self hpos.ne']
  refine le_trans ?_ (min_one_le_logb_two_one_add (div_nonneg (Nat.cast_nonneg _) hpos.le))
  rw [← div_self hpos.ne', min_div_div_right hpos.le]
  gcongr
  exact le_min (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_le.2 (hle x))

/-- The edges in the directions of `s` are paid for by the fibres along `s`. -/
private lemma sum_card_filter_add_single_mem_le_sum_logb (A : Finset (ι → ZMod 2))
    (s : Finset ι) :
    ∑ i ∈ s, (#{x ∈ A | x + Pi.single i 1 ∈ A} : ℝ) ≤ ∑ x ∈ A, logb 2 #(cubeFiber A s x) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact sum_nonneg fun x hx ↦ logb_nonneg one_lt_two
      (Nat.one_le_cast.2 (card_pos.2 ⟨x, self_mem_cubeFiber _ hx⟩))
  | insert j s hj ih =>
    rw [sum_insert hj]
    calc _ ≤ ∑ x ∈ A, (logb 2 #(cubeFiber A (insert j s) x) - logb 2 #(cubeFiber A s x)) +
          ∑ x ∈ A, logb 2 #(cubeFiber A s x) :=
          add_le_add (card_filter_add_single_mem_le_sum_logb_sub A hj) ih
      _ = _ := by rw [← sum_add_distrib]; simp

/-! ### Edges inside a set and its edge boundary -/

/-- **Edges inside a set of points of the cube.** The number of pairs `(x, i)` with `x ∈ A` and
`x + Pi.single i 1 ∈ A` is at most `#A * logb 2 #A`. Each edge `{x, x + Pi.single i 1}` contained
in `A` is counted twice, so `A` contains at most `(#A / 2) * logb 2 #A` edges of the cube. -/
theorem sum_card_filter_add_single_mem_le_card_mul_logb (A : Finset (ι → ZMod 2)) :
    ∑ i, (#{x ∈ A | x + Pi.single i 1 ∈ A} : ℝ) ≤ #A * logb 2 #A := by
  simpa [cubeFiber_univ, sum_const, nsmul_eq_mul] using
    sum_card_filter_add_single_mem_le_sum_logb A univ

/-- **The edge boundary of a set of points of the cube.** The number of pairs `(x, i)` with
`x ∈ A` and `x + Pi.single i 1 ∉ A` is at least `#A * (n - logb 2 #A)`, where `n` is the number of
coordinates. -/
theorem card_mul_sub_logb_le_sum_card_filter_add_single_notMem (A : Finset (ι → ZMod 2)) :
    (#A : ℝ) * (Fintype.card ι - logb 2 #A) ≤
      ∑ i, (#{x ∈ A | x + Pi.single i 1 ∉ A} : ℝ) := by
  have h (i : ι) : (#{x ∈ A | x + Pi.single i 1 ∉ A} : ℝ) =
      #A - #{x ∈ A | x + Pi.single i 1 ∈ A} := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not]
  simp_rw [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub]
  linarith [sum_card_filter_add_single_mem_le_card_mul_logb A]

/-! ### The edge-isoperimetric inequality for sign-valued functions -/

/-- **The edge-isoperimetric inequality** on the cube: if `f` is sign-valued and `α` is the
density of the set where `f = -1`, then `2 α logb 2 α⁻¹ ≤ totalInfluence f`. For `α = 0` the left
side is `0`. Applied to `-f`, it gives the same bound with `1 - α` in place of `α`. -/
theorem two_mul_dens_mul_logb_inv_le_totalInfluence {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    2 * (({x | f x = -1} : Finset (ι → ZMod 2)).dens : ℝ) *
        logb 2 (({x | f x = -1} : Finset (ι → ZMod 2)).dens : ℝ)⁻¹ ≤ totalInfluence f := by
  set A : Finset (ι → ZMod 2) := {x | f x = -1}
  rcases A.eq_empty_or_nonempty with hA | hA
  · simpa [hA] using totalInfluence_nonneg f
  have hfilter (i : ι) : ({x | f x = -1 ∧ f (x + Pi.single i 1) = 1} : Finset (ι → ZMod 2)) =
      {x ∈ A | x + Pi.single i 1 ∉ A} := by
    ext x
    rcases hf (x + Pi.single i 1) with h | h <;> norm_num [A, h]
  have hN : (Fintype.card (ι → ZMod 2) : ℝ) = 2 ^ Fintype.card ι := by simp
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  simp_rw [totalInfluence_def, influence_eq_two_mul_dens _ hf, hfilter, nnratCast_dens, hN]
  rw [inv_div, logb_div (by positivity) hApos.ne', logb_pow, logb_self_eq_one one_lt_two,
    ← mul_sum, ← sum_div]
  calc 2 * (#A / 2 ^ Fintype.card ι) * (Fintype.card ι * 1 - logb 2 #A)
      = 2 * ((#A : ℝ) * (Fintype.card ι - logb 2 #A)) / 2 ^ Fintype.card ι := by ring
    _ ≤ 2 * (∑ i, (#{x ∈ A | x + Pi.single i 1 ∉ A} : ℝ)) / 2 ^ Fintype.card ι := by
        gcongr
        exact card_mul_sub_logb_le_sum_card_filter_add_single_notMem A
    _ = _ := by ring

end TauCeti
