/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Data.Fintype.Sort

/-!
# The Lovász extension of a set function

For a function `f : Finset α → ℝ` on the subsets of a finite type `α`, the Lovász extension
`TauCeti.lovaszExtension f` is the function on `α → ℝ` given by
`lovaszExtension f w = ∑ t, t * (f {i | t ≤ w i} - f {i | t < w i})`, the sum running over the
finite set of values of `w`. No ordering of `α` enters the definition.

If `i₁, …, iₙ` lists `α` with `w i₁ ≥ … ≥ w iₙ` and `Sₖ = {i₁, …, iₖ}`, the extension is
`∑ k, w iₖ * (f Sₖ - f Sₖ₋₁)` (`TauCeti.lovaszExtension_eq_sum_of_antitone`); in particular this
sum does not depend on how ties among the values of `w` are broken. At the indicator of a set
`S` the extension takes the value `f S - f ∅` (`TauCeti.lovaszExtension_indicator`), so when
`f ∅ = 0` it extends `f` from the vertices of the cube `[0, 1]^α` to all of `α → ℝ`.

The extension is linear in `f`, positively homogeneous in `w`, and changes by
`c * (f univ - f ∅)` when the constant `c` is added to `w`. It does not change when a constant is
added to `f`, so statements about it need no normalization of `f ∅`. The extension relates
submodular set functions to convex functions: by a theorem of Lovász it is convex exactly when `f`
is submodular, and by a theorem of Edmonds, for submodular `f` with `f ∅ = 0`, it is the greatest
value of a linear function on the base polytope of `f`. This file develops the extension itself;
those theorems are in `TauCeti.Combinatorics.Optimization.BasePolytope`.

On the unit cube `[0, 1]^α` the extension of a set function with `f ∅ = 0` has the same least
value as `f` (`TauCeti.isLeast_image_lovaszExtension_iff`), so minimizing `f` over the finitely many
sets is equivalent to minimizing its extension over the cube, which for submodular `f` is a convex
problem.

## Main declarations

* `TauCeti.lovaszExtension`: the Lovász extension of a set function.
* `TauCeti.lovaszExtension_eq_sum_of_antitone`: the formula along a listing of `α` by
  nonincreasing values of `w`.
* `TauCeti.lovaszExtension_indicator`: the value at the indicator of a set.
* `TauCeti.lovaszExtension_indicator_add_indicator`: the value at the sum of the indicators of two
  sets.
* `TauCeti.lovaszExtension_smul_right`, `TauCeti.lovaszExtension_add_const_right`: positive
  homogeneity and the effect of adding a constant to `w`.
* `TauCeti.lovaszExtension_add_left`, `TauCeti.lovaszExtension_smul_left`,
  `TauCeti.lovaszExtension_sum_left`, `TauCeti.lovaszExtension_add_const_left`: linearity in `f`,
  and invariance under adding a constant to `f`.
* `TauCeti.sub_le_lovaszExtension`: a lower bound `m` for `f` gives the lower bound `m - f ∅` for
  the extension on the unit cube.
* `TauCeti.isLeast_image_lovaszExtension_iff`: for `f ∅ = 0`, the least value of the extension
  on the unit cube is the least value of `f`.

## References

* L. Lovász, *Submodular functions and convexity*, in Mathematical Programming: The State of the
  Art (1983), 235–257.
* F. Bach, *Learning with submodular functions: a convex optimization perspective*,
  Definition 3.1, Proposition 3.1 and Proposition 3.7.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [Fintype α]

/-- The **Lovász extension** of a set function `f : Finset α → ℝ`, evaluated at `w : α → ℝ`: the
sum over the values `t` of `w` of `t * (f {i | t ≤ w i} - f {i | t < w i})`. When `f ∅ = 0`, it
agrees with `f` at the indicators of sets (`TauCeti.lovaszExtension_indicator`). -/
noncomputable def lovaszExtension (f : Finset α → ℝ) (w : α → ℝ) : ℝ :=
  ∑ t ∈ univ.image w, t * (f {i | t ≤ w i} - f {i | t < w i})

/-- The defining formula of the Lovász extension, as a sum over the values of `w`. -/
theorem lovaszExtension_def (f : Finset α → ℝ) (w : α → ℝ) :
    lovaszExtension f w = ∑ t ∈ univ.image w, t * (f {i | t ≤ w i} - f {i | t < w i}) :=
  (rfl)

/-- The sum defining the Lovász extension may run over any finite set of reals containing the
values of `w`: a real `t` that is not a value of `w` contributes `0`. -/
theorem lovaszExtension_eq_sum_of_image_subset (f : Finset α → ℝ) (w : α → ℝ) {T : Finset ℝ}
    (hT : univ.image w ⊆ T) :
    lovaszExtension f w = ∑ t ∈ T, t * (f {i | t ≤ w i} - f {i | t < w i}) := by
  rw [lovaszExtension_def]
  refine sum_subset hT fun t _ ht ↦ ?_
  have hlevel : (univ.filter fun i ↦ t ≤ w i) = univ.filter fun i ↦ t < w i := by
    refine filter_congr fun i _ ↦ ⟨fun h ↦ h.lt_of_ne fun hti ↦ ht ?_, le_of_lt⟩
    exact mem_image.2 ⟨i, mem_univ i, hti.symm⟩
  rw [hlevel, sub_self, mul_zero]

/-- **The Lovász extension along a sorted listing.** If `e` lists `α` so that the values of `w`
are nonincreasing, then the Lovász extension at `w` is `∑ k, w (e k) * (f Sₖ - f Sₖ₋₁)`, where
`Sₖ` is the set of the first `k + 1` elements of the listing. The right side therefore does not
depend on the order chosen among elements with equal values. -/
theorem lovaszExtension_eq_sum_of_antitone (f : Finset α → ℝ) (w : α → ℝ) {n : ℕ} (e : Fin n ≃ α)
    (hw : Antitone (w ∘ e)) :
    lovaszExtension f w = ∑ k, w (e k) * (f {i | e.symm i ≤ k} - f {i | e.symm i < k}) := by
  -- `g c` is the value of `f` at the set of the first `c` elements of the listing
  set g : ℕ → ℝ := fun c ↦ f {i | (e.symm i : ℕ) < c} with hg
  have hstep (k : Fin n) : f {i | e.symm i ≤ k} - f {i | e.symm i < k} = g (k + 1) - g k := by
    simp only [hg, Fin.le_def, Fin.lt_def, Nat.lt_succ_iff]
  -- the steps along an initial segment of the listing telescope
  have htel (c : ℕ) (hc : c ≤ n) :
      ∑ k ∈ univ.filter fun k : Fin n ↦ (k : ℕ) < c, (g (k + 1) - g k) = g c - g 0 := by
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun k ↦ if k < c then g (k + 1) - g k else 0),
      ← sum_filter, ← sum_range_sub g c]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    omega
  -- a set of positions closed under passing to earlier positions is an initial segment
  have hinit (s : Set (Fin n)) (hs : IsLowerSet s) : ∃ c ≤ n, ∀ k, k ∈ s ↔ (k : ℕ) < c := by
    rcases hs.eq_univ_or_Iio with rfl | ⟨a, rfl⟩
    · exact ⟨n, le_rfl, fun k ↦ by simp [k.isLt]⟩
    · exact ⟨a, a.isLt.le, fun k ↦ by simp⟩
  -- the term of a value `t` collects the steps at the positions where `w` takes the value `t`
  have hlevel (t : ℝ) : f {i | t ≤ w i} - f {i | t < w i} =
      ∑ k : Fin n with w (e k) = t, (g (k + 1) - g k) := by
    obtain ⟨b, hb, hbt⟩ := hinit {k | t ≤ w (e k)} fun _ _ hjk h ↦ h.trans (hw hjk)
    obtain ⟨a, ha, hat⟩ := hinit {k | t < w (e k)} fun _ _ hjk h ↦ h.trans_le (hw hjk)
    have hb' : (univ.filter fun i ↦ t ≤ w i) = univ.filter fun i ↦ (e.symm i : ℕ) < b :=
      filter_congr fun i _ ↦ by simpa using hbt (e.symm i)
    have ha' : (univ.filter fun i ↦ t < w i) = univ.filter fun i ↦ (e.symm i : ℕ) < a :=
      filter_congr fun i _ ↦ by simpa using hat (e.symm i)
    rw [hb', ha', show g b - g a = (g b - g 0) - (g a - g 0) by ring, ← htel b hb, ← htel a ha]
    simp only [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [← hbt k, ← hat k]
    rcases lt_trichotomy (w (e k)) t with h | h | h
    · simp [h.not_ge, h.not_gt, h.ne]
    · simp [h]
    · simp [h.le, h, h.ne']
  rw [lovaszExtension_def]
  simp_rw [hlevel, hstep, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun k ↦ w (e k)) (t := univ.image w)
    fun k _ ↦ mem_image_of_mem w (mem_univ (e k))]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun k hk ↦ by rw [(mem_filter.1 hk).2]

/-- The Lovász extension at the indicator of a set `S` is `f S - f ∅`. -/
@[simp]
theorem lovaszExtension_indicator (f : Finset α → ℝ) (S : Finset α) :
    lovaszExtension f ((S : Set α).indicator 1) = f S - f ∅ := by
  rw [lovaszExtension_eq_sum_of_image_subset (T := {0, 1}), sum_pair zero_ne_one]
  · have h₁ : (univ.filter fun i ↦ (1 : ℝ) ≤ (S : Set α).indicator 1 i) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
    have h₂ : (univ.filter fun i ↦ (1 : ℝ) < (S : Set α).indicator 1 i) = ∅ := by
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [h₁, h₂, zero_mul, one_mul, zero_add]
  · intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    by_cases hi : i ∈ S <;> simp [hi]

/-- The Lovász extension at the sum of the indicators of `S` and `T` is
`f (S ∪ T) + f (S ∩ T) - 2 * f ∅`. -/
@[simp]
theorem lovaszExtension_indicator_add_indicator [DecidableEq α] (f : Finset α → ℝ)
    (S T : Finset α) :
    lovaszExtension f ((S : Set α).indicator 1 + (T : Set α).indicator 1) =
      f (S ∪ T) + f (S ∩ T) - 2 * f ∅ := by
  set u : α → ℝ := (S : Set α).indicator 1 + (T : Set α).indicator 1 with hu
  -- `u` takes the value `2` on `S ∩ T`, `1` on the rest of `S ∪ T` and `0` elsewhere
  have key (i : α) : (1 ≤ u i ↔ i ∈ S ∪ T) ∧ (1 < u i ↔ i ∈ S ∩ T) ∧ (2 ≤ u i ↔ i ∈ S ∩ T) ∧
      ¬2 < u i ∧ u i ∈ ({0, 1, 2} : Finset ℝ) := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> norm_num [hu, hS, hT]
  have h₁ : ({i | (1 : ℝ) ≤ u i} : Finset α) = S ∪ T := by
    ext i
    simp [(key i).1]
  have h₂ : ({i | (1 : ℝ) < u i} : Finset α) = S ∩ T := by
    ext i
    simp [(key i).2.1]
  have h₃ : ({i | (2 : ℝ) ≤ u i} : Finset α) = S ∩ T := by
    ext i
    simp [(key i).2.2.1]
  have h₄ : ({i | (2 : ℝ) < u i} : Finset α) = ∅ := by
    ext i
    simp [(key i).2.2.2.1]
  rw [lovaszExtension_eq_sum_of_image_subset (T := {0, 1, 2}), sum_insert (by norm_num),
    sum_pair (by norm_num), h₁, h₂, h₃, h₄]
  · ring
  · intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    exact (key i).2.2.2.2

/-- The Lovász extension at the constant vector `1`, the indicator of `univ`, is
`f univ - f ∅`. -/
@[simp]
theorem lovaszExtension_one_right (f : Finset α → ℝ) : lovaszExtension f 1 = f univ - f ∅ := by
  simpa using lovaszExtension_indicator f univ

/-- The Lovász extension is positively homogeneous: `lovaszExtension f (c • w)` is
`c * lovaszExtension f w` for `0 ≤ c`. -/
theorem lovaszExtension_smul_right (f : Finset α → ℝ) (w : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    lovaszExtension f (c • w) = c * lovaszExtension f w := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_mul, lovaszExtension_def]
    refine sum_eq_zero fun t ht ↦ ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    simp
  rw [lovaszExtension_def, lovaszExtension_def, mul_sum,
    show univ.image (c • w) = (univ.image w).image (c * ·) by
      simp only [image_image, Pi.smul_def, smul_eq_mul, Function.comp_def],
    sum_image fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h]
  refine sum_congr rfl fun t _ ↦ ?_
  have h₁ : (univ.filter fun i ↦ c * t ≤ (c • w) i) = univ.filter fun i ↦ t ≤ w i :=
    filter_congr fun i _ ↦ by simp [mul_le_mul_iff_of_pos_left hc]
  have h₂ : (univ.filter fun i ↦ c * t < (c • w) i) = univ.filter fun i ↦ t < w i :=
    filter_congr fun i _ ↦ by simp [mul_lt_mul_iff_of_pos_left hc]
  rw [h₁, h₂, mul_assoc]

/-- The Lovász extension vanishes at the zero vector. -/
@[simp]
theorem lovaszExtension_zero_right (f : Finset α → ℝ) : lovaszExtension f 0 = 0 := by
  simpa using lovaszExtension_smul_right f 0 le_rfl

/-- Adding the constant `c` to `w` adds `c * (f univ - f ∅)` to the Lovász extension. -/
@[simp]
theorem lovaszExtension_add_const_right (f : Finset α → ℝ) (w : α → ℝ) (c : ℝ) :
    lovaszExtension f (fun i ↦ w i + c) = lovaszExtension f w + c * (f univ - f ∅) := by
  -- a listing of `α` by nonincreasing values of `w`
  obtain ⟨σ, he⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  rw [lovaszExtension_eq_sum_of_antitone f (fun i ↦ w i + c) σ.symm
      fun j k hjk ↦ by simpa using he hjk,
    lovaszExtension_eq_sum_of_antitone f w σ.symm he]
  -- the steps along the listing add up to `f univ - f ∅`, the extension at the constant `1`
  have hsum := lovaszExtension_eq_sum_of_antitone f 1 σ.symm antitone_const
  rw [lovaszExtension_one_right] at hsum
  simp only [Pi.one_apply, one_mul] at hsum
  simp only [add_mul, sum_add_distrib, ← mul_sum, ← hsum]

/-- The Lovász extension at the constant vector `c` is `c * (f univ - f ∅)`. -/
@[simp]
theorem lovaszExtension_const (f : Finset α → ℝ) (c : ℝ) :
    lovaszExtension f (fun _ ↦ c) = c * (f univ - f ∅) := by
  simpa using lovaszExtension_add_const_right f 0 c

/-- The Lovász extension is additive in the set function. -/
@[simp]
theorem lovaszExtension_add_left (f g : Finset α → ℝ) (w : α → ℝ) :
    lovaszExtension (f + g) w = lovaszExtension f w + lovaszExtension g w := by
  simp only [lovaszExtension_def, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The Lovász extension is homogeneous in the set function. -/
@[simp]
theorem lovaszExtension_smul_left (c : ℝ) (f : Finset α → ℝ) (w : α → ℝ) :
    lovaszExtension (c • f) w = c * lovaszExtension f w := by
  simp only [lovaszExtension_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The Lovász extension of the zero set function is zero. -/
@[simp]
theorem lovaszExtension_zero_left (w : α → ℝ) : lovaszExtension (0 : Finset α → ℝ) w = 0 := by
  simpa using lovaszExtension_smul_left 0 0 w

/-- The Lovász extension of a finite sum of set functions is the sum of their extensions. -/
@[simp]
theorem lovaszExtension_sum_left {ι : Type*} (s : Finset ι) (f : ι → Finset α → ℝ)
    (w : α → ℝ) : lovaszExtension (∑ i ∈ s, f i) w = ∑ i ∈ s, lovaszExtension (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, lovaszExtension_add_left, ih]

/-- The Lovász extension does not change when a constant is added to the set function. -/
@[simp]
theorem lovaszExtension_add_const_left (f : Finset α → ℝ) (c : ℝ) (w : α → ℝ) :
    lovaszExtension (fun S ↦ f S + c) w = lovaszExtension f w := by
  simp only [lovaszExtension_def, add_sub_add_right_eq_sub]

/-! ### The least value on the unit cube -/

/-- On the unit cube `[0, 1]^α`, the Lovász extension is bounded below by `m - f ∅` for every
lower bound `m` of `f`. Submodularity is not needed. -/
theorem sub_le_lovaszExtension {f : Finset α → ℝ} {m : ℝ} (hm : ∀ S, m ≤ f S) {w : α → ℝ}
    (hw : w ∈ Set.Icc 0 1) : m - f ∅ ≤ lovaszExtension f w := by
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  rw [lovaszExtension_eq_sum_of_antitone f w σ.symm hσ]
  -- the values of `f` at the initial segments, and the values of `w` along the listing
  set g : ℕ → ℝ := fun c ↦ f {i | (σ i : ℕ) < c} with hg
  set a : ℕ → ℝ := fun k ↦ if h : k < Fintype.card α then w (σ.symm ⟨k, h⟩) else 0 with ha
  have hsum : ∑ k, w (σ.symm k) * (f {i | σ.symm.symm i ≤ k} - f {i | σ.symm.symm i < k}) =
      ∑ k ∈ range (Fintype.card α), a k * (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [ha, hg, k.isLt, dite_true, Fin.eta, Equiv.symm_symm, Fin.le_def, Fin.lt_def,
      Nat.lt_succ_iff]
  have ha₀ (k : ℕ) : 0 ≤ a k := by
    simp only [ha]
    split_ifs
    exacts [hw.1 _, le_rfl]
  have ha₁ (k : ℕ) : a k ≤ 1 := by
    simp only [ha]
    split_ifs
    exacts [hw.2 _, zero_le_one]
  have hanti (c : ℕ) (hc : c + 1 < Fintype.card α) : a (c + 1) ≤ a c := by
    simp only [ha, hc, (Nat.lt_succ_self c).trans hc, dite_true]
    exact hσ (Fin.mk_le_mk.2 c.le_succ)
  -- Abel's inequality: the partial sums `g k - g 0` of `g (k + 1) - g k` dominate those of the
  -- sequence that is `m - g 0` at `0` and zero elsewhere
  have key := sum_range_smul_le_sum_range_smul (f := fun k ↦ if k = 0 then m - g 0 else 0)
    (g := fun k ↦ g (k + 1) - g k) (w := a) (N := Fintype.card α) (fun c _ ↦ by
      rw [sum_range_sub g]
      rcases c with _ | c
      · simp
      · simpa [hg] using hm {i | (σ i : ℕ) < c + 1}) hanti (ha₀ _)
  have hg₀ : g 0 = f ∅ := by simp [hg]
  simp only [smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_range, hg₀] at key
  rw [hsum]
  split_ifs at key <;> nlinarith [ha₀ 0, ha₁ 0, hm ∅]

/-- For a set function `f` with `f ∅ = 0`, the least value of the Lovász extension on the unit
cube `[0, 1]^α` is the least value of `f`: a real `m` is one exactly when it is the other. The
least value on the cube is attained at the indicator of a set. Submodularity is not needed. -/
theorem isLeast_image_lovaszExtension_iff {f : Finset α → ℝ} (h0 : f ∅ = 0) {m : ℝ} :
    IsLeast (lovaszExtension f '' Set.Icc 0 1) m ↔ IsLeast (Set.range f) m := by
  have hind (S : Finset α) : (S : Set α).indicator 1 ∈ Set.Icc (0 : α → ℝ) 1 :=
    ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]⟩
  have hfwd {m : ℝ} (hm : IsLeast (Set.range f) m) :
      IsLeast (lovaszExtension f '' Set.Icc 0 1) m := by
    obtain ⟨⟨S, rfl⟩, hlow⟩ := hm
    refine ⟨⟨_, hind S, by rw [lovaszExtension_indicator, h0, sub_zero]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa [h0] using sub_le_lovaszExtension (fun T ↦ hlow ⟨T, rfl⟩) hw
  refine ⟨fun hm ↦ ?_, hfwd⟩
  -- `f` has a least value, which by the forward direction is the least value on the cube
  obtain ⟨S, hS⟩ := Finite.exists_min f
  have hS' : IsLeast (Set.range f) (f S) := ⟨⟨S, rfl⟩, by rintro _ ⟨T, rfl⟩; exact hS T⟩
  rwa [hm.unique (hfwd hS')]

end TauCeti
