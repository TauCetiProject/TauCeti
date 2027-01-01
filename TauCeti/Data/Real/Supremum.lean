/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith

/-!
# Real suprema and infima

This file collects elementary lemmas about suprema and infima of sets of real numbers:

* `Real.iInf_neg` and `Real.iSup_neg`: `⨅ i, -f i = -⨆ i, f i` and `⨆ i, -f i = -⨅ i, f i` for
  every real family, bounded or not.
* `Real.liminf_neg` and `Real.limsup_neg`: `liminf (-u) f = -limsup u f` and
  `limsup (-u) f = -liminf u f` for every real function and filter, bounded or not.
* `Real.abs_sSup_image_sub_sSup_image_le` and `Real.abs_sSup_image_sub_sSup_image_le_of_abs_le`:
  a uniform pointwise bound on the difference of two functions bounds the difference of their
  suprema even when the domain is empty or the functions are unbounded above;
  `Real.abs_iSup_sub_iSup_le_of_abs_le` is the same bound for indexed suprema, and
  `Real.abs_iSup_le_of_abs_le` bounds an indexed supremum of a uniformly bounded family.
* `Real.abs_sInf_image_sub_sInf_image_le_of_abs_le`: the same bound for infima.
* `Real.iSup_comp_eq_iSup_of_support_subset`: the supremum of a nonnegative family is unchanged by
  leaving out indices at which the family is `0`.
* `Real.exists_lt_and_forall_mul_le`: stopping-radius selection via supremum — if `c < f r` for
  some `r ∈ (0, a]` while `f ≤ c` on `(a, b]`, then for any `k > 1` some `r ∈ (0, a]` with
  `c < f r` satisfies `f r' ≤ c` for all `r' ∈ [k * r, b]`.
* `Real.le_of_forall_le_half_or_le`: halving. If every value of a function bounded above is at
  most half of each nonnegative upper bound or at most `c ≥ 0`, the function is at most `c`.
* `Real.sSup_image_mul_const_Icc`: the supremum of `r c` over `r ∈ [a, b]` is `max(a c, b c)`.

## Further results

* `TauCeti.exists_forall_abs_sub_le_of_abs_sub_le_add`: If `|φ x - φ y| ≤ w x + w y` for all `x` and
  `y`, then there is a constant `a` such that `|φ x - a| ≤ w x` for every `x`.
-/

public section

open Set

namespace Real

/-- The infimum of `-f` is minus the supremum of `f`, for every real family. For an empty family or
one unbounded above, both sides are `0`. -/
protected theorem iInf_neg {ι : Sort*} (f : ι → ℝ) : ⨅ i, -f i = -⨆ i, f i := by
  rw [iSup, ← Real.sInf_neg, ← image_neg_eq_neg, ← range_comp, iInf, Function.comp_def]

/-- The supremum of `-f` is minus the infimum of `f`, for every real family. For an empty family or
one unbounded below, both sides are `0`. -/
protected theorem iSup_neg {ι : Sort*} (f : ι → ℝ) : ⨆ i, -f i = -⨅ i, f i := by
  rw [← neg_neg (⨆ i, -f i), ← Real.iInf_neg]
  simp only [neg_neg]

/-- The lower limit of `-u` is minus the upper limit of `u`, for every real function and filter.
Where `u` is not bounded and cobounded, both sides take the same junk value. -/
protected theorem liminf_neg {α : Type*} (u : α → ℝ) (f : Filter α) :
    Filter.liminf (-u) f = -Filter.limsup u f := by
  rw [Filter.liminf_eq, Filter.limsup_eq, ← Real.sSup_neg]
  congr 1
  ext a
  simp [le_neg]

/-- The upper limit of `-u` is minus the lower limit of `u`, for every real function and filter.
Where `u` is not bounded and cobounded, both sides take the same junk value. -/
protected theorem limsup_neg {α : Type*} (u : α → ℝ) (f : Filter α) :
    Filter.limsup (-u) f = -Filter.liminf u f := by
  rw [← neg_neg (Filter.limsup (-u) f), ← Real.liminf_neg, neg_neg]

/-- If `F ≤ G + c` and `G ≤ F + c` on `U` with `c ≥ 0`, the suprema of `F` and `G` over `U` differ
by at most `c`. If either image is unbounded above, so is the other and both suprema are `0`. -/
theorem abs_sSup_image_sub_sSup_image_le {W : Type*} {U : Set W} {F G : W → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hFG : ∀ u ∈ U, F u ≤ G u + c) (hGF : ∀ u ∈ U, G u ≤ F u + c) :
    |sSup (F '' U) - sSup (G '' U)| ≤ c := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simpa using hc
  have ub {F G : W → ℝ} (hFG : ∀ u ∈ U, F u ≤ G u + c) (hG : BddAbove (G '' U)) :
      sSup (G '' U) + c ∈ upperBounds (F '' U) :=
    forall_mem_image.2 fun u hu ↦
      (hFG u hu).trans (add_le_add (le_csSup hG (mem_image_of_mem _ hu)) le_rfl)
  by_cases hG : BddAbove (G '' U)
  · have hF : BddAbove (F '' U) := ⟨_, ub hFG hG⟩
    have h₁ := csSup_le (hU.image _) (ub hFG hG)
    have h₂ := csSup_le (hU.image _) (ub hGF hF)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · have hF : ¬BddAbove (F '' U) := fun hF ↦ hG ⟨_, ub hGF hF⟩
    rw [Real.sSup_of_not_bddAbove hF, Real.sSup_of_not_bddAbove hG]
    simpa using hc

/-- If `0 ≤ c` and `|F - G| ≤ c` on `U`, the suprema of `F` and `G` over `U` differ by at most
`c`. -/
theorem abs_sSup_image_sub_sSup_image_le_of_abs_le {W : Type*} {U : Set W} {F G : W → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ u ∈ U, |F u - G u| ≤ c) : |sSup (F '' U) - sSup (G '' U)| ≤ c := by
  apply abs_sSup_image_sub_sSup_image_le hc
  · intro u hu
    exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h u hu)).1
  · intro u hu
    exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h u hu)).2

/-- If `0 ≤ c` and `|u i - v i| ≤ c` for every `i`, the suprema of `u` and `v` differ by at most
`c`, even when the index type is empty or the families are unbounded above. -/
theorem abs_iSup_sub_iSup_le_of_abs_le {ι : Sort*} {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |u i - v i| ≤ c) : |(⨆ i, u i) - ⨆ i, v i| ≤ c := by
  have h' := abs_sSup_image_sub_sSup_image_le_of_abs_le (U := univ)
    (F := fun i : PLift ι ↦ u i.down) (G := fun i ↦ v i.down) hc fun i _ ↦ h i.down
  simpa only [image_univ, sSup_range, iSup_plift_down] using h'

/-- If `0 ≤ c` and `|u i| ≤ c` for every `i`, then `|⨆ i, u i| ≤ c`. -/
theorem abs_iSup_le_of_abs_le {ι : Sort*} {u : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |u i| ≤ c) : |⨆ i, u i| ≤ c := by
  simpa using abs_iSup_sub_iSup_le_of_abs_le (v := fun _ ↦ (0 : ℝ)) hc (by simpa using h)

/-- Let `f` be a nonnegative real family that vanishes outside the range of `e`. Then `f ∘ e` and
`f` have the same supremum. If they are unbounded above, both suprema are `0`. -/
theorem iSup_comp_eq_iSup_of_support_subset {ι : Type*} {κ : Sort*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {e : κ → ι} (he : Function.support f ⊆ range e) :
    ⨆ k, f (e k) = ⨆ i, f i := by
  have he' {i : ι} (hi : i ∉ range e) : f i = 0 := Function.notMem_support.1 fun h ↦ hi (he h)
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · simp [he']
  · refine csSup_eq_csSup_of_forall_exists_le
      (forall_mem_range.2 fun k ↦ ⟨_, mem_range_self (e k), le_rfl⟩) (forall_mem_range.2 fun i ↦ ?_)
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      exact ⟨_, mem_range_self k, le_rfl⟩
    · exact ⟨_, mem_range_self k₀, (he' hi).trans_le (hf _)⟩

/-- If `0 ≤ c` and `|F - G| ≤ c` on `U`, the infima of `F` and `G` over `U` differ by at most
`c`. -/
theorem abs_sInf_image_sub_sInf_image_le_of_abs_le {W : Type*} {U : Set W} {F G : W → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ u ∈ U, |F u - G u| ≤ c) : |sInf (F '' U) - sInf (G '' U)| ≤ c := by
  have hneg (F : W → ℝ) : sInf (F '' U) = -sSup ((fun u ↦ -F u) '' U) := by
    rw [Real.sInf_def, ← image_neg_eq_neg, image_image]
  rw [hneg F, hneg G, neg_sub_neg, abs_sub_comm]
  refine abs_sSup_image_sub_sSup_image_le_of_abs_le hc fun u hu ↦ ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact h u hu

/-- **Stopping-radius selection via supremum.** Suppose `1 < k`, `c < f r` for some `0 < r ≤ a`,
and `f r ≤ c` for every `a < r ≤ b`. Then some `0 < r ≤ a` with `c < f r` satisfies `f r' ≤ c`
for every `k * r ≤ r' ≤ b`. -/
theorem exists_lt_and_forall_mul_le {γ : Type*} [LinearOrder γ] {f : ℝ → γ} {c : γ}
    {a b k : ℝ} (hk : 1 < k) (hne : ∃ r, 0 < r ∧ r ≤ a ∧ c < f r)
    (hlarge : ∀ r, a < r → r ≤ b → f r ≤ c) :
    ∃ r, (0 < r ∧ r ≤ a ∧ c < f r) ∧ ∀ r', k * r ≤ r' → r' ≤ b → f r' ≤ c := by
  set S := {r | 0 < r ∧ r ≤ a ∧ c < f r}
  have hS : S.Nonempty := hne
  have hbdd : BddAbove S := ⟨a, fun r hr ↦ hr.2.1⟩
  have hσ : 0 < sSup S := hS.some_mem.1.trans_le (le_csSup hbdd hS.some_mem)
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup hS (div_lt_self hσ hk)
  have hmax : ∀ r' ∈ S, r' < k * r := fun r' hr' ↦
    (le_csSup hbdd hr').trans_lt ((div_lt_iff₀' (zero_lt_one.trans hk)).1 hr)
  refine ⟨r, hrS, fun r' h1 h2 ↦ ?_⟩
  rcases le_or_gt r' a with h3 | h3
  · by_contra hcon
    exact (not_lt.2 h1)
      (hmax r' ⟨(mul_pos (zero_lt_one.trans hk) hrS.1).trans_le h1, h3, not_le.1 hcon⟩)
  · exact hlarge r' h3 h2

/-- **Halving.** Let `f` be bounded above and `c ≥ 0`. If for every upper bound `M ≥ 0` of `f`
each value is at most `M / 2` or at most `c`, then `f ≤ c`. -/
theorem le_of_forall_le_half_or_le {X : Sort*} {f : X → ℝ} {c B : ℝ} (hB : ∀ x, f x ≤ B)
    (hc : 0 ≤ c) (h : ∀ M ≥ (0 : ℝ), (∀ x, f x ≤ M) → ∀ x, f x ≤ M / 2 ∨ f x ≤ c) (x : X) :
    f x ≤ c := by
  -- The supremum `S` satisfies `S ≤ max (|S| / 2) c`, which forces `S ≤ c`.
  set S := sSup (range f)
  have h_le_sup (y : X) : f y ≤ S := le_csSup ⟨B, forall_mem_range.2 hB⟩ (mem_range_self y)
  have h_sup : S ≤ max (|S| / 2) c :=
    Real.sSup_le (forall_mem_range.2 fun y ↦ le_max_iff.2 <| h |S| (abs_nonneg _)
      (fun z ↦ (h_le_sup z).trans (le_abs_self _)) y) (le_max_of_le_right hc)
  have h_sup_le : S ≤ c := by
    rcases le_max_iff.1 h_sup with h' | h'
    · rcases le_or_gt S 0 with h₀ | h₀
      · linarith
      · rw [abs_of_pos h₀] at h'
        linarith
    · exact h'
  exact (h_le_sup x).trans h_sup_le

/-- For `a ≤ b`, the supremum of `r c` over `r ∈ [a, b]` is `max(a c, b c)`. -/
theorem sSup_image_mul_const_Icc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    sSup ((· * c) '' Icc a b) = max (a * c) (b * c) := by
  rw [← uIcc_of_le hab, image_mul_const_uIcc, uIcc, csSup_Icc min_le_max]

end Real

section
open Set

public section

namespace TauCeti

/-- If `|φ x - φ y| ≤ w x + w y` for all `x` and `y`, then there is a constant `a` such that
`|φ x - a| ≤ w x` for every `x`.

Compare the centering argument in M. Cipollina, `MCMC.ToMathlib.Probability.Kernel.Contraction`.
-/
theorem exists_forall_abs_sub_le_of_abs_sub_le_add {X : Type*} {φ w : X → ℝ}
    (hlip : ∀ x y, |φ x - φ y| ≤ w x + w y) :
    ∃ a, ∀ x, |φ x - a| ≤ w x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  let _ := hX
  obtain ⟨a, ha, ha'⟩ := exists_between_of_forall_le (range_nonempty fun x ↦ φ x - w x)
    (range_nonempty fun x ↦ φ x + w x) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      linarith [(abs_le.1 (hlip x y)).2])
  refine ⟨a, fun x ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have h : a ≤ φ x + w x := ha' (mem_range_self x)
    linarith
  · have h : φ x - w x ≤ a := ha (mem_range_self x)
    linarith

end TauCeti

end

end
