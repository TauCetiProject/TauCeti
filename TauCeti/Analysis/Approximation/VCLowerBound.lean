/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Combinatorics.SetFamily.VCDimSet

/-!
# A lower bound for approximation from classes of bounded VC dimension

Let `F` be a class of real functions on a pseudometric space `X` for which the family of positivity
sets `{x | 0 < g x}`, `g ∈ F`, has finite VC dimension. If a finite set `s ⊆ X` has more points than
this VC dimension, then some pattern of signs on `s` is not realized by `F`. A Lipschitz function
`f` with the values `±h` on `s` that follow this pattern is then at distance at least `h` from every
`g ∈ F`, at some point of `s`: there `f` and `g` have opposite signs.

On `[0, 1]` the `m + 1` equally spaced nodes `j / m` give a function `f` in the unit ball of `Lip 1`
at uniform distance at least `1 / (2 m + 1)` from every member of a class of VC dimension at most
`m`. This bounds from below the rate of approximation by any nonlinear class, such as neural
networks of a given architecture, in terms of its VC dimension alone.

## Main definitions

* `TauCeti.lipBall`: the unit ball of `Lip 1` on `[0, 1]`, for the sum of the bound and the
  Lipschitz constant.

## Main results

* `TauCeti.exists_lipschitzWith_far_of_vcDimSet_lt_card`: the lower bound on a pseudometric space,
  for a finite set of nodes.
* `TauCeti.exists_lipBall_far_of_vcDimSet_le`: the lower bound `1 / (2 m + 1)` for the unit ball of
  `Lip 1` on `[0, 1]`.

## References

* R. DeVore, B. Hanin and G. Petrova, *Neural network approximation*, Acta Numerica 30 (2021),
  327–444, (5.14)–(5.15), pp. 386–387. There the far function is a sum of bumps of disjoint
  supports; here it is a Lipschitz extension from the nodes, which gives a better constant.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-! ### The unit ball of `Lip 1` -/

/-- The unit ball of `Lip 1` on `[0, 1]` for the norm `‖f‖_C + |f|_Lip`: the functions `f : ℝ → ℝ`
that are bounded on `[0, 1]` by some `M` and have there some Lipschitz constant `L`, with
`M + L ≤ 1`. Nothing is asked of `f` off `[0, 1]`. -/
def lipBall : Set (ℝ → ℝ) :=
  {f | ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ M + L ≤ 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|}

/-- Membership in the unit ball of `Lip 1` on `[0, 1]`: a bound `M` and a Lipschitz constant `L` on
`[0, 1]` with `M + L ≤ 1`. -/
theorem mem_lipBall_iff {f : ℝ → ℝ} :
    f ∈ lipBall ↔ ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ M + L ≤ 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| :=
  Iff.rfl

/-- A function in the unit ball of `Lip 1` is bounded by `1` on `[0, 1]`. -/
theorem abs_le_one_of_mem_lipBall {f : ℝ → ℝ} (hf : f ∈ lipBall) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x| ≤ 1 := by
  obtain ⟨M, L, -, hL, hML, hM, -⟩ := mem_lipBall_iff.1 hf
  linarith [hM x hx]

/-- A function in the unit ball of `Lip 1` is `1`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_one_of_mem_lipBall {f : ℝ → ℝ} (hf : f ∈ lipBall) :
    LipschitzOnWith 1 f (Icc 0 1) := by
  obtain ⟨M, L, hM, -, hML, -, hL⟩ := mem_lipBall_iff.1 hf
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one]
  exact (hL x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- The constant `c` is in the unit ball of `Lip 1` if and only if `|c| ≤ 1`. -/
@[simp]
theorem const_mem_lipBall_iff {c : ℝ} : (fun _ ↦ c) ∈ lipBall ↔ |c| ≤ 1 :=
  ⟨fun h ↦ abs_le_one_of_mem_lipBall h (left_mem_Icc.2 zero_le_one), fun h ↦
    mem_lipBall_iff.2 ⟨|c|, 0, abs_nonneg c, le_rfl, by rwa [add_zero], fun _ _ ↦ le_rfl,
      fun _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul]⟩⟩

/-! ### The lower bound -/

variable {X : Type*} [PseudoMetricSpace X]

/-- **Approximation from a class of bounded VC dimension.** Let `F` be a class of real functions on
a pseudometric space, and let `s` be a finite set with more points than the VC dimension of the
family of positivity sets `{x | 0 < g x}`, `g ∈ F`. If `2 h ≤ K d(x, y)` for any two points of `s`,
then there is a `K`-Lipschitz function `f` with `|f| ≤ h` such that every `g ∈ F` has
`h ≤ |f x - g x|` at some point `x` of `s`. -/
theorem exists_lipschitzWith_far_of_vcDimSet_lt_card {F : Set (X → ℝ)} {s : Finset X}
    (hF : vcDimSet ((fun g : X → ℝ ↦ {x | 0 < g x}) '' F) < s.card) {h : ℝ} (hh : 0 ≤ h)
    {K : ℝ≥0} (hs : (s : Set X).Pairwise fun x y ↦ 2 * h ≤ K * dist x y) :
    ∃ f : X → ℝ, LipschitzWith K f ∧ (∀ x, |f x| ≤ h) ∧ ∀ g ∈ F, ∃ x ∈ s, h ≤ |f x - g x| := by
  classical
  -- a subset `u` of the nodes that is not cut out by any positivity set
  obtain ⟨u, -, hu⟩ : ∃ u ⊆ s, ∀ g ∈ F, ∃ x ∈ s, ¬(0 < g x ↔ x ∈ u) := by
    by_contra! hcon
    refine hF.not_ge (card_le_vcDimSet fun u hu ↦ ?_)
    obtain ⟨g, hg, hgu⟩ := hcon u hu
    exact ⟨_, mem_image_of_mem _ hg, hgu⟩
  have hlip : LipschitzOnWith K (fun x ↦ if x ∈ u then h else -h) s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h0 : 0 ≤ K * dist x y := by positivity
    rcases eq_or_ne x y with rfl | hxy
    · rwa [dist_self]
    · have h1 := hs hx hy hxy
      rw [Real.dist_eq]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨f, hf, hfs⟩ := hlip.extend_real
  refine ⟨fun x ↦ max (-h) (min h (f x)), (hf.const_min h).const_max (-h), fun x ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun g hg ↦ ?_⟩
  obtain ⟨x, hx, hgx⟩ := hu g hg
  refine ⟨x, hx, ?_⟩
  have hfx : f x = if x ∈ u then h else -h := (hfs hx).symm
  simp only [hfx]
  by_cases hxu : x ∈ u
  · have hgx : g x ≤ 0 := not_lt.1 fun hpos ↦ hgx (iff_of_true hpos hxu)
    rw [ite_eq_left hxu, min_self, max_eq_right (by linarith)]
    exact le_abs.2 (Or.inl (by linarith))
  · have hgx : 0 < g x := not_le.1 fun hneg ↦ hgx (iff_of_false hneg.not_gt hxu)
    rw [ite_eq_right hxu, min_eq_right (by linarith), max_self]
    exact le_abs.2 (Or.inr (by linarith))

/-- **Approximation of the unit ball of `Lip 1` from a class of bounded VC dimension.** If the
positivity sets `{x | 0 < g x}`, `g ∈ F`, form a family of VC dimension at most `m`, then some `f`
in the unit ball of `Lip 1` on `[0, 1]` is at uniform distance at least `1 / (2 m + 1)` on `[0, 1]`
from every `g ∈ F`. -/
theorem exists_lipBall_far_of_vcDimSet_le (F : Set (ℝ → ℝ)) {m : ℕ}
    (hF : vcDimSet ((fun g : ℝ → ℝ ↦ {x | 0 < g x}) '' F) ≤ m) :
    ∃ f ∈ lipBall, ∀ g ∈ F, ∃ x ∈ Icc (0 : ℝ) 1, 1 / (2 * (m : ℝ) + 1) ≤ |f x - g x| := by
  set h : ℝ := 1 / (2 * (m : ℝ) + 1) with hh
  have hh0 : 0 ≤ h := by positivity
  -- for `m = 0` the only node is `0 / 0 = 0`
  let s : Finset ℝ := (Finset.range (m + 1)).image fun j : ℕ ↦ (j : ℝ) / m
  have hs01 : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    exact ⟨by positivity, div_le_one_of_le₀ hjm (Nat.cast_nonneg m)⟩
  have hcard : s.card = m + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp_all
    · exact Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.2 hm.ne')).1 hij)
  have hsep : (s : Set ℝ).Pairwise fun x y ↦ 2 * h ≤ (2 * m * h.toNNReal : ℝ≥0) * dist x y := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hm : (m : ℝ) ≠ 0 := fun hm ↦ hxy (by simp [hm])
    have hij : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have hij' : (i : ℤ) - j ≠ 0 :=
        sub_ne_zero.2 fun h ↦ hxy (by rw [Int.natCast_inj.1 h])
      exact_mod_cast Int.one_le_abs hij'
    have hdist : (m : ℝ) * dist ((i : ℝ) / m) (j / m) = |(i : ℝ) - j| := by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hm]
    calc 2 * h ≤ 2 * h * |(i : ℝ) - j| := le_mul_of_one_le_right (by positivity) hij
      _ = (2 * m * h.toNNReal : ℝ≥0) * dist ((i : ℝ) / m) (j / m) := by
        rw [← hdist]
        push_cast
        rw [Real.coe_toNNReal h hh0]
        ring
  obtain ⟨f, hfL, hfh, hfF⟩ := exists_lipschitzWith_far_of_vcDimSet_lt_card (s := s)
    (hF.trans_lt (by rw [hcard]; exact_mod_cast Nat.lt_succ_self m)) hh0 hsep
  refine ⟨f, mem_lipBall_iff.2 ⟨h, 2 * m * h, hh0, by positivity, ?_, fun x _ ↦ hfh x,
    fun x _ y _ ↦ ?_⟩, fun g hg ↦ ?_⟩
  · rw [hh]
    exact le_of_eq (by field_simp; ring)
  · simpa [Real.dist_eq, Real.coe_toNNReal h hh0] using hfL.dist_le_mul x y
  · obtain ⟨x, hx, hgx⟩ := hfF g hg
    exact ⟨x, hs01 x hx, hgx⟩

end TauCeti
