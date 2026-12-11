/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# The Beck–Fiala theorem

If every point of a finite type `V` lies in at most `t ≥ 1` sets of a finite family
`S : ι → Finset V`, then the discrepancy of the family is at most `2t − 1`, a bound independent of
how many points and sets there are (`TauCeti.setSystemDisc_le_two_mul_sub_one`).

The proof is the floating-colour argument. Start from the fractional colouring `y = 0` in the
cube `[-1, 1]^V`. A point is frozen when `y v = ±1` and floating otherwise, and a set is dangerous
when it contains more than `t` floating points. By double counting, fewer sets are dangerous than
points are floating (`TauCeti.card_filter_lt_card_inter_lt_card`), so there is a nonzero direction
which vanishes on the frozen points and keeps the sum over every dangerous set unchanged. Moving
`y` along it until a new coordinate reaches `±1` freezes one more point. When every point is frozen,
`y` is a colouring. A set keeps its initial sum while it is dangerous; once it is not, at most `t`
of its points still move, each by less than `2`. So the final imbalance of every set is less than
`2t`, and being an integer it is at most `2t − 1`.

The induction is carried out from an arbitrary starting point of the cube: every `y ∈ [-1, 1]^V`
can be rounded to a colouring which agrees with `y` on its frozen points and changes the sum over
every set by less than `2t` (`TauCeti.exists_coloring_abs_sum_sub_lt`).

## Main results

* `TauCeti.card_filter_lt_card_inter_lt_card`: for a nonempty set `P` of points, each in at most
  `t` sets, fewer than `#P` sets meet `P` in more than `t` points.
* `TauCeti.exists_coloring_abs_sum_sub_lt`: the rounding of a fractional colouring.
* `TauCeti.setSystemDisc_le_two_mul_sub_one`: the Beck–Fiala theorem.

## References

* J. Beck and T. Fiala, *"Integer-making" theorems*, Discrete Appl. Math. 3 (1981), 1–8.
* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), Theorem 2.2 and Lemma 2.3.
* A. Nikolov, *Discrepancy Theory*, lecture notes, Prague Summer School 2018, Lecture 3,
  Theorem 2.
-/

public section

namespace TauCeti

open Finset

variable {ι V : Type*}

/-- If every point of a nonempty set `P` lies in at most `t` of the sets `S i`, then fewer than
`#P` of the sets meet `P` in more than `t` points. -/
theorem card_filter_lt_card_inter_lt_card [Fintype ι] [DecidableEq V] (S : ι → Finset V) {t : ℕ}
    {P : Finset V} (hP : P.Nonempty) (hdeg : ∀ v ∈ P, #{i | v ∈ S i} ≤ t) :
    #{i | t < #(S i ∩ P)} < #P := by
  have h := card_nsmul_le_card_nsmul (r := fun i v ↦ v ∈ S i) (s := {i | t < #(S i ∩ P)})
    (t := P) (m := t + 1) (n := t)
    (fun i hi ↦ by
      rw [bipartiteAbove, filter_mem_eq_inter, inter_comm]
      exact (mem_filter.1 hi).2)
    (fun v hv ↦ by
      rw [bipartiteBelow]
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg v hv))
  simp only [smul_eq_mul] at h
  have := hP.card_pos
  nlinarith

/-- If fewer sets are listed in `D` than there are points in `P`, some nonzero real vector
vanishes outside `P` and has sum `0` over every set `S i` with `i ∈ D`. -/
private theorem exists_ne_zero_sum_eq_zero [Finite V] (S : ι → Finset V) {P : Finset V}
    {D : Finset ι} (h : #D < #P) :
    ∃ δ : V → ℝ, δ ≠ 0 ∧ (∀ v ∉ P, δ v = 0) ∧ ∀ i ∈ D, ∑ v ∈ S i, δ v = 0 := by
  classical
  have := Fintype.ofFinite V
  -- The constraints form a linear map with fewer coordinates than unknowns.
  let f : (V → ℝ) →ₗ[ℝ] ((Pᶜ : Finset V) ⊕ D → ℝ) :=
    LinearMap.pi (Sum.elim (fun v ↦ LinearMap.proj (v : V)) fun i ↦ ∑ v ∈ S i, LinearMap.proj v)
  have hrank : Module.finrank ℝ ((Pᶜ : Finset V) ⊕ D → ℝ) < Module.finrank ℝ (V → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe,
      card_compl]
    have := P.card_le_univ
    omega
  obtain ⟨δ, hδ, hne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have hfδ : f δ = 0 := LinearMap.mem_ker.1 hδ
  refine ⟨δ, hne, fun v hv ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [f] using congrFun hfδ (Sum.inl ⟨v, mem_compl.2 hv⟩)
  · simpa [f] using congrFun hfδ (Sum.inr ⟨i, hi⟩)

/-- Moving a point `a ∈ [-1, 1]` in direction `d ≠ 0` by a step `c ≥ 0` no longer than the
distance to the end of the interval in that direction keeps it in `[-1, 1]`. -/
private theorem abs_add_mul_le_one {a d c : ℝ} (ha : |a| ≤ 1) (hd : d ≠ 0) (hc₀ : 0 ≤ c)
    (hc : c ≤ (if 0 < d then 1 - a else -1 - a) / d) : |a + c * d| ≤ 1 := by
  rw [abs_le] at ha ⊢
  rcases hd.lt_or_gt with hd | hd
  · simp only [hd.not_gt, ↓reduceIte, le_div_iff_of_neg hd] at hc
    constructor <;> nlinarith
  · simp only [hd, ↓reduceIte, le_div_iff₀ hd] at hc
    constructor <;> nlinarith

/-- In the cube `[-1, 1]^V`, moving along a nonzero direction which vanishes on the coordinates
equal to `±1` reaches a point of the cube at which a new coordinate equals `±1`. -/
private theorem exists_abs_add_mul_eq_one [Finite V] {y δ : V → ℝ} (hy : ∀ v, |y v| ≤ 1)
    (hδ : δ ≠ 0) (hδy : ∀ v, |y v| = 1 → δ v = 0) :
    ∃ c : ℝ, (∀ v, |y v + c * δ v| ≤ 1) ∧ ∃ v, |y v| < 1 ∧ |y v + c * δ v| = 1 := by
  have := Fintype.ofFinite V
  -- Step to the first coordinate that reaches the boundary of `[-1, 1]`.
  let g : V → ℝ := fun v ↦ (if 0 < δ v then 1 - y v else -1 - y v) / δ v
  have hg (v : V) (hv : δ v ≠ 0) : 0 ≤ g v := by
    have := abs_le.1 (hy v)
    rcases hv.lt_or_gt with hv | hv
    · exact div_nonneg_of_nonpos (by simp only [hv.not_gt, ↓reduceIte]; linarith) hv.le
    · exact div_nonneg (by simp only [hv, ↓reduceIte]; linarith) hv.le
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image {v | δ v ≠ 0} g
    (by simpa [filter_nonempty_iff] using Function.ne_iff.1 hδ)
  have hv₀ : δ v₀ ≠ 0 := (mem_filter.1 hv₀).2
  refine ⟨g v₀, fun v ↦ ?_, v₀, (hy v₀).lt_of_ne fun h ↦ hv₀ (hδy v₀ h), ?_⟩
  · by_cases hv : δ v = 0
    · simpa [hv] using hy v
    · exact abs_add_mul_le_one (hy v) hv (hg v₀ hv₀) (hmin v (mem_filter.2 ⟨mem_univ _, hv⟩))
  · simp only [g, div_mul_cancel₀ _ hv₀]
    split_ifs <;> simp

/-- If a set `s` meets the floating points `P` of a fractional colouring `y` in at most `t ≥ 1`
points, then any colouring `x` which agrees with `y` outside `P` changes the sum over `s` by less
than `2t`. -/
private theorem abs_sum_sub_lt_two_mul [DecidableEq V] {s P : Finset V} {x : V → ℤˣ} {y : V → ℝ}
    {t : ℕ} (ht : 1 ≤ t) (hy : ∀ v ∈ P, |y v| < 1) (hx : ∀ v ∉ P, ((x v : ℤ) : ℝ) = y v)
    (hs : #(s ∩ P) ≤ t) : |∑ v ∈ s, (((x v : ℤ) : ℝ) - y v)| < 2 * t := by
  rw [← sum_subset inter_subset_left fun v hvs hv ↦ by
    rw [hx v fun hvP ↦ hv (mem_inter.2 ⟨hvs, hvP⟩), sub_self]]
  rcases (s ∩ P).eq_empty_or_nonempty with he | hne
  · simp only [he, sum_empty, abs_zero]
    positivity
  · calc |∑ v ∈ s ∩ P, (((x v : ℤ) : ℝ) - y v)|
        ≤ ∑ v ∈ s ∩ P, |((x v : ℤ) : ℝ) - y v| := abs_sum_le_sum_abs _ _
      _ < ∑ _v ∈ s ∩ P, (2 : ℝ) := sum_lt_sum_of_nonempty hne fun v hv ↦ by
        have := hy v (mem_inter.1 hv).2
        linarith [abs_sub ((x v : ℤ) : ℝ) (y v), abs_unit_intCast (α := ℝ) (x v)]
      _ ≤ 2 * t := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        gcongr

/-- **Rounding a fractional colouring.** For finitely many points and sets, let every point lie in
at most `t ≥ 1` of the sets `S i`. Every `y ∈ [-1, 1]^V` can be rounded to a colouring
`x : V → ℤˣ` which agrees with `y` wherever `y v = ±1` and changes the sum over every set by less
than `2t`: `|∑ v ∈ S i, (x v - y v)| < 2t`. -/
theorem exists_coloring_abs_sum_sub_lt [Fintype ι] [Finite V] [DecidableEq V]
    (S : ι → Finset V) {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ v, #{i | v ∈ S i} ≤ t) {y : V → ℝ}
    (hy : ∀ v, |y v| ≤ 1) :
    ∃ x : V → ℤˣ, (∀ v, |y v| = 1 → ((x v : ℤ) : ℝ) = y v) ∧
      ∀ i, |∑ v ∈ S i, (((x v : ℤ) : ℝ) - y v)| < 2 * t := by
  have := Fintype.ofFinite V
  -- Induction on the number of floating points `P`, the coordinates of `y` inside `(-1, 1)`.
  induction hn : #{v | |y v| < 1} using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  set P : Finset V := {v | |y v| < 1}
  have hfrozen (v : V) (hv : v ∉ P) : |y v| = 1 :=
    (hy v).eq_of_not_lt fun h ↦ hv (mem_filter.2 ⟨mem_univ v, h⟩)
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · -- Every point is frozen, so `y` is itself a colouring.
    have hx (v : V) : (((if 0 < y v then 1 else -1 : ℤˣ) : ℤ) : ℝ) = y v := by
      rcases (abs_eq zero_le_one).1 (hfrozen v (by simp [hPe])) with h | h <;> norm_num [h]
    refine ⟨fun v ↦ if 0 < y v then 1 else -1, fun v _ ↦ hx v, fun i ↦ ?_⟩
    simp only [hx, sub_self, sum_const_zero, abs_zero]
    positivity
  -- Fewer sets are dangerous than points are floating, so some nonzero direction `δ` fixes the
  -- frozen points and the sums over dangerous sets; move along it to freeze one more point.
  obtain ⟨δ, hδ, hδP, hδD⟩ :=
    exists_ne_zero_sum_eq_zero S (card_filter_lt_card_inter_lt_card S hPne fun v _ ↦ hdeg v)
  have hδy (v : V) (hv : |y v| = 1) : δ v = 0 := hδP v (by simp [P, hv])
  obtain ⟨c, hc, v₀, hv₀, hv₀'⟩ := exists_abs_add_mul_eq_one hy hδ hδy
  have hlt : #{v | |y v + c * δ v| < 1} < n := by
    rw [← hn]
    refine card_lt_card ((ssubset_iff_of_subset fun v hv ↦ ?_).2 ⟨v₀, ?_, ?_⟩)
    · by_contra hvP
      have := (mem_filter.1 hv).2
      rw [hδy v (hfrozen v hvP), mul_zero, add_zero, hfrozen v hvP] at this
      exact this.false
    · simpa [P] using hv₀
    · simp [hv₀']
  obtain ⟨x, hxF, hxS⟩ := ih _ hlt hc rfl
  have hxy (v : V) (hv : |y v| = 1) : ((x v : ℤ) : ℝ) = y v := by
    simpa [hδy v hv] using hxF v (by simp [hδy v hv, hv])
  refine ⟨x, hxy, fun i ↦ ?_⟩
  by_cases hi : t < #(S i ∩ P)
  · -- A dangerous set keeps its sum along `δ`.
    have hsum : ∑ v ∈ S i, (((x v : ℤ) : ℝ) - (y v + c * δ v)) =
        ∑ v ∈ S i, (((x v : ℤ) : ℝ) - y v) - c * ∑ v ∈ S i, δ v := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ ↦ by ring
    rw [hδD i (by simpa using hi), mul_zero, sub_zero] at hsum
    exact hsum ▸ hxS i
  · exact abs_sum_sub_lt_two_mul ht (fun v hv ↦ (mem_filter.1 hv).2)
      (fun v hv ↦ hxy v (hfrozen v hv)) (not_lt.1 hi)

/-- **The Beck–Fiala theorem.** If every point lies in at most `t ≥ 1` sets of a finite family
`S` of subsets of a finite type `V`, then the discrepancy of the family is at most `2t − 1`. -/
theorem setSystemDisc_le_two_mul_sub_one [Finite ι] [Finite V] (S : ι → Finset V) (t : ℕ)
    (ht : 1 ≤ t) (hdeg : ∀ v, Nat.card {i // v ∈ S i} ≤ t) :
    setSystemDisc S ≤ 2 * t - 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, -, hx⟩ := exists_coloring_abs_sum_sub_lt S ht
    (fun v ↦ by simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hdeg v)
    (y := 0) (by simp)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine (setSystemDisc_le_iff S (by linarith)).2 ⟨x, fun i ↦ ?_⟩
  -- The imbalance is an integer below `2t`, hence at most `2t − 1`.
  have h : |∑ v ∈ S i, (x v : ℤ)| < 2 * t := by
    have h : ((|∑ v ∈ S i, (x v : ℤ)| : ℤ) : ℝ) < 2 * t := by
      simpa [← Int.cast_sum, ← Int.cast_abs] using hx i
    exact_mod_cast h
  have h' : |∑ v ∈ S i, (x v : ℤ)| ≤ 2 * t - 1 := by omega
  rw [← Int.cast_sum, ← Int.cast_abs]
  exact_mod_cast h'

end TauCeti
