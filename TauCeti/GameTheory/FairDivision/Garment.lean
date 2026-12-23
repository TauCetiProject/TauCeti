/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
/-!
# Garment-consistent division of a bankrupt estate
Claimants `i : ι` hold claims `d i` against an estate `E`. A division of `E`
(`TauCeti.FairDivision.IsDivision`) gives each claimant an award between `0` and its claim, and
the awards add up to `E`. The contested-garment rule gives the claimant with claim `a`, when an
amount `t` is divided with a claimant with claim `b`, the share `garmentShare a b t`: what `b`
concedes, `max (t - b) 0`, plus half of what neither concedes. A vector of awards is
garment-consistent (`TauCeti.FairDivision.IsGarmentConsistent`) when every two distinct claimants
split what they jointly receive by this rule.
For nonnegative claims and an estate between `0` and the total claim, exactly one division is
garment-consistent (Aumann–Maschler). For existence, some level `l` makes the constrained equal
awards `min (d i / 2) l` of the half-claims add up to `min E (∑ i, d i - E)`; the awards
`min (d i / 2) l`, or `d i - min (d i / 2) l` when the estate exceeds half the total claim, then
form a garment-consistent division. For uniqueness, two different divisions with the same total
have claimants `i` and `j` with `x i < y i` and `y j < x j`, contradicting monotonicity of the
garment share in the amount divided.
## Main definitions and results
* `TauCeti.FairDivision.garmentShare`, `IsDivision`, `IsGarmentConsistent`, and
  `garmentShare_add_swap`, `garmentShare_monotone`: the two garment shares add up to the amount
  divided, and each is nondecreasing in it.
* `TauCeti.FairDivision.existsUnique_isDivision_isGarmentConsistent`.
## References
* A. Karlin and Y. Peres, *Game Theory, Alive*, Definition 11.2.1 and the garment rule
  (pp. 198–199), Definition 11.2.2 and Theorem 11.2.3 (pp. 200–201).
-/
public section
namespace TauCeti.FairDivision
variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
/-- The contested-garment share of the claimant with claim `a` against a claimant with claim
`b`, when the amount `t` is divided: what the other concedes, `max (t - b) 0`, plus half of what
neither concedes. -/
noncomputable def garmentShare (a b t : ℝ) : ℝ :=
  (t + max (t - b) 0 - max (t - a) 0) / 2
theorem garmentShare_def (a b t : ℝ) :
    garmentShare a b t = (t + max (t - b) 0 - max (t - a) 0) / 2 := by unfold garmentShare; rfl
/-- A division of the estate `E` among claims `d`: every award is nonnegative and at most its
claim, and the awards add up to `E`. -/
def IsDivision (d : ι → ℝ) (E : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ d i) ∧ ∑ i, x i = E
theorem isDivision_iff {E : ℝ} {x : ι → ℝ} :
    IsDivision d E x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ d i) ∧ ∑ i, x i = E := by unfold IsDivision; rfl
theorem IsDivision.mk {E : ℝ} {x : ι → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ d i) (hs : ∑ i, x i = E) :
    IsDivision d E x := isDivision_iff.2 ⟨h, hs⟩
theorem IsDivision.nonneg {E : ℝ} {x : ι → ℝ} (h : IsDivision d E x) (i : ι) :
    0 ≤ x i := ((isDivision_iff.1 h).1 i).1
theorem IsDivision.le {E : ℝ} {x : ι → ℝ} (h : IsDivision d E x) (i : ι) :
    x i ≤ d i := ((isDivision_iff.1 h).1 i).2
theorem IsDivision.sum_eq {E : ℝ} {x : ι → ℝ} (h : IsDivision d E x) :
    ∑ i, x i = E := (isDivision_iff.1 h).2
/-- Pairwise consistency with the contested-garment rule: every two distinct claimants split
what they jointly receive as the contested-garment rule splits it between their two claims. -/
omit [Fintype ι] in def IsGarmentConsistent (d x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → x i = garmentShare (d i) (d j) (x i + x j)
omit [Fintype ι] in theorem isGarmentConsistent_iff {x : ι → ℝ} :
    IsGarmentConsistent d x ↔ ∀ i j, i ≠ j → x i = garmentShare (d i) (d j) (x i + x j) := by
  unfold IsGarmentConsistent; rfl
omit [Fintype ι] in
theorem IsGarmentConsistent.eq {x : ι → ℝ} (h : IsGarmentConsistent d x) {i j : ι} (hij : i ≠ j) :
    x i = garmentShare (d i) (d j) (x i + x j) := isGarmentConsistent_iff.1 h i j hij
/-- The two contested-garment shares of an amount `t` add up to `t`. -/
@[simp] theorem garmentShare_add_swap (a b t : ℝ) :
    garmentShare a b t + garmentShare b a t = t := by
  unfold garmentShare; ring
/-- The contested-garment share is nondecreasing in the amount divided. -/
theorem garmentShare_monotone (a b : ℝ) : Monotone (garmentShare a b) := fun s t hst ↦ by
  have h₁ := abs_max_sub_max_le_abs (t - a) (s - a) 0
  rw [show t - a - (s - a) = t - s by ring, abs_of_nonneg (sub_nonneg.2 hst)] at h₁
  have h₂ : max (s - b) 0 ≤ max (t - b) 0 := max_le_max_right 0 (sub_le_sub_right hst b)
  unfold garmentShare
  rw [div_le_div_iff_of_pos_right two_pos]
  linarith [le_abs_self (max (t - a) 0 - max (s - a) 0)]
/-- Two claimants who both take the constrained equal award `min (· / 2) l`, or both the loss
`· - min (· / 2) l`, of their half-claims, split their total by the contested-garment rule. -/
theorem garment_pair (a b l : ℝ) :
    min (a / 2) l = garmentShare a b (min (a / 2) l + min (b / 2) l) ∧
      a - min (a / 2) l = garmentShare a b (a - min (a / 2) l + (b - min (b / 2) l)) := by
  unfold garmentShare
  constructor <;> (simp only [min_def, max_def]; split_ifs <;> linarith)
/-- Some `l ≥ 0` makes the awards `min (d i / 2) l` add up to `c`, for `0 ≤ c ≤ ∑ i, d i / 2`. -/
theorem exists_sum_min_half_eq {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ ∑ i, d i / 2) :
    ∃ l, 0 ≤ l ∧ ∑ i, min (d i / 2) l = c := by
  have htop : ∑ i, min (d i / 2) (∑ j, max (d j / 2) 0) = ∑ i, d i / 2 :=
    Finset.sum_congr rfl fun i _ ↦ min_eq_left <| (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ max (d j / 2) 0) (fun j _ ↦ le_max_right _ _)
        (Finset.mem_univ i))
  obtain ⟨l, hlmem, hl⟩ := intermediate_value_Icc
    (Finset.sum_nonneg fun i _ ↦ le_max_right (d i / 2) 0)
    (by fun_prop : Continuous fun l : ℝ ↦ ∑ i, min (d i / 2) l).continuousOn
    (show c ∈ Set.Icc (∑ i, min (d i / 2) 0) (∑ i, min (d i / 2) (∑ j, max (d j / 2) 0)) by
      rw [htop]
      exact ⟨(Finset.sum_nonpos fun i _ ↦ min_le_right _ _).trans hc0, hc⟩)
  exact ⟨l, hlmem.1, hl⟩
/-- Two garment-consistent award vectors with the same total are equal. -/
theorem IsGarmentConsistent.eq_of_sum_eq {x y : ι → ℝ} (hx : IsGarmentConsistent d x)
    (hy : IsGarmentConsistent d y) (hs : ∑ i, x i = ∑ i, y i) : x = y := by
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi⟩ : ∃ i, y i < x i := by
    by_contra h
    push Not at h
    exact hk ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).1 hs k (Finset.mem_univ k)).symm
  obtain ⟨j, hj⟩ : ∃ j, x j < y j := by
    by_contra h
    push Not at h
    exact hk ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ h j).1 hs.symm k (Finset.mem_univ k))
  have hij : i ≠ j := by rintro rfl; linarith
  rcases le_total (y i + y j) (x i + x j) with hle | hle
  · have := garmentShare_monotone (d j) (d i) (show y j + y i ≤ x j + x i by linarith)
    rw [← hy.eq hij.symm, ← hx.eq hij.symm] at this
    linarith
  · have := garmentShare_monotone (d i) (d j) (show x i + x j ≤ y i + y j by linarith)
    rw [← hx.eq hij, ← hy.eq hij] at this
    linarith
/-- The Talmud-form vector at a level `l` with `∑ i, min (d i / 2) l = min E (∑ i, d i - E)` is a
garment-consistent division of `E`. -/
theorem talmud_isDivision_isGarmentConsistent (hd : ∀ i, 0 ≤ d i) {E l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∑ i, min (d i / 2) l = min E ((∑ i, d i) - E)) :
    IsDivision d E (fun i ↦ if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l) ∧
      IsGarmentConsistent d
        (fun i ↦ if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l) := by
  have hml : ∀ i, 0 ≤ min (d i / 2) l ∧ min (d i / 2) l ≤ d i / 2 :=
    fun i ↦ ⟨le_min (by linarith [hd i]) hl0, min_le_left _ _⟩
  refine ⟨IsDivision.mk (fun i ↦ ?_) ?_, isGarmentConsistent_iff.2 fun i j _ ↦ ?_⟩
  · have h1 := (hml i).1; have h2 := (hml i).2; split_ifs <;> constructor <;> linarith [hd i]
  · split_ifs with h
    · rw [hl, min_eq_left (by linarith)]
    · rw [Finset.sum_sub_distrib, hl, min_eq_right (by linarith)]; ring
  · split_ifs
    exacts [(garment_pair (d i) (d j) l).1, (garment_pair (d i) (d j) l).2]
/-- **Aumann–Maschler.** For nonnegative claims `d` and an estate `E` between `0` and the total
claim, exactly one division of `E` is pairwise consistent with the contested-garment rule. -/
theorem existsUnique_isDivision_isGarmentConsistent (hd : ∀ i, 0 ≤ d i) (hE : 0 ≤ E)
    (hED : E ≤ ∑ i, d i) :
    ∃! x : ι → ℝ, IsDivision d E x ∧ IsGarmentConsistent d x := by
  obtain ⟨l, hl0, hl⟩ := exists_sum_min_half_eq (c := min E ((∑ i, d i) - E))
    (le_min hE (sub_nonneg.2 hED))
    (by rw [← Finset.sum_div _ _ _, le_div_iff₀ two_pos]
        linarith [min_le_left E ((∑ i, d i) - E), min_le_right E ((∑ i, d i) - E)])
  obtain ⟨hxd, hxc⟩ := talmud_isDivision_isGarmentConsistent hd hl0 hl
  exact ⟨_, ⟨hxd, hxc⟩, fun y ⟨hyd, hyc⟩ ↦
    hyc.eq_of_sum_eq hxc (hyd.sum_eq.trans hxd.sum_eq.symm)⟩
end TauCeti.FairDivision
