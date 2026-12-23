/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Divisions, the contested-garment rule and the Talmud allocation

Claimants `i : ι` hold claims `d i` against an estate `E`. A division of `E`
(`TauCeti.FairDivision.IsDivision`) gives each claimant an award between `0` and its claim, and
the awards add up to `E`. The contested-garment rule gives the claimant with claim `a`, when an
amount `t` is divided with a claimant with claim `b`, the share `garmentShare a b t`: what `b`
concedes, `max (t - b) 0`, plus half of what neither concedes. A vector of awards is
garment-consistent (`TauCeti.FairDivision.IsGarmentConsistent`) when every two distinct claimants
split what they jointly receive by this rule; `TauCeti.FairDivision.IsTalmudAllocation` is the
Talmud allocation.

The two garment shares add up to `t`, the share is nondecreasing in `t`, and it is piecewise
linear in `t`, with slopes `0`, `1/2` and `1`.
## References

* A. Karlin and Y. Peres, *Game Theory, Alive*, Definition 11.2.1 and the garment rule
  (pp. 198–199), Definition 11.2.2 and Theorem 11.2.3 (pp. 200–201).
-/
public section
namespace TauCeti.FairDivision
/-- The contested-garment share of the claimant with claim `a` against a claimant with claim
`b`, when the amount `t` is divided: what the other concedes, `max (t - b) 0`, plus half of what
neither concedes. -/
noncomputable def garmentShare (a b t : ℝ) : ℝ :=
  (t + max (t - b) 0 - max (t - a) 0) / 2
theorem garmentShare_def (a b t : ℝ) :
    garmentShare a b t = (t + max (t - b) 0 - max (t - a) 0) / 2 := by unfold garmentShare; rfl
/-- The two contested-garment shares of an amount `t` add up to `t`. -/
@[simp] theorem garmentShare_add_swap (a b t : ℝ) :
    garmentShare a b t + garmentShare b a t = t := by
  unfold garmentShare; ring
/-- The contested-garment share is nondecreasing in the amount divided. -/
theorem garmentShare_monotone (a b : ℝ) : Monotone (garmentShare a b) := fun s t hst ↦ by
  unfold garmentShare; simp only [max_def]; split_ifs <;> linarith
/-- Below both claims, the contested-garment share is half the amount divided. -/
theorem garmentShare_of_le_min {a b t : ℝ} (h : t ≤ min a b) : garmentShare a b t = t / 2 := by
  rw [garmentShare_def, max_eq_right (sub_nonpos.2 (h.trans (min_le_right a b))),
    max_eq_right (sub_nonpos.2 (h.trans (min_le_left a b)))]; ring
/-- Between the claim `b` and the claim `a`, the contested-garment share is `t - b / 2`. -/
theorem garmentShare_of_le_of_le {a b t : ℝ} (hb : b ≤ t) (ha : t ≤ a) :
    garmentShare a b t = t - b / 2 := by
  rw [garmentShare_def, max_eq_left (sub_nonneg.2 hb), max_eq_right (sub_nonpos.2 ha)]; ring
/-- Between the claim `a` and the claim `b`, the contested-garment share is `a / 2`. -/
theorem garmentShare_of_ge_of_le {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    garmentShare a b t = a / 2 := by
  rw [garmentShare_def, max_eq_right (sub_nonpos.2 hb), max_eq_left (sub_nonneg.2 ha)]; ring
/-- Above both claims, the contested-garment share is `(t + a - b) / 2`. -/
theorem garmentShare_of_max_le {a b t : ℝ} (h : max a b ≤ t) :
    garmentShare a b t = (t + a - b) / 2 := by
  rw [garmentShare_def, max_eq_left (sub_nonneg.2 ((le_max_right a b).trans h)),
    max_eq_left (sub_nonneg.2 ((le_max_left a b).trans h))]; ring
/-- Two claimants who both take the constrained equal award `min (· / 2) l` of their half-claims
split their total by the contested-garment rule. -/
theorem garmentShare_min_half_add_min_half (a b l : ℝ) :
    garmentShare a b (min (a / 2) l + min (b / 2) l) = min (a / 2) l := by
  rw [garmentShare_def]; simp only [min_def, max_def]; split_ifs <;> linarith
/-- Two claimants who both take their claim minus the constrained equal loss `min (· / 2) l` of
their half-claims split their total by the contested-garment rule. -/
theorem garmentShare_sub_min_half_add_sub_min_half (a b l : ℝ) :
    garmentShare a b (a - min (a / 2) l + (b - min (b / 2) l)) = a - min (a / 2) l := by
  rw [garmentShare_def]; simp only [min_def, max_def]; split_ifs <;> linarith
/-- Pairwise consistency with the contested-garment rule: every two distinct claimants split
what they jointly receive as the contested-garment rule splits it between their two claims. -/
def IsGarmentConsistent {ι : Type*} (d x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → x i = garmentShare (d i) (d j) (x i + x j)
theorem isGarmentConsistent_iff {ι : Type*} {d x : ι → ℝ} :
    IsGarmentConsistent d x ↔ ∀ i j, i ≠ j → x i = garmentShare (d i) (d j) (x i + x j) := by
  unfold IsGarmentConsistent; rfl
theorem IsGarmentConsistent.eq {ι : Type*} {d x : ι → ℝ} (h : IsGarmentConsistent d x) {i j : ι}
    (hij : i ≠ j) :
    x i = garmentShare (d i) (d j) (x i + x j) := isGarmentConsistent_iff.1 h i j hij
variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {E : ℝ} {x : ι → ℝ}
/-- A division of the estate `E` among claims `d`: every award is nonnegative and at most its
claim, and the awards add up to `E`. -/
def IsDivision (d : ι → ℝ) (E : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ d i) ∧ ∑ i, x i = E
theorem isDivision_iff : IsDivision d E x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ d i) ∧ ∑ i, x i = E := by
  unfold IsDivision; rfl
theorem IsDivision.nonneg (h : IsDivision d E x) (i : ι) : 0 ≤ x i := ((isDivision_iff.1 h).1 i).1
theorem IsDivision.le (h : IsDivision d E x) (i : ι) : x i ≤ d i := ((isDivision_iff.1 h).1 i).2
theorem IsDivision.sum_eq (h : IsDivision d E x) : ∑ i, x i = E := (isDivision_iff.1 h).2
/-- The Talmud allocation: the awards add up to `E`, and for some level `l` every award is the
constrained equal award `min (d i / 2) l` of the half-claim when the estate is at most half the
total claim, and otherwise the claim minus the constrained equal loss `min (d i / 2) l`. -/
def IsTalmudAllocation (d : ι → ℝ) (E : ℝ) (x : ι → ℝ) : Prop :=
  ∑ i, x i = E ∧ ∃ l : ℝ, ∀ i,
    x i = if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l
theorem isTalmudAllocation_iff : IsTalmudAllocation d E x ↔ ∑ i, x i = E ∧ ∃ l : ℝ, ∀ i,
    x i = if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l := by
  unfold IsTalmudAllocation; rfl
end TauCeti.FairDivision
