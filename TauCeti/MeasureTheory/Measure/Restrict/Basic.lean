/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Almost-everywhere vanishing outside the topological support

If the topological support `tsupport f` of a function `f : α → β` is contained in a set `s`, then
`f` vanishes everywhere on the open set `(tsupport f)ᶜ`, which contains `sᶜ` and is measurable in
any `OpensMeasurableSpace`. Consequently `f =ᵐ[μ.restrict sᶜ] 0` without any measurability
assumption on `s` or `f`.

The file also records that almost every point under `μ.restrict s` belongs to `closure s` whether
or not `s` is measurable, the total mass of a rescaled restriction, and that normalized
restrictions to sets of positive mass, scaled by the smallest mass over their number, sum to at
most the measure. On a linear order, a property of almost every point of `[a, ∞)` holds almost
everywhere on `Ι a b` for `a ≤ b`, the form of hypothesis that interval integrals use. Also on a
linear order, restricting a measure with null singletons to `(a, ∞)` and then to `[b, ∞)` restricts
it to `(max a b, ∞)`.

## Main results

* `MeasureTheory.ae_restrict_mem_closure`: almost every point under `μ.restrict s` lies in
  `closure s`.
* `MeasureTheory.Measure.smul_restrict_univ`: `(s • μ.restrict A) univ = s * μ A`.
* `MeasureTheory.Measure.smul_sum_inv_smul_restrict_le`: the normalized restrictions of a measure
  to finitely many sets, scaled by the smallest mass over their number, sum to at most the
  measure.
* `MeasureTheory.ae_restrict_compl_eq_zero_of_tsupport_subset`: if `tsupport f ⊆ s`, then
  `f =ᵐ[μ.restrict sᶜ] 0`.
* `MeasureTheory.ae_uIoc_of_ae_restrict_Ici`: a property of almost every point of `[a, ∞)` holds
  for almost every point of `Ι a b` when `a ≤ b`.
* `MeasureTheory.Measure.restrict_Ioi_restrict_Ici`: for a measure with null singletons,
  `(μ.restrict (Ioi a)).restrict (Ici b) = μ.restrict (Ioi (max a b))`.
-/

public section

open Set
open scoped ENNReal Interval

namespace MeasureTheory

/-- Almost every point under `μ.restrict s` belongs to `closure s`, whether or not `s` is
measurable. -/
theorem ae_restrict_mem_closure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (s : Set α) :
    ∀ᵐ x ∂μ.restrict s, x ∈ closure s :=
  ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_mem isClosed_closure.measurableSet)

/-- A function whose topological support lies in `s` vanishes almost everywhere on `sᶜ`. -/
theorem ae_restrict_compl_eq_zero_of_tsupport_subset {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [Zero β] {μ : Measure α} {s : Set α}
    {f : α → β} (hf : tsupport f ⊆ s) : f =ᵐ[μ.restrict sᶜ] 0 :=
  ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.2 hf) <|
    ae_restrict_of_forall_mem (isClosed_tsupport f).isOpen_compl.measurableSet fun _ hx ↦
      image_eq_zero_of_notMem_tsupport hx

/-- A property of almost every point of `[a, ∞)` holds for almost every point of `Ι a b` when
`a ≤ b`, whether or not `[a, ∞)` is measurable. -/
theorem ae_uIoc_of_ae_restrict_Ici {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ : Measure α} {a b : α} {P : α → Prop} (h : ∀ᵐ x ∂μ.restrict (Ici a), P x) (hab : a ≤ b) :
    ∀ᵐ x ∂μ, x ∈ Ι a b → P x :=
  (ae_imp_of_ae_restrict h).mono fun _ hx hxab ↦ hx (uIoc_of_le hab ▸ hxab).1.le

namespace Measure

/-- On a linear order, restricting a measure with null singletons to `(a, ∞)` and then to `[b, ∞)`
restricts it to `(max a b, ∞)`. The rays need not be measurable. -/
theorem restrict_Ioi_restrict_Ici {α : Type*} [LinearOrder α] {_ : MeasurableSpace α}
    (μ : Measure α) [NullSingletonClass μ] (a b : α) :
    (μ.restrict (Ioi a)).restrict (Ici b) = μ.restrict (Ioi (max a b)) := by
  rcases le_or_gt b a with h | h
  · rw [max_eq_left h]
    refine le_antisymm restrict_le_self (le_iff.2 fun s hs ↦ ?_)
    rw [restrict_apply hs, restrict_apply hs]
    have hsub : s ∩ Ioi a ⊆ s ∩ Ici b ∩ Ioi a := fun x hx ↦ ⟨⟨hx.1, h.trans hx.2.le⟩, hx.2⟩
    exact (measure_mono hsub).trans (le_restrict_apply _ _)
  · rw [max_eq_right h.le, restrict_restrict_of_subset (Ici_subset_Ioi.2 h),
      restrict_Ioi_eq_restrict_Ici]

/-- The total mass of the restriction to `A` of a measure, rescaled by `s`. -/
theorem smul_restrict_univ {α : Type*} [MeasurableSpace α] (s : ℝ≥0∞) (μ : Measure α)
    (A : Set α) : (s • μ.restrict A) univ = s * μ A := by
  simp only [_root_.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]


/-- Scaling the normalized restrictions `(π (W i))⁻¹ • π.restrict (W i)` of a measure `π` by
`π (W j) / n`, where `W j` has minimal mass, and summing over `i : Fin n` stays below `π`. -/
theorem smul_sum_inv_smul_restrict_le {α : Type*} [MeasurableSpace α] {π : Measure α}
    {n : ℕ} {W : Fin n → Set α} {j : Fin n} (hj : ∀ i, π (W j) ≤ π (W i)) :
    (π (W j) / n) • Measure.sum (fun i ↦ (π (W i))⁻¹ • π.restrict (W i)) ≤ π := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact j.elim0
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hterm : ∀ i, π (W j) / n * ((π (W i))⁻¹ • π.restrict (W i)) s ≤ (n : ℝ≥0∞)⁻¹ * π s :=
    fun i ↦ by
    have hti : π (W j) / n * (π (W i))⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
      calc π (W j) / n * (π (W i))⁻¹ ≤ π (W i) / n * (π (W i))⁻¹ :=
            mul_le_mul_left (ENNReal.div_le_div_right (hj i) _) _
        _ ≤ (n : ℝ≥0∞)⁻¹ := by
            rw [div_eq_mul_inv, mul_right_comm]
            exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)
    calc π (W j) / n * ((π (W i))⁻¹ • π.restrict (W i)) s
        = π (W j) / n * (π (W i))⁻¹ * π (s ∩ W i) := by
          simp [Measure.restrict_apply hs, mul_assoc]
      _ ≤ (n : ℝ≥0∞)⁻¹ * π s := by gcongr; exact Set.inter_subset_left
  calc ((π (W j) / n) • Measure.sum (fun i ↦ (π (W i))⁻¹ • π.restrict (W i))) s
      = ∑ i, π (W j) / n * ((π (W i))⁻¹ • π.restrict (W i)) s := by
        simp [Finset.mul_sum]
    _ ≤ ∑ _i : Fin n, (n : ℝ≥0∞)⁻¹ * π s := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = π s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n), one_mul]

end Measure

end MeasureTheory
