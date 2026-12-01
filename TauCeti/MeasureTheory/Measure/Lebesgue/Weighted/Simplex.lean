/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Marginals of Lebesgue measure on a weighted simplex

Let `ι` be a finite type with `n` elements, let `a : ι → ℝ` be positive weights and let
`c : ℝ`. The weighted simplex

`Δ = {x ∈ [0, ∞)^ι | ∑ i, a i * x i ≤ c}`

carries the restriction of Lebesgue measure. This file computes two of its one-dimensional
marginals, the pushforwards by the weighted sum and by a coordinate.

* **The weighted sum.** The linear form `x ↦ ∑ i, a i * x i` sends Lebesgue measure on `Δ` to the
  measure on `[0, c]` with density `s ↦ s^(n-1) / ((n-1)! ∏ i, a i)`
  (`TauCeti.map_volume_restrict_setOf_sum_mul_le_sum_mul`). This is the restriction to `[0, c]` of
  the law of the weighted sum on the whole orthant (`TauCeti.map_volume_restrict_pi_Ici_sum_mul`).
* **A coordinate.** The coordinate `x ↦ x k` sends Lebesgue measure on `Δ` to the measure on
  `[0, c / a k]` with density `s ↦ (c - a k * s)^(n-1) / ((n-1)! ∏ i ≠ k, a i)`
  (`TauCeti.map_volume_restrict_setOf_sum_mul_le_apply`). Splitting off the coordinate `k`
  identifies Lebesgue measure on `ℝ^ι` with the product of Lebesgue measures on `ℝ` and on
  `ℝ^(ι ∖ {k})`, and the section of `Δ` over `x k = s` is the weighted simplex of size
  `c - a k * s` in the remaining coordinates, of volume
  `(c - a k * s)^(n-1) / ((n-1)! ∏ i ≠ k, a i)`
  (`TauCeti.volume_setOf_forall_nonneg_and_sum_mul_le`).

For unit weights and `c = a`, `Δ` is the standard simplex of size `a`; the sum of the coordinates
then has density `s^(n-1) / (n-1)!` on `[0, a]` and each coordinate has density
`(a - s)^(n-1) / (n-1)!` on `[0, a]`. Up to the factor `(2π)^n`, these are the
Duistermaat–Heckman measures of the diagonal circle and of a coordinate circle acting on `ℂPⁿ`,
whose torus moment polytope is the standard simplex.

## References

* S. Kotz, N. Balakrishnan, N. L. Johnson, *Continuous Multivariate Distributions*, vol. 1,
  2nd ed., Wiley, 2000, ch. 49 (Dirichlet distributions and their marginals).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **The weighted sum on a weighted simplex.** For positive weights `a` and a nonempty finite type
`ι` with `n` elements, the linear form `x ↦ ∑ i, a i * x i` sends Lebesgue measure on the weighted
simplex `{x ∈ [0, ∞)^ι | ∑ i, a i * x i ≤ c}` to the measure on `[0, c]` with density
`s^(n-1) / ((n-1)! ∏ i, a i)`. -/
theorem map_volume_restrict_setOf_sum_mul_le_sum_mul [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (c : ℝ) :
    (volume.restrict {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, a i * x i ≤ c}).map
        (fun x ↦ ∑ i, a i * x i) =
      (volume.restrict (Icc 0 c)).withDensity fun s ↦ ENNReal.ofReal
        (s ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial * ∏ i, a i)) := by
  have hf : Measurable fun x : ι → ℝ ↦ ∑ i, a i * x i := by fun_prop
  -- The simplex is the part of the orthant where the weighted sum is at most `c`.
  have hS : {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, a i * x i ≤ c} =
      (fun x ↦ ∑ i, a i * x i) ⁻¹' Iic c ∩ univ.pi fun _ ↦ Ici 0 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, mem_univ_pi, mem_Ici]
    exact and_comm
  rw [hS, ← Measure.restrict_restrict (hf measurableSet_Iic), ← Measure.restrict_map hf
    measurableSet_Iic, map_volume_restrict_pi_Ici_sum_mul ha,
    restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ici]

/-- The section over `s` of the weighted simplex, written in the coordinate `x k` and the remaining
coordinates, is the weighted simplex of size `c - a k * s` in the remaining coordinates when
`0 ≤ s`, and is empty when `s < 0`. -/
private theorem preimage_prodMk_setOf_sum_mul_le [DecidableEq ι] {a : ι → ℝ} {c s : ℝ} (k : ι) :
    Prod.mk s ⁻¹' {p : ℝ × ({i // i ≠ k} → ℝ) |
        0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ a k * p.1 + ∑ i : {i // i ≠ k}, a i * p.2 i ≤ c} =
      {_y | 0 ≤ s} ∩
        {y | (∀ i, 0 ≤ y i) ∧ ∑ i : {i // i ≠ k}, a i * y i ≤ c - a k * s} := by
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hs, hy, hsum⟩
    exact ⟨hs, hy, by linarith⟩
  · rintro ⟨hs, hy, hsum⟩
    exact ⟨hs, hy, by linarith⟩

/-- The volume of a section of the weighted simplex over the coordinate `x k = s`: it is
`(c - a k * s)^(n-1) / ((n-1)! ∏ i ≠ k, a i)` for `0 ≤ s ≤ c / a k`, and zero otherwise. -/
private theorem volume_preimage_prodMk_setOf_sum_mul_le [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (c : ℝ) (k : ι) (s : ℝ) :
    volume (Prod.mk s ⁻¹' {p : ℝ × ({i // i ≠ k} → ℝ) |
        0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ a k * p.1 + ∑ i : {i // i ≠ k}, a i * p.2 i ≤ c}) =
      (Icc 0 (c / a k)).indicator (fun s ↦ ENNReal.ofReal (a k * (c - a k * s) ^
        (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial * ∏ i, a i))) s := by
  have hcard : Fintype.card {i // i ≠ k} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  -- The product of the remaining weights is the product of all weights divided by `a k`.
  have hprod : ∏ i : {i // i ≠ k}, a i = (∏ i, a i) / a k := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k, mul_div_cancel_left₀ _ (ha k).ne']
  rw [preimage_prodMk_setOf_sum_mul_le]
  by_cases hs : s ∈ Icc 0 (c / a k)
  · have hsc : 0 ≤ c - a k * s := by
      have := (le_div_iff₀' (ha k)).1 hs.2
      linarith
    have h₀ : {_y : {i // i ≠ k} → ℝ | 0 ≤ s} = univ := eq_univ_of_forall fun _ ↦ hs.1
    rw [indicator_of_mem hs, h₀, univ_inter,
      volume_setOf_forall_nonneg_and_sum_mul_le (a := fun i : {i // i ≠ k} ↦ a i) (fun i ↦ ha i)
        hsc, hcard, hprod]
    congr 1
    have := ha k
    field_simp
  · rw [indicator_of_notMem hs]
    refine measure_mono_null (t := ∅) (fun y ⟨hs₀, hy, hsum⟩ ↦ hs ⟨hs₀, ?_⟩) measure_empty
    -- Beyond `c / a k` the remaining weighted sum would have to be negative.
    rw [le_div_iff₀' (ha k)]
    have : 0 ≤ ∑ i : {i // i ≠ k}, a i * y i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (hy i)
    linarith

/-- **A coordinate on a weighted simplex.** For positive weights `a` on a finite type `ι` with `n`
elements, the coordinate `x ↦ x k` sends Lebesgue measure on the weighted simplex
`{x ∈ [0, ∞)^ι | ∑ i, a i * x i ≤ c}` to the measure on `[0, c / a k]` with density
`(c - a k * s)^(n-1) / ((n-1)! ∏ i ≠ k, a i) = a k (c - a k * s)^(n-1) / ((n-1)! ∏ i, a i)`. -/
theorem map_volume_restrict_setOf_sum_mul_le_apply {a : ι → ℝ} (ha : ∀ i, 0 < a i) (c : ℝ)
    (k : ι) :
    (volume.restrict {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, a i * x i ≤ c}).map (fun x ↦ x k) =
      (volume.restrict (Icc 0 (c / a k))).withDensity fun s ↦ ENNReal.ofReal
        (a k * (c - a k * s) ^ (Fintype.card ι - 1) /
          ((Fintype.card ι - 1).factorial * ∏ i, a i)) := by
  classical
  -- Split `ℝ^ι` as `ℝ × ℝ^(ι ∖ {k})`, the first factor being the coordinate `k`.
  have h₁ : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ≠ k))
      volume ((volume : Measure ({i // i ≠ k} → ℝ)).prod
        (volume : Measure ({i // ¬i ≠ k} → ℝ))) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ≠ k)
  -- The factor indexed by the single coordinate `k` is a copy of `ℝ`.
  have h₂ : MeasurePreserving (fun f : {i // ¬i ≠ k} → ℝ ↦ f ⟨k, not_not.2 rfl⟩) volume volume := by
    refine ⟨measurable_pi_apply _, ?_⟩
    have hk : Finset.univ.erase (⟨k, not_not.2 rfl⟩ : {i // ¬i ≠ k}) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj ↦
        (Finset.mem_erase.1 hj).1 (Subtype.ext (not_not.1 j.property))
    rw [volume_pi, Measure.pi_map_eval, hk, Finset.prod_empty, one_smul]
  -- Unfolding the splitting equivalence, the composite is `x ↦ (x k, (x i)_(i ≠ k))`.
  have hΦ : MeasurePreserving (fun x : ι → ℝ ↦ (x k, fun i : {i // i ≠ k} ↦ x i)) volume
      (volume.prod volume) :=
    Measure.measurePreserving_swap.comp (((MeasurePreserving.id _).prod h₂).comp h₁)
  set T := {p : ℝ × ({i // i ≠ k} → ℝ) |
    0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ a k * p.1 + ∑ i : {i // i ≠ k}, a i * p.2 i ≤ c}
  have hT : MeasurableSet T := by
    have hsum : Measurable fun p : ℝ × ({i // i ≠ k} → ℝ) ↦
        a k * p.1 + ∑ i : {i // i ≠ k}, a i * p.2 i := by fun_prop
    simp only [T, ofPred_and, ofPred_forall]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
        ((measurable_pi_apply i).comp measurable_snd)).inter
          (measurableSet_le hsum measurable_const))
  -- In these coordinates the simplex is `T`.
  have hpre : {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, a i * x i ≤ c} =
      (fun x : ι → ℝ ↦ (x k, fun i : {i // i ≠ k} ↦ x i)) ⁻¹' T := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, T, Fintype.sum_eq_add_sum_subtype_ne _ k]
    constructor
    · rintro ⟨hx, hsum⟩
      exact ⟨hx k, fun i ↦ hx i, hsum⟩
    · rintro ⟨hk, hx, hsum⟩
      refine ⟨fun i ↦ ?_, hsum⟩
      obtain rfl | hi := eq_or_ne i k
      · exact hk
      · exact hx ⟨i, hi⟩
  have hfst : (fun x : ι → ℝ ↦ x k) =
      Prod.fst ∘ fun x : ι → ℝ ↦ (x k, fun i : {i // i ≠ k} ↦ x i) := rfl
  rw [hpre, hfst, ← Measure.map_map measurable_fst hΦ.measurable,
    (hΦ.restrict_preimage hT).map_eq, Measure.map_fst_restrict_prod_eq_withDensity _ _ hT,
    ← withDensity_indicator measurableSet_Icc]
  congr 1
  funext s
  exact volume_preimage_prodMk_setOf_sum_mul_le ha c k s

end TauCeti
