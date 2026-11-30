/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner

/-!
# Mixtures of the frozen point masses and extreme points of slope fibres

A measure carried by the three frozen tilings `M₁`, `M₂`, `M₃` (the configurations
`fun e => decide (e.k = k)` of all edges of direction `k = 0, 1, 2`) is the mixture
`∑ₖ μ {M_k} δ_{M_k}` of their point masses (`TauCeti.eq_sum_smul_dirac_decide_k_eq`). Each `M_k`
is fixed by the translations, so such a measure is translation-invariant, and if it is a
probability measure it lies in `𝒢_inv` (`TauCeti.mem_lozengeGibbsInvariant_of_ae_frozen`). Its
weights are its edge densities, `μ {M_k} = μ {ω | ω ⟨0, k⟩ = true}`
(`TauCeti.measure_singleton_decide_k_eq_of_ae_frozen`), so it is determined by its slope
(`TauCeti.eq_of_ae_frozen_of_lozengeSlope_eq`).

Hence such a probability measure is an extreme point of its slope fibre in `𝒢_inv`
(`TauCeti.mem_extremePoints_setOf_lozengeSlope_eq_of_ae_frozen`): if it is a proper combination
of two measures of the fibre, both are carried by the frozen tilings, so both equal it. If its slope
`(s, t)` is not a corner of the slope triangle, some weight lies strictly between `0` and `1`, and
the invariant event `{M_k}` shows that it is not ergodic
(`TauCeti.not_ergodicVAdd_of_ae_frozen`). By the characterisation of the extreme points of
`𝒢_inv` as the ergodic measures, the mixture `s δ_{M₁} + t δ_{M₂} + (1 − s − t) δ_{M₃}` is then an
extreme point of the fibre over `(s, t)` but not of `𝒢_inv`, so no fibre over a non-corner slope is
a face of `𝒢_inv` (`TauCeti.not_isExtreme_setOf_lozengeSlope_eq`): the existence of an ergodic
Gibbs measure of a given slope does not follow from Krein–Milman on the fibre.

## Main statements

* `TauCeti.eq_of_ae_frozen_of_lozengeSlope_eq`: probability measures carried by the frozen
  tilings are determined by their slopes.
* `TauCeti.mem_extremePoints_setOf_lozengeSlope_eq_of_ae_frozen`: they are extreme points of their
  slope fibres.
* `TauCeti.not_ergodicVAdd_of_ae_frozen`: they are not ergodic unless their slope is a corner.
* `TauCeti.not_isExtreme_setOf_lozengeSlope_eq`: no slope fibre over a non-corner point of the
  slope triangle is a face of `𝒢_inv`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

/-- The three frozen tilings are distinct. -/
theorem decide_k_eq_injective :
    Function.Injective fun (k : Fin 3) (e : TriEdge) => decide (e.k = k) := by
  intro k j h
  simpa using congrFun h ⟨0, k⟩

/-- A frozen tiling contains the edge `⟨0, k⟩` exactly when it is `M_{k+1}`. -/
theorem decide_k_eq_apply_eq_true_iff (j k : Fin 3) :
    decide ((⟨0, k⟩ : TriEdge).k = j) = true ↔
      (fun e : TriEdge => decide (e.k = j)) = fun e : TriEdge => decide (e.k = k) := by
  rw [decide_k_eq_injective.eq_iff]
  simp [eq_comm]

section Frozen

variable {μ : Measure (TriEdge → Bool)}

/-- **Measures carried by the frozen tilings are mixtures of their point masses.** -/
theorem eq_sum_smul_dirac_decide_k_eq
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k)) :
    μ = ∑ k : Fin 3, μ {fun e : TriEdge => decide (e.k = k)} •
      Measure.dirac fun e : TriEdge => decide (e.k = k) := by
  classical
  have h : ∀ᵐ ω ∂μ, ω ∈ Finset.univ.image fun (k : Fin 3) (e : TriEdge) => decide (e.k = k) := by
    filter_upwards [hμ] with ω ⟨k, hk⟩
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm⟩
  conv_lhs => rw [Measure.ae_mem_finset_iff.1 h]
  exact Finset.sum_image fun _ _ _ _ hkj => decide_k_eq_injective hkj

/-- A measure carried by the frozen tilings is translation-invariant. -/
theorem vaddInvariantMeasure_of_ae_frozen
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k)) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ := by
  refine ⟨fun w s _ => measure_congr ?_⟩
  filter_upwards [hμ] with ω ⟨k, hk⟩
  subst hk
  rw [mem_preimage, vadd_decide_k_eq]

/-- **Probability measures carried by the frozen tilings lie in `𝒢_inv`.** -/
theorem mem_lozengeGibbsInvariant_of_ae_frozen [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k)) :
    μ ∈ lozengeGibbsInvariant :=
  have := vaddInvariantMeasure_of_ae_frozen hμ
  mem_lozengeGibbsInvariant_iff.2 ⟨isLozengeGibbs_of_ae_isFrozenTiling
    (hμ.mono fun _ ⟨k, hk⟩ => hk ▸ isFrozenTiling_decide_k_eq k), this⟩

/-- The weights of a measure carried by the frozen tilings are its edge densities:
`μ {M_{k+1}} = μ {ω | ω ⟨0, k⟩ = true}`. -/
theorem measure_singleton_decide_k_eq_of_ae_frozen
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k)) (k : Fin 3) :
    μ {fun e : TriEdge => decide (e.k = k)} = μ {ω | ω ⟨0, k⟩ = true} := by
  refine measure_congr ?_
  filter_upwards [hμ] with ω ⟨j, hj⟩
  subst hj
  exact (decide_k_eq_apply_eq_true_iff j k).symm

/-- **Probability measures carried by the frozen tilings are determined by their slopes.** -/
theorem eq_of_ae_frozen_of_lozengeSlope_eq {ν : Measure (TriEdge → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k))
    (hν : ∀ᵐ ω ∂ν, ∃ k : Fin 3, ω = fun e => decide (e.k = k))
    (h : lozengeSlope μ = lozengeSlope ν) : μ = ν := by
  have := vaddInvariantMeasure_of_ae_frozen hμ
  have := vaddInvariantMeasure_of_ae_frozen hν
  have hdens : ∀ k, lozengeEdgeDensity μ k = lozengeEdgeDensity ν k := by
    have hμ' := sum_lozengeEdgeDensity
      (hμ.mono fun _ ⟨k, hk⟩ => hk ▸ (isFrozenTiling_decide_k_eq k).isTiling)
    have hν' := sum_lozengeEdgeDensity
      (hν.mono fun _ ⟨k, hk⟩ => hk ▸ (isFrozenTiling_decide_k_eq k).isTiling)
    have h0 : lozengeEdgeDensity μ 0 = lozengeEdgeDensity ν 0 := by simpa using congrArg Prod.fst h
    have h1 : lozengeEdgeDensity μ 1 = lozengeEdgeDensity ν 1 := by simpa using congrArg Prod.snd h
    rw [Fin.sum_univ_three] at hμ' hν'
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue]
      linarith
  rw [eq_sum_smul_dirac_decide_k_eq hμ, eq_sum_smul_dirac_decide_k_eq hν]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [measure_singleton_decide_k_eq_of_ae_frozen hμ, measure_singleton_decide_k_eq_of_ae_frozen hν,
    ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hk := hdens k
  rw [lozengeEdgeDensity_def, lozengeEdgeDensity_def, measureReal_def, measureReal_def] at hk
  rw [hk]

/-- **Mixtures of frozen point masses are extreme in their slope fibres.** A probability measure
carried by the frozen tilings is an extreme point of the set of the measures of `𝒢_inv` with the
same slope. -/
theorem mem_extremePoints_setOf_lozengeSlope_eq_of_ae_frozen [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k)) :
    μ ∈ extremePoints ℝ≥0∞
      {ν | ν ∈ lozengeGibbsInvariant ∧ lozengeSlope ν = lozengeSlope μ} := by
  refine ⟨⟨mem_lozengeGibbsInvariant_of_ae_frozen hμ, rfl⟩, fun ν₁ h₁ ν₂ _ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, _, hμeq⟩ := hseg
  have := (mem_lozengeGibbsInvariant_iff.1 h₁.1).1.isProbabilityMeasure
  have hμ' := hμ
  rw [← hμeq, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff ha.ne',
    Measure.ae_ennreal_smul_measure_iff hb.ne']
    at hμ'
  exact eq_of_ae_frozen_of_lozengeSlope_eq hμ'.1 hμ h₁.2

/-- A frozen tiling is the only configuration whose translate by `w` is that frozen tiling. -/
theorem preimage_vadd_singleton_decide_k_eq (w : ℤ × ℤ) (k : Fin 3) :
    (w +ᵥ ·) ⁻¹' {fun e : TriEdge => decide (e.k = k)} = {fun e : TriEdge => decide (e.k = k)} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff]
  conv_lhs => rw [← vadd_decide_k_eq w k]
  exact vadd_left_cancel_iff w

/-- **Mixtures of frozen point masses of non-corner slope are not ergodic.** For a probability
measure carried by the frozen tilings whose slope is not a corner of the slope triangle, some
event `{M_k}`, which is invariant, has probability strictly between `0` and `1`. -/
theorem not_ergodicVAdd_of_ae_frozen [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k))
    (h₀ : lozengeSlope μ ≠ (1, 0)) (h₁ : lozengeSlope μ ≠ (0, 1)) (h₂ : lozengeSlope μ ≠ (0, 0)) :
    ¬ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ := by
  intro herg
  have h01 : ∀ k : Fin 3, lozengeEdgeDensity μ k = 0 ∨ lozengeEdgeDensity μ k = 1 := by
    intro k
    have hc := herg.aeconst_of_forall_preimage_vadd_ae_eq
      (s := {fun e : TriEdge => decide (e.k = k)}) (measurableSet_singleton _)
      fun w => by rw [preimage_vadd_singleton_decide_k_eq]
    rw [lozengeEdgeDensity_def, measureReal_def, ← measure_singleton_decide_k_eq_of_ae_frozen hμ]
    rcases eventuallyEmptyOrUniv_iff.1 hc with h | h
    · right
      rw [(prob_compl_eq_zero_iff (measurableSet_singleton _)).1 (ae_iff.1 h),
        ENNReal.toReal_one]
    · left
      rw [measure_eq_zero_iff_ae_notMem.2 h, ENNReal.toReal_zero]
  have := vaddInvariantMeasure_of_ae_frozen hμ
  have hsum := sum_lozengeEdgeDensity
    (hμ.mono fun _ ⟨k, hk⟩ => hk ▸ (isFrozenTiling_decide_k_eq k).isTiling)
  rw [Fin.sum_univ_three] at hsum
  rw [show lozengeSlope μ = (lozengeEdgeDensity μ 0, lozengeEdgeDensity μ 1) from
    Prod.ext (lozengeSlope_fst μ) (lozengeSlope_snd μ)] at h₀ h₁ h₂
  rcases h01 0 with a | a <;> rcases h01 1 with b | b <;> rcases h01 2 with c | c <;>
    revert hsum h₀ h₁ h₂ <;> simp only [a, b, c] <;> norm_num

end Frozen

/-- The edge densities of the mixture `∑ⱼ wⱼ δ_{M_{j+1}}` are its weights. -/
theorem lozengeEdgeDensity_sum_smul_dirac_decide_k_eq (w : Fin 3 → ℝ≥0) (k : Fin 3) :
    lozengeEdgeDensity (∑ j : Fin 3, w j • Measure.dirac fun e : TriEdge => decide (e.k = j)) k =
      w k := by
  rw [lozengeEdgeDensity_def, measureReal_def, FunLike.coe_sum, Finset.sum_apply,
    Fin.sum_univ_three]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _),
    ENNReal.smul_def]
  fin_cases k <;> simp

/-- The mixture `∑ⱼ wⱼ δ_{M_{j+1}}` is carried by the frozen tilings. -/
theorem ae_frozen_sum_smul_dirac_decide_k_eq (w : Fin 3 → ℝ≥0) :
    ∀ᵐ ω ∂(∑ j : Fin 3, w j • Measure.dirac fun e : TriEdge => decide (e.k = j)),
      ∃ k : Fin 3, ω = fun e => decide (e.k = k) := by
  rw [← Measure.sum_fintype, Measure.ae_sum_iff]
  intro j
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact ⟨j, rfl⟩

/-- **No slope fibre over a non-corner point is a face of `𝒢_inv`.** For `(s, t)` in the slope
triangle other than its corners, the mixture `s δ_{M₁} + t δ_{M₂} + (1 − s − t) δ_{M₃}` is an
extreme point of the fibre over `(s, t)` but is not ergodic, hence not an extreme point of
`𝒢_inv`. -/
theorem not_isExtreme_setOf_lozengeSlope_eq {p : ℝ × ℝ} (hp : p ∈ slopeTriangle)
    (h₀ : p ≠ (1, 0)) (h₁ : p ≠ (0, 1)) (h₂ : p ≠ (0, 0)) :
    ¬ IsExtreme ℝ≥0∞ lozengeGibbsInvariant
      {μ | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = p} := by
  intro hF
  obtain ⟨hs, ht, hst⟩ := mem_slopeTriangle.1 hp
  let w : Fin 3 → ℝ≥0 := ![⟨p.1, hs⟩, ⟨p.2, ht⟩, ⟨1 - p.1 - p.2, by linarith⟩]
  have hw : ∑ j, w j = 1 := by
    apply NNReal.eq
    simp only [w, Fin.sum_univ_three, NNReal.coe_add, NNReal.coe_one]
    change p.1 + p.2 + (1 - p.1 - p.2) = 1
    ring
  let μ := ∑ j : Fin 3, w j • Measure.dirac fun e : TriEdge => decide (e.k = j)
  have := isProbabilityMeasure_sum_smul_dirac hw fun (j : Fin 3) (e : TriEdge) => decide (e.k = j)
  have hae : ∀ᵐ ω ∂μ, ∃ k : Fin 3, ω = fun e => decide (e.k = k) :=
    ae_frozen_sum_smul_dirac_decide_k_eq w
  have hslope : lozengeSlope μ = p := by
    rw [show lozengeSlope μ = (lozengeEdgeDensity μ 0, lozengeEdgeDensity μ 1) from
    Prod.ext (lozengeSlope_fst μ) (lozengeSlope_snd μ),
      lozengeEdgeDensity_sum_smul_dirac_decide_k_eq, lozengeEdgeDensity_sum_smul_dirac_decide_k_eq]
    rfl
  have hext := mem_extremePoints_setOf_lozengeSlope_eq_of_ae_frozen hae
  rw [hslope, hF.extremePoints_eq] at hext
  refine not_ergodicVAdd_of_ae_frozen hae (hslope ▸ h₀) (hslope ▸ h₁) (hslope ▸ h₂) ?_
  exact (mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd hext.1.1).1 hext.2

end TauCeti
