/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# Monotone maps preserve the likelihood ratio and hazard rate orders

For a nondecreasing map `φ : ℝ → ℝ` and finite measures `μ, ν` on `ℝ`, the image measures
`μ.map φ` and `ν.map φ` are in the likelihood ratio order, respectively the hazard rate order,
when `μ` and `ν` are.

## Main results

* `TauCeti.LikelihoodRatioLE.map`: nondecreasing maps preserve the likelihood ratio order.
* `TauCeti.HazardRateLE.measureReal_mul_le_of_isUpperSet`: the hazard rate inequality
  `μ(V) ν(U) ≤ μ(U) ν(V)` holds for all upper sets `V ⊆ U` of `ℝ`.
* `TauCeti.HazardRateLE.map`: nondecreasing maps preserve the hazard rate order.

## Implementation notes

The preimages `A = φ ⁻¹' s` and `B = φ ⁻¹' t` of sets `s` below `t` need not lie one below the
other: when `φ` is not injective, a fibre of `φ` over a point of `s ∩ t` lies in both. The proof
splits them into `A \ B`, `A ∩ B` and `B \ A`; each of these three sets lies below each later
one, and three instances of the order on `μ, ν` add up to the claim.

For the hazard rate order, `φ ⁻¹' Ioi x` is an upper set of `ℝ`: empty, all of `ℝ`, `Ioi a` or
`Ici a`. The masses of `Ici a` and of `ℝ` are limits of masses of rays `Ioi w`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, New York, 2007: Theorem 1.B.2, p. 18, and Theorem 1.C.8, p. 46.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Nondecreasing maps preserve the likelihood ratio order. -/
theorem LikelihoodRatioLE.map (h : LikelihoodRatioLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    LikelihoodRatioLE (μ.map φ) (ν.map φ) := by
  have hm : Measurable φ := hφ.measurable
  rw [likelihoodRatioLE_iff_measure_mul_le] at h ⊢
  intro s t hs ht hst
  rw [Measure.map_apply hm hs, Measure.map_apply hm ht, Measure.map_apply hm hs,
    Measure.map_apply hm ht]
  have hA : MeasurableSet (φ ⁻¹' s) := hm hs
  have hB : MeasurableSet (φ ⁻¹' t) := hm ht
  -- A point of `A` strictly above a point of `B` lies in `B`, and the lower point lies in `A`.
  have below : ∀ x ∈ φ ⁻¹' s, ∀ y ∈ φ ⁻¹' t, (x ∉ φ ⁻¹' t ∨ y ∉ φ ⁻¹' s) → x ≤ y := by
    intro x hx y hy hxy
    by_contra! hyx
    have heq : φ x = φ y := le_antisymm (hst _ hx _ hy) (hφ hyx.le)
    rcases hxy with hxy | hxy
    · exact hxy (heq ▸ hy : φ x ∈ t)
    · exact hxy (heq ▸ hx : φ y ∈ s)
  have h₁ := h _ _ (hA.diff hB) (hA.inter hB)
    fun x hx y hy ↦ below x hx.1 y hy.2 (Or.inl hx.2)
  have h₂ := h _ _ (hA.diff hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inl hx.2)
  have h₃ := h _ _ (hA.inter hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inr hy.2)
  rw [← measure_sdiff_add_inter (μ := μ) (φ ⁻¹' s) hB,
    ← measure_sdiff_add_inter (μ := μ) (φ ⁻¹' t) hA,
    ← measure_sdiff_add_inter (μ := ν) (φ ⁻¹' s) hB,
    ← measure_sdiff_add_inter (μ := ν) (φ ⁻¹' t) hA, inter_comm (φ ⁻¹' t)]
  calc (μ (φ ⁻¹' t \ φ ⁻¹' s) + μ (φ ⁻¹' s ∩ φ ⁻¹' t)) *
        (ν (φ ⁻¹' s \ φ ⁻¹' t) + ν (φ ⁻¹' s ∩ φ ⁻¹' t))
      = μ (φ ⁻¹' t \ φ ⁻¹' s) * ν (φ ⁻¹' s \ φ ⁻¹' t) +
          μ (φ ⁻¹' t \ φ ⁻¹' s) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s \ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) := by ring
    _ ≤ μ (φ ⁻¹' s \ φ ⁻¹' t) * ν (φ ⁻¹' t \ φ ⁻¹' s) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' t \ φ ⁻¹' s) +
          μ (φ ⁻¹' s \ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) :=
      add_le_add (add_le_add (add_le_add h₂ h₃) h₁) le_rfl
    _ = (μ (φ ⁻¹' s \ φ ⁻¹' t) + μ (φ ⁻¹' s ∩ φ ⁻¹' t)) *
        (ν (φ ⁻¹' t \ φ ⁻¹' s) + ν (φ ⁻¹' s ∩ φ ⁻¹' t)) := by ring

/-! ### The hazard rate order -/

/-- An upper set of `ℝ` is empty, all of `ℝ`, an open ray `Ioi a` or a closed ray `Ici a`. This
is a general order fact; it has no host file here. -/
private theorem isUpperSet_real_cases {U : Set ℝ} (hU : IsUpperSet U) :
    U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a ∨ U = Ici a := by
  rcases U.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · exact Or.inl h
  by_cases hb : BddBelow U
  · refine Or.inr (Or.inr ⟨sInf U, ?_⟩)
    by_cases ha : sInf U ∈ U
    · exact Or.inr (Set.ext fun x ↦ ⟨fun hx ↦ csInf_le hb hx, fun hx ↦ hU hx ha⟩)
    · refine Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ lt_of_le_of_ne (csInf_le hb hx) ?_, fun hx ↦ ?_⟩)
      · rintro rfl
        exact ha hx
      · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨u, hu⟩ hx
        exact hU hyx.le hy
  · refine Or.inr (Or.inl (eq_univ_of_forall fun x ↦ ?_))
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hb x
    exact hU hyx.le hy

/-- The masses of the rays `Ioi (b - 1 / (n + 1))` tend to the mass of `Ici b`. -/
private theorem tendsto_measureReal_Ioi_sub_one_div (ρ : Measure ℝ) [IsFiniteMeasure ρ] (b : ℝ) :
    Tendsto (fun n : ℕ ↦ ρ.real (Ioi (b - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (ρ.real (Ici b))) := by
  have hm : Antitone fun n : ℕ ↦ Ioi (b - 1 / ((n : ℝ) + 1)) := fun m n hmn ↦
    Ioi_subset_Ioi (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) b)
  have hI : ⋂ n : ℕ, Ioi (b - 1 / ((n : ℝ) + 1)) = Ici b := by
    ext y
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    refine ⟨fun hy ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_, fun hy n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [hy n]
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hy]
  have := tendsto_measure_iInter_atTop (μ := ρ) (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) hm
    ⟨0, measure_ne_top ρ _⟩
  rw [hI] at this
  exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp this

/-- The masses of the rays `Ioi (-n)` tend to the mass of `ℝ`. -/
private theorem tendsto_measureReal_Ioi_neg_natCast (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun n : ℕ ↦ ρ.real (Ioi (-(n : ℝ)))) atTop (𝓝 (ρ.real univ)) := by
  have hm : Monotone fun n : ℕ ↦ Ioi (-(n : ℝ)) := fun m n hmn ↦
    Ioi_subset_Ioi (neg_le_neg (by exact_mod_cast hmn))
  have hU : ⋃ n : ℕ, Ioi (-(n : ℝ)) = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-y)
    exact ⟨n, by simp only [mem_Ioi]; linarith⟩
  have := tendsto_measure_iUnion_atTop (μ := ρ) hm
  rw [hU] at this
  exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp this

/-- The hazard rate inequality for a ray `Ioi x` and an upper set inside it. -/
private theorem HazardRateLE.measureReal_mul_le_of_subset_Ioi (h : HazardRateLE μ ν) {x : ℝ}
    {V : Set ℝ} (hV : IsUpperSet V) (hVx : V ⊆ Ioi x) :
    μ.real V * ν.real (Ioi x) ≤ μ.real (Ioi x) * ν.real V := by
  rcases isUpperSet_real_cases hV with rfl | rfl | ⟨b, rfl | rfl⟩
  · simp
  · exact absurd (hVx (mem_univ x)) (lt_irrefl x)
  · exact hazardRateLE_def.1 h x b (Ioi_subset_Ioi_iff.1 hVx)
  · have hxb : x < b := hVx (mem_Ici.2 le_rfl)
    refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_sub_one_div μ b).mul_const _)
      ((tendsto_measureReal_Ioi_sub_one_div ν b).const_mul _) ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxb)
    filter_upwards [eventually_ge_atTop n] with m hm
    refine hazardRateLE_def.1 h x _ ?_
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    linarith

/-- The hazard rate inequality holds for all upper sets `V ⊆ U` of `ℝ`, not only for the rays
`Ioi y ⊆ Ioi x`. -/
theorem HazardRateLE.measureReal_mul_le_of_isUpperSet (h : HazardRateLE μ ν) {U V : Set ℝ}
    (hU : IsUpperSet U) (hV : IsUpperSet V) (hVU : V ⊆ U) :
    μ.real V * ν.real U ≤ μ.real U * ν.real V := by
  rcases isUpperSet_real_cases hU with rfl | rfl | ⟨a, rfl | rfl⟩
  · simp [subset_empty_iff.1 hVU]
  · by_cases hVu : V = univ
    · subst hVu
      exact le_rfl
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem V).1 hVu
    refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_neg_natCast ν).const_mul _)
      ((tendsto_measureReal_Ioi_neg_natCast μ).mul_const _) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-w)
    filter_upwards [eventually_ge_atTop n] with m hm
    refine h.measureReal_mul_le_of_subset_Ioi hV fun z hz ↦ ?_
    have hwz : w < z := lt_of_not_ge fun hzw ↦ hw (hV hzw hz)
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    simp only [mem_Ioi]
    linarith
  · exact h.measureReal_mul_le_of_subset_Ioi hV hVU
  · refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_sub_one_div ν a).const_mul _)
      ((tendsto_measureReal_Ioi_sub_one_div μ a).mul_const _) (Eventually.of_forall fun n ↦ ?_)
    refine h.measureReal_mul_le_of_subset_Ioi hV (hVU.trans fun z hz ↦ ?_)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [mem_Ioi, mem_Ici] at hz ⊢
    linarith

/-- Nondecreasing maps preserve the hazard rate order. -/
theorem HazardRateLE.map (h : HazardRateLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    HazardRateLE (μ.map φ) (ν.map φ) := by
  refine hazardRateLE_def.2 fun x y hxy ↦ ?_
  simp only [map_measureReal_apply hφ.measurable measurableSet_Ioi]
  exact h.measureReal_mul_le_of_isUpperSet ((IsUpperSet.Ioi _).preimage hφ)
    ((IsUpperSet.Ioi _).preimage hφ) (preimage_mono (Ioi_subset_Ioi hxy))

end TauCeti
