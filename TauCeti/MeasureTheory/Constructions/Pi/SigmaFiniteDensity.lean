/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.WithDensity
-- Access the outer-measure construction of `Measure.pi`: the covers by boxes come from it.
import all Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Sets of finite measure in a product of arbitrary measures

Mathlib's product measure `MeasureTheory.Measure.pi μ` is defined for arbitrary factors, but most of
its theory needs σ-finite factors. A measure with an a.e. finitely strongly measurable density
against `Measure.pi μ` is carried by a box on whose sides the factors are σ-finite. This includes
every a.e. measurable density of finite integral.

## Main statements

* `TauCeti.MeasureTheory.Measure.exists_sigmaFinite_restrict_subset_pi_union`: countably many sets
  of finite product measure are covered by a box with σ-finite sides and the preimages of null
  sets of the factors.
* `MeasureTheory.AEFinStronglyMeasurable.exists_sigmaFinite_withDensity_pi_eq`: an a.e. finitely
  strongly measurable density against `Measure.pi μ` gives the same measure when each factor is
  restricted to a suitable measurable set of σ-finite measure. The density vanishes almost
  everywhere off these sets along almost every line parallel to an axis.
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {μ : ∀ i, Measure (α i)}

/-- Countably many sets of finite measure for a product of arbitrary measures `μ i` are covered by
the box of measurable sets `T i` on which `μ i` is σ-finite, together with the preimages of null
sets `N i` of the factors. -/
theorem _root_.TauCeti.MeasureTheory.Measure.exists_sigmaFinite_restrict_subset_pi_union
    {κ : Type*} [Countable κ] {D : κ → Set (∀ i, α i)}
    (hD : ∀ n, Measure.pi μ (D n) ≠ ∞) :
    ∃ T N : ∀ i, Set (α i), (∀ i, MeasurableSet (T i)) ∧
      (∀ i, SigmaFinite ((μ i).restrict (T i))) ∧ (∀ i, μ i (N i) = 0) ∧
      ⋃ n, D n ⊆ univ.pi T ∪ ⋃ i, eval i ⁻¹' N i := by
  have hcover (n) : ∃ t : ℕ → Set (∀ i, α i), D n ⊆ ⋃ k, t k ∧
      ∀ k, (t k).Nonempty → ∏ i, μ i (eval i '' t k) ≠ ∞ := by
    have hlt := (hD n).lt_top
    rw [Measure.pi] at hlt
    replace hlt := (le_toMeasure_apply _ _ _).trans_lt hlt
    rw [OuterMeasure.pi, OuterMeasure.boundedBy_apply] at hlt
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hsub, hsum⟩ := iInf_lt_iff.1 ht
    refine ⟨t, hsub, fun k hk ↦ ?_⟩
    simpa [hk, piPremeasure] using ne_top_of_tsum_ne_top hsum.ne k
  choose t hsub hfin using hcover
  -- `T i` is the union of the hulls of the sides of finite measure, `N i` of the null sides.
  let A (i : ι) (p : κ × ℕ) : Set (α i) := eval i '' t p.1 p.2
  let H (i : ι) (p : κ × ℕ) : Set (α i) := ⋃ _ : μ i (A i p) ≠ ∞, toMeasurable (μ i) (A i p)
  have hH (i p) : MeasurableSet (H i p) := .iUnion fun _ ↦ measurableSet_toMeasurable _ _
  have hμH (i p) : μ i (H i p) < ∞ := by
    by_cases h : μ i (A i p) = ∞
    · simp [H, h]
    · simpa [H, h] using lt_top_iff_ne_top.2 h
  refine ⟨fun i ↦ ⋃ p, H i p, fun i ↦ ⋃ (p : κ × ℕ) (_ : μ i (A i p) = 0), A i p,
    fun i ↦ .iUnion (hH i), fun i ↦ ?_, fun i ↦ ?_, iUnion_subset fun n x hx ↦ ?_⟩
  · exact (μ i).sigmaFinite_restrict_iUnion (H i) (hμH i)
  · exact measure_iUnion_null fun p ↦ measure_iUnion_null id
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub n hx)
    have hxA (i) : x i ∈ A i (n, k) := mem_image_of_mem _ hk
    by_cases h0 : ∃ i, μ i (A i (n, k)) = 0
    · obtain ⟨i, hi⟩ := h0
      exact .inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨(n, k), hi, hxA i⟩⟩)
    · refine .inl fun i _ ↦ mem_iUnion.2 ⟨(n, k), mem_iUnion.2 ⟨fun htop ↦ ?_,
        subset_toMeasurable _ _ (hxA i)⟩⟩
      exact hfin n k ⟨x, hk⟩ <| WithTop.prod_eq_top_iff.2
        ⟨⟨i, Finset.mem_univ i, htop⟩, fun j _ ↦ not_exists.1 h0 j⟩

/-- **Reduction to σ-finite factors.** Let `f` be a.e. finitely strongly measurable for a product
of measures `μ i`. There are measurable sets `T i` on which `μ i` is σ-finite such that the
measure with density `f` does not change when every `μ i` is restricted to `T i`. Moreover, along
almost every line in direction `i`, the function `f` vanishes almost everywhere off `T i`. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.exists_sigmaFinite_withDensity_pi_eq
    [DecidableEq ι] {f : (∀ i, α i) → ℝ≥0∞}
    (hf : AEFinStronglyMeasurable f (Measure.pi μ)) :
    ∃ T : ∀ i, Set (α i), (∀ i, MeasurableSet (T i)) ∧ (∀ i, SigmaFinite ((μ i).restrict (T i))) ∧
      (Measure.pi μ).withDensity f = (Measure.pi fun i ↦ (μ i).restrict (T i)).withDensity f ∧
      ∀ i, ∀ᵐ x ∂Measure.pi μ, (f ∘ update x i) =ᵐ[(μ i).restrict (T i)ᶜ] 0 := by
  obtain ⟨s, hs, hfs, hσs⟩ := hf.exists_set_sigmaFinite
  -- Include the exceptional null set in the cover, since we need pointwise control on lines.
  let ν := (Measure.pi μ).restrict (support f)
  have : SigmaFinite ν := by
    refine sigmaFinite_of_le ((Measure.pi μ).restrict s) (restrict_mono_ae ?_)
    filter_upwards [(ae_restrict_iff' hs.compl).1 hfs] with x hx
    exact fun h ↦ not_not.mp fun hxs ↦ h (hx hxs)
  obtain ⟨T, N, hT, hσ, hN, hsub⟩ :=
    TauCeti.MeasureTheory.Measure.exists_sigmaFinite_restrict_subset_pi_union (μ := μ)
      (D := fun n ↦ spanningSets ν n ∩ support f) fun n ↦ by
        rw [← restrict_apply (measurableSet_spanningSets ν n)]
        exact (measure_spanningSets_lt_top ν n).ne
  have hzero {x} (hxT : x ∉ univ.pi T) (hxN : ∀ i, x i ∉ N i) : f x = 0 := by
    by_contra h
    rcases hsub (mem_iUnion.2 ⟨_, mem_spanningSetsIndex ν x, h⟩) with hx | hx
    · exact hxT hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hxN i hi
  have hNae : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∉ N i :=
    ae_pi_of_ae fun i ↦ measure_eq_zero_iff_ae_notMem.1 (hN i)
  refine ⟨T, hT, hσ, ?_, fun i ↦ ?_⟩
  · rw [← restrict_pi_pi_of_measurableSet μ hT, ← withDensity_indicator (.univ_pi hT)]
    refine withDensity_congr_ae ?_
    filter_upwards [hNae] with x hx
    exact (Set.indicator_apply_eq_self.mpr fun hxT ↦ hzero hxT hx).symm
  · filter_upwards [hNae] with x hx
    filter_upwards [ae_restrict_mem (hT i).compl,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hN i))] with a haT haN
    exact hzero (fun h ↦ haT (by simpa using h i (mem_univ i)))
      ((Function.forall_update_iff x (fun j y ↦ y ∉ N j)).2 ⟨haN, fun j _ ↦ hx j⟩)

end MeasureTheory.Measure
