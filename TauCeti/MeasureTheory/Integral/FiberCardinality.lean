/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Measurable multiplicities for locally compact sources

For a continuous map `f : X → Y` from a locally compact, second-countable
`T₀` space to a Hausdorff measurable space with measurable open sets, the function
`y ↦ #(f ⁻¹' {y})` is measurable as an extended nonnegative real-valued function.

If a continuous map `g : Y → Z` into another such target satisfies
`ν (g '' s) ≤ C * μ s` on every σ-compact set `s`, the integrated fiber
cardinality of `g ∘ f` against `ν` is at most `C` times that of `f` against
`μ`. This compares volumes counted with multiplicity under postcomposition.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

section Codes

variable {X Y : Type*}

private noncomputable def membershipCode (S : ℕ → Set X) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i ↦ @decide (x ∈ S i) (Classical.propDecidable _)

private theorem membershipCode_eq_iff (S : ℕ → Set X) {n : ℕ} {x y : X} :
    membershipCode S n x = membershipCode S n y ↔ ∀ i : Fin n, x ∈ S i ↔ y ∈ S i := by
  simp only [membershipCode, funext_iff, decide_eq_decide]

private theorem isSigmaCompact_membershipCode_fiber [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i)) (n : ℕ) (b : Fin n → Bool) :
    IsSigmaCompact (membershipCode S n ⁻¹' {b}) := by
  let P := ⋂ i : Fin n, if b i then S i else univ
  let U := ⋂ i : Fin n, if b i then univ else (S i)ᶜ
  have hP : IsClosed P := isClosed_iInter fun i ↦ by split <;> simp [hS]
  have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ by split <;> simp [(hS i).isOpen_compl]
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨K, hK, hUK⟩ := isSigmaCompact_iff_sigmaCompactSpace.2
    (inferInstance : SigmaCompactSpace U)
  have he : membershipCode S n ⁻¹' {b} = P ∩ U := by
    ext x
    simp only [membershipCode, mem_preimage, mem_singleton_iff, funext_iff, mem_inter_iff,
      P, U, mem_iInter, ← forall_and]
    apply forall_congr'
    intro i
    cases b i <;> simp
  rw [he, ← hUK, inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun k ↦ (hK k).inter_left hP

private theorem monotone_encard_image_membershipCode (S : ℕ → Set X) (s : Set X) :
    Monotone (fun n ↦ (membershipCode S n '' s).encard) := by
  intro m n hmn
  let r : (Fin n → Bool) → (Fin m → Bool) := fun b i ↦ b (Fin.castLE hmn i)
  -- The monotonicity predicate applies the indexed function to m and n. Reduce
  -- those applications so rewriting can see the images of the two codes.
  change (membershipCode S m '' s).encard ≤ (membershipCode S n '' s).encard
  have hr : r ∘ membershipCode S n = membershipCode S m := rfl
  rw [← hr, image_comp]
  exact encard_image_le _ _

private theorem eventually_injective_membershipCode (S : ℕ → Set X)
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y)
    {m : ℕ} {v : Fin m → X} (hv : Function.Injective v) :
    ∀ᶠ n in atTop, Function.Injective (membershipCode S n ∘ v) := by
  have hpair (i j : Fin m) : ∀ᶠ n in atTop,
      membershipCode S n (v i) = membershipCode S n (v j) → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ ↦ hij
    · have hex : ∃ k, ¬ (v i ∈ S k ↔ v j ∈ S k) := by
        by_contra! h
        exact hij (hv (hsep _ _ h))
      obtain ⟨k, hk⟩ := hex
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn he
      exact False.elim (hk ((membershipCode_eq_iff S).1 he ⟨k, hn⟩))
  exact (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hpair i j).mono fun _ h ↦ h

private theorem iSup_encard_image_membershipCode (S : ℕ → Set X)
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y) (s : Set X) :
    (⨆ n, (membershipCode S n '' s).encard) = s.encard := by
  apply le_antisymm (iSup_le fun n ↦ encard_image_le _ _)
  apply ENat.forall_natCast_le_iff_le.1
  intro m hm
  obtain ⟨v, hvs, hv⟩ := (le_encard_iff_exists_fin_injective s m).1 hm
  obtain ⟨n, hnv⟩ := (eventually_injective_membershipCode S hsep hv).exists
  refine le_iSup_of_le n ((le_encard_iff_exists_fin_injective _ m).2 ?_)
  exact ⟨_, fun i ↦ mem_image_of_mem _ (hvs i), hnv⟩

private theorem toENNReal_encard_image_membershipCode_eq_sum
    (S : ℕ → Set X) (f : X → Y) (n : ℕ) (y : Y) :
    ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) =
      ∑ b : Fin n → Bool, (f '' (membershipCode S n ⁻¹' {b})).indicator 1 y := by
  classical
  have he : membershipCode S n '' (f ⁻¹' {y}) =
      ((Finset.univ.filter fun b : Fin n → Bool ↦ y ∈ f '' (membershipCode S n ⁻¹' {b})) :
        Set (Fin n → Bool)) := by
    ext b
    simp only [mem_image, mem_preimage, mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact exists_congr fun _ ↦ and_comm
  rw [he, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [Finset.natCast_card_filter, indicator, Pi.one_apply]

private theorem measurableSet_image_membershipCode_fiber [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i)) {f : X → Y} (hf : Continuous f)
    (n : ℕ) (b : Fin n → Bool) :
    MeasurableSet (f '' (membershipCode S n ⁻¹' {b})) := by
  obtain ⟨K, hK, hcov⟩ := (isSigmaCompact_membershipCode_fiber S hS n b).image hf
  rw [← hcov]
  exact MeasurableSet.iUnion fun k ↦ (hK k).measurableSet

private theorem lintegral_toENNReal_encard_fiber_eq_iSup [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i))
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y)
    {f : X → Y} (hf : Continuous f) (μ : Measure Y) :
    (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) =
      ⨆ n, ∑ b : Fin n → Bool, μ (f '' (membershipCode S n ⁻¹' {b})) := by
  have hmeas n b := measurableSet_image_membershipCode_fiber S hS hf n b
  have hm n : Measurable (fun y ↦ ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞)) := by
    simp_rw [toENNReal_encard_image_membershipCode_eq_sum]
    exact Finset.measurable_sum _ fun b _ ↦ measurable_const.indicator (hmeas n b)
  have hmono : Monotone (fun n y ↦ ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞)) :=
    fun m n hmn y ↦ ENat.toENNReal_mono (monotone_encard_image_membershipCode S _ hmn)
  have hi (y : Y) : ((f ⁻¹' {y}).encard : ℝ≥0∞) =
      ⨆ n, ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) := by
    rw [← ENat.toENNReal_iSup, iSup_encard_image_membershipCode S hsep]
  simp_rw [hi]
  rw [lintegral_iSup hm hmono]
  congr 1
  funext n
  simp_rw [toENNReal_encard_image_membershipCode_eq_sum]
  rw [lintegral_finsetSum (f := fun b ↦ (f '' (membershipCode S n ⁻¹' {b})).indicator 1)
    Finset.univ (fun b _ ↦ measurable_const.indicator (hmeas n b))]
  exact Finset.sum_congr rfl fun b _ ↦ lintegral_indicator_one (hmeas n b)

end Codes

/-- The extended cardinality of a fiber of a continuous map from a locally compact second-countable
Kolmogorov space is measurable, as a function with values in the extended nonnegative reals. -/
theorem _root_.Continuous.measurable_toENNReal_encard_fiber {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Measurable (fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞)) := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X isClosed_empty univ
  have hsep' (x y : X) := hsep x (mem_univ x) y (mem_univ y)
  have he (y : Y) : ((f ⁻¹' {y}).encard : ℝ≥0∞) =
      ⨆ n, ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) := by
    rw [← ENat.toENNReal_iSup, iSup_encard_image_membershipCode S hsep']
  simp_rw [he, toENNReal_encard_image_membershipCode_eq_sum]
  apply Measurable.iSup
  intro n
  refine Finset.measurable_sum _ fun b _ ↦ measurable_const.indicator ?_
  exact measurableSet_image_membershipCode_fiber S hS hf n b

/-- If a continuous map increases the measure of every σ-compact set by at most a common
factor, it increases the integrated fiber cardinality by at most that factor when
postcomposed with a continuous map from a locally compact second-countable Kolmogorov space. -/
theorem _root_.Continuous.lintegral_toENNReal_encard_fiber_comp_le {X Y Z : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (μ : Measure Y) (ν : Measure Z) (C : ℝ≥0∞)
    (h : ∀ s : Set Y, IsSigmaCompact s → ν (g '' s) ≤ C * μ s) :
    (∫⁻ z, (((g ∘ f) ⁻¹' {z}).encard : ℝ≥0∞) ∂ν) ≤
      C * (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X isClosed_empty univ
  have hsep' (x y : X) := hsep x (mem_univ x) y (mem_univ y)
  rw [lintegral_toENNReal_encard_fiber_eq_iSup S hS hsep' (hg.comp hf) ν,
    lintegral_toENNReal_encard_fiber_eq_iSup S hS hsep' hf μ, ENNReal.mul_iSup]
  refine iSup_mono fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [image_comp]
  exact h _ ((isSigmaCompact_membershipCode_fiber S hS n b).image hf)

/-- The identity has one point in each fiber, so the integrated multiplicity is the total mass. -/
theorem lintegral_toENNReal_encard_fiber_id {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (∫⁻ y, (((id : X → X) ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) = μ univ := by
  simp

end MeasureTheory
