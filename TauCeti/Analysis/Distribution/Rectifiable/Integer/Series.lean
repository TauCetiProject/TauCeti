/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
import TauCeti.MeasureTheory.Integral.IntegerSeries
import TauCeti.Analysis.Distribution.Rectifiable.Mass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign

/-!
# Summable series of integer-rectifiable currents

A series of integer-rectifiable currents of locally summable mass has an integer-rectifiable
sum. The union of the carriers has locally finite Hausdorff measure, and its approximate tangent
plane agrees almost everywhere with the planes of the summands. A measurable frame identifies
all their signed multiplicities, which sum to a locally integrable integer weight.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3, Definition 3.1 and
  Remark 3.2(3) (integer multiplicity and the mass formula).
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {n : ℕ∞} {k : ℕ}

local notation "Form" => E [⋀^Fin k]→L[ℝ] ℝ
local notation "Cur" => 𝓓^{n}(Ω, Form) →L[ℝ] ℝ

private theorem hasSum_frameCurrent_aligned {ι : Type*} [Countable ι]
    {w : ι → E → ℤ} {v : E → ℤ} {σ : E → Fin k → E}
    (hσm : Measurable σ) (hwmeas : ∀ i, Measurable (fun x ↦ (w i x : ℝ)))
    (hwloc : ∀ i, LocallyIntegrableOn (fun x ↦ (w i x : ℝ)) Ω μHE[k])
    (hwo : ∀ i x, (w i x : ℝ) ≠ 0 → Orthonormal ℝ (σ x))
    (hv : LocallyIntegrableOn (fun x ↦ (v x : ℝ)) Ω μHE[k])
    (hvo : ∀ x, (v x : ℝ) ≠ 0 → Orthonormal ℝ (σ x))
    (hwfin : ∀ K, IsCompact K → K ⊆ Ω → (∑' i, ∫⁻ x in K, ‖(w i x : ℝ)‖ₑ ∂μHE[k]) ≠ ∞)
    (hloc : ∀ K, IsCompact K → K ⊆ Ω →
        ∀ᵐ x ∂μHE[k].restrict K, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ))
    (φ : 𝓓^{n}(Ω, Form)) : HasSum
      (fun i ↦ frameCurrent (fun x ↦ (w i x : ℝ)) σ φ)
      (frameCurrent (fun x ↦ (v x : ℝ)) σ φ) := by
  let K := tsupport φ
  let ν : Measure E := μHE[k].restrict K
  have hK : IsCompact K := φ.hasCompactSupport
  have hKΩ : K ⊆ Ω := φ.tsupport_subset
  let g (x : E) := φ x (σ x)
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hgb (i : ι) {x : E} (hx : (w i x : ℝ) ≠ 0) : ‖g x‖ ≤ C := by
    have hb := (φ x).le_opNorm_mul_prod_of_le (b := fun _ ↦ (1 : ℝ))
      (fun j ↦ ((hwo i x hx).norm_eq_one j).le)
    simp only [Finset.prod_const_one, mul_one] at hb
    exact hb.trans (hC x)
  have hwgb (i : ι) (x : E) :
      ‖(w i x : ℝ) * g x‖ₑ ≤ ENNReal.ofReal C * ‖(w i x : ℝ)‖ₑ := by
    by_cases hx : (w i x : ℝ) = 0
    · simp [hx]
    · rw [eNorm_mul, mul_comm]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hgb i hx)
  have hi (i : ι) : Integrable (fun x ↦ (w i x : ℝ) * g x) ν :=
    (integrable_frameCurrent_integrand (hwloc i) hσm (hwo i) φ).restrict
  have hbnd : (∑' i, ∫⁻ x, ‖(w i x : ℝ) * g x‖ₑ ∂ν) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top (hwfin K hK hKΩ)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← lintegral_const_mul'' _ (hwmeas i).aemeasurable.eNorm]
    exact lintegral_mono (hwgb i)
  have hnorm : Summable (fun i ↦ ∫ x, ‖(w i x : ℝ) * g x‖ ∂ν) := by
    have H := (tsum_eNorm_ne_top_iff_summable_norm (f := fun i ↦ ∫ x,
      ‖(w i x : ℝ) * g x‖ ∂ν)).mp (by
        simpa only [eNorm_integral_norm_eq_lintegral_eNorm (hi _)] using hbnd)
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))] using H
  have hvsum' : (∫ x, ∑' i, (w i x : ℝ) * g x ∂ν) = ∫ x, (v x : ℝ) * g x ∂ν :=
    integral_congr_ae ((hloc K hK hKΩ).mono fun x hx ↦ (hx.mul_right (g x)).tsum_eq)
  have hrestrict (a : E → ℝ) (τ' : E → Fin k → E) :
      (∫ x, a x * φ x (τ' x) ∂μHE[k]) = ∫ x, a x * φ x (τ' x) ∂ν := by
    simp only [ν]
    rw [← integral_indicator hK.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  have htest (i : ι) : frameCurrent (fun x ↦ (w i x : ℝ)) σ φ =
      ∫ x, (w i x : ℝ) * g x ∂ν := by
    rw [frameCurrent_apply (hwloc i) hσm (hwo i), hrestrict]
  rw [frameCurrent_apply hv hσm hvo, hrestrict]
  simpa only [htest, hvsum'] using hasSum_integral_of_summable_integral_norm hi hnorm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem exists_measurable_frame_iUnion {ι : Type*} [Countable ι] [Nonempty ι]
    {S : ι → Set E} {τ : ι → E → Fin k → E} (hS : ∀ i, MeasurableSet (S i))
    (hτ : ∀ i, Measurable (τ i)) :
    ∃ σ : E → Fin k → E, Measurable σ ∧
      ∀ x ∈ ⋃ i, S i, ∃ i, x ∈ S i ∧ σ x = τ i x := by
  classical
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  have hw (x : E) : ∃ n, x ∈ S (s n) ∨ x ∉ ⋃ i, S i := by
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, rfl⟩ := hs i
      exact ⟨n, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  let σ (x : E) := τ (s (Nat.find (hw x))) x
  refine ⟨σ, Measurable.find (fun n ↦ hτ (s n))
    (fun n ↦ (hS (s n)).union (MeasurableSet.iUnion hS).compl) hw, ?_⟩
  exact fun x hx ↦ ⟨s (Nat.find (hw x)), (Nat.find_spec (hw x)).resolve_right (fun h ↦ h hx), rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem ae_densityZeroOutsideCones_frame_iUnion {ι : Type*} [Countable ι]
    {S : ι → Set E} {τ : ι → E → Fin k → E} {σ : E → Fin k → E}
    (ht : ∀ i, ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S i →
      DensityZeroOutsideCones k (⋃ i, S i) x (Submodule.span ℝ (range (τ i x))) ∧
      ∀ Q : Submodule ℝ E, finrank ℝ Q = k → DensityZeroOutsideCones k (⋃ i, S i) x Q →
        Q = Submodule.span ℝ (range (τ i x)))
    (hσ : ∀ x ∈ ⋃ i, S i, ∃ i, x ∈ S i ∧ σ x = τ i x) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ ⋃ i, S i →
      DensityZeroOutsideCones k (⋃ i, S i) x (Submodule.span ℝ (range (σ x))) := by
  filter_upwards [ae_all_iff.2 ht] with x hx hxΩ hxU
  obtain ⟨i, hi, hxi⟩ := hσ x hxU
  exact hxi.symm ▸ (hx i hxΩ hi).1

omit [FiniteDimensional ℝ E] in
private theorem ae_frameSign_mul_apply_of_iUnion {U : Set E} {θ : E → ℤ}
    {σ τ : E → Fin k → E} (hσ : ∀ x ∈ U, Orthonormal ℝ (σ x))
    (hσtan : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ U →
      DensityZeroOutsideCones k U x (Submodule.span ℝ (range (σ x))))
    (hτ : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (ht : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ x ≠ 0 →
      DensityZeroOutsideCones k U x (Submodule.span ℝ (range (τ x))) ∧
      ∀ Q : Submodule ℝ E, finrank ℝ Q = k → DensityZeroOutsideCones k U x Q →
        Q = Submodule.span ℝ (range (τ x)))
    (hsub : {x | θ x ≠ 0} ⊆ U) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → ∀ ψ : Form,
      ((frameSign (σ x) (τ x) * θ x : ℤ) : ℝ) * ψ (σ x) = (θ x : ℝ) * ψ (τ x) := by
  filter_upwards [ht, hσtan] with x hx hxs hxΩ ψ
  by_cases hx₀ : θ x = 0
  · simp [hx₀]
  have hxU := hsub hx₀
  have he := (hx hxΩ hx₀).2 _ (by
    simpa only [Fintype.card_fin] using finrank_span_eq_card (hσ x hxU).linearIndependent)
    (hxs hxΩ hxU)
  have hmap := ψ.toAlternatingMap.map_eq_frameSign_smul_of_mem_span (hσ x hxU) (hτ x hx₀)
    (fun j ↦ he ▸ Submodule.subset_span (mem_range_self j))
  have hm : ψ (τ x) = (frameSign (σ x) (τ x) : ℝ) * ψ (σ x) := by
    simpa only [zsmul_eq_mul, ContinuousAlternatingMap.coe_toAlternatingMap] using hmap
  simp only [Int.cast_mul, hm]
  ring

private theorem isIntegerRectifiable_of_hasSum_of_tsum_localMass_ne_top_of_nonempty
    {T : Cur} {ι : Type*} [Countable ι] [Nonempty ι] {Tn : ι → Cur}
    (hTn : ∀ i, IsIntegerRectifiable (Tn i))
    (hfin : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      (∑' i, localMass (Tn i) W) ≠ ∞)
    (hT : ∀ φ : 𝓓^{n}(Ω, Form), HasSum (fun i ↦ Tn i φ) (T φ)) : IsIntegerRectifiable T := by
  classical
  choose θ τ hθm hτm hSn hθi hτo htan heq using
    fun i ↦ isIntegerRectifiable_iff.mp (hTn i)
  -- Local mass summability bounds the measure of the union of the carriers.
  let S (i : ι) := {x | θ i x ≠ 0}
  let U := ⋃ i, S i
  have hSm (i : ι) : MeasurableSet (S i) := (hθm i) (measurableSet_singleton 0).compl
  have hUm : MeasurableSet U := MeasurableSet.iUnion hSm
  have hU : CountablyRectifiable k U := CountablyRectifiable.iUnion hSn
  have hsumK (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      (∑' i, ∫⁻ x in K, ‖(θ i x : ℝ)‖ₑ ∂μHE[k]) ≠ ∞ := by
    obtain ⟨W, hWo, hKW, hWΩ, hWc⟩ :=
      exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
    refine ne_top_of_le_ne_top (hfin ⟨W, hWo⟩ hWc hWΩ) (tsum_le_tsum fun i ↦ ?_)
    rw [Opens.coe_mk, heq i, localMass_frameCurrent (hθi i) (hτm i)
      (fun x hx ↦ hτo i x (by exact_mod_cast hx)) hWo]
    exact lintegral_mono' (Measure.restrict_mono (subset_inter hKW hKΩ) le_rfl) le_rfl
  have hμU (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      μHE[k] (U ∩ K) ≠ ∞ := ne_top_of_le_ne_top (hsumK K hK hKΩ)
    (measure_iUnion_int_support_inter_le_tsum_lintegral hSm)
  -- Use an input frame at each point of the union and transport the weights to it.
  obtain ⟨σ, hσm, hσsrc⟩ := exists_measurable_frame_iUnion hSm hτm
  have hσ (x : E) (hx : x ∈ U) : Orthonormal ℝ (σ x) := by
    obtain ⟨i, hi, hxi⟩ := hσsrc x hx
    exact hxi.symm ▸ hτo i x hi
  have ht (i : ι) := hU.ae_densityZeroOutsideCones_of_subset Ω.isOpen hUm.nullMeasurableSet hμU
    (subset_iUnion S i) (hSm i).nullMeasurableSet (fun x hx ↦ by
      simpa only [Fintype.card_fin] using finrank_span_eq_card (hτo i x hx).linearIndependent)
    (htan i)
  have hσtan := ae_densityZeroOutsideCones_frame_iUnion (Ω := Ω) (S := S) (σ := σ) ht hσsrc
  let w (i : ι) (x : E) : ℤ := frameSign (σ x) (τ i x) * θ i x
  have hwt (i : ι) : Measurable (w i) := (hσm.frameSign (hτm i)).mul (hθm i)
  have hwe (i : ι) (x : E) : ‖(w i x : ℝ)‖ₑ = ‖(θ i x : ℝ)‖ₑ := by
    have hs : |(frameSign (σ x) (τ i x) : ℝ)| = 1 := by exact_mod_cast abs_frameSign _ _
    simp only [w, Int.cast_mul, Real.eNorm_eq_ofReal_abs, abs_mul, hs, one_mul]
  have hwfin (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      (∑' i, ∫⁻ x in K, ‖(w i x : ℝ)‖ₑ ∂μHE[k]) ≠ ∞ := by
    simpa only [hwe] using hsumK K hK hKΩ
  -- The aligned weights have a single measurable integer sum.
  obtain ⟨v, hvm, hvz, hv, hloc⟩ := exists_locallyIntegrableOn_intCast_hasSum Ω.isOpen hwt hwfin
  have hwzero (i : ι) (x : E) (hx : x ∉ U) : θ i x = 0 := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨i, h⟩)
  have hvzero (x : E) (hx : v x ≠ 0) : x ∈ U := by
    by_contra h
    exact hx (hvz x (fun i ↦ by simp [w, hwzero i x h]))
  have hwmeas (i : ι) : Measurable (fun x ↦ (w i x : ℝ)) := measurable_from_top.comp (hwt i)
  have hval (i : ι) := ae_frameSign_mul_apply_of_iUnion hσ hσtan (hτo i) (ht i) (subset_iUnion S i)
  refine isIntegerRectifiable_iff.mpr ⟨v, σ, hvm, hσm, hU.mono (fun x ↦ hvzero x),
    hv, (fun x hx ↦ hσ x (hvzero x hx)), ?_, ?_⟩
  · filter_upwards [hσtan] with x hx hxΩ hxv
    exact (hx hxΩ (hvzero _ hxv)).mono (fun y ↦ hvzero y)
  · -- The sum evaluated on a test form equals the frame pairing with the summed weight.
    ext φ : 1
    have hwloc (i : ι) : LocallyIntegrableOn (fun x ↦ (w i x : ℝ)) Ω μHE[k] :=
      (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun L hLΩ hL ↦
        ⟨(hwmeas i).aestronglyMeasurable, (le_tsum _ i).trans_lt (hwfin L hL hLΩ).lt_top⟩
    have hwo (i : ι) (x : E) (hx : (w i x : ℝ) ≠ 0) : Orthonormal ℝ (σ x) :=
      hσ x (mem_iUnion.mpr ⟨i, fun hz ↦ hx (by simp [w, hz])⟩)
    have htest (i : ι) : Tn i = frameCurrent (fun x ↦ (w i x : ℝ)) σ := by
      rw [heq i]
      exact (frameCurrent_eq_of_ae (hwloc i) hσm (hwo i) (hθi i) (hτm i)
        (fun x hx ↦ hτo i x (by exact_mod_cast hx)) (hval i)).symm
    apply (hT φ).unique
    simpa only [htest] using
      hasSum_frameCurrent_aligned hσm hwmeas hwloc hwo hv
        (fun x hx ↦ hσ x (hvzero x (by exact_mod_cast hx))) hwfin hloc φ

/-- A series of integer-rectifiable currents has an integer-rectifiable sum whenever
its masses are summable on all relatively compact open subsets of the domain. -/
theorem IsIntegerRectifiable.of_hasSum_of_tsum_localMass_ne_top {T : Cur} {ι : Type*} [Countable ι]
    {Tn : ι → Cur} (hTn : ∀ i, IsIntegerRectifiable (Tn i))
    (hT : ∀ φ : 𝓓^{n}(Ω, Form), HasSum (fun i ↦ Tn i φ) (T φ))
    (hfin : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      (∑' i, localMass (Tn i) W) ≠ ∞) : IsIntegerRectifiable T := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hzero : T = 0 := by
      ext φ : 1
      exact (hT φ).unique (by simp)
    exact hzero.symm ▸ isIntegerRectifiable_zero
  · exact isIntegerRectifiable_of_hasSum_of_tsum_localMass_ne_top_of_nonempty hTn hfin hT

end Distribution
