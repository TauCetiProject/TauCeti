/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
import TauCeti.MeasureTheory.Integral.IntegerSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Analysis.Distribution.Rectifiable.Mass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign

/-!
# Summable series of integer-rectifiable currents

A series of integer-rectifiable currents of locally summable mass has an integer-rectifiable
sum. The union of the carriers has locally finite Hausdorff measure, and its approximate tangent
plane agrees almost everywhere with the planes of the summands. A measurable frame identifies
all their signed multiplicities, which sum to a locally integrable integer weight.
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ}

local notation "Form" => E [⋀^Fin k]→L[ℝ] ℝ
local notation "Cur" => 𝓓(Ω, Form) →L[ℝ] ℝ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measure_iUnion_int_support_inter_ne_top {ι : Type*} [Countable ι]
    {θ : ι → E → ℤ} {K : Set E}
    (hSm : ∀ i, MeasurableSet {x | θ i x ≠ 0})
    (hsumK : (∑' i, ∫⁻ x in K, ‖(θ i x : ℝ)‖ₑ ∂μHE[k]) ≠ ∞) :
    μHE[k] ((⋃ i, {x | θ i x ≠ 0}) ∩ K) ≠ ∞ := by
  let S (i : ι) := {x | θ i x ≠ 0}
  let U := ⋃ i, S i
  have hUm : MeasurableSet U := MeasurableSet.iUnion hSm
  let ν : Measure E := μHE[k].restrict K
  have hb (i : ι) : ν (S i) ≤ ∫⁻ x, ‖(θ i x : ℝ)‖ₑ ∂ν := by
    rw [show ν (S i) = ∫⁻ _ in S i, (1 : ℝ≥0∞) ∂ν by simp]
    refine (setLIntegral_mono' (hSm i) fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  refine ne_top_of_le_ne_top hsumK ?_
  calc
    μHE[k] (U ∩ K) = ν U := (Measure.restrict_apply hUm).symm
    _ ≤ ∑' i, ν (S i) := measure_iUnion_le _
    _ ≤ _ := tsum_le_tsum hb

private theorem ae_densityZeroOutsideCones_of_subset {S U : Set E} {τ : E → Fin k → E}
    (hS : CountablyRectifiable k S) (hSm : MeasurableSet S)
    (hU : CountablyRectifiable k U) (hUm : MeasurableSet U) (hsub : S ⊆ U)
    (hSfin : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (S ∩ K) ≠ ∞)
    (hUfin : ∀ K, IsCompact K → K ⊆ Ω → μHE[k] (U ∩ K) ≠ ∞)
    (hτo : ∀ x ∈ S, Orthonormal ℝ (τ x))
    (htan : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S →
      DensityZeroOutsideCones k S x (Submodule.span ℝ (range (τ x)))) :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ S →
      DensityZeroOutsideCones k U x (Submodule.span ℝ (range (τ x))) ∧
      ∀ P : Submodule ℝ E, finrank ℝ P = k → DensityZeroOutsideCones k U x P →
        P = Submodule.span ℝ (range (τ x)) := by
  filter_upwards [hU.ae_existsUnique_densityZeroOutsideCones Ω.isOpen hUm.nullMeasurableSet hUfin,
    hS.ae_existsUnique_densityZeroOutsideCones Ω.isOpen hSm.nullMeasurableSet
      hSfin, htan]
    with x hx hx' ht hxΩ hxi
  obtain ⟨P, hP, hPcon, hPuniq⟩ := hx hxΩ (hsub hxi)
  obtain ⟨_, _, _, hQuniq⟩ := hx' hxΩ hxi
  have heq : Submodule.span ℝ (range (τ x)) = P := by
    refine (hQuniq _ ?_ (ht hxΩ hxi)).trans (hQuniq P hP (hPcon.mono hsub)).symm
    simpa only [Fintype.card_fin] using finrank_span_eq_card (hτo x hxi).linearIndependent
  rw [heq]
  exact ⟨hPcon, hPuniq⟩

omit [BorelSpace E] in
private theorem exists_locallyIntegrableOn_intCast_hasSum {ι : Type*} [Countable ι]
    {μ : Measure E} {w : ι → E → ℤ} {s : ℕ → ι} (hs : Function.Surjective s)
    (hwt : ∀ i, Measurable (w i))
    (hwfin : ∀ K, IsCompact K → K ⊆ Ω →
      (∑' i, ∫⁻ x in K, ‖(w i x : ℝ)‖ₑ ∂μ) ≠ ∞) :
    ∃ v : E → ℤ, Measurable v ∧ (∀ x, (∀ i, w i x = 0) → v x = 0) ∧
      LocallyIntegrableOn (fun x ↦ (v x : ℝ)) Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω →
        ∀ᵐ x ∂μ.restrict K, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ) := by
  classical
  let I (n : ℕ) := (Finset.range n).image s
  have hI : Tendsto I atTop atTop := by
    apply ((Finset.image_mono s).comp Finset.range_mono).tendsto_atTop_finset
    intro i
    obtain ⟨j, rfl⟩ := hs i
    exact ⟨j + 1, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩⟩
  let v (x : E) := ⌊limsup (fun n ↦ ∑ i ∈ I n, (w i x : ℝ)) atTop⌋
  have hwmeas (i : ι) : Measurable (fun x ↦ (w i x : ℝ)) := measurable_from_top.comp (hwt i)
  have hvm : Measurable v := Int.measurable_floor.comp
    (Measurable.limsup (fun n ↦ Finset.measurable_sum _ fun i _ ↦ hwmeas i))
  have hloc (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      IntegrableOn (fun x ↦ (v x : ℝ)) K μ ∧
        ∀ᵐ x ∂μ.restrict K, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ) := by
    obtain ⟨z, _, hzi, hz⟩ := exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top
      (fun i ↦ (hwt i).aemeasurable) (hwfin K hK hKΩ)
    have heq : ∀ᵐ x ∂μ.restrict K, v x = z x := by
      filter_upwards [hz] with x hx
      have ht := (show Tendsto (fun J : Finset ι ↦ ∑ i ∈ J, (w i x : ℝ)) atTop
          (𝓝 (z x : ℝ)) from hx).comp hI
      change Tendsto (fun n ↦ ∑ i ∈ I n, (w i x : ℝ)) atTop (𝓝 (z x : ℝ)) at ht
      simp [v, ht.limsup_eq]
    exact ⟨hzi.congr (heq.mono fun _ hx ↦ congrArg (Int.cast : ℤ → ℝ) hx.symm),
      hz.mp (heq.mono fun _ hx hz ↦ hx.symm ▸ hz)⟩
  refine ⟨v, hvm, fun x hx ↦ ?_, ?_, fun K hK hKΩ ↦ (hloc K hK hKΩ).2⟩
  · simp [v, hx]
  · exact (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hKΩ hK ↦ (hloc K hK hKΩ).1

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
    (φ : 𝓓(Ω, Form)) : HasSum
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
    change _ = ∫ x in K, _ ∂μHE[k]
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

private theorem isIntegerRectifiable_of_hasSum_localMass_of_nonempty {T : Cur} {ι : Type*}
    [Countable ι] [Nonempty ι]
    {Tn : ι → Cur} (hTn : ∀ i, IsIntegerRectifiable (Tn i))
    (hfin : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      (∑' i, localMass (Tn i) W) ≠ ∞)
    (hT : ∀ φ : 𝓓(Ω, Form), HasSum (fun i ↦ Tn i φ) (T φ)) : IsIntegerRectifiable T := by
  classical
  choose θ τ hθm hτm hSn hθi hτo htan heq using
    fun i ↦ isIntegerRectifiable_iff.mp (hTn i)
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
    change (∫⁻ x in K, ‖(θ i x : ℝ)‖ₑ ∂μHE[k]) ≤ localMass (Tn i) W
    rw [heq i, localMass_frameCurrent (hθi i) (hτm i)
      (fun x hx ↦ hτo i x (by exact_mod_cast hx)) hWo]
    exact lintegral_mono' (Measure.restrict_mono (subset_inter hKW hKΩ) le_rfl) le_rfl
  have hμU (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      μHE[k] (U ∩ K) ≠ ∞ := measure_iUnion_int_support_inter_ne_top hSm (hsumK K hK hKΩ)
  let enc := Encodable.ofCountable ι
  let s (n : ℕ) : ι := (Encodable.decode (α := ι) n).getD (Classical.choice ‹Nonempty ι›)
  have hs : Function.Surjective s := by
    intro i
    exact ⟨Encodable.encode i, by simp [s]⟩
  have hw (x : E) : ∃ n, x ∈ S (s n) ∨ x ∉ U := by
    by_cases hx : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, rfl⟩ := hs i
      exact ⟨n, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  let σ (x : E) := τ (s (Nat.find (hw x))) x
  have hσm : Measurable σ := Measurable.find (fun n ↦ hτm (s n))
    (fun n ↦ (hSm (s n)).union hUm.compl) hw
  have hσ (x : E) (hx : x ∈ U) : Orthonormal ℝ (σ x) :=
    hτo _ x ((Nat.find_spec (hw x)).resolve_right (fun h ↦ h hx))
  have ht (i : ι) := ae_densityZeroOutsideCones_of_subset (Ω := Ω) (hSn i) (hSm i) hU hUm
    (subset_iUnion S i) (fun _ ↦ (hθi i).measure_setOf_intCast_ne_zero_inter_ne_top) hμU
    (hτo i) (htan i)
  have hσtan : ∀ᵐ x ∂μHE[k], x ∈ Ω → x ∈ U →
      DensityZeroOutsideCones k U x (Submodule.span ℝ (range (σ x))) := by
    filter_upwards [ae_all_iff.2 ht] with x hx hxΩ hxU
    exact (hx _ hxΩ ((Nat.find_spec (hw x)).resolve_right (fun h ↦ h hxU))).1
  let w (i : ι) (x : E) : ℤ := frameSign (σ x) (τ i x) * θ i x
  have hwt (i : ι) : Measurable (w i) := (hσm.frameSign (hτm i)).mul (hθm i)
  have hwe (i : ι) (x : E) : ‖(w i x : ℝ)‖ₑ = ‖(θ i x : ℝ)‖ₑ := by
    have hs : |(frameSign (σ x) (τ i x) : ℝ)| = 1 := by exact_mod_cast abs_frameSign _ _
    simp only [w, Int.cast_mul, Real.eNorm_eq_ofReal_abs, abs_mul, hs, one_mul]
  have hwfin (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      (∑' i, ∫⁻ x in K, ‖(w i x : ℝ)‖ₑ ∂μHE[k]) ≠ ∞ := by
    simpa only [hwe] using hsumK K hK hKΩ
  obtain ⟨v, hvm, hvz, hv, hloc⟩ := exists_locallyIntegrableOn_intCast_hasSum (Ω := Ω) hs hwt hwfin
  have hwzero (i : ι) (x : E) (hx : x ∉ U) : θ i x = 0 := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨i, h⟩)
  have hvzero (x : E) (hx : v x ≠ 0) : x ∈ U := by
    by_contra h
    exact hx (hvz x (fun i ↦ by simp [w, hwzero i x h]))
  have hwmeas (i : ι) : Measurable (fun x ↦ (w i x : ℝ)) := measurable_from_top.comp (hwt i)
  have hval (i : ι) : ∀ᵐ x ∂μHE[k], x ∈ Ω → ∀ ψ : Form,
      (w i x : ℝ) * ψ (σ x) = (θ i x : ℝ) * ψ (τ i x) := by
    filter_upwards [ht i, hσtan] with x hxi hxs hxΩ ψ
    by_cases hx : θ i x = 0
    · simp [w, hx]
    have hxU : x ∈ U := mem_iUnion.mpr ⟨i, hx⟩
    have he : Submodule.span ℝ (range (σ x)) = Submodule.span ℝ (range (τ i x)) :=
      (hxi hxΩ hx).2 _ (by simpa using finrank_span_eq_card (hσ x hxU).linearIndependent)
        (hxs hxΩ hxU)
    have hmap := ψ.toAlternatingMap.map_eq_frameSign_smul_of_mem_span (hσ x hxU) (hτo i x hx)
      (fun j ↦ he ▸ Submodule.subset_span (mem_range_self j))
    have hm : ψ (τ i x) = (frameSign (σ x) (τ i x) : ℝ) * ψ (σ x) := by
      simpa only [zsmul_eq_mul, ContinuousAlternatingMap.coe_toAlternatingMap] using hmap
    simp only [w, Int.cast_mul, hm]
    ring
  refine isIntegerRectifiable_iff.mpr ⟨v, σ, hvm, hσm, hU.mono (fun x ↦ hvzero x),
    hv, (fun x hx ↦ hσ x (hvzero x hx)), ?_, ?_⟩
  · filter_upwards [hσtan] with x hx hxΩ hxv
    exact (hx hxΩ (hvzero _ hxv)).mono (fun y ↦ hvzero y)
  · ext φ : 1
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
theorem IsIntegerRectifiable.of_hasSum_localMass {T : Cur} {ι : Type*} [Countable ι]
    {Tn : ι → Cur} (hTn : ∀ i, IsIntegerRectifiable (Tn i))
    (hfin : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      (∑' i, localMass (Tn i) W) ≠ ∞)
    (hT : ∀ φ : 𝓓(Ω, Form), HasSum (fun i ↦ Tn i φ) (T φ)) : IsIntegerRectifiable T := by
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    let _ := hempty
    have hzero : T = 0 := by
      ext φ : 1
      exact (hT φ).unique (by simp)
    exact hzero.symm ▸ isIntegerRectifiable_zero
  | inr hnonempty =>
    let _ := hnonempty
    exact isIntegerRectifiable_of_hasSum_localMass_of_nonempty hTn hfin hT

end Distribution
