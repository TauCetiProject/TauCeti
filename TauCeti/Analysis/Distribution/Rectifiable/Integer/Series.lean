/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
import TauCeti.MeasureTheory.Integral.IntegerSeries
import TauCeti.Analysis.Distribution.Rectifiable.Mass
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Sets.Opens

/-!
# Summable series of integer-rectifiable currents

A series of integer-rectifiable currents of locally summable mass has an integer-rectifiable
sum (`Distribution.IsIntegerRectifiable.of_hasSum_of_tsum_localMass_ne_top`). This reassembles a
current from countably many integer-rectifiable pieces, such as the boundaries of the superlevel
sets of an integer-valued function of locally bounded variation. If the masses are summable, the
series converges on every test form, and a series of currents supported in a closed set `K` has
its sum supported in `K` (`Distribution.exists_isIntegerRectifiable_hasSum_of_tsum_mass_ne_top`).
Consequently the integer-rectifiable currents are closed under approximation in mass on the
relatively compact open subsets of the domain
(`Distribution.IsIntegerRectifiable.of_forall_exists_localMass_sub_lt`).

The union of the carriers has locally finite Hausdorff measure, and its approximate tangent
plane agrees almost everywhere with the planes of the summands. A measurable frame identifies
all their signed multiplicities, which sum to a locally integrable integer weight.

Adapted from Riccardo Brasca's top-degree current series argument in
[ColdingMinicozziTheory][source], using measurable frames for arbitrary degree.

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/4f5e339e4671d3e42f371a465b8ecc0b03c22abe/ForTauCeti/Analysis/Distribution/Rectifiable/TopDegreeSeries.lean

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
  -- Bound the frame pairing uniformly on the support of each weight.
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hgb (i : ι) {x : E} (hx : (w i x : ℝ) ≠ 0) : ‖g x‖ ≤ C := by
    have hb := (φ x).le_opNorm_mul_prod_of_le (b := fun _ ↦ (1 : ℝ))
      (fun j ↦ ((hwo i x hx).norm_eq_one j).le)
    simp only [Finset.prod_const_one, mul_one] at hb
    exact hb.trans (hC x)
  have hEval : Continuous (fun p : Form × (Fin k → E) ↦ p.1 p.2) := by fun_prop
  have hg : AEStronglyMeasurable g ν :=
    hEval.comp_aestronglyMeasurable
      (φ.continuous.aestronglyMeasurable.prodMk hσm.aestronglyMeasurable)
  have hrestrict (a : E → ℝ) (τ' : E → Fin k → E) :
      (∫ x, a x * φ x (τ' x) ∂μHE[k]) = ∫ x, a x * φ x (τ' x) ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]).symm
  have htest (i : ι) : frameCurrent (fun x ↦ (w i x : ℝ)) σ φ =
      ∫ x, (w i x : ℝ) * g x ∂ν := by
    rw [frameCurrent_apply (hwloc i) hσm (hwo i), hrestrict]
  rw [frameCurrent_apply hv hσm hvo, hrestrict]
  simp only [htest]
  simpa only [smul_eq_mul] using hasSum_integral_smul_of_tsum_lintegral_ne_top
    (fun i ↦ (hwmeas i).aestronglyMeasurable) (hwfin K hK hKΩ) (hloc K hK hKΩ) hg
    (fun i ↦ ae_of_all _ fun _ ↦ hgb i)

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
      μHE[k] (U ∩ K) ≠ ∞ := by
    apply ne_top_of_le_ne_top (hsumK K hK hKΩ)
    rw [← Measure.restrict_apply hUm]
    exact measure_iUnion_int_support_le_tsum_lintegral hSm
  -- Use an input frame at each point of the union and transport the weights to it.
  obtain ⟨σ, hσm, hσsrc⟩ := exists_measurable_eq_of_mem_iUnion hSm hτm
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
  obtain ⟨v, hvm, hvz, hv, hloc⟩ := exists_locallyIntegrableOn_intCast_hasSum
    Ω.isOpen.isLocallyClosed hwt hwfin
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

/-- **Series of summable mass.** A series of integer-rectifiable currents supported in a closed
set `K`, with summable masses, converges on every test form to an integer-rectifiable current
supported in `K`, of mass at most the sum of the masses. -/
theorem exists_isIntegerRectifiable_hasSum_of_tsum_mass_ne_top {K : Set E} (hK : IsClosed K)
    {ι : Type*} (Tn : ι → Cur) (hTn : ∀ i, IsIntegerRectifiable (Tn i))
    (hTnK : ∀ i, dsupport (Tn i) ⊆ K) (h : ∑' i, mass (Tn i) ≠ ⊤) :
    ∃ T : Cur, IsIntegerRectifiable T ∧ mass T ≤ ∑' i, mass (Tn i) ∧ dsupport T ⊆ K ∧
      ∀ φ, HasSum (fun i ↦ Tn i φ) (T φ) := by
  obtain ⟨T, hm, hs⟩ := exists_hasSum_of_tsum_mass_ne_top Tn h
  -- Only the countably many summands of nonzero mass contribute to the sum.
  set s := Function.support fun i ↦ mass (Tn i)
  have : Countable s := (Summable.countable_support_ennreal h).to_subtype
  have hss (φ) : (Function.support fun i ↦ Tn i φ) ⊆ s :=
    Function.support_subset_iff'.2 fun i hi ↦ by
      simp [(mass_eq_zero_iff (Tn i)).1 (Function.notMem_support.1 hi)]
  refine ⟨T, IsIntegerRectifiable.of_hasSum_of_tsum_localMass_ne_top (fun i : s ↦ hTn i)
    (fun φ ↦ (hasSum_subtype_iff_of_support_subset (hss φ)).2 (hs φ)) fun _ _ _ ↦
    ne_top_of_le_ne_top h ((tsum_le_tsum fun _ ↦ localMass_le_mass).trans
      (tsum_comp_le_tsum_of_injective Subtype.coe_injective fun i ↦ mass (Tn i))), hm, ?_, hs⟩
  -- Each summand vanishes on the tests supported off `K`, hence so does the sum.
  refine IsVanishingOn.dsupport_subset (fun φ hφ ↦ ?_) hK
  have h0 : (fun i ↦ Tn i φ) = 0 := funext fun i ↦
    map_eq_zero_of_disjoint_dsupport (Tn i) (Disjoint.mono hφ (hTnK i) disjoint_compl_left)
  exact (hs φ).unique (h0 ▸ hasSum_zero)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the currents `S i` converge to `T` in mass on a set `U`, with errors at most `2⁻ⁱ` for
`i ≥ N`, and the masses on `U` of the successive differences are summable, then `T - S 0` is the sum
of these differences on the test forms supported in `U`. -/
private theorem hasSum_succ_sub_apply {T : Cur} {S : ℕ → Cur} {U : Set E} {N : ℕ}
    (hS : ∀ i ≥ N, localMass (T - S i) U ≤ 2⁻¹ ^ i)
    (hfin : ∑' i, localMass (S (i + 1) - S i) U ≠ ∞) {φ : 𝓓^{n}(Ω, Form)} (hφ : tsupport φ ⊆ U) :
    HasSum (fun i ↦ (S (i + 1) - S i) φ) ((T - S 0) φ) := by
  set c := ‖φ.toBoundedContinuousFunction‖ₑ
  have hs : Summable fun i ↦ (S (i + 1) - S i) φ := by
    have hc : ∑' i, localMass (S (i + 1) - S i) U * c ≠ ∞ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hfin eNorm_ne_top
    exact .of_norm_bounded (ENNReal.summable_toReal hc) fun i ↦ by
      simpa using ENNReal.toReal_mono (ne_top_of_tsum_ne_top hc i)
        (enorm_apply_le_localMass_mul (S (i + 1) - S i) hφ)
  have hlim : Tendsto (fun i ↦ S i φ) atTop (𝓝 (T φ)) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    have h0 : Tendsto (fun i : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ i * c) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
        (Or.inr (eNorm_ne_top (x := φ.toBoundedContinuousFunction)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [eNorm_sub_rev, ← _root_.sub_apply]
    exact (enorm_apply_le_localMass_mul (T - S i) hφ).trans (by gcongr; exact hS i hi)
  -- The partial sums telescope.
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  have htel (m : ℕ) : ∑ i ∈ Finset.range m, (S (i + 1) - S i) φ = S m φ - S 0 φ := by
    simpa using Finset.sum_range_sub (fun i ↦ S i φ) m
  simp_rw [htel, _root_.sub_apply]
  exact hlim.sub_const (S 0 φ)

/-- **Integer-rectifiable currents are closed in mass.** If on every relatively compact open subset
`W` of the domain the current `T` is approximated in mass by integer-rectifiable currents, then `T`
is integer-rectifiable. -/
theorem IsIntegerRectifiable.of_forall_exists_localMass_sub_lt {T : Cur}
    (h : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ S : Cur, IsIntegerRectifiable S ∧ localMass (T - S) W < ε) :
    IsIntegerRectifiable T := by
  have := Ω.isOpen.locallyCompactSpace
  obtain ⟨V, hVc, hVsucc, hVΩ, hVW⟩ := Ω.exists_isCompact_closure_subset_succ_forall_exists_le
  have hVmono : Monotone V := monotone_nat_of_le_succ fun i ↦
    SetLike.coe_subset_coe.1 (subset_closure.trans (hVsucc i))
  choose S hS hSm using fun i ↦ h (V i) (hVc i) (hVΩ i) (2⁻¹ ^ i) (by simp)
  -- `T - S 0` is the sum of the differences of successive approximations.
  have hR (i : ℕ) : IsIntegerRectifiable (S (i + 1) - S i) := by
    simpa only [sub_eq_add_neg] using (hS (i + 1)).add (hS i).neg
  have hSV {W : Opens E} {N i : ℕ} (hW : W ≤ V N) (hi : N ≤ i) :
      localMass (T - S i) W ≤ 2⁻¹ ^ i :=
    (localMass_mono (SetLike.coe_subset_coe.2 (hW.trans (hVmono hi)))).trans (hSm i).le
  have hfin (W : Opens E) (hWc : IsCompact (closure (W : Set E)))
      (hWΩ : closure (W : Set E) ⊆ Ω) : ∑' i, localMass (S (i + 1) - S i) W ≠ ∞ := by
    obtain ⟨N, hN⟩ := hVW W hWc hWΩ
    have hle (i : ℕ) : localMass (S (i + N + 1) - S (i + N)) W ≤ 2 * 2⁻¹ ^ i := by
      have hpow {j : ℕ} (hj : i ≤ j) : (2⁻¹ : ℝ≥0∞) ^ j ≤ 2⁻¹ ^ i :=
        pow_le_pow_of_le_one zero_le (by simp) hj
      rw [← sub_sub_sub_cancel_left _ _ T, FunLike.coe_sub, two_mul]
      exact localMass_sub_le.trans (add_le_add ((hSV hN (by lia)).trans (hpow (by lia)))
        ((hSV hN (by lia)).trans (hpow (by lia))))
    rw [← Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ ↦ ne_top_of_le_ne_top
      ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 (hR i).hasLocallyFiniteMass _ hWc hWΩ)
      (localMass_mono subset_closure), ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)⟩
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    simp [ENNReal.mul_eq_top]
  have hsum (φ : 𝓓^{n}(Ω, Form)) : HasSum (fun i ↦ (S (i + 1) - S i) φ) ((T - S 0) φ) := by
    obtain ⟨W, hφW, hWΩ, hWc⟩ :=
      Opens.exists_between_and_isCompact_closure φ.hasCompactSupport φ.tsupport_subset
    obtain ⟨N, hN⟩ := hVW W hWc hWΩ
    exact hasSum_succ_sub_apply (fun i hi ↦ hSV hN hi) (hfin W hWc hWΩ) hφW
  have hT := (IsIntegerRectifiable.of_hasSum_of_tsum_localMass_ne_top hR hsum hfin).add (hS 0)
  rwa [sub_add_cancel] at hT

end Distribution
