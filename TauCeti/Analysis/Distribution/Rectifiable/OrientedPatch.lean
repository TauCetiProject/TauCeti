/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Analysis.Normed.Module.RelativeApproximation
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt
import TauCeti.MeasureTheory.Measure.ChangeOfVariables

/-!
# Signed multiplicities in bi-Lipschitz current charts

An orthonormal tangent frame and the orientation of a bi-Lipschitz chart differ by a measurable
sign. The signed parameter multiplicity gives the action of the original current restricted to the
chart on every test form, including charts with a merely measurable parameter domain.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.19, 4.1.28.
-/

public noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem ae_on_bilipschitz_patch {B : Set D} {f : D → V} {L : ℝ≥0}
    (hB : MeasurableSet B) (hi : AntilipschitzWith L (B.domRestrict f)) {P : V → Prop}
    (hP : ∀ᵐ y ∂μHE[k], y ∈ f '' B → P y) : ∀ᵐ u ∂volume.restrict B, P (f u) := by
  apply (ae_restrict_iff' hB).2
  rw [ae_iff]
  let S := {u ∈ B | ¬P (f u)}
  have hS : μHE[k] (f '' S) = 0 := measure_mono_null (by
    rintro _ ⟨u, hu, rfl⟩ h
    exact hu.2 (h (mem_image_of_mem f hu.1))) (ae_iff.mp hP)
  have h := volume_le_mul_euclideanHausdorffMeasure_image_of_antilipschitzWith hi
    (show S ⊆ B from sep_subset _ _)
  have hvol : volume S = 0 := by
    simpa only [finrank_euclideanSpace_fin, hS, mul_zero, nonpos_iff_eq_zero] using h
  exact measure_mono_null (fun u hu ↦ by simpa [S, Classical.not_imp] using hu) hvol

private theorem integral_image_patch (B : Set D) {f : D → V} {K : ℝ≥0}
    (hB : MeasurableSet B) (hf : LipschitzWith K f) (hinj : InjOn f B) (w : V → ℝ) :
    ∫ y in f '' B, w y ∂μHE[k] =
      ∫ u in B, (fderiv ℝ f u).normDet * w (f u) := by
  have he := hf.continuous.continuousOn.measurableEmbedding hB hinj
  have hmap := Measure.map_withDensity_eq_restrict_image volume (μHE[finrank ℝ D]) hB he.measurable
    (fun s hs hsub ↦ (hf.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      hs (hinj.mono hsub)).symm)
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _),
    smul_eq_mul] using setIntegral_image_eq_of_map_withDensity hB he
      (measurable_normDet_fderiv f).ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) hmap w

private theorem ae_range_eq_of_densityZeroOutsideCones
    {B : Set D} {f : D → V} (hB : MeasurableSet B) {Q : V → Submodule ℝ V} {P : V → Prop}
    (htan : ∀ᵐ y ∂μHE[k], y ∈ f '' B → P y → DensityZeroOutsideCones k (f '' B) y (Q y)) :
    ∀ᵐ u ∂volume.restrict B, (fderiv ℝ f u).normDet ≠ 0 → P (f u) →
      finrank ℝ (Q (f u)) ≤ k → Q (f u) = (fderiv ℝ f u).range := by
  let G := {u | DifferentiableAt ℝ f u ∧ (fderiv ℝ f u).normDet ≠ 0}
  have hG : MeasurableSet G := measurableSet_setOf_differentiableAt_normDet_ne_zero f
  obtain ⟨C, A, hC, -, hcov, hinj, happ⟩ :=
    exists_partition_linear_approximation_of_hasFDerivWithinAt (hB.inter hG)
      (fun u hu ↦ hu.2.1.hasFDerivAt.hasFDerivWithinAt)
      (fun u hu ↦ ((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hu.2.2)
      (δ := 2⁻¹) (by norm_num)
  have hc (i : ℕ) : ∀ᵐ u ∂volume, u ∈ C i → P (f u) → finrank ℝ (Q (f u)) ≤ k →
      Q (f u) = (fderiv ℝ f u).range := by
    obtain ⟨L, hi⟩ := exists_antilipschitzWith_domRestrict_of_approx (hinj i)
      (by norm_num) (happ i)
    have hsub : C i ⊆ B ∩ G := hcov ▸ subset_iUnion C i
    have hc' := ae_on_bilipschitz_patch (hC i) hi (htan.mono fun y hy h ↦
      hy (image_mono (hsub.trans inter_subset_left) h))
    apply (ae_restrict_iff' (hC i)).1
    filter_upwards [ae_restrict_mem (hC i), hc', Besicovitch.ae_tendsto_measure_inter_div volume
      (C i)] with u hu hy hd hp hdim
    have huG := (hsub hu).2
    exact huG.1.hasFDerivAt.hasFDerivWithinAt.eq_range_of_densityZeroOutsideCones
      (((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp huG.2) hi
      (image_mono (hsub.trans inter_subset_left))
      (by simpa only [Measure.addHaar_closedBall_center] using hd)
      (by simpa only [finrank_euclideanSpace_fin] using hdim)
      (by simpa only [finrank_euclideanSpace_fin] using hy hp)
  filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae (ae_all_iff.2 hc)] with u hu h hJ
  have hd : DifferentiableAt ℝ f u := by
    by_contra hn
    cases k with
    | zero => exact hn (hasFDerivAt_of_subsingleton f u (𝕜 := ℝ)).differentiableAt
    | succ k => simp [fderiv_zero_of_not_differentiableAt hn, LinearMap.normDet_zero] at hJ
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm.subset ⟨hu, hd, hJ⟩)
  exact h i hi

/-- On a measurable parameter domain, evaluation on an orthonormal tangent frame agrees, up to a
measurable integer sign in the multiplicity, with evaluation on the derivative of the
parametrization. The identity holds simultaneously for all alternating forms at almost every
parameter. -/
theorem exists_integer_multiplicity_pullback_of_tangent_frame
    {θ : V → ℤ} {τ : V → Fin k → V} {B : Set D} {f : D → V}
    (hθ : Measurable (θ ∘ f)) (hτ : Measurable (τ ∘ f)) (hB : MeasurableSet B)
    (hτo : ∀ᵐ u ∂volume.restrict B, θ (f u) ≠ 0 → Orthonormal ℝ (τ (f u)))
    (htan : ∀ᵐ y ∂μHE[k], y ∈ f '' B → θ y ≠ 0 →
      DensityZeroOutsideCones k (f '' B) y (Submodule.span ℝ (range (τ y)))) :
    ∃ m : D → ℤ, Measurable m ∧ (∀ u, |m u| = |θ (f u)|) ∧
      ∀ᵐ u ∂volume.restrict B, ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
        (fderiv ℝ f u).normDet * ((θ (f u) : ℝ) * ω (τ (f u))) =
          (m u : ℝ) * ω (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let e (u : D) := gramSchmidtNormed ℝ ((fderiv ℝ f u) ∘ b)
  have hem (i : Fin k) : Measurable fun u ↦ e u i :=
    Measurable.gramSchmidtNormed (fun j ↦ measurable_fderiv_apply_const ℝ f (b j)) i
  have he : Measurable e := Measurable.of_eval hem
  let m (u : D) := frameSign (e u) (τ (f u)) * θ (f u)
  refine ⟨m, (he.frameSign hτ).mul hθ, fun u ↦ by simp [m, abs_mul, abs_frameSign], ?_⟩
  filter_upwards [ae_range_eq_of_densityZeroOutsideCones hB htan, hτo] with u hu hτu ω
  have hω : ω ((fderiv ℝ f u) ∘ b) = (fderiv ℝ f u).normDet * ω (e u) :=
    ω.apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed (fderiv ℝ f u).toLinearMap b
  change _ = (m u : ℝ) * ω ((fderiv ℝ f u) ∘ b)
  rw [hω]
  by_cases hz : θ (f u) = 0
  · have hm : m u = 0 := by simp [m, hz]
    simp [hm, hz]
  by_cases hJ : (fderiv ℝ f u).normDet = 0
  · simp [hJ]
  have hinj := ((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hJ
  have ho := hτu hz
  have hrange := hu hJ hz (by simpa using (finrank_span_eq_card ho.linearIndependent).le)
  have heo : Orthonormal ℝ (e u) := gramSchmidtNormed_orthonormal
    (b.toBasis.linearIndependent.map_injOn (fderiv ℝ f u).toLinearMap hinj.injOn)
  have hspan : ∀ j, τ (f u) j ∈ Submodule.span ℝ (range (e u)) := by
    intro j
    rw [show Submodule.span ℝ (range (e u)) = (fderiv ℝ f u).range by
      dsimp only [e]
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using
        (b.toBasis.range_eq_span_comp (fderiv ℝ f u).toLinearMap).symm, ← hrange]
    exact Submodule.subset_span (mem_range_self j)
  have hpair : ω (τ (f u)) = (frameSign (e u) (τ (f u)) : ℝ) * ω (e u) := by
    simpa [zsmul_eq_mul] using ω.toAlternatingMap.map_eq_frameSign_smul_of_mem_span heo ho hspan
  rw [hpair]
  simp [m, mul_comm, mul_assoc, mul_left_comm]

/-- The restriction of a frame current to an injective Lipschitz patch acts by integration over the
parameter domain against its signed integer multiplicity. -/
theorem exists_integer_multiplicity_massRestrict_frameCurrent_patch
    {Ω : Opens V} {n : ℕ∞} {θ : V → ℤ} {τ : V → Fin k → V}
    (hτ : Measurable τ)
    (hθi : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[k])
    (hτo : ∀ y, θ y ≠ 0 → Orthonormal ℝ (τ y))
    {B : Set D} {f : D → V} {K : ℝ≥0} (hB : MeasurableSet B) (hf : LipschitzWith K f)
    (hi : InjOn f B) (hθ : Measurable (θ ∘ f))
    (htan : ∀ᵐ y ∂μHE[k], y ∈ f '' B → θ y ≠ 0 →
      DensityZeroOutsideCones k (f '' B) y (Submodule.span ℝ (range (τ y)))) :
    ∃ m : D → ℤ, Measurable m ∧ (∀ u, |m u| = |θ (f u)|) ∧
      ∀ ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        massRestrict (frameCurrent (fun y ↦ (θ y : ℝ)) τ)
          ((hB.image_of_continuousOn_injOn hf.continuous.continuousOn
            hi).preimage measurable_subtypeVal) ω =
          ∫ u in B, (m u : ℝ) * ω (f u) (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  obtain ⟨m, hm, habs, hmω⟩ := exists_integer_multiplicity_pullback_of_tangent_frame
    hθ (hτ.comp hf.continuous.measurable) hB
    (.of_forall fun u ↦ hτo (f u)) htan
  have hA := hB.image_of_continuousOn_injOn hf.continuous.continuousOn hi
  have ho : ∀ y, (θ y : ℝ) ≠ 0 → Orthonormal ℝ (τ y) := fun y hy ↦ hτo y (by exact_mod_cast hy)
  refine ⟨m, hm, habs, fun ω ↦ ?_⟩
  rw [massRestrict_frameCurrent hθi hτ ho hA,
    frameCurrent_apply ((hθi.mono_set inter_subset_left).indicator_of_closure hA.nullMeasurableSet)
      hτ (fun y hy ↦ ho y (by simpa [mem_of_indicator_ne_zero hy] using hy)) ω]
  calc
    _ = ∫ y in f '' B, (θ y : ℝ) * ω y (τ y) ∂μHE[k] := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact .of_forall fun y ↦ by by_cases hy : y ∈ f '' B <;> simp [hy]
    _ = _ := (integral_image_patch B hB hf hi (fun y ↦ (θ y : ℝ) * ω y (τ y))).trans
      (integral_congr_ae (hmω.mono fun u hu ↦ hu (ω (f u))))

/-- The multiplicity of a frame current vanishes almost everywhere on the part of its open
domain outside the distributional support. -/
theorem ae_eq_zero_off_dsupport_frameCurrent
    {Ω : Opens V} {n : ℕ∞} {θ : V → ℝ} {τ : V → Fin k → V}
    (hθi : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ y, θ y ≠ 0 → Orthonormal ℝ (τ y)) :
    ∀ᵐ y ∂μHE[k], y ∈ Ω →
      y ∉ dsupport (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) → θ y = 0 := by
  let T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ := frameCurrent θ τ
  have hz := (localMass_eq_zero_iff_isVanishingOn T (dsupport T)ᶜ).2
    (isVanishingOn_compl_dsupport T)
  rw [localMass_frameCurrent hθi hτ hτo isClosed_dsupport.isOpen_compl] at hz
  have hm := (hθi.mono_set (show (dsupport T)ᶜ ∩ (Ω : Set V) ⊆ Ω from inter_subset_right)
    ).aestronglyMeasurable.aemeasurable.eNorm
  have hzero := (lintegral_eq_zero_iff' hm).1 hz
  change ∀ᵐ y ∂μHE[k].restrict ((dsupport T)ᶜ ∩ (Ω : Set V)), ‖θ y‖ₑ = 0 at hzero
  rw [ae_restrict_iff'
    (isClosed_dsupport.measurableSet.compl.inter Ω.isOpen.measurableSet)] at hzero
  exact hzero.mono fun y hy hyΩ hys ↦ eNorm_eq_zero.mp (hy ⟨hys, hyΩ⟩)

private theorem lintegral_eq_tsum_bilipschitz_patch_jacobian
    {Ω : Opens V} {θ : V → ℤ}
    {B : ℕ → Set D} {f : ℕ → D → V} {m : ℕ → D → ℤ} {K : ℕ → ℝ≥0}
    (hB : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, LipschitzWith (K i) (f i)) (hi : ∀ i, InjOn (f i) (B i))
    (hdis : Pairwise (Disjoint on fun i ↦ f i '' B i))
    (hcover : (⋃ i, f i '' B i) =ᵐ[μHE[k]] {y | θ y ≠ 0} ∩ (Ω : Set V))
    (habs : ∀ i u, |m i u| = |θ (f i u)|) :
    ∫⁻ y in Ω, ‖(θ y : ℝ)‖ₑ ∂μHE[k] =
      ∑' i, ∫⁻ u in B i, ENNReal.ofReal (fderiv ℝ (f i) u).normDet * ‖(m i u : ℝ)‖ₑ := by
  have hA (i : ℕ) := (hB i).image_of_continuousOn_injOn (hf i).continuous.continuousOn (hi i)
  calc
    _ = ∫⁻ y in ⋃ i, f i '' B i, ‖(θ y : ℝ)‖ₑ ∂μHE[k] := by
      rw [← lintegral_indicator Ω.isOpen.measurableSet, ← lintegral_indicator (.iUnion hA)]
      apply lintegral_congr_ae
      filter_upwards [hcover] with y hy
      by_cases hyΩ : y ∈ Ω <;> by_cases hz : θ y = 0 <;> simp [hy, hyΩ, hz]
    _ = ∑' i, ∫⁻ y in f i '' B i, ‖(θ y : ℝ)‖ₑ ∂μHE[k] := lintegral_iUnion hA hdis _
    _ = _ := by
      apply tsum_congr
      intro i
      have harea := (hf i).lintegral_image_eq_lintegral_normDet_fderiv_mul
        (hB i) (hi i) (fun y ↦ ‖(θ y : ℝ)‖ₑ)
      simp only [finrank_euclideanSpace_fin] at harea
      rw [harea]
      apply lintegral_congr
      intro u
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← Int.cast_abs, ← Int.cast_abs,
        habs i u]

/-- Every integer-rectifiable current is the sum on tests of its signed pullback integrals over
pairwise disjoint bi-Lipschitz charts in its support. The same signed multiplicities work for every
test form, and their absolute values recover the mass through the chart Jacobians. -/
theorem IsIntegerRectifiable.exists_hasSum_bilipschitz_patch_integrals
    {Ω : Opens V} {n : ℕ∞} {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) :
    ∃ (B : ℕ → Set D) (f : ℕ → D → V) (m : ℕ → D → ℤ),
      (∀ i, MeasurableSet (B i)) ∧ (∀ i, Measurable (m i)) ∧
      (∀ i, ∃ K L, LipschitzWith K (f i) ∧ AntilipschitzWith L ((B i).domRestrict (f i))) ∧
      Pairwise (Disjoint on fun i ↦ f i '' B i) ∧
      (∀ i, MapsTo (f i) (B i) ((Ω : Set V) ∩ dsupport T)) ∧
      (mass T = ∑' i, ∫⁻ u in B i,
        ENNReal.ofReal (fderiv ℝ (f i) u).normDet * ‖(m i u : ℝ)‖ₑ) ∧
      ∀ ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ), HasSum (fun i ↦
        ∫ u in B i, (m i u : ℝ) * ω (f i u) (fderiv ℝ (f i) u ∘
          EuclideanSpace.basisFun (Fin k) ℝ)) (T ω) := by
  obtain ⟨θ, τ, hθ, hτ, hS, hθi, hτo, ht, rfl⟩ := isIntegerRectifiable_iff.mp hT
  let S := {y | θ y ≠ 0} ∩ (Ω : Set V)
  have hSm : MeasurableSet S := (hθ (measurableSet_singleton 0).compl).inter Ω.isOpen.measurableSet
  let T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ := frameCurrent (fun y ↦ (θ y : ℝ)) τ
  have ho : ∀ y, (θ y : ℝ) ≠ 0 → Orthonormal ℝ (τ y) := fun y hy ↦ hτo y (by exact_mod_cast hy)
  have hz := ae_eq_zero_off_dsupport_frameCurrent (n := n) hθi hτ ho
  have hSsupport : S ∩ dsupport T =ᵐ[μHE[k]] S := by
    filter_upwards [hz] with y hy
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    by_contra hn
    have hz' : (θ y : ℝ) = 0 := hy h.2 hn
    exact h.1 (by exact_mod_cast hz')
  obtain ⟨B, f, K, L, hB, hA, hf, hdis, hsub, hcov⟩ :=
    (hS.mono (show S ∩ dsupport T ⊆ _ from inter_subset_left.trans inter_subset_left)
      ).exists_disjoint_measurable_bilipschitz_cover (hSm.inter isClosed_dsupport.measurableSet
      ).nullMeasurableSet
  have hcover := hcov.trans hSsupport
  have ht' (i : ℕ) : ∀ᵐ y ∂μHE[k], y ∈ f i '' B i → θ y ≠ 0 →
      DensityZeroOutsideCones k (f i '' B i) y (Submodule.span ℝ (range (τ y))) :=
    ht.mono fun y hy hyA hyθ ↦ (hy (hsub i hyA).1.2 hyθ).mono
      ((hsub i).trans (inter_subset_left.trans inter_subset_left))
  choose m hm habs hmω using fun i ↦ exists_integer_multiplicity_pullback_of_tangent_frame
    (hθ.comp (hf i).1.continuous.measurable) (hτ.comp (hf i).1.continuous.measurable)
    (hB i) (.of_forall fun u ↦ hτo (f i u)) (ht' i)
  refine ⟨B, f, m, hB, hm, fun i ↦ ⟨K i, L i, hf i⟩, hdis,
    fun i u hu ↦ ⟨(hsub i (mem_image_of_mem _ hu)).1.2, (hsub i (mem_image_of_mem _ hu)).2⟩,
    ?_, ?_⟩
  · rw [mass_frameCurrent hθi hτ ho]
    exact lintegral_eq_tsum_bilipschitz_patch_jacobian hB (fun i ↦ (hf i).1)
      (fun i ↦ injOn_iff_injective.mpr (hf i).2.injective) hdis hcover habs
  intro ω
  let v (y : V) := (θ y : ℝ) * ω y (τ y)
  have hv := integrable_frameCurrent_integrand hθi hτ ho ω
  have hs := hasSum_integral_iUnion hA hdis hv.integrableOn
  have hwhole : ∫ y in ⋃ i, f i '' B i, v y ∂μHE[k] =
      frameCurrent (fun y ↦ (θ y : ℝ)) τ ω := by
    rw [setIntegral_congr_set hcover, frameCurrent_apply hθi hτ ho ω]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases h : θ y = 0
    · simp [v, h]
    · have hΩ : y ∉ Ω := fun hyΩ ↦ hy ⟨h, hyΩ⟩
      simp [v, ω.zero_on_compl hΩ]
  rw [← hwhole]
  refine hs.congr_fun fun i ↦ ?_
  symm
  exact (integral_image_patch (B i) (hB i) (hf i).1
    (injOn_iff_injective.mpr (hf i).2.injective) v).trans
      (integral_congr_ae ((hmω i).mono fun u hu ↦ hu (ω (f i u))))

end Distribution
