/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Homogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.MeasureTheory.Function.MemLpLoc.NormRpow

/-!
# The radial map to the sphere

Let `E` be a Euclidean space of dimension `n + 1 ≥ 2`. The *radial map* `E → Sⁿ` sends `x ≠ 0` to
`x / ‖x‖` and `0` to an arbitrary point `v₀` of the unit sphere (`TauCeti.Examples.radialMap`). For
`p < n + 1` it is in the local homogeneous energy class, for the norms induced by `E`
(`TauCeti.Examples.memHomogeneousW1pLocM_radialMap`), and it does not agree almost everywhere with
any continuous map (`TauCeti.Examples.not_exists_continuous_ae_eq_radialMap`). So the intrinsic
energy classes contain maps that are not in the class `W^{1,p}_loc(M, N)` of continuous Sobolev
maps, even up to null sets.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Metric Module
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The radial map `x ↦ x / ‖x‖` to the unit sphere, with the value `v₀` at the origin. -/
noncomputable def radialMap (v₀ : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  if h : x = 0 then v₀ else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

/-- Away from the origin, the radial map is `x ↦ x / ‖x‖`. -/
theorem coe_radialMap_of_ne_zero (v₀ : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (radialMap v₀ x : E) = ‖x‖⁻¹ • x := by simp [radialMap, hx]

/-- The value of the radial map at the origin is `v₀`. -/
@[simp]
theorem radialMap_zero (v₀ : sphere (0 : E) 1) : radialMap v₀ 0 = v₀ := by simp [radialMap]

variable [MeasurableSpace E] [BorelSpace E]

open Classical in
private theorem measurable_radialMap [FiniteDimensional ℝ E] (v₀ : sphere (0 : E) 1) :
    Measurable (radialMap v₀) := by
  refine (MeasurableEmbedding.subtypeVal (s := sphere (0 : E) 1)
    isClosed_sphere.measurableSet).measurable_comp_iff.1 ?_
  have : (Subtype.val ∘ radialMap v₀) = fun x : E ↦ if x = 0 then (v₀ : E) else ‖x‖⁻¹ • x := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [coe_radialMap_of_ne_zero v₀ hx, hx]
  exact this ▸ Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_norm.inv.smul measurable_id)

/-- The classical derivative of `x ↦ x / ‖x‖` away from the origin. -/
private noncomputable def radialDeriv (x : E) : E →L[ℝ] E :=
  ‖x‖ ^ (-1 : ℝ) • ContinuousLinearMap.id ℝ E +
    ((-1 * ‖x‖ ^ (-1 - 2 : ℝ)) • innerSL ℝ x).smulRight x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_radialDeriv_le (x : E) : ‖radialDeriv x‖ ≤ 2 * ‖x‖ ^ (-1 : ℝ) := by
  have h1 : ‖x‖ ^ (-1 - 2 : ℝ) * ‖x‖ * ‖x‖ ≤ ‖x‖ ^ (-1 : ℝ) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [Real.rpow_sub hx', Real.rpow_two]
      exact le_of_eq (by field_simp)
  have h2 : ‖x‖ ^ (-1 : ℝ) * ‖ContinuousLinearMap.id ℝ E‖ ≤ ‖x‖ ^ (-1 : ℝ) :=
    mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
    norm_mul, norm_neg, norm_one, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  linarith

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A `C¹` function on the unit sphere extends to a compactly supported `C¹` function on `E`. -/
private theorem exists_contDiff_hasCompactSupport_eq {φ : sphere (0 : E) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 φ) :
    ∃ G : E → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ y : sphere (0 : E) 1, G y = φ y := by
  have hi : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, E) ((1 : ℕ∞) : ℕ∞ω)
      ((↑) : sphere (0 : E) 1 → E) :=
    ⟨contMDiff_coe_sphere.isImmersion_of_injective_mfderiv le_rfl fun y _ _ h ↦
      injective_mvfderiv_subtypeVal_sphere y h,
      Topology.IsEmbedding.subtypeVal⟩
  obtain ⟨G, hG, hGc, -⟩ := (SmoothEmbedding.ofIsSmoothEmbedding _ hi)
    |>.exists_contMDiffMap_extension_hasCompactSupport ⟨φ, hφ⟩ isCompact_univ isOpen_univ
      (subset_univ _)
  exact ⟨G, G.contMDiff.contDiff, hGc, fun y ↦ by simpa using hG (mem_univ y)⟩

omit [Fact (finrank ℝ E = n + 1)] in
/-- The map `x ↦ x / ‖x‖` into `E` is weakly differentiable in dimension at least two. -/
private theorem hasWeakFDerivOn_coe_radialMap (hE : 1 < finrank ℝ E) (v₀ : sphere (0 : E) 1) :
    HasWeakFDerivOn volume (⊤ : Opens E) (fun x ↦ (radialMap v₀ x : E)) radialDeriv := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hE' : (1 : ℝ) < finrank ℝ E := by exact_mod_cast hE
  refine (hasWeakFDerivOn_norm_rpow_smul_self (μ := volume) (p := -1)
    (neg_lt_neg (lt_max_of_lt_right hE')) ⊤).congr_ae ?_
  have hne : ∀ᵐ x : E, x ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hne] with x hx
  rw [coe_radialMap_of_ne_zero v₀ hx, Real.rpow_neg_one]

/-- The radial map is colocally weakly differentiable in dimension at least two. -/
theorem isColocallyWeaklyDifferentiable_radialMap (hn : n ≠ 0) (v₀ : sphere (0 : E) 1) :
    IsColocallyWeaklyDifferentiable 𝓘(ℝ, E) (𝓡 n) (radialMap v₀) := by
  refine isColocallyWeaklyDifferentiable_iff.2
    ⟨isChartAEMeasurableMap_modelWithCornersSelf_iff.2 (measurable_radialMap v₀).aemeasurable,
      fun φ hφ _ ↦ ?_⟩
  obtain ⟨G, hG, hGc, hGφ⟩ := exists_contDiff_hasCompactSupport_eq hφ
  obtain ⟨C, hC⟩ := hG.lipschitzWith_of_hasCompactSupport hGc one_ne_zero
  have hE : 1 < finrank ℝ E := by
    rw [Fact.out (p := finrank ℝ E = n + 1)]
    omega
  have h := (hasWeakFDerivOn_coe_radialMap hE v₀).contDiff_comp_of_lipschitzWith hG hC
  simp only [hGφ] at h
  exact memW1pLocM_modelWithCornersSelf_iff.2 h.memW1pLoc_one

omit [Fact (finrank ℝ E = n + 1)] in
/-- The derivative of `x ↦ x / ‖x‖` is locally `Lᵖ` for `p < dim E`. -/
private theorem memLpLoc_radialDeriv (hE : 1 < finrank ℝ E) {p : ℝ≥0∞} (hp : p < finrank ℝ E)
    (v₀ : sphere (0 : E) 1) : MemLpLoc p univ (radialDeriv : E → E →L[ℝ] E) := by
  have hq : max p 1 < finrank ℝ E := max_lt hp (by exact_mod_cast hE)
  have hq_top : max p 1 ≠ ⊤ := (hq.trans_le le_top).ne
  have hqr : (max p 1).toReal < finrank ℝ E := by
    simpa using (ENNReal.toReal_lt_toReal hq_top (by simp)).2 hq
  have hmax : MemLpLoc (max p 1) univ fun x : E ↦ ‖x‖ ^ (-1 : ℝ) :=
    memLpLoc_norm_rpow (one_pos.trans_le (le_max_right p 1)).ne' hq_top (by linarith) univ
  suffices h : MemLpLoc (max p 1) univ (radialDeriv : E → E →L[ℝ] E) from
    h.mono_exponent (le_max_left p 1)
  refine memLpLoc_iff.2 fun K hKt hK ↦ ?_
  have hmeas := (hasWeakFDerivOn_coe_radialMap hE v₀).locallyIntegrableOn_deriv.aestronglyMeasurable
  refine (memLpLoc_iff.1 hmax K hKt hK).of_le_mul (c := 2) (hmeas.mono_set hKt)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_radialDeriv_le x

/-- **The radial map has locally finite energy.** In dimension `n + 1 ≥ 2` and for `p < n + 1`, the
radial map `E → Sⁿ` is in the local homogeneous energy class, for the norm of `E` on the source and
the norm that `E` induces on the tangent spaces of the sphere. -/
theorem memHomogeneousW1pLocM_radialMap (hn : n ≠ 0) {p : ℝ≥0∞} (hp : p < n + 1)
    (v₀ : sphere (0 : E) 1) :
    MemHomogeneousW1pLocM 𝓘(ℝ, E) (𝓡 n) p (fun _ ↦ normSeminorm ℝ E)
      (fun y ↦ (normSeminorm ℝ E).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) y).toLinearMap) (radialMap v₀) := by
  have hfin : finrank ℝ E = n + 1 := Fact.out
  have hE : 1 < finrank ℝ E := by omega
  obtain ⟨Du, hDu⟩ :=
    (isColocallyWeaklyDifferentiable_radialMap hn v₀).exists_hasColocalWeakMFDeriv
  refine memHomogeneousW1pLocM_iff.2 ⟨Du, hDu, ?_⟩
  -- The differential of the inclusion of the sphere takes `Du` to the derivative of `x / ‖x‖`.
  have hae := (hDu.contMDiff_comp_of_isProperMap (contMDiff_coe_sphere (m := 1))
    isClosed_sphere.isClosedEmbedding_subtypeVal.isProperMap).ae_eq
      (hasWeakMFDerivFun_modelWithCornersSelf_iff.2
        (hasWeakFDerivOn_coe_radialMap hE v₀)).hasColocalWeakMFDeriv
  rw [Manifold.ae_modelWithCornersSelf volume] at hae
  have hnorm : ∀ᵐ x : E, ‖radialDeriv x‖ = mfderivNorm (I := 𝓘(ℝ, E)) (J := 𝓡 n)
      (fun _ ↦ normSeminorm ℝ E) (fun y ↦ (normSeminorm ℝ E).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) y).toLinearMap)
        (radialMap v₀) Du x := by
    filter_upwards [hae] with x hx
    refine Eq.trans ?_ (mfderivNorm_comp_of_forall_eq (K := 𝓘(ℝ, E))
      (ν'' := fun _ : E ↦ normSeminorm ℝ E) (g := ((↑) : sphere (0 : E) 1 → E)) (Df := Du)
      (L := fun x ↦ mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (radialMap v₀ x))
      fun _ ↦ rfl)
    refine Eq.trans ?_ (mfderivNorm_modelSpace _ _ x).symm
    exact congrArg norm (ContinuousLinearMap.ext fun w ↦ ((congrArg (fun L ↦ L w) hx).trans
      (NormedSpace.fromTangentSpace_symm_apply _ _)).symm)
  have hd : MemLpLoc p univ (radialDeriv : E → E →L[ℝ] E) :=
    memLpLoc_radialDeriv hE (by rw [hfin]; exact_mod_cast hp) v₀
  exact memLpLocM_modelWithCornersSelf_iff.2 ((hd.of_le
    (hasWeakFDerivOn_coe_radialMap hE v₀).locallyIntegrableOn_deriv.aestronglyMeasurable.norm
    (.of_forall fun x ↦ (norm_norm _).le)).congr_ae (ae_restrict_of_ae hnorm))

/-- **The radial map has no continuous representative.** -/
theorem not_exists_continuous_ae_eq_radialMap (v₀ : sphere (0 : E) 1) :
    ¬ ∃ g : E → sphere (0 : E) 1, Continuous g ∧ g =ᵐ[volume] radialMap v₀ := by
  rintro ⟨g, hg, hgr⟩
  have : Nontrivial E := ⟨v₀, 0, ne_zero_of_mem_unit_sphere v₀⟩
  have hcont : ContinuousOn (fun x : E ↦ ‖x‖⁻¹ • x) {0}ᶜ := by
    exact ContinuousOn.smul (continuousOn_id.norm.inv₀ fun x hx ↦ norm_ne_zero_iff.2 hx)
      continuousOn_id
  have heq : EqOn (fun x ↦ (g x : E)) (fun x ↦ ‖x‖⁻¹ • x) {0}ᶜ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_compl_singleton
      (continuous_subtypeVal.comp hg).continuousOn hcont
    filter_upwards [ae_restrict_of_ae hgr, ae_restrict_mem isOpen_compl_singleton.measurableSet]
      with x hx hx0
    rw [hx, coe_radialMap_of_ne_zero v₀ hx0]
  -- The limits at the origin along the rays through `v₀` and `-v₀` are `v₀` and `-v₀`.
  have hray (w : E) (hw : ‖w‖ = 1) : (g 0 : E) = w := by
    have hlim : Tendsto (fun t : ℝ ↦ (g (t • w) : E)) (𝓝[>] 0) (𝓝 (g 0)) := by
      have : Continuous fun t : ℝ ↦ (g (t • w) : E) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
    refine ((heq (smul_ne_zero ht0.ne' hw0 : t • w ∈ ({0}ᶜ : Set E))).trans ?_).symm
    simp only [norm_smul, hw, mul_one, Real.norm_of_nonneg ht0.le, smul_smul]
    rw [inv_mul_cancel₀ ht0.ne', one_smul]
  have h := (hray v₀ (norm_eq_of_mem_sphere v₀)).symm.trans
    (hray (-v₀) (by rw [norm_neg, norm_eq_of_mem_sphere v₀]))
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
  exact ne_zero_of_mem_unit_sphere v₀ (h.resolve_left two_ne_zero)

end TauCeti.Examples
