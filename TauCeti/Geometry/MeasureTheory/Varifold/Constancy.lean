/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Embedding
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Regular
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Distribution.Constancy.Measure
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.LocallyClosed
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Measurable
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormDet
import TauCeti.Geometry.MeasureTheory.Rectifiable.EmbeddedSubmanifold
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Immersion
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Restrict
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Tangency
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Glue

/-!
# The constancy theorem for stationary varifolds in a Euclidean space

Let `W` be an open subset of a Euclidean space `E`, let `V` be a stationary `k`-varifold on `W` and
let `S ⊆ W` be a connected set that is, near each of its points, a `C²` embedded `k`-submanifold.
If `spt ‖V‖ ∩ W ⊆ S`, then either `V = 0`, or `S` is closed in `W`, `μHE[k]⌞S` is finite on the
compact subsets of `W`, and `V = c v(S, 1)` for a constant `c > 0`
(`Euclidean.IsStationary.eq_zero_or_eq_rectifiableVarifold`). In particular `S` can be the image of
a `C²` embedding of a connected `k`-manifold
(`Euclidean.IsStationary.eq_zero_or_eq_rectifiableVarifold_range`).

The formula `V = v(S, c)` with a constant `c ∈ [0, ∞)` needs only that `‖V‖` is carried by `S`, that
is, `‖V‖(E \ S) = 0` (`Euclidean.IsStationary.exists_eq_rectifiableVarifold`). Under this weaker
hypothesis `S` need not be closed in `W`: for `k ≥ 2` a `k`-plane with a point removed carries the
varifold of the plane.

The theorem applies locally on the regular set `reg^2 V` of any stationary `V`. If `U ⊆ W` is open
and `spt ‖V‖ ∩ U` is a connected `C²` embedded `k`-submanifold of `U`, then the restriction of `V`
to `U` is `v(spt ‖V‖ ∩ U, c)` for a constant `c > 0`, the density of `‖V‖` at each point of
`spt ‖V‖ ∩ U` (`Euclidean.IsStationary.exists_restrictOpens_eq_rectifiableVarifold`). So the
multiplicity of `V` is locally constant on `reg^2 V`
(`Euclidean.IsStationary.isLocallyConstant_upperDensity_regularSet`).

The proof of the constancy theorem has two steps.

* **The planes are tangent.** `V`-almost every plane is the tangent space of `S`
  (`Euclidean.HasLocallyBoundedFirstVariation.ae_coe_range_eq_tangentConeAt`). This step needs only
  that `V` has locally bounded first variation.
* **The multiplicity is constant.** In a local parametrization `ψ` of `S` with density
  `w = normDet (dψ)`, the field with coordinates `(φ / w) v` has tangential divergence `w⁻¹ ∂_v φ`.
  So the image in the coordinates of `w⁻¹ ‖V‖` integrates every `∂_v φ` to zero, and by
  `MeasureTheory.Measure.exists_restrict_eq_smul_of_integral_fderiv_eq_zero` it is a multiple
  of Lebesgue measure. By the area formula `‖V‖` is then a multiple of `μHE[k]⌞S` near each point of
  `S`, and the multiple does not depend on the point as `S` is connected. The absolute
  continuity of `‖V‖` with respect to `μHE[k]⌞S` is a consequence, and no density of `‖V‖` is used.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §41.
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}
  {O S : Set E}

/-! ### Local constancy of the multiplicity -/

section Parametrization

variable {ψ : EuclideanSpace ℝ (Fin k) → E} {ρ : E → EuclideanSpace ℝ (Fin k)}
  {T : Set (EuclideanSpace ℝ (Fin k))}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The test field of the constancy theorem: for a smooth `φ` with compact support in the parameter
domain, there is a `C¹` field with compact support in `O ∩ W` which over `S ∩ O` is the tangent
field with coordinates `(φ / w) v`, `w = normDet (dψ)`. -/
private theorem exists_testFunction_eq (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφT : tsupport φ ⊆ T) (v : EuclideanSpace ℝ (Fin k)) :
    ∃ X : 𝓓^{1}(W, E), tsupport X ⊆ O ∧ ∀ t ∈ T,
      X (ψ t) = fderiv ℝ ψ t ((φ t / (fderiv ℝ ψ t).toLinearMap.normDet) • v) := by
  -- Extend by the retraction and cut off with `χ = 1` on the compact set `ψ (spt φ)`.
  obtain ⟨χ, hχ, -, hχ1, hχc, hχO⟩ :=
    (hφc.isCompact.image_of_continuousOn (h.contDiffOn.continuousOn.mono hφT)
      ).exists_contDiff_cutoff_eventuallyEq_one h.isOpen_target
      (image_subset_iff.2 fun t ht ↦ (h.apply_mem (hφT ht)).2)
  have hψ' : ContDiffOn ℝ 1 (fderiv ℝ ψ) T :=
    h.contDiffOn.fderiv_of_isOpen h.isOpen_source (by norm_num)
  have hw : ContDiffOn ℝ 1 (fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet) T := fun t ht ↦
    ((ContinuousLinearMap.contDiffAt_normDet (h.injective_fderiv two_ne_zero ht)
      ).comp_contDiffWithinAt t (hψ' t ht))
  have hY : ContDiffOn ℝ 1
      (fun t ↦ fderiv ℝ ψ t ((φ t / (fderiv ℝ ψ t).toLinearMap.normDet) • v)) T :=
    hψ'.clm_apply (((hφ.of_le (by simp)).contDiffOn.div hw fun t ht ↦
      (h.normDet_pos two_ne_zero ht).ne').smul contDiffOn_const)
  refine ⟨⟨fun y ↦ χ y • fderiv ℝ ψ (ρ y)
      ((φ (ρ y) / (fderiv ℝ ψ (ρ y)).toLinearMap.normDet) • v),
    (hY.comp (h.contDiffOn_retraction.of_le (by norm_num)) h.mapsTo_retraction
      ).contDiff_smul_of_tsupport_subset h.isOpen_target (hχ.of_le (by simp)).contDiffOn hχO,
    hχc.smul_right, (tsupport_smul_subset_left _ _).trans (hχO.trans hOW)⟩,
    (tsupport_smul_subset_left _ _).trans hχO, fun t ht ↦ ?_⟩
  simp only [TestFunction.coe_mk, h.leftInvOn ht]
  by_cases htφ : t ∈ tsupport φ
  · rw [(hχ1 _ (mem_image_of_mem ψ htφ)).self_of_nhds, one_smul]
  · simp [image_eq_zero_of_notMem_tsupport htφ]

/-- In the coordinates of a local parametrization, `w⁻¹ ‖V‖` integrates every directional derivative
of a test function to zero. -/
private theorem IsStationary.integral_inv_normDet_mul_fderiv_eq_zero [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W)
    (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφT : tsupport φ ⊆ T)
    (v : EuclideanSpace ℝ (Fin k)) :
    ∫ y in O, (fderiv ℝ ψ (ρ y)).toLinearMap.normDet⁻¹ * fderiv ℝ φ (ρ y) v ∂weight V = 0 := by
  obtain ⟨X, hXO, hX⟩ := exists_testFunction_eq h hOW hφ hφc hφT v
  have hOm := h.isOpen_target.measurableSet
  set g : E → ℝ := fun y ↦ (fderiv ℝ ψ (ρ y)).toLinearMap.normDet⁻¹ * fderiv ℝ φ (ρ y) v
  have hg : ContinuousOn g O :=
    (((h.continuousOn_normDet two_ne_zero).inv₀ fun t ht ↦ (h.normDet_pos two_ne_zero ht).ne').mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).comp
      h.contDiffOn_retraction.continuousOn h.mapsTo_retraction
  have hdiv : ∀ᵐ q ∂V, O.indicator g q.1 = tangentialDivergence X q.1 q.2 := by
    filter_upwards [ae_of_ae_weight hS,
      hV.hasLocallyBoundedFirstVariation.ae_range_eq_range_fderiv h hS] with q hqS hq
    by_cases hqO : (q.1 : E) ∈ O
    · have ht := h.mapsTo_retraction hqO
      have hi := h.injective_fderiv two_ne_zero ht
      have hP : (q.2 : E →L[ℝ] E) = (fderiv ℝ ψ (ρ q.1)).range.starProjection := by
        obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range q.2.property
        rw [hP]
        simp only [hq hqO]
      have hd := normDet_mul_tangentialDivergence_eq_fderiv (h.contDiffAt ht) hi
        (X.contDiff.differentiable one_ne_zero _) (hφ.differentiable (by simp) _)
        (mem_of_superset (h.isOpen_source.mem_nhds ht) hX)
      rw [h.apply_retraction ⟨hqS hqO, hqO⟩, ← hP] at hd
      simp only [indicator_of_mem hqO, g]
      rw [← hd, inv_mul_cancel_left₀ (h.normDet_pos two_ne_zero ht).ne']
    · rw [indicator_of_notMem hqO,
        tangentialDivergence_eq_zero_of_notMem_tsupport fun hx ↦ hqO (hXO hx)]
  rw [← integral_indicator hOm, integral_weight ((aestronglyMeasurable_indicator_iff hOm).2
    (hg.aestronglyMeasurable hOm)), integral_congr_ae hdiv, ← firstVariation_apply,
    isStationary_iff.1 hV]

/-- The image of `w⁻¹ ‖V‖` in the coordinates of a local parametrization, `w = normDet (dψ)`, is
finite on the compact subsets of the parameter domain. -/
private theorem withDensity_inv_normDet_map_retraction_lt_top [IsFiniteMeasureOnCompacts V]
    (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K) (hKT : K ⊆ T) :
    (((weight V).restrict O).map ρ).withDensity
      (fun t ↦ (ENNReal.ofReal (fderiv ℝ ψ t).toLinearMap.normDet)⁻¹) K < ⊤ := by
  set m := (weight V).restrict O
  have hψρ : ∀ᵐ x ∂m, ψ (ρ x) = x := h.ae_apply_retraction hS
  have hρm : AEMeasurable ρ m := h.aemeasurable_retraction _
  have hψK : IsCompact (ψ '' K) :=
    hK.image_of_continuousOn (h.contDiffOn.continuousOn.mono hKT)
  have hnK : m.map ρ K < ⊤ := calc
    m.map ρ K = m (ρ ⁻¹' K) := Measure.map_apply_of_aemeasurable hρm hK.measurableSet
    _ ≤ m (ψ '' K) := measure_mono_ae <| hψρ.mono fun y hy hyK ↦ ⟨ρ y, hyK, hy⟩
    _ ≤ weight V (ψ '' K) := Measure.restrict_apply_le _ _
    _ < ⊤ := weight_lt_top_of_isCompact hψK <| image_subset_iff.2 fun t ht ↦
      hOW (h.apply_mem (hKT ht)).2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (((h.continuousOn_normDet two_ne_zero).inv₀ fun t ht ↦
      (h.normDet_pos two_ne_zero ht).ne').mono hKT)
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono measurable_const fun t ht ↦ ?_).trans_lt
    ((setLIntegral_const K (ENNReal.ofReal C)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnK))
  rw [← ENNReal.ofReal_inv_of_pos (h.normDet_pos two_ne_zero (hKT ht))]
  exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC t ht))

/-- If the image of `w⁻¹ ‖V‖` in the coordinates of a local parametrization is `c` times Lebesgue
measure, then `‖V‖` is `c μHE[k]⌞S` on the domain of the parametrization, by the area formula. -/
private theorem restrict_weight_eq_smul_of_withDensity (h : IsLocalParametrization ℝ 2 ψ ρ T O S)
    (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) {c : ℝ≥0}
    (hc : ((((weight V).restrict O).map ρ).withDensity
      fun t ↦ (ENNReal.ofReal (fderiv ℝ ψ t).toLinearMap.normDet)⁻¹).restrict T =
        c • volume.restrict T) :
    (weight V).restrict O = c • μHE[k].restrict (S ∩ O) := by
  have hTm := h.isOpen_source.measurableSet
  set m := (weight V).restrict O
  set w := fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet
  have hwm : Measurable fun t ↦ ENNReal.ofReal (w t) := (measurable_normDet_fderiv ψ).ennreal_ofReal
  have hψρ : ∀ᵐ x ∂m, ψ (ρ x) = x := h.ae_apply_retraction hS
  have hρm : AEMeasurable ρ m := h.aemeasurable_retraction _
  -- `n` is the weight in the coordinates `t`, and `ν = w⁻¹ n`.
  set n := m.map ρ
  have hnT : ∀ᵐ t ∂n, t ∈ T := h.ae_map_retraction_mem _
  set ν := n.withDensity fun t ↦ (ENNReal.ofReal (w t))⁻¹
  have hn : n = c • (volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t) := by
    have hinv : ν.withDensity (fun t ↦ ENNReal.ofReal (w t)) = n := by
      simpa only [Pi.inv_def, inv_inv] using withDensity_inv_same (μ := n) hwm.inv
        (ae_of_all _ fun t ↦ by simp)
        (hnT.mono fun t ht ↦ by simpa using h.normDet_pos two_ne_zero ht)
    calc n = n.restrict T := (restrict_eq_self_of_ae_mem hnT).symm
      _ = (c • volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t) := by
          conv_lhs => rw [← hinv]
          rw [restrict_withDensity hTm, hc]
      _ = _ := by
          rw [ENNReal.smul_def, withDensity_smul_measure, ← ENNReal.smul_def]
  have hψm : AEMeasurable ψ n := by
    rw [← restrict_eq_self_of_ae_mem hnT]
    exact h.contDiffOn.continuousOn.aemeasurable hTm
  have hψm' : AEMeasurable ψ ((volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t)) :=
    (h.contDiffOn.continuousOn.aemeasurable hTm).mono_ac (withDensity_absolutelyContinuous _ _)
  have harea := map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hTm
    (fun t ht ↦ h.injective_fderiv two_ne_zero ht) h.injOn
  rw [finrank_euclideanSpace_fin, h.image_eq] at harea
  calc m = m.map (ψ ∘ ρ) := by
        conv_lhs => rw [← Measure.map_id (μ := m)]
        exact Measure.map_congr (hψρ.mono fun _ hx ↦ hx.symm)
    _ = n.map ψ := (AEMeasurable.map_map_of_aemeasurable hψm hρm).symm
    _ = c • μHE[k].restrict (S ∩ O) := by
        rw [hn, Measure.map_smul _ hψm', harea]

/-- **Local constancy of the multiplicity.** If the weight of a stationary varifold is carried on an
open set `O ⊆ W` by a `C²` submanifold `S` with a parametrization of `S ∩ O` by a preconnected open
set, then on `O` it is a constant multiple of `μHE[k]⌞S`. -/
theorem IsStationary.exists_restrict_weight_eq_smul [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hT : IsPreconnected T)
    (hOW : O ⊆ W) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) :
    ∃ c : ℝ≥0, (weight V).restrict O = c • μHE[k].restrict (S ∩ O) := by
  have hOm := h.isOpen_target.measurableSet
  set m := (weight V).restrict O
  set w := fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet
  have hwm : Measurable fun t ↦ ENNReal.ofReal (w t) := (measurable_normDet_fderiv ψ).ennreal_ofReal
  have hρm : AEMeasurable ρ m := h.aemeasurable_retraction _
  -- `n` is the weight in the coordinates `t`, and `ν = w⁻¹ n`.
  set n := m.map ρ
  have hnT : ∀ᵐ t ∂n, t ∈ T := h.ae_map_retraction_mem _
  set ν := n.withDensity fun t ↦ (ENNReal.ofReal (w t))⁻¹
  have hzero (φ : EuclideanSpace ℝ (Fin k) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφT : tsupport φ ⊆ T) (v) : ∫ t, fderiv ℝ φ t v ∂ν = 0 := by
    have hφm : Measurable fun t ↦ fderiv ℝ φ t v :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    calc ∫ t, fderiv ℝ φ t v ∂ν
        = ∫ t, ((ENNReal.ofReal (w t))⁻¹).toReal • fderiv ℝ φ t v ∂n :=
          integral_withDensity_eq_integral_toReal_smul₀ hwm.inv.aemeasurable
            (hnT.mono fun t ht ↦ by simpa using h.normDet_pos two_ne_zero ht) _
      _ = ∫ y in O, ((ENNReal.ofReal (w (ρ y)))⁻¹).toReal • fderiv ℝ φ (ρ y) v ∂weight V :=
          integral_map hρm (hwm.inv.ennreal_toReal.smul hφm).aestronglyMeasurable
      _ = ∫ y in O, (w (ρ y))⁻¹ * fderiv ℝ φ (ρ y) v ∂weight V :=
          setIntegral_congr_fun hOm fun y hy ↦ by
            have hw : 0 < w (ρ y) := h.normDet_pos two_ne_zero (h.mapsTo_retraction hy)
            simp only [ENNReal.toReal_inv, smul_eq_mul, ENNReal.toReal_ofReal hw.le]
      _ = 0 := hV.integral_inv_normDet_mul_fderiv_eq_zero h hOW hS hφ hφc hφT v
  obtain ⟨c, hc⟩ := exists_restrict_eq_smul_of_integral_fderiv_eq_zero volume h.isOpen_source hT
    (fun K hK hKT ↦ withDensity_inv_normDet_map_retraction_lt_top h hOW hS hK hKT) hzero
  exact ⟨c, restrict_weight_eq_smul_of_withDensity h hS hc⟩

end Parametrization

/-! ### The constancy theorem -/

/-- **The weight of a stationary varifold carried by a connected `C²` submanifold.** Let `V` be a
stationary `k`-varifold on `W` whose weight is carried by a preconnected set `S ⊆ W` that is near
each of its points a `C²` embedded `k`-submanifold. Then `‖V‖ = c μHE[k]⌞S` for a constant
`c ∈ [0, ∞)`. -/
theorem IsStationary.exists_weight_eq_smul [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hSc : IsPreconnected S) (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x)
    (hSW : S ⊆ W) (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∃ c : ℝ≥0, weight V = c • μHE[k].restrict S := by
  have hSm := measurableSet_of_forall_isEmbeddedSubmanifoldAt hS
  have hloc (x : S) : ∃ O : Set E, IsOpen O ∧ (x : E) ∈ O ∧
      ∃ c : ℝ≥0, (weight V).restrict O = (c • μHE[k].restrict S).restrict O := by
    obtain ⟨ψ, ρ, O, ε, hxO, hOW, h⟩ :=
      (hS x x.property).exists_isLocalParametrization x.property
        (W.isOpen.mem_nhds (hSW x.property))
    obtain ⟨c, hc⟩ := hV.exists_restrict_weight_eq_smul h (convex_ball _ _).isPreconnected hOW
      (hVS.mono fun y hy _ ↦ hy)
    refine ⟨O, h.isOpen_target, hxO, c, ?_⟩
    rw [hc, Measure.restrict_smul, Measure.restrict_restrict h.isOpen_target.measurableSet,
      inter_comm]
  choose O hO hxO c hc using hloc
  -- The constants of two points agree when one point lies in the neighbourhood of the other.
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [((hO x).preimage continuous_subtypeVal).mem_nhds (hxO x)] with y hy
    obtain ⟨N, hN, hNfin⟩ := (hS y y.property
      ).exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top two_ne_zero
    set A := interior N ∩ (O x ∩ O y)
    have hAo : IsOpen A := isOpen_interior.inter ((hO x).inter (hO y))
    have hpos := (hS y y.property).euclideanHausdorffMeasure_inter_pos two_ne_zero y.property
      (hAo.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hN, hy, hxO y⟩)
    have hlt : μHE[k] (S ∩ A) < ⊤ :=
      (measure_mono (inter_subset_inter_right S (inter_subset_left.trans interior_subset))).trans_lt
        hNfin
    have hval (z : S) (hz : A ⊆ O z) : weight V A = c z * μHE[k] (S ∩ A) := by
      simpa only [Measure.restrict_apply hAo.measurableSet, inter_eq_left.2 hz,
        Measure.coe_nnreal_smul_apply, inter_comm A S] using congr($(hc z) A)
    have := (hval y (inter_subset_right.trans inter_subset_right)).symm.trans
      (hval x (inter_subset_right.trans inter_subset_left))
    exact_mod_cast (ENNReal.mul_left_inj hpos.ne' hlt.ne).1 this
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ x, c x = c₀ := by
    have := isPreconnected_iff_preconnectedSpace.1 hSc
    exact hlc.exists_eq_const |>.imp fun _ h ↦ congr_fun h
  refine ⟨c₀, ?_⟩
  have hr : (weight V).restrict S = (c₀ • μHE[k].restrict S).restrict S :=
    restrict_eq_restrict_of_forall_nhds fun x hx ↦
      ⟨O ⟨x, hx⟩, (hO _).mem_nhds (hxO ⟨x, hx⟩), hc₀ ⟨x, hx⟩ ▸ hc ⟨x, hx⟩⟩
  rwa [restrict_eq_self_of_ae_mem hVS, Measure.restrict_smul, Measure.restrict_restrict hSm,
    inter_self] at hr

/-- **The constancy theorem, for varifolds carried by a submanifold.** A stationary `k`-varifold `V`
on `W` whose weight is carried by a preconnected set `S ⊆ W` that is near each of its points a `C²`
embedded `k`-submanifold is `v(S, c)` for a constant multiplicity `c ∈ [0, ∞)`. -/
theorem IsStationary.exists_eq_rectifiableVarifold [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hSc : IsPreconnected S)
    (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x) (hSW : S ⊆ W)
    (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∃ c : ℝ≥0, V = rectifiableVarifold k W S fun _ ↦ c := by
  obtain ⟨c, hc⟩ := hV.exists_weight_eq_smul hSc hS hSW hVS
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hcover, -, hψ⟩ := exists_countable_cover_isLocalParametrization hS
  have := hI.to_subtype
  have hU := IsLocalParametrization.iUnion_image_eq (fun x : I ↦ hψ x x.property)
    (by simpa using hcover)
  refine ⟨c, ?_⟩
  rw [← hU]
  refine eq_rectifiableVarifold_of_immersions (f' := fun x : I ↦ fderiv ℝ (ψ x))
    (fun x ↦ measurableSet_ball)
    (fun x t ht ↦ (((hψ x x.property).contDiffAt ht).differentiableAt
      two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun x t ht ↦ (hψ x x.property).injective_fderiv two_ne_zero ht) ?_ ?_
  · rw [hU, withDensity_const, hc, ENNReal.smul_def]
  · filter_upwards [ae_of_ae_weight hVS, ae_all_iff.2 fun x : I ↦
      hV.hasLocallyBoundedFirstVariation.ae_range_eq_range_fderiv (hψ x x.property)
        (hVS.mono fun y hy _ ↦ hy)] with q hqS hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcover hqS)
    exact ⟨⟨x, hx⟩, ρ x q.1, (hψ x hx).mapsTo_retraction hqx,
      (hψ x hx).apply_retraction ⟨hqS, hqx⟩, hq ⟨x, hx⟩ hqx⟩

/-- **The constancy theorem** (Simon, *Lectures on Geometric Measure Theory*, §41). Let `V` be a
stationary `k`-varifold on an open set `W` of a Euclidean space and let `S ⊆ W` be a preconnected
set that is near each of its points a `C²` embedded `k`-submanifold. If the support of `‖V‖` in `W`
lies in `S`, then either `V = 0`, or `S` is closed in `W`, `μHE[k]⌞S` is finite on the compact
subsets of `W`, and `V = v(S, c)` for a constant multiplicity `c > 0`. -/
theorem IsStationary.eq_zero_or_eq_rectifiableVarifold [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hSc : IsPreconnected S)
    (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x) (hSW : S ⊆ W)
    (hVS : (weight V).support ∩ W ⊆ S) :
    V = 0 ∨ closure S ∩ W ⊆ S ∧ (∀ K, IsCompact K → K ⊆ W → μHE[k] (S ∩ K) < ⊤) ∧
      ∃ c : ℝ≥0, 0 < c ∧ V = rectifiableVarifold k W S fun _ ↦ c := by
  have hVS' : ∀ᵐ x ∂weight V, x ∈ S := by
    filter_upwards [Measure.support_mem_ae, mem_ae_iff.2 weight_compl_opens] with x hx hxW
      using hVS ⟨hx, hxW⟩
  have hSm := measurableSet_of_forall_isEmbeddedSubmanifoldAt hS
  obtain ⟨c, hc⟩ := hV.exists_eq_rectifiableVarifold hSc hS hSW hVS'
  have hw : weight V = c • μHE[k].restrict S := by
    rw [hc, weight_rectifiableVarifold
      (countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt two_ne_zero hS) hSm.nullMeasurableSet,
      withDensity_const, inter_eq_left.2 hSW, ENNReal.smul_def]
  rcases eq_or_ne c 0 with rfl | hc0
  · refine .inl (Measure.measure_univ_eq_zero.1 ?_)
    rw [← weight_univ, hw]
    simp
  refine .inr ⟨?_, fun K hK hKW ↦ ?_, c, pos_iff_ne_zero.2 hc0, hc⟩
  · refine (inter_subset_inter_left _ (closure_minimal (fun x hx ↦ ?_)
      Measure.isClosed_support)).trans hVS
    refine (Measure.mem_support_iff_forall x).2 fun N hN ↦ ?_
    have h := (hS x hx).euclideanHausdorffMeasure_inter_pos two_ne_zero hx hN
    rw [hw, _root_.smul_apply, Measure.restrict_apply' hSm, inter_comm,
      ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (by simpa using hc0) h.ne'
  · have h := weight_lt_top_of_isCompact (V := V) hK hKW
    rw [hw, _root_.smul_apply, Measure.restrict_apply hK.measurableSet, inter_comm,
      ENNReal.smul_def, smul_eq_mul] at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (by simpa using hc0)

/-- **The constancy theorem for an embedding.** Let `ι : N → E` be a `C²` embedding of a
preconnected boundaryless `k`-manifold with values in `W`. A stationary `k`-varifold `V` on `W` with
`spt ‖V‖ ∩ W ⊆ ι(N)` is zero, or `ι(N)` is closed in `W` with `μHE[k]⌞ι(N)` finite on the compact
subsets of `W`, and `V = v(ι(N), c)` for a constant multiplicity `c > 0`. -/
theorem IsStationary.eq_zero_or_eq_rectifiableVarifold_range [IsFiniteMeasureOnCompacts V]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
    [PreconnectedSpace N] (hV : IsStationary V) {ι : N → E}
    (hι : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) 2 ι) (hk : Module.rank ℝ F = k)
    (hιW : range ι ⊆ W) (hVι : (weight V).support ∩ W ⊆ range ι) :
    V = 0 ∨ closure (range ι) ∩ W ⊆ range ι ∧
      (∀ K, IsCompact K → K ⊆ W → μHE[k] (range ι ∩ K) < ⊤) ∧
        ∃ c : ℝ≥0, 0 < c ∧ V = rectifiableVarifold k W (range ι) fun _ ↦ c :=
  hV.eq_zero_or_eq_rectifiableVarifold (isPreconnected_range hι.isEmbedding.continuous)
    (fun _ hx ↦ (mem_regularLocus.1 ((hι.regularLocus_range hk).symm.subset hx)).2) hιW hVι

/-! ### The multiplicity on the regular set -/

/-- **Constant multiplicity on the regular set.** Let `V` be a stationary `k`-varifold on `W` and
let `U ⊆ W` be open such that `spt ‖V‖ ∩ U` is preconnected and a `C²` embedded `k`-submanifold of
`U`, that is, `spt ‖V‖ ∩ U ⊆ reg^2 V`. Then `μHE[k]⌞spt ‖V‖` is finite on the compact subsets of
`U`, and the restriction of `V` to `U` is `v(spt ‖V‖ ∩ U, c)` for a constant `c > 0`, which is
the density of `‖V‖` at every point of `spt ‖V‖ ∩ U`. -/
theorem IsStationary.exists_restrictOpens_eq_rectifiableVarifold [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) {U : Opens E} (h : U ≤ W) (hc : IsPreconnected ((weight V).support ∩ U))
    (hreg : (weight V).support ∩ U ⊆ regularSet 2 V) :
    (∀ K, IsCompact K → K ⊆ U → μHE[k] ((weight V).support ∩ K) < ⊤) ∧
      ∃ c : ℝ≥0, 0 < c ∧
        restrictOpens V h = rectifiableVarifold k U ((weight V).support ∩ U) (fun _ ↦ c) ∧
          ∀ x ∈ (weight V).support ∩ U, (weight V).HasDensity k x c := by
  have hS (x) (hx : x ∈ (weight V).support ∩ U) :
      IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k ((weight V).support ∩ U) x :=
    (mem_regularLocus.1 ((regularLocus_inter_of_isOpen U.isOpen).superset
      ⟨mem_regularLocus.2 ⟨hx.1, (mem_regularSet.1 (hreg hx)).2.2⟩, hx.2⟩)).2
  have hsupp := support_weight_restrictOpens_inter (V := V) h
  rcases (hV.restrictOpens h).eq_zero_or_eq_rectifiableVarifold hc hS inter_subset_right
    hsupp.subset with h0 | ⟨-, hfin, c, hc0, hcV⟩
  · rw [h0, weight_zero, Measure.support_zero, empty_inter] at hsupp
    rw [h0, ← hsupp]
    refine ⟨fun K _ hKU ↦ ?_, 1, one_pos,
      (rectifiableVarifold_eq_zero_of_null measure_empty).symm, fun _ hx ↦ hx.elim⟩
    rw [← inter_eq_right.2 hKU, ← inter_assoc, ← hsupp]
    simp
  refine ⟨fun K hK hKU ↦ ?_, c, hc0, hcV, fun x hx ↦ ?_⟩
  · simpa only [inter_assoc, inter_eq_right.2 hKU] using hfin K hK hKU
  · rw [← hasDensity_restrict_iff (U.isOpen.mem_nhds hx.2), ← weight_restrictOpens h, hcV]
    exact hasDensity_weight_rectifiableVarifold_const
      (countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt two_ne_zero hS)
      (measurableSet_of_forall_isEmbeddedSubmanifoldAt hS).nullMeasurableSet (hS x hx) two_ne_zero
      hx hx.2 c

/-- **The multiplicity is locally constant on the regular set.** The density of a stationary
`k`-varifold `V` is a locally constant function on `reg^2 V`. The upper density is the density by
`Euclidean.IsStationary.hasDensity_upperDensity`. -/
theorem IsStationary.isLocallyConstant_upperDensity_regularSet [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) :
    IsLocallyConstant fun x : regularSet 2 V ↦ (weight V).upperDensity k (x : E) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨U, hUW, hxU, -, hc, hreg⟩ := exists_opens_isConnected_support_inter x.property univ_mem
  obtain ⟨-, c, -, -, hd⟩ :=
    hV.exists_restrictOpens_eq_rectifiableVarifold hUW hc.isPreconnected hreg
  have hdU (y : regularSet 2 V) (hy : (y : E) ∈ U) : (weight V).upperDensity k (y : E) = c :=
    (hd y ⟨(mem_regularSet.1 y.property).1, hy⟩).upperDensity_eq
  filter_upwards [(U.isOpen.preimage continuous_subtypeVal).mem_nhds hxU] with y hy
  rw [hdU y hy, hdU x hxU]

/-- The density of a stationary `k`-varifold is positive at every point of `reg^2 V`. -/
theorem IsStationary.upperDensity_pos_of_mem_regularSet [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) {x : E} (hx : x ∈ regularSet 2 V) : 0 < (weight V).upperDensity k x := by
  obtain ⟨U, hUW, hxU, -, hc, hreg⟩ := exists_opens_isConnected_support_inter hx univ_mem
  obtain ⟨-, c, hc0, -, hd⟩ :=
    hV.exists_restrictOpens_eq_rectifiableVarifold hUW hc.isPreconnected hreg
  rw [(hd x ⟨(mem_regularSet.1 hx).1, hxU⟩).upperDensity_eq]
  exact_mod_cast hc0

end Euclidean
