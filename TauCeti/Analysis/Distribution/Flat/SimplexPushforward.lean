/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
public import TauCeti.Analysis.Distribution.TestFunction.SimplexCurrent
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Convex.Measure
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Evaluation and Jacobian mass bound for Lipschitz simplex currents

The pushforward of an oriented Euclidean simplex along a Lipschitz map integrates the pullback
test form formed with the almost-everywhere derivative. The pointwise calibration inequality
bounds the mass by the integral of the Jacobian, and the area formula identifies this integral
with the integral of the number of preimages in the simplex.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.3 and 4.1.14.
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction TauCeti
open scoped Distributions Topology ENNReal NNReal BoundedContinuousFunction

namespace Distribution

variable {p : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Opens F}
  {f : EuclideanSpace ℝ (Fin p) → F}

local notation "E" => EuclideanSpace ℝ (Fin p)

/-- A smooth pushforward of the simplex current integrates the derivative pullback against volume
on the full coordinate simplex. -/
theorem lipschitzPushforward_simplexCurrent_apply_of_contDiff
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ω : 𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ)) :
    (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) ω =
      ∫ x in fullSimplex p, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin p) ℝ) := by
  have hs : IsCompact (fullSimplex p) := isCompact_fullSimplex p
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens E))
    hs (by simp)
  have hsupport := dsupport_simplexCurrent_subset (n := ⊤) (⊤ : Opens E)
  rw [lipschitzPushforward_eq_comp_cutoffPullbackCLM (isNormal_simplexCurrent p ⊤)
    (hχ.filter_mono (nhdsSet_mono hsupport)) hf.contDiffOn, ContinuousLinearMap.comp_apply,
    simplexCurrent_apply]
  refine setIntegral_congr_fun hs.measurableSet fun x hx ↦ ?_
  simp [hχ.self_of_nhdsSet x hx, Function.comp_def, EuclideanSpace.basisFun_apply]

variable [FiniteDimensional ℝ F] {K : ℝ≥0}

/-- The pushforward of a simplex current along a Lipschitz map evaluates a test form by
integrating its pullback along the almost-everywhere derivative. -/
theorem lipschitzPushforward_simplexCurrent_apply
    (hf : LipschitzWith K f) (ω : 𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ)) :
    (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) ω =
      ∫ x in fullSimplex p, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin p) ℝ) := by
  have hs : IsCompact (fullSimplex p) := isCompact_fullSimplex p
  obtain ⟨g, hg, hgLip, hgf, hD⟩ :=
    hf.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv hs
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens E))
    hs (by simp)
  have hsupport := dsupport_simplexCurrent_subset (n := ⊤) (⊤ : Opens E)
  have hχ' := hχ.filter_mono (nhdsSet_mono hsupport)
  have hlim := tendsto_lipschitzPushforward (isNormal_simplexCurrent p ⊤) hχ'
    (fun n ↦ (hg n).contDiffOn) hgf.tendstoUniformlyOn
    (L := K) (fun n x _ ↦ norm_fderiv_le_of_lipschitz ℝ (hgLip n)) ω
  have hlim' (n : ℕ) := lipschitzPushforward_eq_comp_cutoffPullbackCLM
    (Ω' := Ω) (isNormal_simplexCurrent p ⊤) hχ' (hg n).contDiffOn (f := g n)
  simp_rw [← ContinuousLinearMap.comp_apply, ← hlim',
    lipschitzPushforward_simplexCurrent_apply_of_contDiff (hg _)] at hlim
  suffices hconv : Tendsto
      (fun n : ℕ ↦ ∫ x in fullSimplex p,
        ω (g n x) (fderiv ℝ (g n) x ∘ EuclideanSpace.basisFun (Fin p) ℝ))
      atTop (𝓝 (∫ x in fullSimplex p,
        ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin p) ℝ))) by
    exact tendsto_nhds_unique hlim hconv
  let ωb : F →ᵇ (F [⋀^Fin p]→L[ℝ] ℝ) := ω
  have hfinite : IsFiniteMeasure (volume.restrict (fullSimplex p)) :=
    isFiniteMeasure_restrict.2 hs.measure_ne_top
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ωb‖ * (K : ℝ) ^ p)
    (fun n ↦ ?_) (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · apply Continuous.aestronglyMeasurable
    apply (ω.continuous.comp (hg n).continuous).eval
    exact continuous_pi fun i ↦ ((hg n).continuous_fderiv (by simp)).clm_apply continuous_const
  · refine ((ω (g n x)).le_opNorm_mul_prod_of_le (b := fun _ ↦ (K : ℝ)) ?_).trans ?_
    · intro i
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [(EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.norm_eq_one i, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ (hgLip n))
    · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact ωb.norm_coe_le_norm (g n x)
  · have hmeasure : (volume : Measure E) ≪ Measure.addHaar :=
      Measure.absolutelyContinuous_isAddHaarMeasure _ _
    filter_upwards [(Measure.ae_le_iff_absolutelyContinuous.2 (hmeasure.restrict _) hD)] with x hx
    apply (ω.continuous.continuousAt.tendsto.comp (hgf.tendsto_at x)).eval
    exact tendsto_pi_nhds.2 fun i ↦
      (ContinuousLinearMap.apply ℝ F
        (EuclideanSpace.basisFun (Fin p) ℝ i)).continuous.continuousAt.tendsto.comp hx

omit [FiniteDimensional ℝ F] in
private theorem fderivWithin_fullSimplex_ae_eq {g : E → F}
    (hfg : EqOn f g (fullSimplex p)) :
    fderivWithin ℝ f (fullSimplex p) =ᵐ[volume.restrict (fullSimplex p)] fderiv ℝ g := by
  have hs := (isCompact_fullSimplex p).measurableSet
  filter_upwards [ae_restrict_mem hs,
    (ae_restrict_iff' hs).2 (convex_fullSimplex p).ae_mem_interior] with x hx hxint
  rw [fderivWithin_congr' hfg hx, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxint)]

/-- A map Lipschitz on the simplex itself defines the same pullback integral, with the
derivative taken within the simplex. No regularity of its values off the simplex is needed. -/
theorem lipschitzPushforward_simplexCurrent_apply_of_lipschitzOnWith
    (hf : LipschitzOnWith K f (fullSimplex p)) (ω : 𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ)) :
    (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) ω =
      ∫ x in fullSimplex p,
        ω (f x) (fderivWithin ℝ f (fullSimplex p) x ∘ EuclideanSpace.basisFun (Fin p) ℝ) := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have heq := lipschitzPushforward_congr (Ω' := Ω) (T := simplexCurrent p ⊤)
    (hgf.mono (dsupport_simplexCurrent_subset _))
  rw [congrArg (fun T : 𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ ↦ T ω) heq,
    lipschitzPushforward_simplexCurrent_apply hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isCompact_fullSimplex p).measurableSet,
    fderivWithin_fullSimplex_ae_eq hgf] with x hx hD
  rw [hgf hx, hD]

/-- The mass of a Lipschitz pushforward of the simplex current is at most the integral of its
(p)-dimensional Jacobian. -/
theorem mass_lipschitzPushforward_simplexCurrent_le
    (hf : LipschitzOnWith K f (fullSimplex p)) :
    mass (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) ≤
      ∫⁻ x in fullSimplex p,
        ENNReal.ofReal (fderivWithin ℝ f (fullSimplex p) x).toLinearMap.normDet := by
  refine mass_le_iff.2 fun ω hω ↦ ?_
  rw [lipschitzPushforward_simplexCurrent_apply_of_lipschitzOnWith hf]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact ((ω (f x)).le_opNorm_mul_normDet (fderivWithin ℝ f (fullSimplex p) x).toLinearMap
    (EuclideanSpace.basisFun (Fin p) ℝ)).trans
    (mul_le_of_le_one_left (LinearMap.normDet_nonneg _) (hω (f x)))

/-- The mass of a Lipschitz pushforward of the simplex current is bounded by the
integral of the number of preimages in the simplex, with Euclidean Hausdorff normalization. -/
theorem mass_lipschitzPushforward_simplexCurrent_le_lintegral_encard
    [MeasurableSpace F] [BorelSpace F]
    (hf : LipschitzOnWith K f (fullSimplex p)) :
    mass (lipschitzPushforward (simplexCurrent p ⊤) f :
      𝓓(Ω, F [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ) ≤
      ∫⁻ y, ((fullSimplex p ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[p] := by
  refine (mass_lipschitzPushforward_simplexCurrent_le hf).trans ?_
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have hint := hg.lintegral_normDet_fderiv_eq_lintegral_encard
    (isCompact_fullSimplex p).measurableSet.nullMeasurableSet
  rw [finrank_euclideanSpace_fin] at hint
  have hset (y : F) : fullSimplex p ∩ f ⁻¹' {y} = fullSimplex p ∩ g ⁻¹' {y} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hx ↦ by rw [hgf hx]
  calc
    _ = ∫⁻ x in fullSimplex p, ENNReal.ofReal (fderiv ℝ g x).toLinearMap.normDet :=
      lintegral_congr_ae ((fderivWithin_fullSimplex_ae_eq hgf).mono fun x hx ↦ by rw [hx])
    _ ≤ _ := by simpa only [hset] using hint.le


end Distribution
