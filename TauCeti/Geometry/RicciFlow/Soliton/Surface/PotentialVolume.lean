/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Potential
public import TauCeti.Geometry.RicciFlow.Soliton.Surface.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.SMulMeasure

/-!
# Volume and scalar curvature on regular slabs of a surface gradient soliton

On a preconnected surface gradient soliton without boundary, the scalar curvature and
Hamilton conservation laws identify the squared gradient and Laplacian as functions of the
potential. The density formula requires compact preimages of compact subsets of the value
interval. Each value in that interval needs a single preimage with nonzero gradient. The
conservation laws give nonvanishing on the whole fiber and an explicit scalar-curvature
integral on each closed subinterval.
The closed-subslab integral uses
`MeasureTheory.Measure.integrableOn_preimage_and_setIntegral_eq_smul_of_restrict_map_eq`
to transfer integrability and the integral of the scalar profile to the potential preimage.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.50(3),
  for the conservation-law input to the regular-slab argument.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M

private noncomputable def scalarProfile (p : M) (u t : ℝ) : ℝ :=
  ∇.scalarCurvature p * Real.exp (t - u)

private theorem hasDerivAt_scalarProfile (p : M) (u t : ℝ) :
    HasDerivAt (scalarProfile (I := I) p u) (scalarProfile (I := I) p u t) t := by
  simpa only [scalarProfile, id_eq, mul_one] using!
    (((hasDerivAt_id t).sub_const u).exp.const_mul (∇.scalarCurvature p))

variable [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- The potential of a preconnected surface gradient soliton without boundary pushes
volume to constant density on an open interval whose compact subsets have compact
preimages. A single preimage with nonzero gradient per value suffices because the
squared gradient depends only on the potential. -/
theorem exists_restrict_map_riemannianVolume_eq_smul_volume_of_surface_soliton
    [I.Boundaryless] [LindelofSpace M]
    (hn : Module.finrank ℝ E = 2) {f : M → ℝ} {ρ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {a b : ℝ}
    (hcompact : ∀ K ⊆ Ioo a b, IsCompact K → IsCompact (f ⁻¹' K))
    (hreg : ∀ t ∈ Ioo a b, ∃ x, f x = t ∧ mgradient I f x ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ((riemannianVolume I M).map f).restrict (Ioo a b) = c • volume.restrict (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, ENNReal.zero_ne_top, by simp [Ioo_eq_empty_of_le hba]⟩
  obtain ⟨p, -, -⟩ := hreg ((a + b) / 2) ⟨by linarith, by linarith⟩
  let r := scalarProfile (I := I) p (f p)
  let C := ∇.scalarCurvature p + ‖mgradient I f p‖ ^ 2
  let q : ℝ → ℝ := fun t ↦ C + 2 * ρ * (t - f p) - r t
  have hgrad (x : M) : ‖mgradient I f x‖ ^ 2 = q (f x) := by
    rw [norm_mgradient_sq_eq_of_surface_soliton hn hf hsol p x]
    dsimp only [q, C, r, scalarProfile]
    ring
  have hq (t : ℝ) : HasDerivAt q (2 * ρ - r t) t := by
    simpa only [q, r, Pi.sub_apply, id_eq, zero_add, mul_one] using!
      ((((hasDerivAt_id t).sub_const (f p)).const_mul (2 * ρ)).const_add C).sub
        (hasDerivAt_scalarProfile (I := I) p (f p) t)
  have hqpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < q t := by
    obtain ⟨x, rfl, hx⟩ := hreg t ht
    rw [← hgrad]
    exact pow_pos (norm_pos_iff.mpr hx) _
  apply exists_restrict_map_riemannianVolume_eq_smul_volume (hf.of_le (by simp))
    hcompact (by dsimp only [q, r, scalarProfile]; fun_prop) hqpos (fun x _ ↦ hgrad x)
  intro x _
  have h := hsol.scalarCurvature_add_laplaceBeltrami x
  rw [hn, Nat.cast_ofNat, scalarCurvature_eq_mul_exp_sub_of_surface_soliton hn hf hsol p x] at h
  rw [(hq _).deriv]
  dsimp only [r, scalarProfile]
  linarith only [h]

/-- Scalar curvature is integrable on a closed subslab of finite constant density. Its integral
equals the density times the difference of the endpoint scalar curvatures. -/
theorem integrableOn_and_setIntegral_scalarCurvature_preimage_Icc_of_surface_soliton
    [LindelofSpace M]
    (hn : Module.finrank ℝ E = 2) {f : M → ℝ} {ρ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {a b : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : ((riemannianVolume I M).map f).restrict (Ioo a b) =
      c • volume.restrict (Ioo a b))
    (p z : M) (hlo : a < f p) (hhi : f z < b) (hpz : f p ≤ f z) :
    IntegrableOn ∇.scalarCurvature (f ⁻¹' Icc (f p) (f z)) (riemannianVolume I M) ∧
    (∫ x in f ⁻¹' Icc (f p) (f z), ∇.scalarCurvature x ∂riemannianVolume I M) =
      c.toReal * (∇.scalarCurvature z - ∇.scalarCurvature p) := by
  let r := scalarProfile (I := I) p (f p)
  have hderiv (t : ℝ) : HasDerivAt r (r t) t := hasDerivAt_scalarProfile p (f p) t
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hR (x : M) : ∇.scalarCurvature x = r (f x) :=
    scalarCurvature_eq_mul_exp_sub_of_surface_soliton hn hf hsol p x
  have hsub : Icc (f p) (f z) ⊆ Ioo a b := Icc_subset_Ioo hlo hhi
  have hri : IntegrableOn r (Icc (f p) (f z)) := hr.integrableOn_Icc
  obtain ⟨hint, hformula⟩ :=
    (riemannianVolume I M).integrableOn_preimage_and_setIntegral_eq_smul_of_restrict_map_eq
      hf.continuous.measurable.aemeasurable hc hmap measurableSet_Icc hsub hri
  have hfun : ∇.scalarCurvature = r ∘ f := funext hR
  refine ⟨hfun ▸ hint, ?_⟩
  calc
    _ = c.toReal * ∫ t in Icc (f p) (f z), r t := by
      simpa only [hfun, Function.comp_apply, smul_eq_mul] using hformula
    _ = c.toReal * (r (f z) - r (f p)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpz,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
          (hr.intervalIntegrable _ _)]
    _ = _ := by rw [hR p, hR z]

end TauCeti.Manifold
