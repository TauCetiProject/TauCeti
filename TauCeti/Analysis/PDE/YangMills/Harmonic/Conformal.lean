/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Conformal
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Energy
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Conformal
import TauCeti.Analysis.PDE.YangMills.Harmonic.GaugeInvariance
import TauCeti.Analysis.PDE.YangMills.Rough.Pullback
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Conformal invariance of the Yang–Mills equation in dimension four

Let `Φ` be a `C²` map from an open set `Ω'` into an open set `Ω` of a four-dimensional real inner
product space, whose derivative at each point of `Ω'` is conformal: a nonzero multiple of a linear
isometry. If `A` is a harmonic Yang–Mills potential on `Ω`, then its pullback `x ↦ A (Φ x) ∘ DΦ(x)`
is a harmonic Yang–Mills potential on `Ω'`. If `Φ` maps `Ω'` bijectively onto `Ω`, then the energies
of `A` on `Ω` and of its pullback on `Ω'` agree.

The main example is the inversion `x ↦ c + (R / |x - c|)² (x - c)` in the sphere of radius `R` about
`c`, which for `c = 0` and `R = 1` is `x ↦ x / |x|²`.

Dimension four enters as follows. Substituting `DΦ(x)` in both arguments of two two-forms multiplies
their inner product by `|DΦ(x)| ^ 4`, and in dimension four this is the Jacobian of `Φ`.

The equation for the pullback tested with `φ` is the equation for `A` tested with the push-forward
of `φ`, which is only of class `C¹`. So the proof uses the weak equation for rough test one-forms,
`TauCeti.CompactMatrixStructureGroup.IsHarmonicYangMills.setIntegral_eq_zero_of_hasWeakFDerivOn`. As
the equation is local, it is enough that `Φ` is locally injective.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsHarmonicYangMills.comp_fderiv_of_isConformalMap`: conformal invariance of the weak equation.
* `isHarmonicYangMills_comp_fderiv_iff_of_isConformalMap`: the equivalence for bijections.
* `energy_comp_fderiv_of_isConformalMap`: conformal invariance of the energy.
* `isHarmonicYangMills_inversion_iff`, `energy_inversion`: invariance under inversions.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The pairing at a point -/

/-- The pairing of a pulled back antisymmetric bilinear map with the covariant derivative of a
pulled back one-form, for a conformal map `L`. The second derivative `H` of the change of variables
does not contribute, as it is symmetric. -/
private theorem bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_comp
    {T D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {L : E →L[ℝ] E} {H : E →L[ℝ] E →L[ℝ] E}
    (hT : ∀ v w, T.bilinearComp L L w v = -T.bilinearComp L L v w) (hL : IsConformalMap L)
    (hH : ∀ v w, H v w = H w v) (a b : E →L[ℝ] S.NormedLieAlgebra) :
    (T.bilinearComp L L).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (a ∘L L) (b ∘L L)
        (D.bilinearComp L L + ContinuousLinearMap.compL ℝ E E _ b ∘L H)) =
      ‖L‖ ^ 4 * T.bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv a b D) := by
  have hcov : S.covariantDerivOfFDeriv (a ∘L L) (b ∘L L)
      (D.bilinearComp L L + ContinuousLinearMap.compL ℝ E E _ b ∘L H) =
        (S.covariantDerivOfFDeriv a b D).bilinearComp L L +
          ContinuousLinearMap.compL ℝ E E _ b ∘L H := by
    ext1 v; ext1 w
    simp [add_right_comm]
  have hsymm := ContinuousLinearMap.bilinearHilbertSchmidtInner_sub_flip_right_of_skew hT
    (ContinuousLinearMap.compL ℝ E E _ b ∘L H)
  have hzero : ContinuousLinearMap.compL ℝ E E _ b ∘L H -
      (ContinuousLinearMap.compL ℝ E E _ b ∘L H).flip = 0 := by
    ext1 v; ext1 w
    simp [hH w v]
  rw [hzero, ContinuousLinearMap.bilinearHilbertSchmidtInner_zero_right, zero_eq_mul] at hsymm
  rw [hcov, ContinuousLinearMap.bilinearHilbertSchmidtInner_add_right,
    hsymm.resolve_left two_ne_zero, add_zero, hL.bilinearHilbertSchmidtInner_bilinearComp rfl]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Ω' : Opens E}
  {A : E → E →L[ℝ] S.NormedLieAlgebra} {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {Φ : E → E}

/-! ### The Yang–Mills equation -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the pullback `z ↦ ψ (Φ z) ∘ DΦ(z)` of a one-form `ψ`. -/
private theorem fderiv_comp_fderiv [NormedSpace ℝ E] {ψ : E → E →L[ℝ] S.NormedLieAlgebra} {x : E}
    (hψ : DifferentiableAt ℝ ψ (Φ x)) (hΦ : ContDiffAt ℝ 2 Φ x) :
    fderiv ℝ (fun z => ψ (Φ z) ∘L fderiv ℝ Φ z) x =
      (fderiv ℝ ψ (Φ x)).bilinearComp (fderiv ℝ Φ x) (fderiv ℝ Φ x) +
        ContinuousLinearMap.compL ℝ E E _ (ψ (Φ x)) ∘L fderiv ℝ (fderiv ℝ Φ) x := by
  have h₁ := hψ.hasFDerivAt.comp x (hΦ.differentiableAt two_ne_zero).hasFDerivAt
  have h₂ := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine (h₁.clm_comp h₂).fderiv.trans ?_
  ext1 v; ext1 w
  simp [add_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Push-forward of a test one-form** along a `C²` chart `e`: a `C¹` one-form `ψ` with compact
support in the target of `e`, whose pullback by `e` is the given test one-form. -/
private theorem exists_contDiff_comp_fderiv_eq [NormedSpace ℝ E] (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ 2 e e.source) (he' : ContDiffOn ℝ 2 e.symm e.target)
    (hΩ : (Ω' : Set E) ⊆ e.source) (φ : 𝓓(Ω', E →L[ℝ] S.NormedLieAlgebra)) :
    ∃ ψ : E → E →L[ℝ] S.NormedLieAlgebra, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ e '' Ω' ∧ ∀ x ∈ e.source, φ x = ψ (e x) ∘L fderiv ℝ e x := by
  set K := e '' tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)
  have hKc : IsCompact K := φ.hasCompactSupport.isCompact.image_of_continuousOn
    (e.continuousOn.mono (φ.tsupport_subset.trans hΩ))
  let f : E → E →L[ℝ] S.NormedLieAlgebra := fun y => φ (e.symm y) ∘L fderiv ℝ e.symm y
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hΩ (φ.tsupport_subset hx))
  have hsupp : e.target ∩ Function.support f ⊆ K := fun y ⟨hyt, hy⟩ =>
    ⟨e.symm y, subset_tsupport _ fun h0 => hy (by simp only [f, h0, ContinuousLinearMap.zero_comp]),
      e.right_inv hyt⟩
  have hts : tsupport (e.target.indicator f) ⊆ K :=
    closure_minimal (by rwa [Set.support_indicator]) hKc.isClosed
  refine ⟨e.target.indicator f, ContDiffOn.contDiff_indicator_of_isClosed ?_ e.open_target
      hKc.isClosed hKt hsupp, hKc.of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (image_mono φ.tsupport_subset), fun x hx => ?_⟩
  · exact ((φ.contDiff.of_le (by simp)).comp_contDiffOn (he'.of_le one_le_two)).clm_comp
      (he'.fderiv_of_isOpen e.open_target (by norm_num))
  · rw [indicator_of_mem (e.map_source hx)]
    simp only [f, e.left_inv hx]
    rw [ContinuousLinearMap.comp_assoc, e.fderiv_symm_comp_fderiv_of_mem_source hx
      ((he.differentiableOn two_ne_zero).differentiableAt (e.open_source.mem_nhds hx))
      ((he'.differentiableOn two_ne_zero).differentiableAt (e.open_target.mem_nhds
        (e.map_source hx))), ContinuousLinearMap.comp_id]

/-- Conformal invariance of the weak equation for an injective change of variables. -/
private theorem IsHarmonicYangMills.comp_fderiv_of_injOn (hd : finrank ℝ E = 4)
    (h : S.IsHarmonicYangMills Ω A μ) (hΦ : ContDiffOn ℝ 2 Φ Ω')
    (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x)) (hmaps : MapsTo Φ Ω' Ω)
    (hinj : InjOn Φ Ω') : S.IsHarmonicYangMills Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ := by
  have hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0 := fun x hx => (hconf x hx).det_ne_zero
  obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
  have hF' := hF.comp_fderiv_contDiffOn_diffeo hΦ hdet hmaps
  refine (isHarmonicYangMills_iff hF').2
    ⟨h.isRoughPotential.comp_fderiv_contDiffOn_diffeo hΦ hdet hmaps, fun φ => ?_⟩
  obtain ⟨e, rfl, hes, he'⟩ := hΦ.exists_openPartialHomeomorph_source_eq two_ne_zero Ω'.isOpen hinj
    fun x hx => ⟨(fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero (hdet x hx), by ext; simp⟩
  obtain ⟨ψ, hψ, hψc, hψs, hφψ⟩ := exists_contDiff_comp_fderiv_eq e (hes ▸ hΦ) he' hes.ge φ
  have hψΩ : tsupport ψ ⊆ Ω := hψs.trans hmaps.image_subset
  have h0 := h.setIntegral_eq_zero_of_hasWeakFDerivOn hF (by omega) (s := ∞)
    (by simp [ENNReal.natCast_div_two_eq_two_iff.2 hd])
    hψ.contDiffOn.hasWeakFDerivOn_fderiv hψc hψΩ (hψ.continuous.memLp_of_hasCompactSupport hψc)
    (hψ.continuous_fderiv one_ne_zero).memLpLoc
  -- Both integrals may be taken over the image of `Ω'`, on which we change variables.
  have hoff (y : E) (hy : y ∉ e '' Ω') : (F y).bilinearHilbertSchmidtInner
      (S.covariantDerivOfFDeriv (A y) (ψ y) (fderiv ℝ ψ y)) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hψs h),
      fderiv_of_notMem_tsupport ℝ fun h => hy (hψs h), covariantDerivOfFDeriv_zero,
      ContinuousLinearMap.bilinearHilbertSchmidtInner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hoff y fun h => hy (hmaps.image_subset h),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    integral_image_eq_integral_abs_det_fderiv_smul μ Ω'.isOpen.measurableSet
      (fun x hx => ((hΦ.differentiableOn two_ne_zero).differentiableAt
        (Ω'.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hinj] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hF'.ae_apply_swap, ae_restrict_mem Ω'.isOpen.measurableSet] with x hskew hx
  have hxn := Ω'.isOpen.mem_nhds hx
  have hφx : (φ : E → E →L[ℝ] S.NormedLieAlgebra) =ᶠ[𝓝 x] fun z => ψ (e z) ∘L fderiv ℝ e z :=
    (Ω'.isOpen.eventually_mem hx).mono fun z hz => hφψ z (hes.ge hz)
  rw [hφx.eq_of_nhds, hφx.fderiv_eq,
    fderiv_comp_fderiv ((hψ.differentiable one_ne_zero) (e x)) (hΦ.contDiffAt hxn),
    bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_comp hskew (hconf x hx) fun v w =>
      ((hΦ.contDiffAt hxn).isSymmSndFDerivAt (by simp)).eq v w,
    (hconf x hx).abs_det_eq_norm_pow, hd, smul_eq_mul]

/-- **Conformal invariance of the Yang–Mills equation in dimension four.** Let `Φ` be a `C²` map
from `Ω'` into `Ω` with conformal derivative at every point of `Ω'`. If `A` is a harmonic potential
on `Ω`, then its pullback `x ↦ A (Φ x) ∘ DΦ(x)` is a harmonic potential on `Ω'`. The map `Φ` need
not be injective. -/
theorem IsHarmonicYangMills.comp_fderiv_of_isConformalMap (hd : finrank ℝ E = 4)
    (h : S.IsHarmonicYangMills Ω A μ) (hΦ : ContDiffOn ℝ 2 Φ Ω')
    (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x)) (hmaps : MapsTo Φ Ω' Ω) :
    S.IsHarmonicYangMills Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ := by
  have hloc (x : Ω') : ∃ V : Opens E, (x : E) ∈ V ∧ V ≤ Ω' ∧ InjOn Φ V := by
    have hx := Ω'.isOpen.mem_nhds x.property
    have hs := (hΦ.contDiffAt hx).hasStrictFDerivAt_fderiv two_ne_zero
    rw [← (fderiv ℝ Φ x).coe_toContinuousLinearEquivOfDetNeZero
      (hconf x x.property).det_ne_zero] at hs
    obtain ⟨P, hP, hxP, hPΩ, hinj, -⟩ := hs.exists_isOpen_injOn_and_image_mem_nhds hx
    exact ⟨⟨P, hP⟩, hxP, hPΩ, hinj⟩
  choose V hxV hV hinj using hloc
  have hsup : ⨆ x, V x = Ω' := le_antisymm (iSup_le hV) fun x hx =>
    Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  rw [← hsup, isHarmonicYangMills_iSup_iff (by omega)]
  exact fun x => h.comp_fderiv_of_injOn hd (hΦ.mono (hV x)) (fun y hy => hconf y (hV x hy))
    (hmaps.mono_left (hV x)) (hinj x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A `C²` bijection with conformal derivative has an inverse of the same kind, and pulling back by
both maps in turn gives back the one-form. -/
private theorem exists_conformal_inverse (hΦ : ContDiffOn ℝ 2 Φ Ω')
    (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x)) (hbij : BijOn Φ Ω' Ω) :
    ∃ Ψ : E → E, ContDiffOn ℝ 2 Ψ Ω ∧ (∀ y ∈ (Ω : Set E), IsConformalMap (fderiv ℝ Ψ y)) ∧
      BijOn Ψ Ω Ω' ∧
        ∀ y ∈ (Ω : Set E), (A (Φ (Ψ y)) ∘L fderiv ℝ Φ (Ψ y)) ∘L fderiv ℝ Ψ y = A y := by
  obtain ⟨e, rfl, hes, he'⟩ := hΦ.exists_openPartialHomeomorph_source_eq two_ne_zero Ω'.isOpen
    hbij.injOn fun x hx => ⟨(fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero
      (hconf x hx).det_ne_zero, by ext; simp⟩
  have het : e.target = Ω := by rw [← e.image_source_eq_target, hes, hbij.image_eq]
  have hmem (y : E) (hy : y ∈ (Ω : Set E)) : e.symm y ∈ (Ω' : Set E) :=
    hes ▸ e.map_target (het ▸ hy)
  have hid (y : E) (hy : y ∈ (Ω : Set E)) :
      fderiv ℝ e (e.symm y) ∘L fderiv ℝ e.symm y = .id ℝ E :=
    e.fderiv_comp_fderiv_symm (het ▸ hy)
      ((hΦ.differentiableOn two_ne_zero).differentiableAt (Ω'.isOpen.mem_nhds (hmem y hy)))
      ((he'.differentiableOn two_ne_zero).differentiableAt (e.open_target.mem_nhds (het ▸ hy)))
  refine ⟨e.symm, het ▸ he', fun y hy => (hconf _ (hmem y hy)).of_comp_eq_id (hid y hy),
    het ▸ hes ▸ e.symm.bijOn, fun y hy => ?_⟩
  rw [ContinuousLinearMap.comp_assoc, hid y hy, ContinuousLinearMap.comp_id,
    e.right_inv (het ▸ hy)]

/-- **Conformal invariance of the Yang–Mills equation in dimension four**, as an equivalence for
bijections: if a `C²` map `Φ` with conformal derivative maps `Ω'` bijectively onto `Ω`, then the
pullback `x ↦ A (Φ x) ∘ DΦ(x)` is a harmonic potential on `Ω'` exactly when `A` is one on `Ω`. -/
theorem isHarmonicYangMills_comp_fderiv_iff_of_isConformalMap (hd : finrank ℝ E = 4)
    (hΦ : ContDiffOn ℝ 2 Φ Ω') (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x))
    (hbij : BijOn Φ Ω' Ω) :
    S.IsHarmonicYangMills Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ ↔
      S.IsHarmonicYangMills Ω A μ := by
  refine ⟨fun h => ?_, fun h => h.comp_fderiv_of_isConformalMap hd hΦ hconf hbij.mapsTo⟩
  obtain ⟨Ψ, hΨ, hΨc, hΨb, hA⟩ := exists_conformal_inverse (A := A) hΦ hconf hbij
  exact (h.comp_fderiv_of_isConformalMap hd hΨ hΨc hΨb.mapsTo).congr_ae
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono hA)

/-! ### The energy -/

/-- The energy does not increase under a conformal bijection. -/
private theorem energy_comp_fderiv_le (hd : finrank ℝ E = 4) (hΦ : ContDiffOn ℝ 2 Φ Ω')
    (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x)) (hbij : BijOn Φ Ω' Ω) :
    S.energy Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ ≤ S.energy Ω A μ := by
  by_cases hA : ∃ F, S.HasCurvatureOn Ω A F μ
  swap
  · exact (energy_eq_top hA).symm ▸ le_top
  obtain ⟨F, hF⟩ := hA
  refine (hF.comp_fderiv_contDiffOn_diffeo hΦ (fun x hx => (hconf x hx).det_ne_zero)
    hbij.mapsTo).energy_le.trans_eq ?_
  rw [hF.energy_eq, ← hbij.image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    Ω'.isOpen.measurableSet (fun x hx => ((hΦ.differentiableOn two_ne_zero).differentiableAt
        (Ω'.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hbij.injOn]
  refine setLIntegral_congr_fun Ω'.isOpen.measurableSet fun x hx => ?_
  rw [(hconf x hx).bilinearHilbertSchmidtEnergy_bilinearComp rfl, (hconf x hx).abs_det_eq_norm_pow,
    hd, ← ENNReal.ofReal_mul (by positivity), mul_left_comm]

/-- **Conformal invariance of the energy in dimension four.** If a `C²` map `Φ` with conformal
derivative maps `Ω'` bijectively onto `Ω`, then the energy on `Ω'` of the pullback
`x ↦ A (Φ x) ∘ DΦ(x)` is the energy of `A` on `Ω`. -/
theorem energy_comp_fderiv_of_isConformalMap (hd : finrank ℝ E = 4) (hΦ : ContDiffOn ℝ 2 Φ Ω')
    (hconf : ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ Φ x)) (hbij : BijOn Φ Ω' Ω) :
    S.energy Ω' (fun x => A (Φ x) ∘L fderiv ℝ Φ x) μ = S.energy Ω A μ := by
  refine le_antisymm (energy_comp_fderiv_le hd hΦ hconf hbij) ?_
  obtain ⟨Ψ, hΨ, hΨc, hΨb, hA⟩ := exists_conformal_inverse (A := A) hΦ hconf hbij
  exact (energy_congr_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono hA)).symm.trans_le
    (energy_comp_fderiv_le (A := fun x => A (Φ x) ∘L fderiv ℝ Φ x) hd hΨ hΨc hΨb)

/-! ### Inversions -/

section Inversion

open EuclideanGeometry

variable {c : E} {R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Away from its centre, an inversion is a `C²` map with conformal derivative. -/
private theorem contDiffOn_inversion_and_isConformalMap (hR : R ≠ 0) (hc : c ∉ Ω') :
    ContDiffOn ℝ 2 (inversion c R) Ω' ∧
      ∀ x ∈ (Ω' : Set E), IsConformalMap (fderiv ℝ (inversion c R) x) := by
  have hne (x : E) (hx : x ∈ (Ω' : Set E)) : x ≠ c := fun h => hc (h ▸ hx)
  refine ⟨contDiffOn_const.inversion contDiffOn_const contDiffOn_id hne, fun x hx => ?_⟩
  rw [(hasFDerivAt_inversion (hne x hx)).fderiv]
  exact (LinearIsometryEquiv.toLinearIsometry _).isConformalMap.smul
    (pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.2 (hne x hx))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bijOn_inversion (hR : R ≠ 0) (hΩ : (Ω' : Set E) = inversion c R ⁻¹' Ω) :
    BijOn (inversion c R) Ω' Ω :=
  hΩ ▸ (inversion_bijective c hR).bijOn_preimage

/-- **The Yang–Mills equation in dimension four is invariant under inversions.** Let `ι` be the
inversion in the sphere of radius `R` about `c`, and let `Ω'` be an open set, not containing `c`,
with image `Ω`. Then `A` is a harmonic potential on `Ω` exactly when `x ↦ A (ι x) ∘ Dι(x)` is one on
`Ω'`. For `c = 0` and `R = 1` this is the conformal inversion `x ↦ x / |x|²`. -/
theorem isHarmonicYangMills_inversion_iff (hd : finrank ℝ E = 4) (hR : R ≠ 0) (hc : c ∉ Ω')
    (hΩ : (Ω' : Set E) = inversion c R ⁻¹' Ω) :
    S.IsHarmonicYangMills Ω' (fun x => A (inversion c R x) ∘L fderiv ℝ (inversion c R) x) μ ↔
      S.IsHarmonicYangMills Ω A μ :=
  let ⟨h₁, h₂⟩ := contDiffOn_inversion_and_isConformalMap hR hc
  isHarmonicYangMills_comp_fderiv_iff_of_isConformalMap hd h₁ h₂ (bijOn_inversion hR hΩ)

/-- **The Yang–Mills energy in dimension four is invariant under inversions**: with the notation of
`TauCeti.CompactMatrixStructureGroup.isHarmonicYangMills_inversion_iff`, the energy of
`x ↦ A (ι x) ∘ Dι(x)` on `Ω'` is the energy of `A` on `Ω`. -/
theorem energy_inversion (hd : finrank ℝ E = 4) (hR : R ≠ 0) (hc : c ∉ Ω')
    (hΩ : (Ω' : Set E) = inversion c R ⁻¹' Ω) :
    S.energy Ω' (fun x => A (inversion c R x) ∘L fderiv ℝ (inversion c R) x) μ =
      S.energy Ω A μ :=
  let ⟨h₁, h₂⟩ := contDiffOn_inversion_and_isConformalMap hR hc
  energy_comp_fderiv_of_isConformalMap hd h₁ h₂ (bijOn_inversion hR hΩ)

end Inversion

end TauCeti.CompactMatrixStructureGroup
