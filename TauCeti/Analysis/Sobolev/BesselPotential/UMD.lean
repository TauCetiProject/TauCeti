/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Cpow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.ImaginaryPower
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
import TauCeti.Analysis.Fourier.Multiplier.TemperedDistribution
import TauCeti.Analysis.Normed.Group.UniformConvergence
import TauCeti.Analysis.Sobolev.BesselPotential.AnalyticFamily
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Bessel potentials of complex order on UMD spaces

For a complex UMD space `X` and `1 < p < ∞`, the powers `J^w` of the Japanese bracket
act on `Lᵖ(E; X)` for `re w ≤ 0`. Their norms grow at most like `(1 + |im w|) ^ dim E`,
uniformly in the real part. This gives the boundary estimates for complex interpolation
of Bessel-potential spaces. The family is strongly continuous up to the imaginary axis
and holomorphic in the interior.

The isotropic Mihlin theorem bounds imaginary powers uniformly in the shift, including
the homogeneous case. Contractivity of the real potentials then gives the full estimate.
On scalar functions times a fixed vector,
dependence on the order reduces to the scalar case of
`BesselPotentialSpace.besselPotentialNonposCLM`. Local uniform bounds allow passage
from these functions to arbitrary Bochner inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.5–5.6.
-/

public section

open MeasureTheory Module TemperedDistribution BesselPotentialSpace Filter Set Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞}

/-- The symbols `(a + ‖ξ‖²) ^ (t * I / 2)` are Fourier multipliers on
UMD-valued `Lᵖ`, with polynomial growth of degree at most the dimension, uniformly
in the shift `a ≥ 0`. Taking `a = 0` gives homogeneous powers and `a = 1` the Japanese bracket. -/
theorem exists_fourierMultiplierBound_add_norm_sq_cpow_mul_I (hp : 1 < p) (ht : p ≠ ∞)
    (hX : UMD.beta ℝ X p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ a : ℝ, 0 ≤ a → ∀ t : ℝ, FourierMultiplierBound p
      (fun ξ : E ↦ ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (t * Complex.I / 2) • ContinuousLinearMap.id ℂ X)
      (C * (1 + ‖t‖₊) ^ finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, fun a ha t ↦ ?_⟩
    have h (ξ : E) : ‖ξ‖ = 0 := by rw [Subsingleton.elim ξ 0, norm_zero]
    simp only [h, zero_pow two_ne_zero, add_zero, finrank_zero_of_subsingleton, pow_zero, mul_one]
    apply (fourierMultiplierBound_id.smul ((a : ℂ) ^ (t * Complex.I / 2))).mono
    rw [mul_one, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    simpa [Complex.arg_ofReal_of_nonneg ha] using Complex.norm_cpow_le (a : ℂ) (t * Complex.I / 2)
  let d := finrank ℝ E
  have : NeZero d := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  have hp' : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hp
  obtain ⟨hβ, -, hH, -⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp.le ht hX
  let H := fourierMultiplierNorm p (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
  let B := UMD.beta ℂ X p
  let K : ℝ≥0 := (2 ^ d * (2 ^ d - 1) : ℕ) * (81 * H.toNNReal ^ d * B.toNNReal * B.toNNReal)
  refine ⟨K * (1 + d) ^ d, fun a ha t ↦ ?_⟩
  have hm := mihlinBound_add_norm_sq_cpow_mul_I (ι := Fin d) X ha hp'.le t
  have hX' : UMD.beta ℝ X (.ofReal p.toReal) ≠ ∞ := by rwa [ENNReal.ofReal_toReal ht]
  have hb := hm.fourierMultiplierNorm_le hp' hX' hX'
  simp only [Fintype.card_fin, ENNReal.ofReal_toReal ht, min_self] at hb
  have hmul : FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (t * Complex.I / 2) • ContinuousLinearMap.id ℂ X)
      (K * (‖t‖₊ + d) ^ d) := by
    rw [fourierMultiplierBound_iff_norm_le]
    refine hb.trans_eq ?_
    simp only [K, H, B, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_ofNat, ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ]
    ring
  have h := hmul.comp_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr
  simp only [Function.comp_def, LinearIsometryEquiv.norm_map] at h
  apply h.mono
  rw [mul_assoc K, ← mul_pow]
  gcongr K * ?_ ^ d
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_left zero_le_one)
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

variable [Fact (1 ≤ p)]

/-- A multiplier bound for the imaginary order gives the same operator norm bound for
`J^w` from `H^{s,p}` to `H^{s - re w,p}`, for every real Sobolev order `s`. -/
theorem FourierMultiplierBound.exists_besselPotentialCLM (ht : p ≠ ∞) {w : ℂ} {A : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ : E ↦
      japaneseBracketCpow (w.im * Complex.I) ξ • ContinuousLinearMap.id ℂ X) A) (s : ℝ) :
    ∃ S : H^{s, p}(E, X) →L[ℂ] H^{s - w.re, p}(E, X),
      (∀ u, (S u).toDistr = fourierMultiplierCLM X (japaneseBracketCpow w) u.toDistr) ∧
        ‖S‖ ≤ A := by
  let M := fourierMultiplierCLM X (japaneseBracketCpow (E := E) w)
  have hM (u : H^{s, p}(E, X)) :
      ∃ g : Lp X p (volume : Measure E),
        besselPotential E X (s - w.re) (M u.toDistr) = g ∧ ‖g‖ ≤ A * ‖u‖ := by
    dsimp only [M]
    rw [besselPotential_fourierMultiplierCLM_japaneseBracketCpow, u.bessel_toDistr_eq_toLp,
      ← norm_toLp_eq u]
    exact h.exists_fourierMultiplierCLM_eq_and_norm_le ht u.toLp
  have hmem (u : H^{s, p}(E, X)) : MemSobolev (s - w.re) p (M u.toDistr) :=
    (hM u).imp fun _ hg ↦ hg.1
  let S := mapCLM M hmem
  have hact (u : H^{s, p}(E, X)) : (S u).toDistr = M u.toDistr := toDistr_mapCLM M hmem u
  refine ⟨S, hact, ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun u ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := hM u
  have he : (S u).toLp = g := by
    apply Lp.toTemperedDistribution_injective
    beta_reduce
    rw [← (S u).bessel_toDistr_eq_toLp, hact, hg]
  rw [← norm_toLp_eq, he]
  exact hgu

/-- Factoring off the real order costs no additional norm. -/
private theorem exists_besselPotential_of_imaginary_bound (ht : p ≠ ∞)
    {w : ℂ} (hw : w.re ≤ 0) {A : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ : E ↦
      japaneseBracketCpow (w.im * Complex.I) ξ • ContinuousLinearMap.id ℂ X) A) :
    ∃ T : Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E),
      (∀ f, (T f : 𝓢'(E, X)) = fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X))) ∧
        ‖T‖ ≤ A := by
  obtain ⟨S, hact, hS⟩ := h.exists_besselPotentialCLM ht (w := w) 0
  let e := (toLpₗᵢ E X 0 p).symm
  have hr : 0 ≤ 0 - w.re := sub_nonneg.mpr hw
  refine ⟨inclusionLp hr ∘L S ∘L e.toContinuousLinearEquiv.toContinuousLinearMap, fun f ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun f ↦ ?_⟩
  · exact (toTemperedDistribution_inclusionLp hr (S (e f))).trans
      ((hact (e f)).trans (congrArg _ (toDistr_toLpₗᵢ_zero_symm_apply f)))
  · exact (norm_inclusionLp_apply_le hr (S (e f))).trans
      ((S.le_of_opNorm_le hS (e f)).trans_eq (by rw [e.norm_map]))

/-- On one-dimensional ranges the scalar analytic family suffices, without UMD. -/
private theorem continuousOn_and_differentiableOn_besselPotential_compLp
    (hp : 1 < p) (ht : p ≠ ∞)
    {J : ℂ → Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E)}
    (hJ : ∀ w : ℂ, w.re ≤ 0 → ∀ f, (J w f : 𝓢'(E, X)) =
      fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X)))
    (L : ℂ →L[ℂ] X) (g : Lp ℂ p (volume : Measure E)) :
    ContinuousOn (fun w ↦ J w (L.compLp g)) {w | w.re ≤ 0} ∧
      DifferentiableOn ℂ (fun w ↦ J w (L.compLp g)) {w | w.re < 0} := by
  let u := (toLpₗᵢ E ℂ 0 p).symm g
  let T : H^{0, p}(E, ℂ) →L[ℂ] Lp X p (volume : Measure E) :=
    L.compLpL p volume ∘L inclusionLp le_rfl
  have he (w : ℂ) (hw : w.re ≤ 0) :
      J w (L.compLp g) = T (besselPotentialNonposCLM hp ht w u) := by
    apply Lp.toTemperedDistribution_injective
    beta_reduce
    rw [hJ w hw]
    ext φ
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
      Lp.toTemperedDistribution_compLp_apply, toTemperedDistribution_inclusionLp,
      toDistr_besselPotentialNonposCLM hw, u, toDistr_toLpₗᵢ_zero_symm_apply,
      fourierMultiplierCLM_apply_apply]
  exact ⟨(T.continuous.comp_continuousOn (continuousOn_besselPotentialNonposCLM_apply
    (hp := hp) (hp_top := ht) u)).congr he,
    (T.differentiable.comp_differentiableOn (differentiableOn_besselPotentialNonposCLM_apply
      (hp := hp) (hp_top := ht) u)).congr fun w (hw : w.re < 0) ↦ he w hw.le⟩

/-- **Complex powers of the Japanese bracket on UMD spaces.** For `1 < p < ∞`, the
operators `J^w` on Bochner `Lᵖ` are strongly continuous on `re w ≤ 0` and strongly
holomorphic on `re w < 0`. The polynomial norm bound is uniform in the real part.
The action on tempered distributions uniquely specifies each operator on the closed
half-plane. -/
theorem exists_besselPotential_analyticFamily_of_beta_ne_top (hp : 1 < p) (ht : p ≠ ∞)
    (hX : UMD.beta ℝ X p ≠ ∞) :
    ∃ (J : ℂ → Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E)) (C : ℝ≥0),
      (∀ w : ℂ, w.re ≤ 0 → ∀ f, (J w f : 𝓢'(E, X)) =
        fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X))) ∧
      (∀ f, ContinuousOn (fun w ↦ J w f) {w | w.re ≤ 0} ∧
        DifferentiableOn ℂ (fun w ↦ J w f) {w | w.re < 0}) ∧
      ∀ w : ℂ, w.re ≤ 0 → ‖J w‖ ≤ C * (1 + |w.im|) ^ finrank ℝ E := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierBound_add_norm_sq_cpow_mul_I (E := E) hp ht hX
  specialize hC 1 zero_le_one
  simp only [← japaneseBracketCpow_def] at hC
  choose! J hJ hnorm using fun (w : ℂ) (hw : w.re ≤ 0) ↦
    exists_besselPotential_of_imaginary_bound ht hw (hC w.im)
  let B (w : ℂ) := (C : ℝ) * (1 + |w.im|) ^ finrank ℝ E
  have hb (w : ℂ) (hw : w.re ≤ 0) : ‖J w‖ ≤ B w := by
    simpa only [B, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
      Real.norm_eq_abs] using hnorm w hw
  refine ⟨J, C, hJ, ?_, hb⟩
  intro u
  induction u using Lp.induction ht with
  | indicatorConst x hs hμ =>
    simpa only [Lp.simpleFunc.coe_indicatorConst, ContinuousLinearMap.compLp_indicatorConstLp,
      ContinuousLinearMap.toSpanSingleton_apply_one] using
      continuousOn_and_differentiableOn_besselPotential_compLp hp ht hJ
        (ContinuousLinearMap.toSpanSingleton ℂ x) (indicatorConstLp p hs hμ.ne 1)
  | add _ _ _ h₁ h₂ =>
    simp only [map_add]
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  | isClosed =>
    apply isSeqClosed_iff_isClosed.mp
    intro g f hg hf
    have hlim : TendstoLocallyUniformlyOn (fun n w ↦ J w (g n)) (fun w ↦ J w f)
        atTop {w | w.re ≤ 0} := by
      refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z _ ↦ ?_
      have hc : Continuous B := by
        unfold B
        fun_prop
      refine ⟨{w | w.re ≤ 0} ∩ {w | B w < B z + 1}, inter_mem_nhdsWithin _
        (hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (B z)))), ?_⟩
      apply tendstoUniformlyOn_of_norm_sub_le
        (u := fun n ↦ (B z + 1) * ‖g n - f‖)
      · simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul (B z + 1)
      · refine .of_forall fun n w hw ↦ ?_
        rw [← map_sub]
        exact (J w).le_of_opNorm_le ((hb w hw.1).trans hw.2.le) _
    have hi : {w : ℂ | w.re < 0} ⊆ {w | w.re ≤ 0} := by
      simp only [subset_def, mem_ofPred_eq]
      exact fun _ hw ↦ hw.le
    exact ⟨hlim.continuousOn (.of_forall fun n ↦ (hg n).1),
      (hlim.mono hi).differentiableOn
        (.of_forall fun n ↦ (hg n).2) (isOpen_lt Complex.continuous_re continuous_const)⟩

end TauCeti
