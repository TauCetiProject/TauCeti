/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.PhaseGroup
public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.PDE.Strichartz.LittlewoodPaley
import TauCeti.Analysis.PDE.Strichartz.Realization
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.Analysis.PDE.Wave.TimeExponentTwo

/-!
# Strichartz estimates for the half-wave evolution of homogeneous Sobolev and Besov data

On a real inner product space `E` of dimension `n` let `D = √(-Δ)`, and let `W±(t) = exp(±itD)` be
the half-wave propagators. For a wave-admissible pair `(q, r)`, `2 / q + (n - 1) / r ≤ (n - 1) / 2`,
with scaling-critical regularity `γ = n / 2 - n / r - 1 / q`, this file proves the Strichartz
estimates on the whole time line with data in the completed homogeneous spaces,

* `‖W±(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot H^γ}` for `f ∈ \dot H^γ = \dot B^γ_{2,2}` and `r < ∞`;
* `‖W±(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot B^γ_{2,1}}` for `f ∈ \dot B^γ_{2,1}` and `r ≤ ∞`.

The time exponents are `2 ≤ q ≤ ∞`. For `q = 2` the dimension is at least four, which for `r < ∞`
follows from admissibility, and the endpoint `r = 2(n - 1) / (n - 3)` is included. For `q = ∞` the
bounds hold at every time, and the evolution is continuous in time with values in `L^r`; the pair
`(∞, ∞)`, where `γ = n / 2`, is included for data in `\dot B^γ_{2,1}`. It is not claimed for data in
`\dot H^{n/2}`, which does not embed in `L^∞`.

The data are tempered distributions modulo those with spectrum at the origin, not `L²` functions.
The propagators act on these classes through the Littlewood–Paley blocks
(`TauCeti.HomogeneousBesovSpace.halfWavePropagator`), as a strongly continuous group of isometries;
in particular `‖W±(t) f‖ = ‖f‖` in `\dot H^γ` (`TauCeti.HomogeneousBesovSpace.phasePropagator_add`,
`TauCeti.HomogeneousBesovSpace.norm_phasePropagator_apply` and
`TauCeti.HomogeneousBesovSpace.continuous_phasePropagator_apply`). Since `γ ≤ n / 2`, the class
`W±(t) f` is realised by one tempered distribution without low-frequency part
(`TauCeti.HomogeneousBesovSpace.realizationQuotientL`). The theorems state that this distribution
is an `L^r` function `U(t)`, and bound `‖U‖_{L^q_t L^r_x}`. For data that are `L²` functions it is
the evolution in `L²`
(`TauCeti.HomogeneousBesovSpace.realizationQuotientL_phasePropagator_mk_of_toDistr_eq`).

## Main declarations

* `TauCeti.HomogeneousBesovSpace.halfWavePropagator`: the half-wave propagator on the classes of
  `\dot B^s_{2,b}`.
* In the `ContDiffBump` namespace, for data in `\dot H^γ`:
  `exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le_sq` for `2 ≤ q < ∞`, its
  counterpart `exists_realizationQuotientL_halfWavePropagator_neg_eq_and_eLpNorm_le_sq` for `W₋`,
  and `exists_continuous_realizationQuotientL_halfWavePropagator_eq_and_le_sq` for `q = ∞`.
* In the same namespace, for data in `\dot B^γ_{2,1}`:
  `exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le` for `2 ≤ q < ∞`, its
  counterpart `exists_realizationQuotientL_halfWavePropagator_neg_eq_and_eLpNorm_le` for `W₋`, and
  `exists_continuous_realizationQuotientL_halfWavePropagator_eq_and_le` for `q = ∞`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti.HomogeneousBesovSpace

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r b : ℝ≥0∞}

/-- The regularity `γ = n / 2 - n / r - 1 / q` of a pair with `q < ∞` is below `n / 2`, so the
classes of `\dot B^γ_{2,b}` are realised in `𝓢'_h` for every `b`. -/
theorem realizationCondition_two_sub_sub_inv {q : ℝ≥0} (hq : q ≠ 0) :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 b := by
  have hq' : 0 < (q : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hq)
  have h : 0 ≤ (Module.finrank ℝ E : ℝ) * (r⁻¹).toReal := by positivity
  refine .inl ?_
  rw [ENNReal.toReal_ofNat, ← div_eq_mul_inv]
  linarith

/-- The regularity `γ = n / 2 - n / r` of a pair `(∞, r)` is at most `n / 2`, so the classes of
`\dot B^γ_{2,1}` are realised in `𝓢'_h`. -/
theorem realizationCondition_two_sub_one :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal) 2 1 :=
  realizationCondition_two_of_le (sub_le_self _ (by positivity)) le_rfl

/-- In positive dimension the regularity `γ = n / 2 - n / r` of a pair `(∞, r)` with `0 < r < ∞` is
below `n / 2`, so the classes of `\dot B^γ_{2,b}` are realised in `𝓢'_h` for every `b`. -/
theorem realizationCondition_two_sub [Nontrivial E] [FiniteDimensional ℝ E] (hr0 : r ≠ 0)
    (hr : r ≠ ∞) :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal) 2 b := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have h := mul_pos hn (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hr) (ENNReal.inv_ne_top.2 hr0))
  refine .inl ?_
  rw [ENNReal.toReal_ofNat, ← div_eq_mul_inv]
  linarith

end Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The half-wave propagator** `W₊(t) = exp(itD)`, `D = √(-Δ)`, on the classes of `\dot B^s_{2,b}`
modulo distributions with spectrum at the origin, and in particular on `\dot H^s = \dot B^s_{2,2}`.
It applies the half-wave propagator of `L²` to every Littlewood–Paley block. The backward propagator
`W₋(t) = exp(-itD)` is `W₊(-t)`. -/
abbrev halfWavePropagator (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : E)) (s : ℝ) (b : ℝ≥0∞) [Fact (1 ≤ b)] (t : ℝ) :
    SeparationQuotient (HomogeneousBesovSpace F φ s 2 b) →L[ℂ]
      SeparationQuotient (HomogeneousBesovSpace F φ s 2 b) :=
  phasePropagator F φ s b sqrtNegLaplacianSymbol t

end TauCeti.HomogeneousBesovSpace

namespace ContDiffBump

open TauCeti TauCeti.HomogeneousBesovSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E)) {r : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A wave-admissible pair `(2, r)` with `1 ≤ r < ∞` exists only in dimension at least four. -/
private theorem three_lt_finrank_of_waveAdmissible [Fact (1 ≤ r)]
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr_top : r ≠ ∞) : 3 < Module.finrank ℝ E := by
  have h1 : 1 ≤ r := Fact.out
  have hpos : 0 < (r⁻¹).toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hr_top)
    (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le h1).ne')
  have hle : (r⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 h1)
  by_contra! h
  have h3 : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast h
  nlinarith

/-- Reflecting time turns a bound for a realised evolution `x(t)` into one for `x(-t)`. -/
private theorem exists_eq_and_eLpNorm_le_neg [Fact (1 ≤ r)] {q B : ℝ≥0∞}
    (hB : B ≠ ∞) {T : ℝ → 𝓢'(E, ℂ)}
    (h : ∃ U : ℝ → Lp ℂ r (volume : Measure E),
      (∀ᵐ t, T t = U t) ∧ eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ B) :
    ∃ U : ℝ → Lp ℂ r (volume : Measure E),
      (∀ᵐ t, T (-t) = U t) ∧ eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ B := by
  obtain ⟨U, hU, hle⟩ := h
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hmeas : AEStronglyMeasurable (fun t ↦ ‖U t‖ₑ) (volume : Measure ℝ) := by
    by_contra hm
    exact (hle.trans_lt hB.lt_top).ne (eLpNorm_of_not_aestronglyMeasurable hm)
  exact ⟨fun t ↦ U (-t), hneg.quasiMeasurePreserving.ae hU,
    (eLpNorm_comp_measurePreserving hmeas hneg).trans_le hle⟩

/-! ### Data in `\dot H^γ` -/

/-- **The Strichartz estimate for the half-wave evolution of data in `\dot H^γ`.** Let `E` be
nontrivial of dimension `n`, let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`,
with `2 ≤ q < ∞` and `1 ≤ r < ∞`, and let `γ = n / 2 - n / r - 1 / q`. There is `C` such that for
every `f ∈ \dot H^γ = \dot B^γ_{2,2}`, modulo distributions with spectrum at the origin, the
realisation of `W₊(t) f` in `𝓢'_h` is an `L^r` function for almost every `t ∈ ℝ`, and

`‖W₊(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`.

For `q = 2` the hypotheses force `n ≥ 4`, and the endpoint `r = 2(n - 1) / (n - 3)` is included. -/
theorem exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le_sq [Nontrivial E]
    [Fact (1 ≤ r)] {q : ℝ≥0} (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 2),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, realizationQuotientL
          (realizationCondition_two_sub_sub_inv (two_pos.trans_le hq).ne')
            (halfWavePropagator ℂ φ _ 2 t f) = U t) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ := by
  simp only [HomogeneousBesovSpace.halfWavePropagator, HomogeneousBesovSpace.phasePropagator_def]
  refine φ.exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le_of_le_tsum_sq_rpow
    (F := ℂ) (q := q) (r := r) (by exact_mod_cast one_le_two.trans hq) _
    (fun t ↦ (memLp_phaseSymbol sqrtNegLaplacianSymbol t).toLp _) (fun f ↦ ?_) ?_
  · simpa only [← TauCeti.phasePropagator_def] using
      (continuous_phasePropagator_apply _ f).aestronglyMeasurable
  simp only [← TauCeti.phasePropagator_def]
  rcases hq.lt_or_eq with hq | rfl
  · exact φ.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hq hqr hr
  · simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, div_self (two_ne_zero (α := ℝ))] at hqr ⊢
    exact φ.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow_of_le_endpoint
      (three_lt_finrank_of_waveAdmissible hqr hr) hqr hr

/-- **The Strichartz estimate for the backward half-wave evolution of data in `\dot H^γ`.** Under
the hypotheses of
`ContDiffBump.exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le_sq`, for
`W₋(t) = W₊(-t)` there is `C` such that for every `f ∈ \dot H^γ`,
`‖W₋(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`. -/
theorem exists_realizationQuotientL_halfWavePropagator_neg_eq_and_eLpNorm_le_sq [Nontrivial E]
    [Fact (1 ≤ r)] {q : ℝ≥0} (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 2),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, realizationQuotientL
          (realizationCondition_two_sub_sub_inv (two_pos.trans_le hq).ne')
            (halfWavePropagator ℂ φ _ 2 (-t) f) = U t) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ :=
    φ.exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le_sq hq hqr hr
  exact ⟨C, fun f ↦ exists_eq_and_eLpNorm_le_neg
    (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hC f)⟩

/-- **The half-wave evolution of data in `\dot H^γ` at the pairs `(∞, r)`.** Let `E` be nontrivial
of dimension `n`, let `2 ≤ r < ∞` and let `γ = n / 2 - n / r`. There is `C` such that for every
`f ∈ \dot H^γ = \dot B^γ_{2,2}`, modulo distributions with spectrum at the origin, the realisation
of `W₊(t) f` in `𝓢'_h` is an `L^r` function at every time `t ∈ ℝ`, continuous in `t` with values in
`L^r`, and `‖W₊(t) f‖_r ≤ C ‖f‖_{\dot H^γ}`. Since `t` ranges over `ℝ`, this covers
`W₋(t) = W₊(-t)`, and `t = 0` is the Sobolev embedding of `\dot H^γ` in `L^r`. -/
theorem exists_continuous_realizationQuotientL_halfWavePropagator_eq_and_le_sq [Nontrivial E]
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal) 2 2),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        (∀ t, realizationQuotientL (realizationCondition_two_sub (two_pos.trans_le hr2).ne' hr)
          (halfWavePropagator ℂ φ _ 2 t f) = U t) ∧
        ∀ t, ‖U t‖ₑ ≤ C * ‖f‖ₑ := by
  simp only [HomogeneousBesovSpace.halfWavePropagator, HomogeneousBesovSpace.phasePropagator_def]
  refine
    φ.exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le_of_le_tsum_sq_rpow
      (F := ℂ) (r := r) _ (fun t ↦ (memLp_phaseSymbol sqrtNegLaplacianSymbol t).toLp _) ?_
      fun j m hm f t₀ ↦ ?_
  · simpa only [← TauCeti.phasePropagator_def] using
      φ.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le hr2 hr _
        (fun t ↦ TauCeti.halfWavePropagator ℂ t)
        (fun t n x ↦ (fourierMultiplierCLM_halfWavePropagator_apply t n x).symm)
        (φ.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le hr2)
  · simpa only [← TauCeti.phasePropagator_def,
      ← fourierMultiplierCLM_halfWavePropagator_apply] using
      φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
        (continuous_phasePropagator_apply _ f) t₀

/-! ### Data in `\dot B^γ_{2,1}` -/

/-- **The Strichartz estimate for the half-wave evolution of data in `\dot B^γ_{2,1}`.** Let `E`
have dimension `n`, let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with
`2 ≤ q < ∞` and `1 ≤ r ≤ ∞`, where `q = 2` only in dimension `n ≥ 4`, and let
`γ = n / 2 - n / r - 1 / q`. There is `C` such that for every `f ∈ \dot B^γ_{2,1}`, modulo
distributions with spectrum at the origin, the realisation of `W₊(t) f` in `𝓢'_h` is an `L^r`
function for almost every `t ∈ ℝ`, and

`‖W₊(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot B^γ_{2,1}}`.

The exponent `r = ∞` is included. -/
theorem exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le [Fact (1 ≤ r)] {q : ℝ≥0}
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hq2 : q = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 1),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, realizationQuotientL
          (realizationCondition_two_sub_sub_inv (two_pos.trans_le hq).ne')
            (halfWavePropagator ℂ φ _ 1 t f) = U t) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ := by
  simp only [HomogeneousBesovSpace.halfWavePropagator, HomogeneousBesovSpace.phasePropagator_def]
  refine φ.exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le
    (F := ℂ) (q := q) (r := r) (by exact_mod_cast one_le_two.trans hq) _
    (fun t ↦ (memLp_phaseSymbol sqrtNegLaplacianSymbol t).toLp _) (fun f ↦ ?_) ?_
  · simpa only [← TauCeti.phasePropagator_def] using
      (continuous_phasePropagator_apply _ f).aestronglyMeasurable
  simp only [← TauCeti.phasePropagator_def]
  rcases hq.lt_or_eq with hq | rfl
  · exact φ.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le hq
      (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr
  · simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, div_self (two_ne_zero (α := ℝ))] at hqr ⊢
    exact φ.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le_of_le_endpoint
      (hq2 rfl) hqr

/-- **The Strichartz estimate for the backward half-wave evolution of data in `\dot B^γ_{2,1}`.**
Under the hypotheses of
`ContDiffBump.exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le`, for
`W₋(t) = W₊(-t)` there is `C` such that for every `f ∈ \dot B^γ_{2,1}`,
`‖W₋(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot B^γ_{2,1}}`. -/
theorem exists_realizationQuotientL_halfWavePropagator_neg_eq_and_eLpNorm_le [Fact (1 ≤ r)]
    {q : ℝ≥0} (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hq2 : q = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 1),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, realizationQuotientL
          (realizationCondition_two_sub_sub_inv (two_pos.trans_le hq).ne')
            (halfWavePropagator ℂ φ _ 1 (-t) f) = U t) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ :=
    φ.exists_realizationQuotientL_halfWavePropagator_eq_and_eLpNorm_le hq hqr hq2
  exact ⟨C, fun f ↦ exists_eq_and_eLpNorm_le_neg
    (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hC f)⟩

/-- **The half-wave evolution of data in `\dot B^γ_{2,1}` at the pairs `(∞, r)`.** Let `E` have
dimension `n`, let `2 ≤ r ≤ ∞` and let `γ = n / 2 - n / r`. There is `C` such that for every
`f ∈ \dot B^γ_{2,1}`, modulo distributions with spectrum at the origin, the realisation of
`W₊(t) f` in `𝓢'_h` is an `L^r` function at every time `t ∈ ℝ`, continuous in `t` with values in
`L^r`, and `‖W₊(t) f‖_r ≤ C ‖f‖_{\dot B^γ_{2,1}}`. The pair `(∞, ∞)` is included, with
`γ = n / 2`. Since `t` ranges over `ℝ`, this covers `W₋(t) = W₊(-t)`. -/
theorem exists_continuous_realizationQuotientL_halfWavePropagator_eq_and_le [Fact (1 ≤ r)]
    (hr2 : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ f : SeparationQuotient (HomogeneousBesovSpace ℂ φ
        ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal) 2 1),
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        (∀ t, realizationQuotientL realizationCondition_two_sub_one
          (halfWavePropagator ℂ φ _ 1 t f) = U t) ∧
        ∀ t, ‖U t‖ₑ ≤ C * ‖f‖ₑ := by
  simp only [HomogeneousBesovSpace.halfWavePropagator, HomogeneousBesovSpace.phasePropagator_def]
  refine φ.exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le (F := ℂ) (r := r) _
    (fun t ↦ (memLp_phaseSymbol sqrtNegLaplacianSymbol t).toLp _) ?_ fun j m hm f t₀ ↦ ?_
  · simpa only [← TauCeti.phasePropagator_def] using
      φ.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le hr2
  · simpa only [← TauCeti.phasePropagator_def,
      ← fourierMultiplierCLM_halfWavePropagator_apply] using
      φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
        (continuous_phasePropagator_apply _ f) t₀

end ContDiffBump
