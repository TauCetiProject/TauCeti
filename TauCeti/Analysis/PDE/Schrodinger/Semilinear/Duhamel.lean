/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Forcing
public import TauCeti.Analysis.PDE.Schrodinger.DualForcing
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional

/-!
# Duhamel's formula for the nonlinear Schrödinger equation

For the power nonlinearity `g(z) = μ|z|^α z`, Duhamel's formula reads

`u(t) = S(t)u(0) - i ∫₀ᵗ S(t-s)g(u(s)) ds`.

Here `S` is the free Schrödinger group and the integral is `TauCeti.schrodingerRetardedL`.
The forcing need only belong to a dual Strichartz space. We use a representative on each
`(0, S]` with `S < T`, so no integrability up to the possible blow-up time `T` is required.

* `TauCeti.IsNLSSolution.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL`
  identifies the solution on `[0, S]` for any such representative.
* `TauCeti.isNLSSolution_iff_duhamel` characterizes solutions by the integral equation
  in the class with locally finite Strichartz norm.
* `TauCeti.isNLSSolution_iff_exists_duhamel_of_mul_le_four` needs no separate regularity
  hypotheses on the curve. For `α > 0`, `d ≥ 1` and `dα ≤ 4`, a solution supplies the forcing
  by the power estimate. Conversely the integral equation supplies continuity and the mixed norm
  bound.
* `TauCeti.exists_eLpNorm_eLpNorm_schrodingerRetardedL_strichartzExponent_le` is the retarded
  Strichartz estimate at the pair `(q, α + 2)` for `(d - 2)α ≤ 4`, with forcing in the dual space.
  `TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sub_le` is
  the resulting estimate for the difference of two Duhamel formulas with the same initial value.
* `TauCeti.eq_and_isNLSSolution_of_ae_eq_powerNonlinearity`: Duhamel's formula on `(0, T]` with a
  forcing that represents its own nonlinearity is a solution on `[0, T)`.

The equivalence uses the linear weak formulation and uniqueness theorems of
`TauCeti.Analysis.PDE.Schrodinger.DualForcing`.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Proposition 3.1.3 and Lemma 4.2.8.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS
open scoped ENNReal NNReal InnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α T S : ℝ} {u : ℝ → Lp ℂ 2 (volume : Measure E)}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

section Dual

variable {p r' : ℝ≥0∞} [Fact (1 ≤ r')]

/-- In the weak equation one can pair the dual forcing with the test function using
the pointwise power nonlinearity on every initial subinterval. -/
private theorem setIntegral_integral_inner_eq_of_ae_eq_powerNonlinearity
    {I : Set ℝ} (hSI : Ioc 0 S ⊆ I)
    {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x))
    (φ : 𝓢(E, ℂ)) {t : ℝ} (ht : t ≤ S) :
    (∫ s in Ioc 0 t, (∫ x, ⟪φ x, Φ s x⟫_ℂ) ∂volume.restrict I) =
      ∫ s in Ioc 0 t, ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) (u s x)⟫_ℂ := by
  have hsub : Ioc 0 t ⊆ Ioc 0 S := Ioc_subset_Ioc_right ht
  rw [Measure.restrict_restrict_of_subset (hsub.trans hSI)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hΦ] with s hs
  exact integral_congr_ae (hs.mono fun x hx ↦ congrArg (inner ℂ (φ x)) hx)

variable {q r : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] [r'.HolderConjugate r]

/-- **Duhamel's formula for a solution.** If `Φ` represents the nonlinearity in the
dual of an admissible pair on `(0, S]`, the retarded integral computed from `Φ` gives
the solution at every time in `[0, S]`. The forcing may be defined on any measurable
set `I` between `(0, S]` and `[0, ∞)`. -/
theorem IsNLSSolution.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL
    (hu : IsNLSSolution μ α T u) (hE : 0 < finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
    (hS : S < T) {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ici 0) (hSI : Ioc 0 S ⊆ I)
    {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) :
    EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0) -
      Complex.I • schrodingerRetardedL p r' I Φ t) (Icc 0 S) := by
  have hsub : Icc 0 S ⊆ Ico 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hS⟩
  refine eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq
    hE hq hn hqr hI hI₀ (u 0) Φ (hu.continuousOn.mono hsub) fun φ t ht ↦ ?_
  rw [setIntegral_integral_inner_eq_of_ae_eq_powerNonlinearity hSI hΦ φ ht.2]
  exact hu.inner_toLp_eq φ t (hsub ht)

/-- **From Duhamel to the weak formulation.** A curve of locally finite mixed norm is
a solution if, on every compact initial interval, it is given by Duhamel's formula
with a dual Strichartz representative of its nonlinearity. In particular continuity
in `L²` follows from the formula. -/
theorem isNLSSolution_of_exists_duhamel (hE : 0 < finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
    (hu : ∀ S < T, eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q
      (volume.restrict (Ico 0 S)) < ∞)
    (h : ∀ S < T, ∃ Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ioc 0 S)),
      (∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
        Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) ∧
      EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0) -
        Complex.I • schrodingerRetardedL p r' (Ioc 0 S) Φ t) (Icc 0 S)) :
    IsNLSSolution μ α T u := by
  refine ⟨fun t ht ↦ ?_, hu, fun φ t ht ↦ ?_⟩
  · obtain ⟨S, htS, hS⟩ := exists_between ht.2
    obtain ⟨Φ, -, heq⟩ := h S hS
    have hc := (continuous_phasePropagator_apply laplacianSymbol (u 0)).sub
      ((schrodingerRetardedL p r' (Ioc 0 S) Φ).continuous.const_smul Complex.I)
    have huS : ContinuousOn u (Icc 0 S) := hc.continuousOn.congr heq
    refine (huS t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds htS))
      (fun _ hs ↦ ⟨hs.1.1, hs.2⟩)
  · obtain ⟨Φ, hΦ, heq⟩ := h t ht.2
    have hlin := inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL
      hE hq hn hqr measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
      (u 0) Φ φ ht.1
    rw [setIntegral_integral_inner_eq_of_ae_eq_powerNonlinearity Subset.rfl hΦ φ le_rfl] at hlin
    rw [heq ⟨ht.1, le_rfl⟩, hlin]
    congr 3
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [heq (Ioc_subset_Icc_self hs)]

/-- **Duhamel's formula has finite Strichartz norm.** For `α > 0`, `d ≥ 1` and `(d - 2)α ≤ 4`, the
curve `S(t) f - i ∫_{s < t} S(t - s) (1_I Φ)(s) ds` lies in `L^q(ℝ; L^{α+2})`, `q = 4(α + 2)/(dα)`,
for every `f ∈ L²` and every forcing `Φ` in the dual of an admissible pair. -/
theorem eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_lt_top
    (hα : 0 < α) (hE : 0 < finrank ℝ E) (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
    {I : Set ℝ} (hI : MeasurableSet I) (f : Lp ℂ 2 (volume : Measure E))
    (Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)) :
    eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f -
      Complex.I • schrodingerRetardedL p r' I Φ t : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
        R volume) Q volume < ∞ := by
  obtain ⟨hq', hn', hqr', -, -⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
    (p₁ := p) (r₁' := r') hE hq' hn' hqr' hq hn hqr
  exact (hC f hI Φ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by finiteness))

/-- **Duhamel's formula with a self-consistent forcing is a solution.** Let `α > 0`, `d ≥ 1` and
`(d - 2)α ≤ 4`. If `Φ`, in the dual of an admissible pair, represents on `(0, T]` the nonlinearity
of `u(t) = S(t) u₀ - i ∫₀ᵗ S(t - s) Φ(s) ds`, then `u(0) = u₀` and `u` is a solution on `[0, T)`.
This is the form in which a fixed point of the Duhamel map gives a solution. -/
theorem eq_and_isNLSSolution_of_ae_eq_powerNonlinearity
    (hα : 0 < α) (hE : 0 < finrank ℝ E) (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
    (u₀ : Lp ℂ 2 (volume : Measure E))
    (Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ioc 0 T)))
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) ((schrodingerPropagator ℂ s u₀ -
        Complex.I • schrodingerRetardedL p r' (Ioc 0 T) Φ s : Lp ℂ 2 (volume : Measure E)) x)) :
    schrodingerPropagator ℂ 0 u₀ - Complex.I • schrodingerRetardedL p r' (Ioc 0 T) Φ 0 = u₀ ∧
      IsNLSSolution μ α T (fun t ↦ schrodingerPropagator ℂ t u₀ -
        Complex.I • schrodingerRetardedL p r' (Ioc 0 T) Φ t) := by
  have hI0 : Ioc (0 : ℝ) T ⊆ Ici 0 := Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self
  have h0 : schrodingerPropagator ℂ 0 u₀ -
      Complex.I • schrodingerRetardedL p r' (Ioc 0 T) Φ 0 = u₀ := by
    simp [schrodingerRetardedL_apply_zero hE hq hn hqr measurableSet_Ioc hI0]
  refine ⟨h0, ((continuous_phasePropagator_apply laplacianSymbol u₀).sub
    ((schrodingerRetardedL _ _ _ Φ).continuous.const_smul Complex.I)).continuousOn,
    fun T' _ ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
      (eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_lt_top hα hE hαd
        hq hn hqr measurableSet_Ioc u₀ Φ), fun φ t ht ↦ ?_⟩
  rw [h0, inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL hE hq hn hqr
    measurableSet_Ioc hI0 u₀ Φ φ ht.1,
    setIntegral_integral_inner_eq_of_ae_eq_powerNonlinearity Subset.rfl hΦ φ ht.2.le]

/-- **Duhamel characterization with given forcing.** Fix a representative of `g(u)`
in the dual of an admissible pair on each `(0, S]` with `S < T`. In the local Strichartz
class the weak equation and the integral equation are equivalent. -/
theorem isNLSSolution_iff_duhamel (hE : 0 < finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
    (hu : ∀ S < T, eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q
      (volume.restrict (Ico 0 S)) < ∞)
    (Φ : ∀ S, S < T → Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ioc 0 S)))
    (hΦ : ∀ S (hS : S < T), ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
      Φ S hS s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) :
    IsNLSSolution μ α T u ↔ ∀ S (hS : S < T),
      EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0) -
        Complex.I • schrodingerRetardedL p r' (Ioc 0 S) (Φ S hS) t) (Icc 0 S) :=
  ⟨fun h S hS ↦ h.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL
      hE hq hn hqr hS measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
      Subset.rfl (hΦ S hS),
    fun h ↦ isNLSSolution_of_exists_duhamel hE hq hn hqr hu fun S hS ↦
      ⟨Φ S hS, hΦ S hS, h S hS⟩⟩

end Dual

/-! ### The retarded estimate in the exponents of the nonlinear Schrödinger equation -/

/-- **The retarded Strichartz estimate in the exponents of the nonlinear Schrödinger equation.**
For `(d - 2)α ≤ 4` there is `C` such that for every time set `I` and every forcing `Φ` in the
Strichartz space on `I` dual to `(q, α + 2)`, with `q = 4(α + 2)/(dα)`,

`‖t ↦ ∫_{s < t} S(t - s) (1_I Φ)(s) ds‖_{L^q(ℝ; L^{α+2})} ≤ C ‖Φ‖`.

For `α > 0` and `d ≥ 1` this is the estimate at the admissible pair `(q, α + 2)`; otherwise one of
the exponents is `0` and the left-hand side vanishes. -/
theorem exists_eLpNorm_eLpNorm_schrodingerRetardedL_strichartzExponent_le
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm (schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t)
          R volume) Q volume ≤ C * ‖Φ‖ₑ := by
  by_cases h : 0 < α ∧ 0 < finrank ℝ E
  · obtain ⟨hα, hE⟩ := h
    obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
    exact exists_eLpNorm_eLpNorm_schrodingerRetardedL_le hE hq hn hqr hq hn hqr
  · refine ⟨0, fun _ Φ ↦ le_of_eq_of_le ?_ zero_le⟩
    rcases ofReal_strichartzExponent_eq_zero_or h with hq | hr
    · exact (congrArg (eLpNorm _ · volume) hq).trans (eLpNorm_exponent_zero
        (((schrodingerRetardedL _ _ _ Φ).continuous.aestronglyMeasurable).aemeasurable_eLpNorm_Lp
          .rfl _).aestronglyMeasurable)
    · simp [hr, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]

/-- **The Strichartz estimate for the difference of two Duhamel formulas.** For `(d - 2)α ≤ 4`
there is `C` such that two curves `S(t) f - i ∫_{s < t} S(t - s) (1_I Φ)(s) ds` with the same
initial value `f` and with forcings `Φ` and `Ψ` in the Strichartz space on `I` dual to
`(q, α + 2)`, `q = 4(α + 2)/(dα)`, differ in `L^q(ℝ; L^{α+2})` by at most `C ‖Φ - Ψ‖`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sub_le
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I → ∀ (f : Lp ℂ 2 (volume : Measure E))
      (Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict I)),
      eLpNorm (fun t ↦ eLpNorm (((schrodingerPropagator ℂ t f -
          Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t) -
        (schrodingerPropagator ℂ t f -
          Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Ψ t) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) R volume) Q volume ≤ C * ‖Φ - Ψ‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerRetardedL_strichartzExponent_le hαd
  refine ⟨C, fun {I} hI f Φ Ψ ↦ ?_⟩
  -- The difference is the retarded integral of the forcing `-i (Φ - Ψ)`.
  have hsub (t : ℝ) : (schrodingerPropagator ℂ t f -
        Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t) -
      (schrodingerPropagator ℂ t f -
        Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Ψ t) =
      schrodingerRetardedL (Q).conjExponent (R).conjExponent I (-Complex.I • (Φ - Ψ)) t := by
    simp only [neg_smul, smul_sub, map_neg, map_sub, map_smul, FunLike.coe_neg, FunLike.coe_sub,
      FunLike.coe_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply]
    abel
  simp_rw [hsub]
  exact (hC hI _).trans_eq (by simp [eNorm_eq_nnNorm, nnNorm_smul])

/-! ### The mass-subcritical and mass-critical cases -/

/-- **Duhamel characterization up to the mass-critical power.** For `dα ≤ 4`, a curve
is a solution exactly when it satisfies the integral equation on every shorter closed
interval, with its nonlinearity in the Strichartz space dual to `(q, α + 2)`.
Both the continuity and the local Strichartz bound on the curve follow from this condition. -/
theorem isNLSSolution_iff_exists_duhamel_of_mul_le_four
    (hα : 0 < α) (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) :
    IsNLSSolution μ α T u ↔ ∀ S < T,
      ∃ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
          (volume.restrict (Ioc 0 S)),
        (∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
          Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) ∧
        EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0) -
          Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent (Ioc 0 S) Φ t)
          (Icc 0 S) := by
  have hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4 := by nlinarith
  obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  constructor
  · intro hu S hS
    obtain ⟨Φ, hΦ⟩ := hu.exists_ae_eq_powerNonlinearity hα hE hd hS
    exact ⟨Φ, hΦ, hu.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL
      hE hq hn hqr hS measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
      Subset.rfl hΦ⟩
  · intro h
    refine isNLSSolution_of_exists_duhamel hE hq hn hqr ?_ h
    intro S hS
    obtain ⟨Φ, -, heq⟩ := h S hS
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) ((eLpNorm_mono_measure _
      Measure.restrict_le_self).trans_lt
        (eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_lt_top hα hE hαd
          hq hn hqr measurableSet_Ioc (u 0) Φ))
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [heq (Ico_subset_Icc_self ht)]

end TauCeti
