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
    have hq := two_le_ofReal_strichartzExponent hα hE hαd
    have hn := two_lt_finrank_of_ofReal_strichartzExponent_eq_two (E := E) hα
    have hqr := two_mul_toReal_inv_ofReal_strichartzExponent_add (E := E) hα.le
    have : (Q).conjExponent.HolderConjugate Q :=
      (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq)).symm
    have : (R).conjExponent.HolderConjugate R :=
      (ENNReal.HolderConjugate.conjExponent (one_le_two.trans (two_lt_ofReal_add_two hα).le)).symm
    exact exists_eLpNorm_eLpNorm_schrodingerRetardedL_le hE hq hn hqr hq hn hqr
  · refine ⟨0, fun _ Φ ↦ le_of_eq_of_le ?_ zero_le⟩
    rcases ofReal_strichartzExponent_eq_zero_or h with hq | hr
    · exact (congrArg (eLpNorm _ · volume) hq).trans (eLpNorm_exponent_zero
        (((schrodingerRetardedL _ _ _ Φ).continuous.aestronglyMeasurable).aemeasurable_eLpNorm_Lp
          .rfl _).aestronglyMeasurable)
    · simp [hr, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]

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
  have hr := two_lt_ofReal_add_two hα
  have hq := hr.trans_le
    (ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff hα hE).2 hd))
  have hn : Q = 2 → 2 < finrank ℝ E := fun h ↦ (hq.ne' h).elim
  have hqr := two_mul_toReal_inv_ofReal_strichartzExponent_add (E := E) hα.le
  have : (Q).conjExponent.HolderConjugate Q :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq.le)).symm
  have : (R).conjExponent.HolderConjugate R :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hr.le)).symm
  constructor
  · intro hu S hS
    have hc : ContinuousOn u (Ioc 0 S) :=
      hu.continuousOn.mono fun _ ht ↦ ⟨ht.1.le, ht.2.trans_lt hS⟩
    have hmix := hu.eLpNorm_eLpNorm_lt_top S hS
    rw [restrict_Ico_eq_restrict_Ioc] at hmix
    obtain ⟨Φ, hΦ⟩ := exists_ae_eq_powerNonlinearity μ hα hE hd
      (fun _ ↦ measure_ne_top _ _) (hc.aestronglyMeasurable measurableSet_Ioc) hmix
    exact ⟨Φ, hΦ, hu.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL
      hE hq.le hn hqr hS measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
      Subset.rfl hΦ⟩
  · intro h
    refine isNLSSolution_of_exists_duhamel hE hq.le hn hqr ?_ h
    intro S hS
    obtain ⟨Φ, -, heq⟩ := h S hS
    obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
      (p₁ := (Q).conjExponent) (r₁' := (R).conjExponent) hE hq.le hn hqr hq.le hn hqr
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) ((eLpNorm_mono_measure _
      Measure.restrict_le_self).trans_lt ((hC (u 0) measurableSet_Ioc Φ).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
          ⟨eNorm_lt_top, eNorm_lt_top⟩))))
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [heq (Ico_subset_Icc_self ht)]

end TauCeti
