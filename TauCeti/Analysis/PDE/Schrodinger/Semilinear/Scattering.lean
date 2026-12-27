/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Scattering
public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Solution
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Forcing
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Order.Interval.Basic

/-!
# Forward scattering for the nonlinear Schrödinger equation

Let `u` solve `i∂ₜu + Δu = g(u)` with `g(z) = μ|z|^α z`. Write `S(t) = exp(itΔ)`.
When `g(u)` lies in the dual of an admissible Strichartz space on the positive half-line,
the profile `S(-t)u(t)` converges in `L²` to

`u₊ = u(0) - i ∫₀^∞ S(-s)g(u(s)) ds`.

The integral here is `TauCeti.schrodingerProfileIntegralL`. The same formula with the
integral cut off at `t` gives the profile at each finite time. Thus the part of the forcing
after `t` controls the error in approximating `u(t)` by `S(t)u₊`.

At the mass-critical power `dα = 4`, finiteness of the single space-time integral
`∫₀^∞ ∫ |u|^{α+2}` suffices. This yields scattering once a global solution with finite
critical norm has been constructed, without a separate smallness hypothesis.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, AMS, 2003, §7.1.
* R. Killip and M. Visan, *Nonlinear Schrödinger equations at critical regularity*,
  Clay Mathematics Proceedings 17 (2013), Theorem 3.4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module Filter NLS
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α T : ℝ} {u : ℝ → Lp ℂ 2 (volume : Measure E)}

section Dual

variable {p q r' r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r')] [p.HolderConjugate q]
  [r'.HolderConjugate r] (hE : 0 < finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < finrank ℝ E)
  (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)

include hE hq hn hqr in
/-- **Duhamel's formula for the profile** of an NLS solution at time `t`. A representative
on a measurable time set between `(0,t]` and `[0,∞)` need agree with the nonlinearity
only on `(0,t]`. -/
theorem IsNLSSolution.schrodingerPropagator_neg_eq (hu : IsNLSSolution μ α T u)
    {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ici 0)
    {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)}
    {t : ℝ} (ht : t ∈ Ico 0 T) (htI : Ioc 0 t ⊆ I)
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) :
    schrodingerPropagator ℂ (-t) (u t) = u 0 - Complex.I •
      schrodingerProfileIntegralL p r' hE hq hn hqr hI
        (Lp.indicatorMultiplication ℂ p (measurableSet_Iio (a := t)) Φ) := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have heq : EqOn u (fun s ↦ schrodingerPropagator ℂ s (u 0) -
      Complex.I • schrodingerRetardedL p r' I Φ s) (Icc 0 t) := by
    refine eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq
      hE hq hn hqr hI hI₀ (u 0) Φ (hu.continuousOn.mono hsub) fun φ s hs ↦ ?_
    have hsI := (Ioc_subset_Ioc_right hs.2).trans htI
    rw [hu.inner_toLp_eq φ s (hsub hs), Measure.restrict_restrict_of_subset hsI]
    congr 3
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hΦ]
      with a ha
    exact integral_congr_ae (ha.mono fun x hx ↦ congrArg (inner ℂ (φ x)) hx.symm)
  rw [heq ⟨ht.1, le_rfl⟩, map_sub, map_smul,
    schrodingerPropagator_neg_schrodingerRetardedL hE hq hn hqr hI]
  simp only [schrodingerPropagator_def, phasePropagator_neg_apply_phasePropagator_apply]

variable {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ici 0))}
  (hΦ : ∀ᵐ s ∂volume.restrict (Ici 0), ∀ᵐ x ∂volume,
    Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x))

include hE hq hn hqr hΦ in
/-- **Forward scattering in `L²`** for a global solution whose nonlinearity belongs to a
dual Strichartz space. The limit state is the initial datum minus `i` times the profile
integral of the nonlinearity. -/
theorem tendsto_schrodingerPropagator_neg_of_ae_eq_powerNonlinearity
    (hu : ∀ T, IsNLSSolution μ α T u) :
    Tendsto (fun t ↦ schrodingerPropagator ℂ (-t) (u t)) atTop
      (𝓝 (u 0 - Complex.I •
        schrodingerProfileIntegralL p r' hE hq hn hqr measurableSet_Ici Φ)) := by
  have h := tendsto_schrodingerPropagator_neg_schrodingerRetardedL hE hq hn hqr
    measurableSet_Ici Φ
  refine ((h.const_smul Complex.I).const_sub (u 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hsub : Ioc 0 t ⊆ Ici 0 := Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self
  rw [(hu (t + 1)).schrodingerPropagator_neg_eq hE hq hn hqr measurableSet_Ici
    Subset.rfl ⟨ht, lt_add_one t⟩ hsub (ae_restrict_of_ae_restrict_of_subset hsub hΦ),
    schrodingerPropagator_neg_schrodingerRetardedL hE hq hn hqr measurableSet_Ici]

include hE hq hn hqr in
/-- **Scattering error bound.** For any extension `Φ` of the nonlinearity past `t`, the
distance to the free orbit with state `u(0) - i ∫₀^∞ S(-s)Φ(s) ds` is bounded by the dual
Strichartz norm of `Φ` on `[t,∞)` times the operator norm of the retarded integral. -/
theorem IsNLSSolution.norm_sub_schrodingerPropagator_le (hu : IsNLSSolution μ α T u)
    {t : ℝ} (ht : t ∈ Ico 0 T)
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) :
    ‖u t - schrodingerPropagator ℂ t (u 0 - Complex.I •
      schrodingerProfileIntegralL p r' hE hq hn hqr measurableSet_Ici Φ)‖ ≤
        ‖schrodingerRetardedL (E := E) p r' (Ici 0)‖ *
          (eLpNorm Φ p (volume.restrict (Ici t))).toReal := by
  let A := schrodingerProfileIntegralL p r' hE hq hn hqr measurableSet_Ici (E := E) (I := Ici 0)
  let past := Lp.indicatorMultiplication ℂ p (measurableSet_Iio (a := t)) Φ
  let tail := Lp.indicatorMultiplication ℂ p (measurableSet_Iio (a := t)).compl Φ
  have hsplit : A Φ - A past = A tail := by
    rw [← map_sub, sub_eq_of_eq_add' (Lp.indicatorMultiplication_add_compl
      (𝕜 := ℂ) (measurableSet_Iio (a := t)) Φ).symm]
  have hnorm : ‖tail‖ = (eLpNorm Φ p (volume.restrict (Ici t))).toReal := by
    rw [Lp.norm_def, Lp.eLpNorm_indicatorMultiplication,
      Measure.restrict_restrict_of_subset (by rw [compl_Iio]; exact Ici_subset_Ici.mpr ht.1),
      compl_Iio]
  rw [← norm_schrodingerPropagator_neg_sub, hu.schrodingerPropagator_neg_eq
    hE hq hn hqr measurableSet_Ici Subset.rfl ht
      (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) hrep]
  rw [sub_sub_sub_cancel_left, ← smul_sub, hsplit, norm_smul, Complex.norm_I, one_mul, ← hnorm]
  exact (norm_schrodingerProfileIntegralL_le hE hq hn hqr measurableSet_Ici tail).trans
    ((schrodingerRetardedL p r' (Ici 0)).le_opNorm tail)

end Dual

/-- **Scattering at the mass-critical power.** A global solution with finite critical
space-time integral scatters in `L²` as `t → ∞`, for either sign of the nonlinearity. -/
theorem exists_tendsto_schrodingerPropagator_neg_of_mul_eq_four
    (hd : finrank ℝ E * α = 4) (hu : ∀ T, IsNLSSolution μ α T u)
    (hint : ∫⁻ t in Ici 0, ∫⁻ x, ‖u t x‖ₑ ^ (α + 2) < ∞) :
    ∃ f, Tendsto (fun t ↦ schrodingerPropagator ℂ (-t) (u t)) atTop (𝓝 f) := by
  have hE : 0 < finrank ℝ E := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd
  have hα : 0 < α := (mul_pos_iff_of_pos_left (by positivity : 0 < (finrank ℝ E : ℝ))).1
    (hd.symm ▸ four_pos)
  have hc : ContinuousOn u (Ici 0) := continuousOn_Ici_of_forall_Icc fun b _ ↦
    (hu (b + 1)).continuousOn.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt (lt_add_one b)⟩
  have hm := hc.aestronglyMeasurable (μ := volume) measurableSet_Ici
  let R := ENNReal.ofReal (α + 2)
  have hmix : eLpNorm (fun t ↦ eLpNorm (u t) R volume)
      (ENNReal.ofReal (strichartzExponent E α)) (volume.restrict (Ici 0)) < ∞ := by
    rw [strichartzExponent_eq_add_two hd]
    refine ((hm.aemeasurable_eLpNorm_Lp .rfl R).aestronglyMeasurable
      |>.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top (by positivity) ?_).eLpNorm_lt_top
    refine lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_) hint
    have h := lintegral_rpow_enorm_eq_eLpNorm_rpow (p := R) (by positivity)
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (u t))
    rw [eNorm_eq_self]
    simpa only [R, ENNReal.toReal_ofReal (by positivity : 0 ≤ α + 2)] using h.symm
  have hex := exists_ae_eq_powerNonlinearity μ hα hE hd.le
    (fun h ↦ (hd.not_lt h).elim) hm hmix
  rw [strichartzExponent_eq_add_two hd] at hex
  obtain ⟨Φ, hΦ⟩ := hex
  have hr := two_lt_ofReal_add_two hα
  have hqr := two_mul_toReal_inv_ofReal_strichartzExponent_add (E := E) hα.le
  rw [strichartzExponent_eq_add_two hd] at hqr
  have : R.conjExponent.HolderConjugate R :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hr.le)).symm
  exact ⟨_, tendsto_schrodingerPropagator_neg_of_ae_eq_powerNonlinearity
    hE hr.le (fun h ↦ (hr.ne' h).elim) hqr hΦ hu⟩

end TauCeti
