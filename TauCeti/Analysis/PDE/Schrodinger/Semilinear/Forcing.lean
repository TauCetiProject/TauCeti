/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Solution
public import TauCeti.Basic.Real.ConjExponents
import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Estimates
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# The nonlinear forcing in the dual Strichartz space

For `α > 0` in dimension `d ≥ 1`, put `r = α + 2` and `q = 4r/(dα)`.
For `dα ≤ 4` we have `r ≤ q`. On a finite time interval
the nonlinear term therefore factors through ordinary space-time Lebesgue spaces,

`L^q L^r ⊆ L^r → L^{r'} ⊆ L^{q'} L^{r'}`,

where the middle arrow is `g(z) = μ|z|^α z`. The two inclusions together cost a factor
of the interval length to the power `1 - dα/4`. At the mass-critical power both are isometries.

We obtain a jointly measurable representative of the `L²` curve from
`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_prod_ae_ae_eq` and use
`MeasureTheory.curryLp` to return to the iterated space required by the retarded integral.
The estimates apply to arbitrary representatives of that forcing.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1, estimates (4.6.6)–(4.6.7).
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti.NLS

section Exponent

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α : ℝ}

/-- In the mass-subcritical and mass-critical cases the time exponent dominates the
space exponent, allowing a reduction to a single space-time norm. -/
theorem ofReal_add_two_le_ofReal_strichartzExponent (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) :
    ENNReal.ofReal (α + 2) ≤ ENNReal.ofReal (strichartzExponent E α) := by
  apply ENNReal.ofReal_le_ofReal
  rcases hd.eq_or_lt with h | h
  · exact (strichartzExponent_eq_add_two h).ge
  · exact ((add_two_lt_strichartzExponent_iff hα hE).2 h).le

end Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α μ : ℝ}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

/-- The spatial dual exponent is exactly the one in the power nonlinearity estimate. -/
private theorem conjExponent_ofReal_add_two (hα : 0 < α) :
    (R).conjExponent = ENNReal.ofReal ((α + 2) / (α + 1)) := by
  have h : Real.HolderConjugate (α + 2) ((α + 2) / (α + 1)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by linarith)]
    ring_nf
  have := h.ennrealOfReal
  exact ENNReal.HolderConjugate.conjExponent_eq

variable {ρ : Measure ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- The `L^r` norm of a space-time representative is bounded by the mixed norm of the
curve times the cost of lowering the time exponent from `q` to `r`. -/
private theorem eLpNorm_prod_le_of_ae_eq (hrq : R ≤ Q)
    {f : ℝ × E → ℂ} (hf : AEStronglyMeasurable f (ρ.prod volume))
    (hfu : ∀ᵐ t ∂ρ, (fun x ↦ f (t, x)) =ᵐ[volume] u t) :
    eLpNorm f R (ρ.prod volume) ≤ eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q ρ *
      ρ Set.univ ^ (1 / (R).toReal - 1 / (Q).toReal) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hf,
    ← eLpNorm_congr_ae (hfu.mono fun _ h ↦ eLpNorm_congr_ae h)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrq hf.eLpNorm_prod_right

/-- **Dual Strichartz forcing.** An a.e. strongly measurable `L²` curve with finite
`L^q L^{α+2}` norm has a power nonlinearity represented in `L^{q'} L^{(α+2)'}` whenever
`dα ≤ 4`. Only the subcritical case requires a finite time measure. The representative
agrees with the pointwise nonlinearity for almost every space point at almost every time. -/
theorem exists_ae_eq_powerNonlinearity [SFinite ρ] (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4)
    (hρ : finrank ℝ E * α < 4 → ρ Set.univ ≠ ∞) (hu : AEStronglyMeasurable u ρ)
    (huq : eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q ρ < ∞) :
    ∃ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent ρ,
      ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Φ t x = Semilinear.powerNonlinearity μ (α + 1) (u t x) := by
  obtain ⟨f, hf, hfu⟩ := hu.exists_stronglyMeasurable_prod_ae_ae_eq ENNReal.ofNat_ne_top
  have hrq := ofReal_add_two_le_ofReal_strichartzExponent hα hE hd
  have hr : 1 < R := by simpa using (by linarith : 1 < α + 2)
  have hfr : MemLp f R (ρ.prod volume) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hr).ne']
    refine (eLpNorm_prod_le_of_ae_eq hrq hf.aestronglyMeasurable hfu).trans_lt
      (ENNReal.mul_lt_top huq ?_)
    rcases hd.eq_or_lt with h | h
    · simp [strichartzExponent_eq_add_two h]
    · exact ENNReal.rpow_lt_top_of_nonneg
        (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (zero_lt_one.trans hr).ne' hrq) (hρ h)
  let g := fun z ↦ Semilinear.powerNonlinearity μ (α + 1) (f z)
  have hg : MemLp g (R).conjExponent (ρ.prod volume) := by
    apply Semilinear.memLp_powerNonlinearity μ (by positivity)
    rw [conjExponent_ofReal_add_two hα, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ (by positivity)]
    exact hfr
  have hc := hg.memLp_curryLp (ENNReal.conjExponent_ne_top hr)
  have hΦ : MemLp (curryLp (R).conjExponent volume g) (Q).conjExponent ρ := by
    rcases hd.eq_or_lt with h | h
    · rw [strichartzExponent_eq_add_two h]
      exact hc
    · have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr (hρ h)⟩
      exact hc.mono_exponent (ENNReal.conjExponent_le_conjExponent hrq)
  refine ⟨hΦ.toLp _, ?_⟩
  filter_upwards [hΦ.coeFn_toLp, hg.ae_memLp_prod_right, hfu] with t ht hgt hut
  rw [ht]
  filter_upwards [coeFn_curryLp (f := g) hgt, hut] with x hx hux
  simp only [hx, g, hux]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gain from the two time inclusions, with the input inclusion counted `α + 1` times. -/
private theorem mul_rpow_time_factor_eq (hα : 0 < α) (hrq : R ≤ Q)
    (A B C T : ℝ≥0∞) :
    let δ := 1 / (R).toReal - 1 / (Q).toReal
    C * (A * T ^ δ) ^ α * (B * T ^ δ) *
      T ^ (1 / (Q).conjExponent.toReal - 1 / (R).conjExponent.toReal) =
    C * T ^ (1 - finrank ℝ E * α / 4) * A ^ α * B := by
  intro δ
  have hr : 1 ≤ R := by simpa using (by linarith : 1 ≤ α + 2)
  have hδ : 0 ≤ δ := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (by positivity) hrq
  have hdual : 1 / (Q).conjExponent.toReal - 1 / (R).conjExponent.toReal = δ := by
    simp only [δ, one_div, ENNReal.inv_toReal_conjExponent hr,
      ENNReal.inv_toReal_conjExponent (hr.trans hrq)]
    ring
  have hexp : 1 - finrank ℝ E * α / 4 = δ * α + δ + δ := by
    simp only [δ, ENNReal.toReal_ofReal (strichartzExponent_nonneg hα.le),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ α + 2)]
    simp only [strichartzExponent_def, one_div, inv_div]
    field_simp
    ring
  rw [hdual, hexp, ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ, ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hα.le]
  ac_rfl

/-- The time inclusion on the output side of the nonlinear estimate. -/
private theorem eNorm_le_of_ae_eq_prod (hrq : R ≤ Q)
    {Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent ρ}
    {f : ℝ × E → ℂ} (hf : AEStronglyMeasurable f (ρ.prod volume))
    (hΦ : ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Φ t x = f (t, x)) :
    ‖Φ‖ₑ ≤ eLpNorm f (R).conjExponent (ρ.prod volume) *
      ρ Set.univ ^ (1 / (Q).conjExponent.toReal - 1 / (R).conjExponent.toReal) := by
  rw [Lp.eNorm_def, eLpNorm_prod_eq_eLpNorm_eLpNorm hf]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.conjExponent_le_conjExponent hrq) (Lp.aestronglyMeasurable Φ)).trans_eq ?_
  congr 1
  rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable Φ)]
  exact eLpNorm_congr_ae (hΦ.mono fun t ht ↦ (Lp.eNorm_def _).trans (eLpNorm_congr_ae ht))

/-- **Nonlinear Strichartz estimate.** The difference of two forcings in the dual space
is bounded by the mixed norm of the difference of the curves. The factor involving the
length of the time interval becomes `1` at the mass-critical power. -/
theorem eNorm_sub_le_of_ae_eq_powerNonlinearity [SFinite ρ] (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4)
    (hu : AEStronglyMeasurable u ρ) (hv : AEStronglyMeasurable v ρ)
    {Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent ρ}
    (hΦ : ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Φ t x = Semilinear.powerNonlinearity μ (α + 1) (u t x))
    (hΨ : ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Ψ t x = Semilinear.powerNonlinearity μ (α + 1) (v t x)) :
    ‖Φ - Ψ‖ₑ ≤ ENNReal.ofReal (|μ| * (α + 1)) * ρ Set.univ ^ (1 - finrank ℝ E * α / 4) *
      (eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q ρ +
        eLpNorm (fun t ↦ eLpNorm (v t) R volume) Q ρ) ^ α *
      eLpNorm (fun t ↦ eLpNorm ((u - v) t) R volume) Q ρ := by
  obtain ⟨f, hf, hfu⟩ := hu.exists_stronglyMeasurable_prod_ae_ae_eq ENNReal.ofNat_ne_top
  obtain ⟨g, hg, hgv⟩ := hv.exists_stronglyMeasurable_prod_ae_ae_eq ENNReal.ofNat_ne_top
  have hrq := ofReal_add_two_le_ofReal_strichartzExponent hα hE hd
  have hN := Semilinear.continuous_powerNonlinearity μ (by positivity : 0 < α + 1)
  refine (eNorm_le_of_ae_eq_prod hrq
    ((hN.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
      (hN.comp_aestronglyMeasurable hg.aestronglyMeasurable)) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub Φ Ψ, hfu, hgv, hΦ, hΨ] with t ht hu' hv' h₁ h₂
    rw [ht, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (Φ t) (Ψ t), hu', hv', h₁, h₂] with x hx hfx hgx hφ hψ
    simp only [hx, Pi.sub_apply, hfx, hgx, hφ, hψ]
  have hsub := eLpNorm_prod_le_of_ae_eq (u := u - v) hrq (hf.sub hg).aestronglyMeasurable
    (by
      filter_upwards [hfu, hgv] with t ht ht'
      exact (Lp.coeFn_sub_ae_eq_of_ae_eq ht.symm ht'.symm).symm)
  have hdiff := Semilinear.eLpNorm_powerNonlinearity_sub_le_dual (ν := ρ.prod volume) μ
    (by linarith : 1 ≤ α + 1) hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two, ← conjExponent_ofReal_add_two hα]
    at hdiff
  rw [← mul_rpow_time_factor_eq hα hrq]
  refine (mul_le_mul' hdiff le_rfl).trans ?_
  rw [add_mul]
  gcongr
  · exact eLpNorm_prod_le_of_ae_eq hrq hf.aestronglyMeasurable hfu
  · exact eLpNorm_prod_le_of_ae_eq hrq hg.aestronglyMeasurable hgv

end TauCeti.NLS
