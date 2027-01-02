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
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The nonlinear forcing in the dual Strichartz space

For `α > 0` in dimension `d ≥ 1`, put `r = α + 2` and `q = 4r/(dα)`.
For `dα ≤ 4` we have `r ≤ q`. On a finite time interval
the nonlinear term therefore factors through ordinary space-time Lebesgue spaces,

`L^q L^r ⊆ L^r → L^{r'} ⊆ L^{q'} L^{r'}`,

where the middle arrow is `g(z) = μ|z|^α z`. On an interval of length `T`, each inclusion
contributes a factor `T^δ` with `δ = 1/r - 1/q`. Since `g` is homogeneous of degree `α + 1`,
the input factor is raised to that power, giving a total factor `T^((α + 2)δ) = T^(1 - dα/4)`.
At the mass-critical power both inclusions are isometries.

The curves may take values in any `Lᵖ` with `1 ≤ p < ∞`: the solutions of the equation are curves
in `L²`, and the contraction argument for local solutions runs on curves in `L^r`. We obtain a
jointly measurable representative of the curve from
`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_prod_ae_ae_eq` and use
`MeasureTheory.curryLp` to return to the iterated space required by the retarded integral.
The estimates apply to arbitrary representatives of that forcing.

Along a solution on `[0, T)` the representative exists on every `(0, t]` with `t < T`
(`TauCeti.IsNLSSolution.exists_ae_eq_powerNonlinearity`). Pairing it with a Schwartz function shows
that the nonlinear term of the weak formulation is integrable on `(0, t]`
(`TauCeti.IsNLSSolution.integrableOn_integral_inner_powerNonlinearity`).

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1, estimates (4.6.6)–(4.6.7).
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti.NLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α μ : ℝ}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

variable {ρ : Measure ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℝ → Lp ℂ p (volume : Measure E)}

/-- **Dual Strichartz forcing.** An a.e. strongly measurable curve in `Lᵖ`, `1 ≤ p < ∞`, with
finite `L^q L^{α+2}` norm has a power nonlinearity represented in `L^{q'} L^{(α+2)'}` whenever
`dα ≤ 4`. Only the subcritical case requires a finite time measure. The representative
agrees with the pointwise nonlinearity for almost every space point at almost every time. -/
theorem exists_ae_eq_powerNonlinearity [SFinite ρ] (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) (hp : p ≠ ∞)
    (hρ : finrank ℝ E * α < 4 → ρ Set.univ ≠ ∞) (hu : AEStronglyMeasurable u ρ)
    (huq : eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q ρ < ∞) :
    ∃ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent ρ,
      ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Φ t x = Semilinear.powerNonlinearity μ (α + 1) (u t x) := by
  obtain ⟨f, hf, hfu⟩ := hu.exists_stronglyMeasurable_prod_ae_ae_eq hp
  have hrq := ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff hα hE).2 hd)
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
    rw [ENNReal.conjExponent_ofReal (by linarith : 1 < α + 2), (by ring : α + 2 - 1 = α + 1),
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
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

/-- **Nonlinear Strichartz estimate.** The difference of two forcings in the dual space
is bounded by the mixed norm of the difference of the curves, which may take values in any `Lᵖ`,
`1 ≤ p < ∞`. The factor involving the length of the time interval becomes `1` at the
mass-critical power. -/
theorem eNorm_sub_le_of_ae_eq_powerNonlinearity [SFinite ρ] (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) (hp : p ≠ ∞)
    (hu : AEStronglyMeasurable u ρ) (hv : AEStronglyMeasurable v ρ)
    {Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent ρ}
    (hΦ : ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Φ t x = Semilinear.powerNonlinearity μ (α + 1) (u t x))
    (hΨ : ∀ᵐ t ∂ρ, ∀ᵐ x ∂volume, Ψ t x = Semilinear.powerNonlinearity μ (α + 1) (v t x)) :
    ‖Φ - Ψ‖ₑ ≤ ENNReal.ofReal (|μ| * (α + 1)) * ρ Set.univ ^ (1 - finrank ℝ E * α / 4) *
      (eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q ρ +
        eLpNorm (fun t ↦ eLpNorm (v t) R volume) Q ρ) ^ α *
      eLpNorm (fun t ↦ eLpNorm ((u - v) t) R volume) Q ρ := by
  obtain ⟨f, hf, hfu⟩ := hu.exists_stronglyMeasurable_prod_ae_ae_eq hp
  obtain ⟨g, hg, hgv⟩ := hv.exists_stronglyMeasurable_prod_ae_ae_eq hp
  have hrq := ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff hα hE).2 hd)
  have hN := Semilinear.continuous_powerNonlinearity μ (by positivity : 0 < α + 1)
  refine (eNorm_le_of_ae_eq_prod (ENNReal.conjExponent_le_conjExponent hrq)
    ((hN.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
      (hN.comp_aestronglyMeasurable hg.aestronglyMeasurable)) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub Φ Ψ, hfu, hgv, hΦ, hΨ] with t ht hu' hv' h₁ h₂
    rw [ht, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (Φ t) (Ψ t), hu', hv', h₁, h₂] with x hx hfx hgx hφ hψ
    simp only [hx, Pi.sub_apply, hfx, hgx, hφ, hψ]
  have hsub := eLpNorm_prod_le_of_ae_eq (u := fun t ↦ (u - v) t) hrq
    (hf.sub hg).aestronglyMeasurable
    (by
      filter_upwards [hfu, hgv] with t ht ht'
      exact (Lp.coeFn_sub_ae_eq_of_ae_eq ht.symm ht'.symm).symm)
  have hdiff := Semilinear.eLpNorm_powerNonlinearity_sub_le_dual (ν := ρ.prod volume) μ
    (by linarith : 1 ≤ α + 1) hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hdual := ENNReal.conjExponent_ofReal (by linarith : 1 < α + 2)
  rw [(by ring : α + 2 - 1 = α + 1)] at hdual
  rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two, ← hdual] at hdiff
  rw [← mul_rpow_time_factor_eq hα hrq]
  refine (mul_le_mul' hdiff le_rfl).trans ?_
  rw [add_mul]
  gcongr
  · exact eLpNorm_prod_le_of_ae_eq hrq hf.aestronglyMeasurable hfu
  · exact eLpNorm_prod_le_of_ae_eq hrq hg.aestronglyMeasurable hgv

end TauCeti.NLS

/-! ### The nonlinear term of a solution -/

namespace TauCeti

open Set NLS
open scoped InnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α T t : ℝ} {u : ℝ → Lp ℂ 2 (volume : Measure E)}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

/-- **Dual Strichartz forcing of a solution.** For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, the
power nonlinearity along a solution on `[0, T)` is represented in `L^{q'}(0, t; L^{(α+2)'})` for
every `t < T`. -/
theorem IsNLSSolution.exists_ae_eq_powerNonlinearity (hu : IsNLSSolution μ α T u) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) (ht : t < T) :
    ∃ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict (Ioc 0 t)),
      ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x ∂volume,
        Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x) := by
  have hc : ContinuousOn u (Ioc 0 t) :=
    hu.continuousOn.mono fun _ hs ↦ ⟨hs.1.le, hs.2.trans_lt ht⟩
  have hmix := hu.eLpNorm_eLpNorm_lt_top t ht
  rw [restrict_Ico_eq_restrict_Ioc] at hmix
  exact NLS.exists_ae_eq_powerNonlinearity μ hα hE hd ENNReal.ofNat_ne_top
    (fun _ ↦ measure_ne_top _ _)
    (hc.aestronglyMeasurable measurableSet_Ioc) hmix

/-- **The nonlinear term of a solution is locally integrable in time up to the mass-critical
power.** For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, a solution on `[0, T)` and a Schwartz
function `φ`, the pairing `s ↦ ∫ ⟪φ(x), g(u(s, x))⟫ dx` of the weak formulation is integrable on
`(0, t]` for every `t < T`. -/
theorem IsNLSSolution.integrableOn_integral_inner_powerNonlinearity
    (hu : IsNLSSolution μ α T u) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (φ : 𝓢(E, ℂ)) (ht : t < T) :
    IntegrableOn (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)
      (Ioc 0 t) := by
  obtain ⟨Φ, hΦ⟩ := hu.exists_ae_eq_powerNonlinearity hα hE hd ht
  have : (R).HolderConjugate (R).conjExponent :=
    .conjExponent (one_le_two.trans (two_lt_ofReal_add_two hα).le)
  -- Pairing with `φ ∈ L^{α+2}` maps `L^{q'}(0, t; L^{(α+2)'})` to `L^{q'}(0, t) ⊆ L¹(0, t)`.
  refine (((φ.memLp R (ENNReal.HolderConjugate.ne_zero R (R).conjExponent)).memLp_integral_inner
    (𝕜 := ℂ) Φ).integrable (ENNReal.one_le_conjExponent _)).congr ?_
  filter_upwards [hΦ] with s hΦs
  exact integral_congr_ae (hΦs.mono fun x hx ↦ congrArg (inner ℂ (φ x)) hx)

end TauCeti
