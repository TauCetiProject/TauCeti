/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Duhamel
public import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.Analysis.PDE.Schrodinger.Endpoint
import TauCeti.Analysis.PDE.Strichartz.EnergyPair

/-!
# The energy pair in the Strichartz estimates for the Schrödinger equation

The Strichartz estimates for the Schrödinger equation `i ∂ₜu + Δu = F`, `u(0) = f`, include the
**energy pair** `(∞, 2)`, whose dual exponents are `(1, 2)`. Along the energy pair alone the
estimate is the energy estimate `‖u(t)‖₂ ≤ ‖f‖₂ + ∫ ‖F(s)‖₂ ds`
(`TauCeti.norm_schrodingerDuhamel_le`), with constant `1`. This file measures the solution along
the energy pair, with forcing in the dual space of any admissible pair `(q, r)`: `2 ≤ q ≤ ∞` and
`2 / q + n / r = n / 2` in dimension `n ≥ 1`, with `n ≥ 3` when `q = 2`, the endpoint pair of Keel
and Tao. Write `S(t) = exp(itΔ)` for the Schrödinger propagator `TauCeti.schrodingerPropagator`,
and `p`, `r'` for the Hölder conjugates of `q`, `r`, so that `L^p_t L^{r'}_x` is the dual
Strichartz space of `(q, r)`. The bound is

`‖∫_I S(t - s) F(s) ds‖₂ ≤ C ‖F‖_{L^p(I; L^{r'})}`

for every set of times `I` and every time `t`, and with it the energy bound
`‖u(t)‖₂ ≤ ‖f‖₂ + C ‖F‖_{L^p(Ι(0, t); L^{r'})}` for the solution `u` given by Duhamel's formula,
with `C` independent of `t`. It holds for every unitary group `exp(itω(D))` satisfying a dual
estimate (`TauCeti.enorm_setIntegral_phasePropagator_sub_le`), and here it is instantiated with
the dual Strichartz estimate at `(q, r)`
(`TauCeti.exists_enorm_integral_schrodingerPropagator_neg_le_of_two_le`).

The converse combination, forcing in `L¹_t L²_x` and solution measured along `(q, r)`, is the
retarded estimate with the energy pair as the forcing pair,
`TauCeti.exists_enorm_integral_setIntegral_Iio_inner_schrodingerPropagator_sub_le_of_integrable`.

## Main declarations

* `TauCeti.exists_enorm_setIntegral_schrodingerPropagator_sub_le`: the `L^∞_t L²_x` bound for
  forcing in a dual Strichartz space.
* `TauCeti.exists_enorm_schrodingerDuhamel_le`: the energy bound for the solution given by
  Duhamel's formula with forcing in a dual Strichartz space.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r r' : ℝ≥0∞} [p.HolderConjugate q]
  [r'.HolderConjugate r]

/-- **The energy bound for the inhomogeneous Schrödinger equation with forcing in a dual
Strichartz space**, in every dimension `n ≥ 1`: solution measured along the energy pair `(∞, 2)` and
forcing in the dual space of an admissible pair, `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2`, with
`n ≥ 3` when `q = 2`, where `p` and `r'` are the Hölder conjugates of `q` and `r`. There is `C` such
that for every `F : ℝ → L²(E)`, every measurable set of times `I` on which `F` is almost everywhere
strongly measurable and `s ↦ S(-s) F(s)` is integrable, and every time `t`,

`‖∫_I S(t - s) F(s) ds‖₂ ≤ C ‖F‖_{L^p(I; L^{r'})}`.

For `I = (-∞, t)` this is the retarded estimate
`‖∫_{s < t} S(t - s) F(s) ds‖_{L^∞_t L²_x} ≤ C ‖F‖_{L^p_t L^{r'}_x}`. For `q = ∞` the forcing pair
is the energy pair as well, `‖F‖_{L¹(I; L²)}` is on the right, and the bound is Minkowski's
inequality. -/
theorem exists_enorm_setIntegral_schrodingerPropagator_sub_le (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → Lp ℂ 2 (volume : Measure E)) {I : Set ℝ}, MeasurableSet I →
      AEStronglyMeasurable F (volume.restrict I) →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) I →
      ∀ t : ℝ, ‖∫ s in I, schrodingerPropagator ℂ (t - s) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p (volume.restrict I) := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_schrodingerPropagator_neg_le_of_two_le (E := E) (p := p)
    (r' := r') hE hq hn hqr
  exact ⟨C, fun F I hI hF hSF t ↦
    enorm_setIntegral_phasePropagator_sub_le (fun G hG _ ↦ hC G hG) hI hF hSF t⟩

/-- **The energy bound for Duhamel's formula with forcing in a dual Strichartz space**, in every
dimension `n ≥ 1`, along an admissible pair: `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2`, with `n ≥ 3`
when `q = 2`, where `p` and `r'` are the Hölder conjugates of `q` and `r`. There is `C` such that
for every `f ∈ L²(E)`, every `F : ℝ → L²(E)` and every time `t` such that, on `Ι(0, t)`, `F` is
almost everywhere strongly measurable and `s ↦ S(-s) F(s)` is integrable, the solution
`u(t) = S(t) f - i ∫_0^t S(t - s) F(s) ds` of `i ∂ₜu + Δu = F`, `u(0) = f`, satisfies

`‖u(t)‖₂ ≤ ‖f‖₂ + C ‖F‖_{L^p(Ι(0, t); L^{r'})}`,

where `Ι(0, t)` is `(0, t]` for `t ≥ 0` and `(t, 0]` for `t ≤ 0`. The constant does not depend on
`t`, so this is the bound `‖u‖_{L^∞(I; L²)} ≤ ‖f‖₂ + C ‖F‖_{L^p(I; L^{r'})}` on every time
interval `I` containing `0`. -/
theorem exists_enorm_schrodingerDuhamel_le (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (F : ℝ → Lp ℂ 2 (volume : Measure E)) (t : ℝ),
      AEStronglyMeasurable F (volume.restrict (uIoc 0 t)) →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) (uIoc 0 t) →
      ‖schrodingerDuhamel f F t‖ₑ ≤
        ‖f‖ₑ + C * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p (volume.restrict (uIoc 0 t)) := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_schrodingerPropagator_sub_le (E := E) (p := p)
    (r' := r') hE hq hn hqr
  refine ⟨C, fun f F t hF hSF ↦ ?_⟩
  have hint : ‖∫ s in (0 : ℝ)..t, schrodingerPropagator ℂ (t - s) (F s)‖ₑ =
      ‖∫ s in uIoc 0 t, schrodingerPropagator ℂ (t - s) (F s)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  rw [schrodingerDuhamel_def]
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [schrodingerPropagator_def, enorm_phasePropagator_apply]
  · rw [← ofReal_norm, norm_smul, Complex.norm_I, one_mul, ofReal_norm, hint]
    exact hC F measurableSet_uIoc hF hSF t

end TauCeti
