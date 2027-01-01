/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Fractional Sobolev spaces

For an s-finite measure `μ` on a real normed space `E` of dimension `d`, an order `s` and an
exponent `1 ≤ p < ∞`, the *Gagliardo–Slobodeckij energy* of `f : E → X` is

`[f]_{s,p}ᵖ = ∫∫ ‖f x - f y‖ᵖ / ‖x - y‖ ^ (d + s p) dμ(x) dμ(y)`,

an extended nonnegative real (`TauCeti.slobodeckijEnergy`). The diagonal contributes nothing,
because the numerator vanishes there. Taking `μ` to be Lebesgue measure restricted to an open set
`D ⊆ ℝᵈ` gives the energy on `D`; taking `0 < s < 1` gives the usual fractional seminorm.

The energy is the `p`-th power of the `Lᵖ` seminorm of the difference field
`(x, y) ↦ f x - f y` for the measure `‖x - y‖ ^ -(d + s p) dμ(x) dμ(y)` on `E × E`
(`TauCeti.slobodeckijMeasure`). This turns the fractional Sobolev space into a closed graph:
`TauCeti.FractionalSobolev 𝕜 X μ s p` consists of the pairs `(f, g)` in the `ℓ¹` product of
`Lᵖ(μ; X)` and `Lᵖ` of that measure with `g` the difference field of `f`. Its norm is
`‖f‖ₚ + [f]_{s,p}`; for complete `X` it is complete, as a closed subspace of a complete space; and
its projection to `Lᵖ(μ; X)` is injective with range the classes of finite energy. The closed-graph
construction follows `TauCeti.WeakDerivStep` (in `TauCeti/Analysis/Sobolev/GraphStep/Basic.lean`),
which adjoins a weak derivative to a space of `Lᵖ` fields as the closed graph of that derivative.
These spaces are the fractional Sobolev spaces `W^{s,p}` whose real interpolation description is
compared with the `K`-method in the theory of Banach-valued function spaces.

## Main definitions

* `TauCeti.slobodeckijEnergy μ s p f`: the energy `[f]_{s,p}ᵖ`, as a product-measure integral.
* `TauCeti.slobodeckijMeasure μ s p`: the measure `‖x - y‖ ^ -(d + s p) d(μ ⊗ μ)` on `E × E`.
* `TauCeti.slobodeckijGraph 𝕜 X μ s p`: the closed graph of the difference field.
* `TauCeti.FractionalSobolev 𝕜 X μ s p`: the fractional Sobolev space, with its injective
  continuous linear map `TauCeti.FractionalSobolev.toLp` to `Lᵖ(μ; X)` and the constructor
  `TauCeti.FractionalSobolev.mk` from a class of finite energy.

## Main statements

* `TauCeti.slobodeckijEnergy_congr_ae`: the energy depends only on the a.e. class of `f`.
* `TauCeti.slobodeckijEnergy_mono_measure`: for s-finite measures, the energy is monotone in the
  measure.
* `TauCeti.slobodeckijEnergy_mono_of_ae_enorm_sub_le`: the energy is monotone in the norms of the
  differences of the function.
* `TauCeti.slobodeckijEnergy_eq_of_toReal_eq_zero`: for `p = 0` and `p = ∞` the energy does not
  depend on the function.
* `TauCeti.slobodeckijEnergy_eq_zero_of_subsingleton`: for `0 < p < ∞`, in dimension zero the energy
  vanishes.
* `TauCeti.slobodeckijEnergy_eq_lintegral_lintegral`: the energy as an iterated integral.
* `TauCeti.slobodeckijEnergy_eq_lintegral_eLpNorm_rpow`: for a translation-invariant measure, the
  energy is `∫ ‖f(· + h) - f‖ₚᵖ / ‖h‖ ^ (d + s p) dh`.
* `TauCeti.slobodeckijEnergy_add_rpow_le`: Minkowski's inequality for the seminorm `[f]_{s,p}`,
  and `TauCeti.slobodeckijEnergy_sum_rpow_le` for finite sums.
* `TauCeti.slobodeckijEnergy_eq_eLpNorm_inv_rpow_smul_sub_rpow`: for `0 < p < ∞`, the energy is the
  `p`-th power of the `Lᵖ(μ ⊗ μ)` seminorm of the normalized difference
  `(f x - f y) / ‖x - y‖ ^ (s + d / p)`, and
  `TauCeti.slobodeckijEnergy_eq_eLpNorm_inv_rpow_mul_norm_sub_rpow` is the form with `‖f x - f y‖`,
  for functions into a normed group.
* `TauCeti.lintegral_enorm_mul_enorm_sub_le`: Hölder's inequality for the integral of
  `|H (x, y)| ‖f x - f y‖`, with the energy of `f` as one factor.
* `TauCeti.enorm_add_slobodeckijEnergy_rpow_le_of_le`: bounds for the `Lᵖ` norm and the energy
  give a bound for `‖f‖ₚ + [f]_{s,p}`.
* `TauCeti.FractionalSobolev.mem_range_toLp_iff`: the image of the fractional Sobolev space in
  `Lᵖ(μ; X)` consists of the classes of finite energy.
* `TauCeti.FractionalSobolev.norm_eq`: the norm is `‖f‖ₚ + [f]_{s,p}`, so the inclusion in `Lᵖ`
  does not increase norms (`TauCeti.FractionalSobolev.norm_toLp_le`).
* The instance `CompleteSpace (TauCeti.FractionalSobolev 𝕜 X μ s p)` for complete `X`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, §2 (the definition of `W^{s,p}`).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §2.5.d (the Banach-valued fractional Sobolev spaces).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Topology Module
open scoped ENNReal

section Definitions

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X]

/-- The Gagliardo–Slobodeckij energy `∫∫ ‖f x - f y‖ᵖ / ‖x - y‖ ^ (d + s p) dμ(x) dμ(y)` of
`f : E → X`, where `d` is the dimension of `E`. It is meant for `1 ≤ p < ∞` and s-finite `μ`, where
it is the `p`-th power of the fractional seminorm `[f]_{s,p}` and the diagonal contributes nothing,
because the numerator vanishes there. For `p = 0` and `p = ∞` the exponent `p.toReal` is `0`, and
the numerator is `1` everywhere. -/
def slobodeckijEnergy (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) (f : E → X) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
    ∂μ.prod μ

/-- The measure `‖x - y‖ ^ -(d + s p) dμ(x) dμ(y)` on `E × E`, where `d` is the dimension of `E`.
For `0 < p < ∞`, the Gagliardo–Slobodeckij energy of an a.e. strongly measurable `f` is the integral
of `‖f x - f y‖ᵖ` against it, on a second-countable `E` with measurable open sets
(`TauCeti.slobodeckijEnergy_eq_eLpNorm_rpow`). It is meaningful for s-finite `μ`. -/
def slobodeckijMeasure (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) : Measure (E × E) :=
  (μ.prod μ).withDensity fun z => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹

/-- The defining product-measure integral of the Gagliardo–Slobodeckij energy. -/
theorem slobodeckijEnergy_def (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) (f : E → X) :
    slobodeckijEnergy μ s p f =
      ∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
        ∂μ.prod μ :=
  (rfl)

/-- The Gagliardo measure is `μ ⊗ μ` with density `‖x - y‖ ^ -(d + s p)`. -/
theorem slobodeckijMeasure_def (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) :
    slobodeckijMeasure μ s p =
      (μ.prod μ).withDensity fun z => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹ :=
  (rfl)

end Definitions

section Energy

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X] {μ : Measure E} {s : ℝ} {p : ℝ≥0∞} {f g : E → X}

/-- A `μ`-a.e. property holds at both coordinates for a.e. point of the Gagliardo measure. -/
theorem ae_slobodeckijMeasure_fst_and_snd {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂slobodeckijMeasure μ s p, P z.1 ∧ P z.2 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_prod_fst_and_snd h h)

/-- The Gagliardo–Slobodeckij energy is monotone in the measure, for s-finite measures. -/
theorem slobodeckijEnergy_mono_measure {ν : Measure E} [SFinite ν] (h : μ ≤ ν)
    (s : ℝ) (p : ℝ≥0∞) (f : E → X) :
    slobodeckijEnergy μ s p f ≤ slobodeckijEnergy ν s p f := by
  rw [slobodeckijEnergy_def, slobodeckijEnergy_def]
  exact lintegral_mono' (Measure.prod_mono h h) le_rfl

/-- The energy is monotone in the norms of the differences of the function: it suffices that
`‖h x - h y‖ ≤ ‖f x - f y‖` for almost every pair `(x, y)`. The functions may take values in
different normed groups. -/
theorem slobodeckijEnergy_mono_of_ae_enorm_sub_le {Y : Type*} [NormedAddCommGroup Y] {h : E → Y}
    (hfh : ∀ᵐ z ∂μ.prod μ, ‖h z.1 - h z.2‖ₑ ≤ ‖f z.1 - f z.2‖ₑ) :
    slobodeckijEnergy μ s p h ≤ slobodeckijEnergy μ s p f := by
  rw [slobodeckijEnergy_def, slobodeckijEnergy_def]
  exact lintegral_mono_ae (hfh.mono fun z hz => ENNReal.div_le_div_right
    (ENNReal.rpow_le_rpow hz ENNReal.toReal_nonneg) _)

/-- For `p = 0` and `p = ∞` the exponent `p.toReal` is `0`, and the energy does not depend on the
function. -/
theorem slobodeckijEnergy_eq_of_toReal_eq_zero (hp : p.toReal = 0) :
    slobodeckijEnergy μ s p f = slobodeckijEnergy μ s p g := by
  simp only [slobodeckijEnergy_def, hp, ENNReal.rpow_zero]

/-- The energy depends only on the a.e. class of the function. -/
theorem slobodeckijEnergy_congr_ae (h : f =ᵐ[μ] g) :
    slobodeckijEnergy μ s p f = slobodeckijEnergy μ s p g := by
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_prod_fst_and_snd h h] with z hz
  rw [hz.1, hz.2]

/-- The difference field of an a.e. strongly measurable function is a.e. strongly measurable for
the Gagliardo measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.slobodeckijMeasure_sub
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : E × E => f z.1 - f z.2) (slobodeckijMeasure μ s p) :=
  (hf.comp_fst.sub hf.comp_snd).mono_ac (withDensity_absolutelyContinuous _ _)

/-- For `0 < p < ∞`, in dimension zero every difference `f x - f y` vanishes, and so does the
energy. -/
theorem slobodeckijEnergy_eq_zero_of_subsingleton [Subsingleton E] (hp : 0 < p.toReal) :
    slobodeckijEnergy μ s p f = 0 := by
  rw [slobodeckijEnergy_def]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z ↦ ?_)
  simp [Subsingleton.elim z.1 z.2, ENNReal.zero_rpow_of_pos hp]

/-- **From an `Lᵖ` bound and an energy bound to a fractional Sobolev bound.** For `1 ≤ p` and
`1 ≤ C`, if `‖v‖ₚ ≤ C D ^ (1 / p) ‖u‖ₚ` and `[v]ᵖ_{s,p} ≤ C D [u]ᵖ_{s,p}`, then
`‖v‖ₚ + [v]_{s,p} ≤ C D ^ (1 / p) (‖u‖ₚ + [u]_{s,p})`. This turns the bounds for the `Lᵖ` norm
and the energy of an extension operator into its bound on fractional Sobolev norms. -/
theorem enorm_add_slobodeckijEnergy_rpow_le_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] {ν : Measure F} [Fact (1 ≤ p)] {u : Lp X p μ}
    {v : Lp X p ν} {C D : ℝ≥0∞} (hC : 1 ≤ C) (hnorm : ‖v‖ₑ ≤ C * D ^ (1 / p.toReal) * ‖u‖ₑ)
    (henergy : slobodeckijEnergy ν s p v ≤ C * D * slobodeckijEnergy μ s p u) :
    ‖v‖ₑ + slobodeckijEnergy ν s p v ^ (1 / p.toReal) ≤
      C * D ^ (1 / p.toReal) * (‖u‖ₑ + slobodeckijEnergy μ s p u ^ (1 / p.toReal)) := by
  have hq : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hq1 : 1 / p.toReal ≤ 1 :=
    sub_nonneg.mp (ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p))
  have henergy' : slobodeckijEnergy ν s p v ^ (1 / p.toReal) ≤
      C * D ^ (1 / p.toReal) * slobodeckijEnergy μ s p u ^ (1 / p.toReal) := by
    refine (ENNReal.rpow_le_rpow henergy hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq]
    gcongr
    exact ENNReal.rpow_le_self_of_one_le hC hq1
  rw [mul_add]
  exact add_le_add hnorm henergy'

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

private theorem aemeasurable_kernel :
    AEMeasurable (fun z : E × E => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹)
      (μ.prod μ) := by
  fun_prop

/-- For `0 < p < ∞` and a.e. strongly measurable `f`, the energy is the `p`-th power of the `Lᵖ`
seminorm of the difference field `(x, y) ↦ f x - f y` for the Gagliardo measure. -/
theorem slobodeckijEnergy_eq_eLpNorm_rpow (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      eLpNorm (fun z : E × E => f z.1 - f z.2) p (slobodeckijMeasure μ s p) ^ p.toReal := by
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hf.slobodeckijMeasure_sub,
    slobodeckijMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (g := fun z : E × E => ‖f z.1 - f z.2‖ₑ ^ p.toReal) aemeasurable_kernel
      ((hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _), slobodeckijEnergy]
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_comm]

/-- For `0 < p < ∞` and a.e. strongly measurable `f`, the energy is finite exactly when the
difference field is `p`-integrable for the Gagliardo measure. -/
theorem slobodeckijEnergy_lt_top_iff_memLp (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f < ∞ ↔
      MemLp (fun z : E × E => f z.1 - f z.2) p (slobodeckijMeasure μ s p) := by
  rw [slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp hf,
    ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp0 hp), memLp_iff_eLpNorm_of_ne_zero hp0]

omit [NormedSpace ℝ E] in
private theorem aestronglyMeasurable_rpow_norm_sub (a : ℝ) :
    AEStronglyMeasurable (fun z : E × E => ‖z.1 - z.2‖ ^ a) (μ.prod μ) :=
  ((by fun_prop : Continuous fun z : E × E => ‖z.1 - z.2‖).measurable.pow_const
    a).aestronglyMeasurable

omit [NormedSpace ℝ E] in
private theorem aestronglyMeasurable_inv_rpow_norm_sub_mul (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    AEStronglyMeasurable (fun z : E × E => (‖z.1 - z.2‖ ^ a)⁻¹ * ‖f z.1 - f z.2‖) (μ.prod μ) :=
  (aestronglyMeasurable_rpow_norm_sub a).aemeasurable.inv.aestronglyMeasurable.mul
    (hf.comp_fst.sub hf.comp_snd).norm

/-- **The energy as an `Lᵖ` seminorm for the product measure.** For `0 < p < ∞` and a.e. strongly
measurable `f`, the energy is the `p`-th power of the `Lᵖ(μ ⊗ μ)` seminorm of the normalized
differences `‖f x - f y‖ / ‖x - y‖ ^ (s + d / p)`, where `d` is the dimension of `E`. This form
needs no scalar multiplication on `X`; for the differences themselves see
`TauCeti.slobodeckijEnergy_eq_eLpNorm_inv_rpow_smul_sub_rpow`. -/
theorem slobodeckijEnergy_eq_eLpNorm_inv_rpow_mul_norm_sub_rpow (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      eLpNorm (fun z : E × E => (‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal))⁻¹ * ‖f z.1 - f z.2‖)
        p (μ.prod μ) ^ p.toReal := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    (aestronglyMeasurable_inv_rpow_norm_sub_mul hf _), slobodeckijEnergy_def]
  refine lintegral_congr fun z => ?_
  rcases eq_or_ne z.1 z.2 with hz | hz
  · simp [hz, ENNReal.zero_rpow_of_pos hp']
  have hz0 : ‖z.1 - z.2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  -- The `p`-th power of the weight is the weight of the energy.
  have hweight : ‖‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal)‖ₑ ^ p.toReal =
      ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) := by
    have h := Real.eNorm_abs_rpow_of_ne_zero hz0 (s + finrank ℝ E / p.toReal)
    rw [abs_norm, eNorm_norm] at h
    rw [h, ← ENNReal.rpow_mul, add_mul, div_mul_cancel₀ _ hp'.ne', add_comm]
  rw [eNorm_mul, eNorm_norm, eNorm_inv (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
    ENNReal.inv_rpow, hweight, ENNReal.div_eq_inv_mul]

/-- **The energy as an `Lᵖ` seminorm of normalized differences.** For `0 < p < ∞` and an a.e.
strongly measurable `f` with values in a real normed space, the energy is the `p`-th power of the
`Lᵖ(μ ⊗ μ)` seminorm of `(f x - f y) / ‖x - y‖ ^ (s + d / p)`, where `d` is the dimension of `E`. -/
theorem slobodeckijEnergy_eq_eLpNorm_inv_rpow_smul_sub_rpow [NormedSpace ℝ X] (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      eLpNorm (fun z : E × E => (‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal))⁻¹ • (f z.1 - f z.2))
        p (μ.prod μ) ^ p.toReal := by
  have hg : AEStronglyMeasurable
      (fun z : E × E => (‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal))⁻¹ • (f z.1 - f z.2))
      (μ.prod μ) :=
    (aestronglyMeasurable_rpow_norm_sub _).aemeasurable.inv.aestronglyMeasurable.smul
      (hf.comp_fst.sub hf.comp_snd)
  have hnorm (z : E × E) :
      ‖(‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal))⁻¹ • (f z.1 - f z.2)‖ =
        (‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal))⁻¹ * ‖f z.1 - f z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [slobodeckijEnergy_eq_eLpNorm_inv_rpow_mul_norm_sub_rpow hp0 hp hf, ← eLpNorm_norm _ hg]
  simp only [hnorm]

/-- **Hölder's inequality with the fractional energy.** Let `p < ∞` and `q` be conjugate exponents
and let `d` be the dimension of `E`. For a.e. strongly measurable `H` and `f`, the integral of
`|H (x, y)| ‖f x - f y‖` is at most the `L^q` seminorm of `‖x - y‖ ^ (s + d / p) H (x, y)` times the
seminorm `[f]_{s,p}`. -/
theorem lintegral_enorm_mul_enorm_sub_le {q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≠ ∞)
    {H : E × E → ℝ} (hH : AEStronglyMeasurable H (μ.prod μ)) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z, ‖H z‖ₑ * ‖f z.1 - f z.2‖ₑ ∂μ.prod μ ≤
      eLpNorm (fun z : E × E => ‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal) * H z) q (μ.prod μ) *
        slobodeckijEnergy μ s p f ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  rw [slobodeckijEnergy_eq_eLpNorm_inv_rpow_mul_norm_sub_rpow hp0 hp hf, one_div,
    ENNReal.rpow_rpow_inv (ENNReal.toReal_pos hp0 hp).ne']
  -- Away from the diagonal the weight cancels, and on it the difference vanishes.
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_enorm_mul_enorm_le (p := q) (q := p)
    ((aestronglyMeasurable_rpow_norm_sub _).mul hH)
    (aestronglyMeasurable_inv_rpow_norm_sub_mul hf _))
  rcases eq_or_ne z.1 z.2 with hz | hz
  · simp [hz]
  have hz0 : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [← eNorm_norm (f z.1 - f z.2), ← eNorm_mul, ← eNorm_mul]
  exact le_of_eq (congrArg _ (by field_simp))

/-- Let `p < ∞` and `q` be conjugate exponents and let `H` and `f` be a.e. strongly measurable. If
`‖x - y‖ ^ (s + d / p) H (x, y)`, where `d` is the dimension of `E`, has a finite `L^q` seminorm and
`f` has finite energy, then `H (x, y) • (f x - f y)` is integrable. -/
theorem integrable_smul_sub_of_slobodeckijEnergy_ne_top [NormedSpace ℝ X] {q : ℝ≥0∞}
    [p.HolderConjugate q] (hp : p ≠ ∞) {H : E × E → ℝ} (hH : AEStronglyMeasurable H (μ.prod μ))
    (hf : AEStronglyMeasurable f μ)
    (hHq : eLpNorm (fun z : E × E => ‖z.1 - z.2‖ ^ (s + finrank ℝ E / p.toReal) * H z) q
      (μ.prod μ) ≠ ∞) (hE : slobodeckijEnergy μ s p f ≠ ∞) :
    Integrable (fun z : E × E => H z • (f z.1 - f z.2)) (μ.prod μ) := by
  refine ⟨hH.smul (hf.comp_fst.sub hf.comp_snd), hasFiniteIntegral_iff_eNorm.2 ?_⟩
  simp only [eNorm_smul]
  exact (lintegral_enorm_mul_enorm_sub_le hp hH hf).trans_lt (ENNReal.mul_lt_top hHq.lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ENNReal.toReal_nonneg) hE))

/-- For s-finite `μ` and a.e. strongly measurable `f`, the energy as an iterated integral
`∫ (∫ ‖f x - f y‖ᵖ / ‖x - y‖ ^ (d + s p) dμ(y)) dμ(x)`. -/
theorem slobodeckijEnergy_eq_lintegral_lintegral [SFinite μ] (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
        ∂μ ∂μ :=
  lintegral_prod _ ((hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _ |>.mul aemeasurable_kernel)

omit [OpensMeasurableSpace E] in
/-- For an s-finite translation-invariant measure, `0 < p < ∞` and a.e. strongly measurable `f`, the
energy is the integral over the increments `h` of `‖f(· + h) - f‖ₚᵖ / ‖h‖ ^ (d + s p)`. -/
theorem slobodeckijEnergy_eq_lintegral_eLpNorm_rpow [BorelSpace E] [SFinite μ]
    [μ.IsAddLeftInvariant] (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      ∫⁻ h, eLpNorm (fun x => f (x + h) - f x) p μ ^ p.toReal /
        ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ := by
  set σ : ℝ := (finrank ℝ E : ℝ) + s * p.toReal
  set F : E × E → ℝ≥0∞ := fun z => ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ σ
  have hF : AEMeasurable F (μ.prod μ) :=
    (hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _ |>.mul aemeasurable_kernel
  have hS := measurePreserving_prod_add μ μ
  -- Substitute `y = x + h` by the measure-preserving shear `(x, h) ↦ (x, x + h)`.
  have hshear : slobodeckijEnergy μ s p f = ∫⁻ z, F (z.1, z.1 + z.2) ∂μ.prod μ := by
    rw [slobodeckijEnergy, ← hS.lintegral_comp_emb
      (MeasurableEquiv.shearAddRight E).measurableEmbedding F]
  have hG : AEMeasurable (fun z : E × E => F (z.1, z.1 + z.2)) (μ.prod μ) :=
    hF.comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  rw [hshear, lintegral_prod_symm _ hG]
  refine lintegral_congr fun h => ?_
  have hfh : AEStronglyMeasurable (fun x => f (x + h) - f x) μ := by
    have : AEStronglyMeasurable (fun x => f (h + x)) μ :=
      hf.comp_quasiMeasurePreserving (measurePreserving_add_left μ h).quasiMeasurePreserving
    simp_rw [add_comm _ h]
    exact this.sub hf
  have hF' (x : E) : F (x, x + h) = ‖f (x + h) - f x‖ₑ ^ p.toReal * (‖h‖ₑ ^ σ)⁻¹ := by
    simp only [F, div_eq_mul_inv, sub_add_cancel_left, eNorm_neg, eNorm_sub_rev (f x)]
  simp only [hF']
  rw [lintegral_mul_const'' _ (hfh.eNorm.pow_const _),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hfh, div_eq_mul_inv]

/-- **Minkowski's inequality** for the Gagliardo–Slobodeckij energy: for `1 ≤ p < ∞` the
fractional seminorm `[f]_{s,p} = ([f]_{s,p}ᵖ) ^ (1 / p)` is subadditive on a.e. strongly
measurable functions. For `p = ∞` the exponent `1 / p.toReal` is `0` and the inequality reads
`1 ≤ 1 + 1`. -/
theorem slobodeckijEnergy_add_rpow_le (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    slobodeckijEnergy μ s p (f + g) ^ (1 / p.toReal) ≤
      slobodeckijEnergy μ s p f ^ (1 / p.toReal) + slobodeckijEnergy μ s p g ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    exact le_add_self
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp').ne'
  simp only [slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' (hf.add hg),
    slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' hf, slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' hg,
    one_div, ENNReal.rpow_rpow_inv hpr]
  -- The difference field of `f + g` is the sum of the difference fields of `f` and `g`.
  have h : (fun z : E × E => (f + g) z.1 - (f + g) z.2) =
      (fun z => f z.1 - f z.2) + fun z => g z.1 - g z.2 := by
    funext z
    simp only [Pi.add_apply, add_sub_add_comm]
  rw [h]
  exact eLpNorm_add_le hp

/-- **Minkowski's inequality for finite sums**: for `1 ≤ p < ∞` the fractional seminorm
`[f]_{s,p} = ([f]_{s,p}ᵖ) ^ (1 / p)` of a finite sum of a.e. strongly measurable functions is at
most the sum of their seminorms. -/
theorem slobodeckijEnergy_sum_rpow_le (hp : 1 ≤ p) (hp' : p ≠ ∞) {ι : Type*} (t : Finset ι)
    {f : ι → E → X} (hf : ∀ i ∈ t, AEStronglyMeasurable (f i) μ) :
    slobodeckijEnergy μ s p (∑ i ∈ t, f i) ^ (1 / p.toReal) ≤
      ∑ i ∈ t, slobodeckijEnergy μ s p (f i) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  refine Finset.le_sum_of_subadditive_on_pred (M := E → X)
    (fun g ↦ slobodeckijEnergy μ s p g ^ (1 / p.toReal)) (AEStronglyMeasurable · μ) ?_
    (fun _ _ hf hg ↦ slobodeckijEnergy_add_rpow_le hp hf hg) (fun _ _ hf hg ↦ hf.add hg) f hf
  simp [slobodeckijEnergy_def, ENNReal.zero_rpow_of_pos hq, hq]

end Energy

section Space

variable {𝕜 E X : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {μ : Measure E} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 X μ s p) in
/-- The ambient space of the fractional Sobolev graph: the `ℓ¹` product of `Lᵖ(μ; X)` and `Lᵖ` of
the Gagliardo measure. -/
abbrev SlobodeckijGraphLp :=
  WithLp 1 (Lp X p μ × Lp X p (slobodeckijMeasure μ s p))

/-- Membership in the fractional Sobolev graph: the second component is the difference field of
the first. -/
private def slobodeckijGraphCarrier : Set (SlobodeckijGraphLp X μ s p) :=
  {u | (u.snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p] fun z => (u.fst : E → X) z.1 - u.fst z.2}

private theorem isClosed_slobodeckijGraphCarrier :
    IsClosed (slobodeckijGraphCarrier (X := X) (μ := μ) (s := s) (p := p)) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have h₁ : Tendsto (fun n => (u n).fst) atTop (𝓝 v.fst) :=
    (WithLp.continuous_fst 1 _ _).continuousAt.tendsto.comp hv
  have h₂ : Tendsto (fun n => (u n).snd) atTop (𝓝 v.snd) :=
    (WithLp.continuous_snd 1 _ _).continuousAt.tendsto.comp hv
  -- Pass to a subsequence along which the first components converge `μ`-a.e., then to a further
  -- one along which the second components converge a.e. for the Gagliardo measure.
  obtain ⟨ns, hns, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) hae₁, hae₂,
    ae_all_iff.2 fun n => hu (ns (ms n))] with z hz₁ hz₂ hz₃
  refine tendsto_nhds_unique hz₂ ?_
  simp only [Function.comp_apply, hz₃]
  exact (hz₁.1.comp hms.tendsto_atTop).sub (hz₁.2.comp hms.tendsto_atTop)

variable (𝕜 X μ s p) in
/-- The closed graph of the difference field: the pairs `(f, g)` with `f ∈ Lᵖ(μ; X)` and `g` equal
to `(x, y) ↦ f x - f y` almost everywhere for the Gagliardo measure. -/
def slobodeckijGraph : ClosedSubmodule 𝕜 (SlobodeckijGraphLp X μ s p) where
  carrier := slobodeckijGraphCarrier
  zero_mem' := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.zero_fst, WithLp.zero_snd]
    filter_upwards [Lp.coeFn_zero X p (slobodeckijMeasure μ s p),
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_zero X p μ)] with z h₁ h₂
    rw [h₁, h₂.1, h₂.2, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_zero]
  add_mem' {u v} hu hv := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at *
    filter_upwards [Lp.coeFn_add u.snd v.snd, hu, hv,
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_add u.fst v.fst)]
      with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, h₄.1, h₄.2, Pi.add_apply, Pi.add_apply]
    abel
  smul_mem' c u hu := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.smul_fst, WithLp.smul_snd] at *
    filter_upwards [Lp.coeFn_smul c u.snd, hu,
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_smul c u.fst)]
      with z h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, h₃.1, h₃.2, Pi.smul_apply, Pi.smul_apply, smul_sub]
  isClosed' := isClosed_slobodeckijGraphCarrier

/-- A pair lies in the fractional Sobolev graph exactly when its second component is a.e. the
difference field of its first. -/
theorem mem_slobodeckijGraph_iff {u : SlobodeckijGraphLp X μ s p} :
    u ∈ slobodeckijGraph 𝕜 X μ s p ↔
      (u.snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p]
        fun z => (u.fst : E → X) z.1 - u.fst z.2 :=
  Iff.rfl

variable (𝕜 X μ s p) in
/-- The fractional Sobolev space `W^{s,p}(μ; X)`: the classes `f ∈ Lᵖ(μ; X)` with finite
Gagliardo–Slobodeckij energy, realized as the closed graph of their difference fields and normed by
`‖f‖ₚ + [f]_{s,p}` (`TauCeti.FractionalSobolev.norm_eq`). It is meaningful for finite `p` and
s-finite `μ`. -/
abbrev FractionalSobolev :=
  (slobodeckijGraph 𝕜 X μ s p).toSubmodule

namespace FractionalSobolev

/-- The fractional Sobolev space is complete for complete `X`, as a closed subspace of a complete
space. -/
instance [CompleteSpace X] : CompleteSpace (FractionalSobolev 𝕜 X μ s p) :=
  (slobodeckijGraph 𝕜 X μ s p).isClosed.completeSpace_coe

variable (𝕜 X μ s p) in
/-- The inclusion of the fractional Sobolev space in `Lᵖ(μ; X)`. -/
def toLp : FractionalSobolev 𝕜 X μ s p →L[𝕜] Lp X p μ :=
  (WithLp.fstL 1 𝕜 _ _).comp (slobodeckijGraph 𝕜 X μ s p).toSubmodule.subtypeL

/-- The inclusion in `Lᵖ(μ; X)` is the first component of the graph. -/
theorem toLp_apply (u : FractionalSobolev 𝕜 X μ s p) :
    toLp 𝕜 X μ s p u = (u : SlobodeckijGraphLp X μ s p).fst :=
  (rfl)

/-- The inclusion in `Lᵖ(μ; X)` does not increase norms: `‖f‖ₚ ≤ ‖f‖ₚ + [f]_{s,p}`. -/
theorem norm_toLp_le (u : FractionalSobolev 𝕜 X μ s p) : ‖toLp 𝕜 X μ s p u‖ ≤ ‖u‖ := by
  rw [toLp_apply, ← Submodule.norm_coe]
  exact WithLp.norm_fst_le _ _

/-- The second component of an element is the difference field of its `Lᵖ` class. -/
theorem snd_ae_eq (u : FractionalSobolev 𝕜 X μ s p) :
    ((u : SlobodeckijGraphLp X μ s p).snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p]
      fun z => (toLp 𝕜 X μ s p u : E → X) z.1 - toLp 𝕜 X μ s p u z.2 := by
  simpa only [toLp_apply] using mem_slobodeckijGraph_iff.1 u.property

/-- An element of the fractional Sobolev space is determined by its `Lᵖ` class. -/
theorem toLp_injective : Function.Injective (toLp 𝕜 X μ s p) := by
  intro u v h
  have h' : (u : SlobodeckijGraphLp X μ s p).fst = (v : SlobodeckijGraphLp X μ s p).fst := by
    simpa only [toLp_apply] using h
  have hsnd : (u : SlobodeckijGraphLp X μ s p).snd = (v : SlobodeckijGraphLp X μ s p).snd := by
    refine Lp.ext ?_
    filter_upwards [snd_ae_eq u, snd_ae_eq v] with z hu hv
    rw [hu, hv, toLp_apply, toLp_apply, h']
  exact Subtype.ext ((WithLp.ext_iff 1).2 (Prod.ext h' hsnd))

@[ext]
theorem ext {u v : FractionalSobolev 𝕜 X μ s p} (h : toLp 𝕜 X μ s p u = toLp 𝕜 X μ s p v) :
    u = v :=
  toLp_injective h

/-- The element of the fractional Sobolev space given by a class of finite energy, for finite `p`.
-/
def mk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (f : Lp X p μ) (hf : slobodeckijEnergy μ s p f < ∞) :
    FractionalSobolev 𝕜 X μ s p :=
  let hD := (slobodeckijEnergy_lt_top_iff_memLp (zero_lt_one.trans_le Fact.out).ne' hp
    (Lp.aestronglyMeasurable f)).1 hf
  ⟨WithLp.toLp 1 (f, hD.toLp _), hD.coeFn_toLp⟩

@[simp]
theorem toLp_mk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (f : Lp X p μ) (hf : slobodeckijEnergy μ s p f < ∞) :
    toLp 𝕜 X μ s p (mk hp f hf) = f :=
  (rfl)

/-- For finite `p`, the energy of the `Lᵖ` class of an element is the `p`-th power of the norm of
its second component. -/
theorem slobodeckijEnergy_toLp [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (u : FractionalSobolev 𝕜 X μ s p) :
    slobodeckijEnergy μ s p (toLp 𝕜 X μ s p u) =
      ‖(u : SlobodeckijGraphLp X μ s p).snd‖ₑ ^ p.toReal := by
  rw [slobodeckijEnergy_eq_eLpNorm_rpow (zero_lt_one.trans_le Fact.out).ne' hp
    (Lp.aestronglyMeasurable _), Lp.eNorm_def, eLpNorm_congr_ae (snd_ae_eq u)]

/-- For finite `p`, the image of the fractional Sobolev space in `Lᵖ(μ; X)` is the subspace of
classes of finite Gagliardo–Slobodeckij energy. -/
theorem mem_range_toLp_iff [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) {f : Lp X p μ} :
    f ∈ LinearMap.range (toLp 𝕜 X μ s p).toLinearMap ↔ slobodeckijEnergy μ s p f < ∞ := by
  refine ⟨?_, fun hf => ⟨mk hp f hf, toLp_mk hp f hf⟩⟩
  rintro ⟨u, rfl⟩
  rw [ContinuousLinearMap.coe_coe, slobodeckijEnergy_toLp hp]
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg eNorm_ne_top

/-- For finite `p`, the norm of the fractional Sobolev space is `‖f‖ₚ + [f]_{s,p}`, where
`[f]_{s,p}` is the `p`-th root of the energy. -/
theorem norm_eq [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (u : FractionalSobolev 𝕜 X μ s p) :
    ‖u‖ = ‖toLp 𝕜 X μ s p u‖ +
      (slobodeckijEnergy μ s p (toLp 𝕜 X μ s p u) ^ (1 / p.toReal)).toReal := by
  have hp' : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp).ne'
  rw [slobodeckijEnergy_toLp hp, ← ENNReal.rpow_mul, mul_one_div_cancel hp', ENNReal.rpow_one,
    toReal_eNorm, ← Submodule.norm_coe, WithLp.prod_norm_eq_of_L1, toLp_apply]

end FractionalSobolev

end Space

end TauCeti
