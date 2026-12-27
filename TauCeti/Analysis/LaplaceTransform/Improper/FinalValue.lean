/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.LaplaceTransform.Abelian
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The final value theorem and the Cesàro form of the Abelian theorem

Let `f : ℝ → E` be locally integrable on `[0, ∞)`, with values in a complex Banach space, and let
`F(s) = ∫₀^∞ e^{-st} f(t) dt` be its improper Laplace transform. This file proves two Abelian
theorems at the origin, in every sector `δ |s| ≤ Re s` with `δ > 0`:

* **the final value theorem**: if the improper integral `∫₀^∞ f` converges to `A`, then
  `F(s) → A` as `s → 0`;
* **the Cesàro form**: if the Cesàro means `t⁻¹ ∫₀^t f` tend to `A`, then the improper integral
  `F(s)` converges for `Re s > 0`, and `s F(s) → A` as `s → 0`.

Both are the cases `ν = 0` and `ν = 1` of one theorem for the primitive `Φ(t) = ∫₀^t f`: if
`Re ν > -1` and `t^{-ν} Φ(t) → A`, then `F(s)` converges for `Re s > 0` and
`s^ν F(s) → Γ(ν + 1) A` as `s → 0` in sectors. Its proof writes `F(s) = s 𝓛Φ(s)` for `Re s > 0`,
where the transform of `Φ` converges absolutely
(`MeasureTheory.LocallyIntegrableOn.exists_hasLaplace_primitive_of_isBigO`, since `Φ` is
`O(t^{Re ν})`), and applies the Abelian theorem at the origin,
`TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero`, to `Φ` with exponent `ν`.

The converses fail: `f = sin` has `F(s) = 1/(s² + 1) → 1`, while `∫₀^T sin = 1 - cos T`
diverges; and `f(t) = t sin t` has `s F(s) = 2s²/(s² + 1)² → 0`, while its Cesàro means
`sin t / t - cos t` diverge. The variable `s` must stay in the open right half-plane: the integral
`∫₀^∞ f` of `f(t) = e^{it}/(1 + t)` converges, but at `s = i` the integrand is `(1 + t)⁻¹`, whose
integral diverges; and `f = 1` has Cesàro means `1`, but `∫₀^∞ e^{-iyt} dt` diverges for every
real `y`. The theorems are proved in sectors, as in Doetsch's Theorem 34.3, because the Abelian
theorem at the origin is.

## Main results

* `TauCeti.improperLaplaceConvergent_of_tendsto_cpow_neg_smul_intervalIntegral`: if
  `t^{-ν} ∫₀^t f` converges, the improper integral converges on the open right half-plane.
* `TauCeti.tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral`:
  the Abelian theorem at the origin for the primitive, `s^ν F(s) → Γ(ν + 1) A` in sectors.
* `TauCeti.HasImproperLaplace.tendsto_improperLaplace_nhdsZero`: the final value theorem.
* `TauCeti.improperLaplaceConvergent_of_tendsto_average`: a Cesàro limit of `f` gives convergence
  of the improper integral on the open right half-plane.
* `TauCeti.tendsto_smul_improperLaplace_nhdsZero_of_tendsto_average`: the Cesàro form.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 34.3, p. 233.
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-Valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser (2011), Theorem 4.1.2(c) and (d), p. 245, for real `s`.
* The final value theorem and the Cesàro form at real points, and the sine counterexample, are
  also proved in B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>, commit
  `33d8c89`), file `SFIT/Laplace/Abelian.lean`. That file was not used for the statements or the
  proofs here.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {A : E}

/-- If `t^{-ν} ∫₀^t f` converges for some `ν`, then for `Re s > 0` the improper integral of `f`
converges at `s`, and its value is `s` times the absolutely convergent transform of the primitive
`Φ(t) = ∫₀^t f`. -/
private theorem exists_hasLaplace_primitive_of_tendsto_cpow_neg_smul
    (hf : LocallyIntegrableOn f (Ici 0)) {ν : ℂ}
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A)) {s : ℂ}
    (hs : 0 < s.re) :
    ∃ G : E, HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) s G ∧
      HasImproperLaplace f s (s • G) := by
  -- The primitive `Φ(t) = ∫₀^t f` is `O(t^{Re ν})`, hence `O(e^{σt})` for `σ = Re s / 2`.
  have hexp : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) =O[atTop] fun t ↦ Real.exp (s.re / 2 * t) :=
    (isBigO_rpow_re_of_tendsto_cpow_neg_smul hA).trans
      (isLittleO_rpow_exp_pos_mul_atTop ν.re (half_pos hs)).isBigO
  simpa using hf.exists_hasLaplace_primitive_of_isBigO (s₀ := 0) (by simpa using hexp)
    (by simpa using half_lt_self hs)

/-- If `t^{-ν} ∫₀^t f` converges for some `ν`, the improper Laplace integral of `f` converges on
the open right half-plane. -/
theorem improperLaplaceConvergent_of_tendsto_cpow_neg_smul_intervalIntegral
    (hf : LocallyIntegrableOn f (Ici 0)) {ν : ℂ}
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A)) {s : ℂ}
    (hs : 0 < s.re) : ImproperLaplaceConvergent f s := by
  obtain ⟨G, -, hG⟩ := exists_hasLaplace_primitive_of_tendsto_cpow_neg_smul hf hA hs
  exact hG.improperLaplaceConvergent

/-- **The Abelian theorem at the origin for the primitive.** Let `f` be locally integrable on
`[0, ∞)`, let `Re ν > -1`, and let `t^{-ν} ∫₀^t f → A` as `t → ∞`. Then
`s^ν F(s) → Γ(ν + 1) A` as `s → 0` in every sector `δ |s| ≤ Re s` with `δ > 0`, where `F` is the
improper Laplace transform of `f`, convergent on `Re s > 0` by
`TauCeti.improperLaplaceConvergent_of_tendsto_cpow_neg_smul_intervalIntegral`. -/
theorem tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral
    (hf : LocallyIntegrableOn f (Ici 0)) {ν : ℂ} (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s ^ ν • improperLaplace f s) (𝓝[{s : ℂ | s ≠ 0 ∧ δ * ‖s‖ ≤ s.re}] 0)
      (𝓝 (Gamma (ν + 1) • A)) := by
  -- Apply the Abelian theorem with exponent `ν` to the primitive `Φ(t) = ∫₀^t f`.
  have hΦ : LocallyIntegrableOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) := by
    simpa using
      (hf.continuousOn_intervalIntegral_cexp_neg_mul_smul 0).locallyIntegrableOn measurableSet_Ici
  refine (tendsto_cpow_smul_setIntegral_cexp_neg_mul_smul_nhdsZero hΦ hν hA hδ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hsδ⟩
  -- `s^ν F(s) = s^{ν + 1} 𝓛Φ(s)`.
  obtain ⟨G, hG, hF⟩ := exists_hasLaplace_primitive_of_tendsto_cpow_neg_smul hf hA
    ((mul_pos hδ (norm_pos_iff.mpr hs0)).trans_le hsδ)
  rw [hF.improperLaplace_eq, hG.integral_eq, cpow_add _ _ hs0, cpow_one, mul_smul]

/-- **The final value theorem in sectors** (Doetsch, Theorem 34.3). If the improper integral
`∫₀^∞ f` converges to `A`, then the improper Laplace transform `F(s) = ∫₀^∞ e^{-st} f(t) dt`, which
converges for `Re s > 0`, tends to `A` as `s → 0` in every sector `δ |s| ≤ Re s` with `δ > 0`.
This is the case `ν = 0` of
`TauCeti.tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral`. -/
theorem HasImproperLaplace.tendsto_improperLaplace_nhdsZero (h : HasImproperLaplace f 0 A)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (improperLaplace f) (𝓝[{s : ℂ | s ≠ 0 ∧ δ * ‖s‖ ≤ s.re}] 0) (𝓝 A) := by
  simpa using tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral
    h.locallyIntegrableOn (ν := 0) (by simp) (by simpa using h.tendsto) hδ

/-- If the Cesàro means `t⁻¹ ∫₀^t f` converge, the improper Laplace integral of `f` converges on
the open right half-plane. -/
theorem improperLaplaceConvergent_of_tendsto_average (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A)) {s : ℂ}
    (hs : 0 < s.re) : ImproperLaplaceConvergent f s :=
  improperLaplaceConvergent_of_tendsto_cpow_neg_smul_intervalIntegral hf (ν := 1)
    (hA.congr fun t ↦ by rw [cpow_neg_one, ← ofReal_inv, coe_smul]) hs

/-- **The Abelian theorem for Cesàro means** (Arendt–Batty–Hieber–Neubrander, Theorem 4.1.2(c)).
If `f` is locally integrable on `[0, ∞)` and `t⁻¹ ∫₀^t f → A` as `t → ∞`, then
`s F(s) → A` as `s → 0` in every sector `δ |s| ≤ Re s` with `δ > 0`, where `F` is the improper
Laplace transform of `f`, convergent on `Re s > 0` by
`TauCeti.improperLaplaceConvergent_of_tendsto_average`. This is the case `ν = 1` of
`TauCeti.tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral`. -/
theorem tendsto_smul_improperLaplace_nhdsZero_of_tendsto_average
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ s • improperLaplace f s) (𝓝[{s : ℂ | s ≠ 0 ∧ δ * ‖s‖ ≤ s.re}] 0)
      (𝓝 A) := by
  have h := tendsto_cpow_smul_improperLaplace_nhdsZero_of_tendsto_cpow_neg_smul_intervalIntegral
    hf (ν := 1) (by simp) (hA.congr fun t ↦ by rw [cpow_neg_one, ← ofReal_inv, coe_smul]) hδ
  simpa [Gamma_add_one 1 one_ne_zero] using h

end TauCeti
