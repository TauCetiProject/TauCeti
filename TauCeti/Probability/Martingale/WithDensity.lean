/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
public import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Bochner

/-!
# Martingales under a change of measure

Let `Q` be a measure which has, for every `t`, a nonnegative `ℱ_t`-measurable density `Z_t` with
respect to `μ` on `ℱ_t`. An adapted process `X` is a `Q`-martingale exactly when `Z X` is a
`μ`-martingale
(`MeasureTheory.StronglyAdapted.martingale_iff_martingale_smul_of_forall_setLIntegral_eq`), and, if
`Q` is finite, `Z` itself is a `μ`-martingale
(`MeasureTheory.martingale_of_forall_setLIntegral_eq`). The main example is a finite measure
`Q = μ.withDensity w` with `Z_t = E_μ[w.toReal | ℱ_t]`. This is the measure-theoretic step in
transferring martingale representations: one first represents the weighted process under the
original measure, then transforms its integrand.
For densities with values in `ℝ≥0∞`, the martingale property of the density process is
`MeasureTheory.martingale_toReal_of_forall_setLIntegral_eq`.

The change-of-measure criterion permits vanishing densities; equivalence of the measures
is unnecessary. It makes no assertion about stochastic integrals, path regularity or
representation. For `Q = μ.withDensity w`, one form uses the conditional expectations themselves and
another accepts any strongly adapted fixed-time version of the conditional
density, allowing a continuous density martingale to be used without identifying its
representative pointwise with conditional expectations. Neither form upgrades
fixed-time agreement to indistinguishability.

When `μ` is finite and the measures are equivalent, `1 / Z_t` is a `Q`-martingale closed
by the reciprocal terminal density `1 / w.toReal`. No deterministic density bounds are
needed. The result uses fixed-time identities only: a continuous version of `Z` would
still need a separate nonattainment-of-zero argument before taking its reciprocal in
a stochastic product formula.

The criterion compares integrals over the sets of `ℱ_t` with
`MeasureTheory.setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq` and uses the
characterization of martingales by set integrals.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]
  {w : Ω → ℝ≥0∞} {X : ι → Ω → E}

/-- **Change of measure for martingales.** Let `ν` be a measure which has on every `ℱ t` a
nonnegative `ℱ t`-measurable density `Z t` with respect to `μ`. An adapted process `X` is a
martingale for `ν` if and only if `Z X` is a martingale for `μ`. The measure `ν` need not be
absolutely continuous with respect to `μ` on the whole σ-algebra. -/
theorem StronglyAdapted.martingale_iff_martingale_smul_of_forall_setLIntegral_eq {ν : Measure Ω}
    {Z : ι → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hZ : StronglyAdapted ℱ Z)
    (hZ0 : ∀ t, 0 ≤ᵐ[μ] Z t)
    (hν : ∀ t s, MeasurableSet[ℱ t] s → ν s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂μ) :
    Martingale X ℱ ν ↔ Martingale (fun t ω ↦ Z t ω • X t ω) ℱ μ := by
  have : SigmaFiniteFiltration ν ℱ := ⟨fun t ↦ by
    rw [trim_eq_trim_withDensity_of_forall_setLIntegral_eq (ℱ.le t) (hν t),
      trim_withDensity (ℱ.le t) (hZ t).measurable.ennreal_ofReal]
    exact SigmaFinite.withDensity_ofReal _⟩
  have hi (t : ι) := integrable_iff_integrable_smul_of_forall_setLIntegral_eq (ℱ.le t)
    ((hZ t).mono (ℱ.le t)).measurable.aemeasurable (hZ0 t) (hν t) (hX t)
  have hs (t : ι) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :=
    setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq (ℱ.le t)
      ((hZ t).mono (ℱ.le t)).measurable.aemeasurable (hZ0 t) (hν t) (hX t) hA
  have hZX : StronglyAdapted ℱ fun t ω ↦ Z t ω • X t ω := fun t ↦ (hZ t).smul (hX t)
  constructor <;> intro hM
  · refine (hZX.martingale_iff_setIntegral_eq fun t ↦ (hi t).1 (hM.integrable t)).2
      fun s t hst A hA ↦ ?_
    rw [← hs s hA, ← hs t (ℱ.mono hst A hA)]
    exact hM.setIntegral_eq hst hA
  · refine (hX.martingale_iff_setIntegral_eq fun t ↦ (hi t).2 (hM.integrable t)).2
      fun s t hst A hA ↦ ?_
    rw [hs s hA, hs t (ℱ.mono hst A hA)]
    exact hM.setIntegral_eq hst hA

/-- A nonnegative adapted process of densities of a finite measure `ν` with respect to `μ` on the
σ-algebras `ℱ t` is a martingale for `μ`. -/
theorem martingale_of_forall_setLIntegral_eq {ν : Measure Ω} [IsFiniteMeasure ν] {Z : ι → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z) (hZ0 : ∀ t, 0 ≤ᵐ[μ] Z t)
    (hν : ∀ t s, MeasurableSet[ℱ t] s → ν s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂μ) :
    Martingale Z ℱ μ := by
  have h := (martingale_const ℱ ν (1 : ℝ)).stronglyAdapted
    |>.martingale_iff_martingale_smul_of_forall_setLIntegral_eq hZ hZ0 hν |>.1
      (martingale_const ℱ ν (1 : ℝ))
  simpa only [smul_eq_mul, mul_one] using h

/-- **A density process is a martingale.** This is
`MeasureTheory.martingale_of_forall_setLIntegral_eq` for densities with values in `ℝ≥0∞`: if `μ` is
σ-finite on every `ℱ t`, and `Z t` is an `ℱ t`-measurable density of the finite measure `ν` with
respect to `μ` on `ℱ t` for every `t`, then `Z`, converted to real values, is a martingale for
`μ`. -/
theorem martingale_toReal_of_forall_setLIntegral_eq {ν : Measure Ω} [IsFiniteMeasure ν]
    {Z : ι → Ω → ℝ≥0∞} (hZ : ∀ t, Measurable[ℱ t] (Z t))
    (hν : ∀ t s, MeasurableSet[ℱ t] s → ν s = ∫⁻ ω in s, Z t ω ∂μ) :
    Martingale (fun t ω ↦ (Z t ω).toReal) ℱ μ :=
  martingale_of_forall_setLIntegral_eq (fun t ↦ (hZ t).ennreal_toReal.stronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ ENNReal.toReal_nonneg) fun t s hs ↦ by
      have hlt := ae_lt_top ((hZ t).mono (ℱ.le t) le_rfl) (hν t s hs ▸ measure_ne_top ν s)
      rw [hν t s hs, lintegral_congr_ae (ofReal_toReal_ae_eq hlt)]

/-- The martingale change-of-measure criterion with any strongly adapted version
`Z` of the conditional density, such as a selected continuous density process.
Only fixed-time almost-sure agreement is required. The density need not be strictly positive. -/
theorem StronglyAdapted.martingale_withDensity_iff_of_ae_eq_condExp
    (hX : StronglyAdapted ℱ X) (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)]
    {Z : ι → Ω → ℝ} (hZ : StronglyAdapted ℱ Z)
    (hZeq : ∀ t, Z t =ᵐ[μ] μ[fun x ↦ (w x).toReal | ℱ t]) :
    Martingale X ℱ (μ.withDensity w) ↔ Martingale (fun t ω ↦ Z t ω • X t ω) ℱ μ :=
  hX.martingale_iff_martingale_smul_of_forall_setLIntegral_eq hZ
    (fun t ↦ (condExp_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg)).trans_eq (hZeq t).symm)
    fun t _ hs ↦ withDensity_apply_eq_setLIntegral_of_ae_eq_condExp (ℱ.le t) hw (hZeq t) hs

/-- An adapted process is a martingale under a finite density change exactly when its
conditional-density-weighted process is a martingale under the original measure. The density need
not be strictly positive. -/
theorem StronglyAdapted.martingale_withDensity_iff (hX : StronglyAdapted ℱ X)
    (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)] :
    Martingale X ℱ (μ.withDensity w) ↔
      Martingale (fun t ω ↦ μ[fun x ↦ (w x).toReal | ℱ t] ω • X t ω) ℱ μ :=
  hX.martingale_withDensity_iff_of_ae_eq_condExp hw (fun _ ↦ stronglyMeasurable_condExp)
    fun _ ↦ .rfl

/-- The reciprocal conditional density is a martingale under a finite density change with
almost everywhere nonzero density. For an almost everywhere measurable density it is the
changed-measure conditional expectation of the reciprocal terminal density. If the real density
is not integrable under the original measure, the process is identically zero. -/
theorem Filtration.martingale_inv_condExp_toReal_withDensity (ℱ : Filtration ι mΩ)
    [IsFiniteMeasure μ] [IsFiniteMeasure (μ.withDensity w)] (hpos : ∀ᵐ x ∂μ, w x ≠ 0) :
    Martingale (fun t x ↦ (μ[fun y ↦ (w y).toReal | ℱ t] x)⁻¹) ℱ
      (μ.withDensity w) := by
  by_cases hint : Integrable (fun x ↦ (w x).toReal) μ
  swap
  · simp only [condExp_of_not_integrable hint, Pi.zero_apply, inv_zero]
    exact martingale_zero ℝ ℱ (μ.withDensity w)
  -- On nonzero values, `toReal` loses only `∞`, which is recovered from the value zero.
  have hrestore : Measurable (fun r : ℝ ↦ if r ∈ ({0} : Set ℝ) then ∞ else ENNReal.ofReal r) :=
    measurable_const.ite (measurableSet_singleton 0) ENNReal.measurable_ofReal
  have hmeas := hrestore.comp_aemeasurable hint.aemeasurable
  have hw : AEMeasurable w μ := hmeas.congr <| hpos.mono fun x hx ↦ by
    by_cases ht : w x = ∞
    · simp [ht]
    · simp [ENNReal.toReal_ne_zero.mpr ⟨hx, ht⟩, ENNReal.ofReal_toReal ht]
  apply (martingale_condExp (fun x ↦ ((w x).toReal)⁻¹) ℱ (μ.withDensity w)).congr
    (fun t ↦ (stronglyMeasurable_condExp (μ := μ)
      (f := fun y ↦ (w y).toReal) (m := ℱ t)).inv₀)
  exact fun t ↦ hw.condExp_inv_toReal_withDensity hpos

end MeasureTheory
