/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Martingale

/-!
# Quasimartingales

A process `X` with values in a real normed space `F` is a *quasimartingale*
(`TauCeti.IsQuasimartingale`) if it is adapted and integrable, and if at each time `t` the
expectations of the elementary integrals `(V ●L X) t` against the simple processes `V` with values
in the unit ball of the dual `F →L[ℝ] ℝ` are bounded above. These expectations are the mean gains at
time `t` of the bounded strategies trading at finitely many dates, and the bound says that the
conditional drifts of `X` along grids of times have bounded total mean variation. Martingales are
the processes for which all these expectations vanish.

Quasimartingales form a vector space (`TauCeti.IsQuasimartingale.add`,
`TauCeti.IsQuasimartingale.const_smul`) which contains the martingales with values in a Banach space
(`MeasureTheory.Martingale.isQuasimartingale`). A strongly adapted modification of a quasimartingale
is a quasimartingale (`TauCeti.IsQuasimartingale.congr`).

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§8–9.
* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.

## Provenance

The definition of `IsQuasimartingale` follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne), file
`BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean` by Rémy Degenne.
-/

public section

open MeasureTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → F}
  {P : Measure Ω}

/-- A process `X` with values in a real normed space `F` is a **quasimartingale** if it is adapted
and integrable, and if at each time `t` the expectations of the elementary integrals `(V ●L X) t` of
the simple processes `V` with values in the unit ball of the dual of `F` are bounded above. -/
structure IsQuasimartingale (𝓕 : Filtration ι mΩ) (X : ι → Ω → F) (P : Measure Ω) : Prop where
  /-- A quasimartingale is strongly adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 X
  /-- A quasimartingale is integrable at each time. -/
  integrable : ∀ t, Integrable (X t) P
  /-- At each time, the expectations of the elementary integrals of the simple processes with
  values in the unit ball of the dual are bounded above. -/
  boundedVariation : ∀ t, ∃ C : ℝ, ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
    ∫ ω, (V ●L X) t ω ∂P ≤ C

namespace IsQuasimartingale

/-- A strongly adapted modification of a quasimartingale is a quasimartingale. -/
protected theorem congr (hX : IsQuasimartingale 𝓕 X P) (hY : StronglyAdapted 𝓕 Y)
    (h : ∀ t, X t =ᵐ[P] Y t) : IsQuasimartingale 𝓕 Y P where
  stronglyAdapted := hY
  integrable t := (hX.integrable t).congr (h t)
  boundedVariation t := by
    obtain ⟨C, hC⟩ := hX.boundedVariation t
    refine ⟨C, fun V hV ↦ (integral_congr_ae ?_).trans_le (hC V hV)⟩
    change (fun ω ↦ (V ●L Y) t ω) =ᵐ[P] fun ω ↦ (V ●L X) t ω
    simp only [SimpleProcess.integralEval_apply, ← Finset.sum_fn]
    refine eventuallyEq_sum fun p _ ↦ ?_
    filter_upwards [h (min p.1 t), h (min p.2 t)] with ω h₁ h₂
    rw [h₁, h₂]

/-- The zero process is a quasimartingale. -/
protected theorem zero : IsQuasimartingale 𝓕 (0 : ι → Ω → F) P where
  stronglyAdapted _ := stronglyMeasurable_zero
  integrable _ := integrable_zero _ _ _
  boundedVariation t := ⟨0, fun V _ ↦ by simp [SimpleProcess.integralEval]⟩

/-- The sum of two quasimartingales is a quasimartingale. -/
protected theorem add (hX : IsQuasimartingale 𝓕 X P) (hY : IsQuasimartingale 𝓕 Y P) :
    IsQuasimartingale 𝓕 (X + Y) P where
  stronglyAdapted := hX.stronglyAdapted.add hY.stronglyAdapted
  integrable t := (hX.integrable t).add (hY.integrable t)
  boundedVariation t := by
    obtain ⟨C, hC⟩ := hX.boundedVariation t
    obtain ⟨D, hD⟩ := hY.boundedVariation t
    refine ⟨C + D, fun V hV ↦ ?_⟩
    rw [SimpleProcess.integralEval, SimpleProcess.integral_add_right, Pi.add_apply, integral_add'
      (V.integrable_integral_apply fun s _ ↦ hX.integrable s)
      (V.integrable_integral_apply fun s _ ↦ hY.integrable s)]
    exact add_le_add (hC V hV) (hD V hV)

/-- A scalar multiple of a quasimartingale is a quasimartingale. -/
protected theorem const_smul (hX : IsQuasimartingale 𝓕 X P) (c : ℝ) :
    IsQuasimartingale 𝓕 (c • X) P where
  stronglyAdapted := fun t ↦ (hX.stronglyAdapted t).const_smul c
  integrable t := (hX.integrable t).smul c
  boundedVariation t := by
    obtain ⟨C, hC⟩ := hX.boundedVariation t
    refine ⟨|c| * C, fun V hV ↦ ?_⟩
    -- `c X` against `V` is `|c| X` against `± V`
    have h := hC ((SignType.sign c : ℝ) • V) fun s ω ↦ by
      rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, norm_smul]
      rcases lt_trichotomy c 0 with hc | rfl | hc <;> simp [*]
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    rw [← integral_const_mul] at h'
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) h'
    simp [SimpleProcess.integralEval, ← mul_assoc, abs_mul_sign]

/-- The opposite of a quasimartingale is a quasimartingale. -/
protected theorem neg (hX : IsQuasimartingale 𝓕 X P) : IsQuasimartingale 𝓕 (-X) P := by
  simpa using hX.const_smul (-1)

/-- The difference of two quasimartingales is a quasimartingale. -/
protected theorem sub (hX : IsQuasimartingale 𝓕 X P) (hY : IsQuasimartingale 𝓕 Y P) :
    IsQuasimartingale 𝓕 (X - Y) P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

end IsQuasimartingale

end TauCeti

/-- A martingale with values in a Banach space is a quasimartingale: the expectations of its
elementary integrals vanish. -/
theorem MeasureTheory.Martingale.isQuasimartingale {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → F} {P : Measure Ω} [SigmaFiniteFiltration P 𝓕]
    (hX : Martingale X 𝓕 P) : TauCeti.IsQuasimartingale 𝓕 X P where
  stronglyAdapted := hX.stronglyAdapted
  integrable := hX.integrable
  boundedVariation t := ⟨0, fun V _ ↦ (V.integral_integral_eq_zero_of_martingale hX t).le⟩
