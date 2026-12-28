/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Martingale
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Probability.Process.SimpleProcess.Grid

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
(`MeasureTheory.Martingale.isQuasimartingale`). For a real quasimartingale, the strategies which
hold one unit of the process or nothing along a grid of times have bounded mean gains
(`TauCeti.IsQuasimartingale.exists_integral_sum_indicator_sub_le`).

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

/-- An adapted process that agrees almost surely, up to each time `t`, with a quasimartingale
depending on `t` is a quasimartingale. In particular, an adapted modification of a quasimartingale
is a quasimartingale. -/
theorem of_forall_exists_ae_eq (hX : StronglyAdapted 𝓕 X)
    (h : ∀ t, ∃ Y : ι → Ω → F, IsQuasimartingale 𝓕 Y P ∧ ∀ s ≤ t, X s =ᵐ[P] Y s) :
    IsQuasimartingale 𝓕 X P where
  stronglyAdapted := hX
  integrable t := by
    obtain ⟨Y, hY, hXY⟩ := h t
    exact (hY.integrable t).congr (hXY t le_rfl).symm
  boundedVariation t := by
    obtain ⟨Y, hY, hXY⟩ := h t
    obtain ⟨C, hC⟩ := hY.boundedVariation t
    exact ⟨C, fun V hV ↦ (integral_congr_ae (V.integral_apply_congr_ae hXY)).trans_le (hC V hV)⟩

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

/-- **A real quasimartingale has bounded mean gains.** At each time `t`, the mean gains of the
strategies which hold one unit of a real quasimartingale `X` or nothing, along nondecreasing grids
of times before `t`, are bounded above. -/
theorem exists_integral_sum_indicator_sub_le {X : ι → Ω → ℝ} (hX : IsQuasimartingale 𝓕 X P)
    (t : ι) :
    ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → s n ≤ t →
      (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ Finset.range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤
        C := by
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  refine ⟨C, fun n s A hs hst hA ↦ ?_⟩
  -- the strategy is a simple process on the grid `s`, with heights `0` and `id` in the dual of `ℝ`
  let a (k : ℕ) : Ω → ℝ →L[ℝ] ℝ := (A k).indicator fun _ ↦ .id ℝ ℝ
  have ha (k : ℕ) (ω : Ω) : ‖a k ω‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans ContinuousLinearMap.norm_id_le
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) <|
    hC (.ofGridSeq s n a (hs.monotoneOn _)
      (fun k _ ↦ stronglyMeasurable_const.indicator (hA k)) fun k _ ↦ ⟨1, ha k⟩) fun u ω ↦ ?_
  · rw [SimpleProcess.integralEval, SimpleProcess.integral_ofGridSeq_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : s (k + 1) ≤ t := (hs (Finset.mem_range.1 hk)).trans hst
    rw [min_eq_left hk, min_eq_left ((hs k.le_succ).trans hk)]
    by_cases hω : ω ∈ A k <;> simp [a, hω]
  · rw [SimpleProcess.ofGridSeq_apply]
    exact Set.PairwiseDisjoint.norm_sum_indicator_le
      (hs.pairwise_disjoint_on_Ioc_succ.set_pairwise _) zero_le_one fun k _ _ ↦ ha k ω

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
