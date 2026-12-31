/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.Quasimartingale.Indicator
import TauCeti.Probability.Martingale.Quasimartingale.IntegrableSup

/-!
# Local martingales have locally integrable supremum

On a right-continuous filtration, for a measure which is σ-finite on each σ-algebra of the
filtration, a local martingale with values in a Banach space has locally integrable supremum, so it
can be localized by martingales with càdlàg paths whose running suprema `⨆ s ≤ t, ‖M s‖ₑ` are all
integrable. The filtration need not be complete. This is what one uses to integrate the jumps of a
local martingale, and to show that the local martingale part of a special semimartingale has locally
integrable supremum. Real local submartingales also have locally integrable supremum. For real
submartingales with right-continuous paths which are almost surely bounded on every interval
`[⊥, t]`, the filtration need not be right-continuous.

A local martingale (`ProbabilityTheory.IsLocalMartingale`) is a process which is locally a
martingale with càdlàg paths, and "locally" is Mathlib's `ProbabilityTheory.Locally`: the process is
stopped at `τ n` and multiplied by the indicator of `{⊥ < τ n}`, so nothing is assumed of the
integrability of its initial value. The time index is a conditionally complete linear order with a
least element whose order topology is second countable, for instance `ℝ≥0`, `ℕ` or a compact
interval.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`: a local martingale has locally
  integrable supremum.
* `ProbabilityTheory.IsLocalMartingale.locally_martingale_isCadlag_hasIntegrableSup`: a local
  martingale is locally a càdlàg martingale with integrable supremum.
* `MeasureTheory.Submartingale.hasLocallyIntegrableSup` and
  `ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup`: real submartingales with
  right-continuous, almost surely locally bounded paths and real local submartingales have locally
  integrable supremum.

## Implementation notes

Martingales with values in a Banach space and real submartingales are quasimartingales
(`MeasureTheory.Martingale.isQuasimartingale`, `MeasureTheory.Submartingale.isQuasimartingale`), so
`TauCeti.IsQuasimartingale.hasLocallyIntegrableSup` applies to those with càdlàg paths, which are
bounded on every interval `[⊥, t]` (`IsCadlag.bddAbove_norm_image_Iic`). The local statements follow
since the processes with integrable supremum form a stable class. Càdlàg martingales are also of
class DL, but the result for that class (`TauCeti.IsClassDL.hasLocallyIntegrableSup`) is for
filtrations with complete trims.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4–1.5.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §§1c–1e.

## Provenance

The statements on local martingales and local submartingales correspond to results of
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was copied; the statements
and proofs here are written from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {P : Measure Ω}
  [SigmaFiniteFiltration P ℱ] [NormedAddCommGroup E]

namespace ProbabilityTheory.IsLocalMartingale

variable [ℱ.IsRightContinuous] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- **Local martingales have locally integrable supremum**, on a right-continuous σ-finite
filtration. -/
theorem hasLocallyIntegrableSup (hX : IsLocalMartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1
      (hY.1.isQuasimartingale.hasLocallyIntegrableSup (fun ω ↦ (hY.2 ω).isRightContinuous)
        (ae_of_all _ fun ω t ↦ ((hY.2 ω).bddAbove_norm_image_Iic t).mono
          (Set.image_mono Set.Icc_subset_Iic_self))))
    (isLocalMartingale_iff.1 hX)

/-- On a right-continuous σ-finite filtration, a local martingale is locally a martingale with
càdlàg paths and integrable supremum. -/
theorem locally_martingale_isCadlag_hasIntegrableSup (hX : IsLocalMartingale X ℱ P) :
    Locally (fun Y ↦ (Martingale Y ℱ P ∧ ∀ ω, IsCadlag (Y · ω)) ∧ HasIntegrableSup Y P) ℱ X P :=
  (ℱ.isStable_martingale_isCadlag.locally_and_iff (ℱ.isStable_hasIntegrableSup P)).2
    ⟨isLocalMartingale_iff.1 hX, hasLocallyIntegrableSup_iff.1 hX.hasLocallyIntegrableSup⟩

end ProbabilityTheory.IsLocalMartingale

variable {X : ι → Ω → ℝ}

/-- On a σ-finite filtration, a real submartingale has locally integrable supremum if its paths are
right-continuous and almost surely bounded on every interval `[⊥, t]`, for instance càdlàg. The
filtration need not be right-continuous. -/
theorem MeasureTheory.Submartingale.hasLocallyIntegrableSup (hX : Submartingale X ℱ P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (hb : ∀ᵐ ω ∂P, ∀ t, BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc ⊥ t)) :
    HasLocallyIntegrableSup X ℱ P :=
  hX.isQuasimartingale.hasLocallyIntegrableSup hc hb

/-- **Real local submartingales have locally integrable supremum**, on a right-continuous σ-finite
filtration. -/
theorem ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup
    [ℱ.IsRightContinuous] (hX : IsLocalSubmartingale X ℱ P) : HasLocallyIntegrableSup X ℱ P :=
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  hasLocallyIntegrableSup_iff.2 <| (ℱ.isStable_hasIntegrableSup P).locally_induction'
    (fun _ hY ↦ hasLocallyIntegrableSup_iff.1
      (hY.1.hasLocallyIntegrableSup (fun ω ↦ (hY.2 ω).isRightContinuous)
        (ae_of_all _ fun ω t ↦ ((hY.2 ω).bddAbove_norm_image_Iic t).mono
          (Set.image_mono Set.Icc_subset_Iic_self))))
    (isLocalSubmartingale_iff.1 hX)
