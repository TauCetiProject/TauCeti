/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Semimartingale.Basic
import TauCeti.Probability.Martingale.Local.FiniteVariation
import TauCeti.Probability.Martingale.Local.IntegrableSup
import TauCeti.Probability.Process.IntegrableSup.Criteria
import TauCeti.Probability.Process.IntegrableSup.Variation
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.IntegrableVariation
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Probability.Semimartingale.Stability

/-!
# Special semimartingales

A semimartingale `X` is *special* if it has a semimartingale decomposition `X = X ⊥ + M + A` whose
finite variation part `A` has locally integrable variation. Special semimartingales with values in a
Banach space form a vector space which is stable under stopping. Every strongly adapted local
martingale with càdlàg paths is special.

A semimartingale is special if and only if `X - X ⊥` has locally integrable supremum. In particular,
a semimartingale with bounded jumps is special. Neither statement needs the filtration to be
right-continuous.

A decomposition whose finite variation part is predictable is unique up to indistinguishability,
and, for a right-continuous filtration, a semimartingale which has one is special. The statements
on the supremum and on predictable parts assume that the measure is σ-finite on the filtration.

## Main definitions

* `TauCeti.IsSpecialSemimartingale`: the process is a special semimartingale.

## Main statements

* `TauCeti.IsSemimartingale.isSpecialSemimartingale_iff`: a semimartingale is special iff
  `X - X ⊥` has locally integrable supremum.
* `TauCeti.IsSemimartingale.isSpecialSemimartingale_of_jump_le`: a semimartingale with bounded jumps
  is special.
* `TauCeti.IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable`: the two parts of a
  decomposition with predictable finite variation part are unique up to indistinguishability.
* `TauCeti.IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable`: a
  semimartingale with such a decomposition is special.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4c.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Special.lean` by Rémy Degenne. The definition of a special
semimartingale is that of that file.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι Ω F F' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {X Y M N A B : ι → Ω → F} {τ : Ω → WithTop ι}

/-- A **special semimartingale** is a strongly adapted process with càdlàg paths which has a
semimartingale decomposition `X = X ⊥ + M + A` whose finite variation part `A` has locally
integrable variation. -/
structure IsSpecialSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- A special semimartingale is strongly adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 X
  /-- A special semimartingale has càdlàg paths. -/
  isCadlag : ∀ ω, IsCadlag (X · ω)
  /-- A special semimartingale has a semimartingale decomposition whose finite variation part has
  locally integrable variation. -/
  exists_hasLocallyIntegrableVariation :
    ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ HasLocallyIntegrableVariation A 𝓕 P

/-- A special semimartingale is a semimartingale. -/
theorem IsSpecialSemimartingale.isSemimartingale (hX : IsSpecialSemimartingale X 𝓕 P) :
    IsSemimartingale X 𝓕 P :=
  have ⟨M, A, h, _⟩ := hX.exists_hasLocallyIntegrableVariation
  ⟨hX.stronglyAdapted, hX.isCadlag, M, A, h⟩

/-- A strongly adapted process with càdlàg paths is a special semimartingale if it has a
semimartingale decomposition whose finite variation part has locally integrable variation. -/
theorem IsSemimartingaleDecomposition.isSpecialSemimartingale
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hA : HasLocallyIntegrableVariation A 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P :=
  ⟨hX, hXc, M, A, h, hA⟩

/-- The zero process is a special semimartingale. -/
@[simp]
theorem isSpecialSemimartingale_zero : IsSpecialSemimartingale (0 : ι → Ω → F) 𝓕 P :=
  isSemimartingaleDecomposition_zero.isSpecialSemimartingale (stronglyAdapted_zero F 𝓕)
    (fun _ ↦ .const) hasLocallyIntegrableVariation_zero

/-- A strongly adapted process of finite variation and of locally integrable variation, with values
in a Banach space, is a special semimartingale. -/
theorem HasFiniteVariation.isSpecialSemimartingale [CompleteSpace F] (hv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) (hi : HasLocallyIntegrableVariation A 𝓕 P) :
    IsSpecialSemimartingale A 𝓕 P :=
  (hv.isSemimartingaleDecomposition hA).isSpecialSemimartingale hA hv.isCadlag
    (hi.sub_const (A ⊥))

/-- A strongly adapted local martingale with càdlàg paths, with values in a Banach space, is a
special semimartingale. Its initial value need not be zero, nor integrable. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isSpecialSemimartingale [CompleteSpace F]
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    IsSpecialSemimartingale M 𝓕 P :=
  have h : IsSemimartingaleDecomposition M (M - fun _ ↦ M ⊥) 0 𝓕 P :=
    { isLocalMartingale := hM.sub_bot
      stronglyAdapted := stronglyAdapted_zero F 𝓕
      hasFiniteVariation := hasFiniteVariation_zero
      localMartingale_bot := sub_self _
      finiteVariation_bot := rfl
      eq_add := fun t ω ↦ by simp }
  h.isSpecialSemimartingale hMa hMc hasLocallyIntegrableVariation_zero

/-! ### Linear operations -/

section Linear

variable [CompleteSpace F] [CompleteSpace F']

/-- The image of a special semimartingale by a continuous linear map between Banach spaces is a
special semimartingale. -/
theorem IsSpecialSemimartingale.continuousLinearMap_comp (hX : IsSpecialSemimartingale X 𝓕 P)
    (L : F →L[ℝ] F') : IsSpecialSemimartingale (fun t ω ↦ L (X t ω)) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have hL := hX.isSemimartingale.continuousLinearMap_comp L
  (h.continuousLinearMap_comp L).isSpecialSemimartingale hL.stronglyAdapted hL.isCadlag
    (hA.continuousLinearMap_comp L)

/-- A real multiple of a special semimartingale is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.const_smul (hX : IsSpecialSemimartingale X 𝓕 P)
    (c : ℝ) : IsSpecialSemimartingale (c • X) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have hc := hX.isSemimartingale.const_smul c
  (h.const_smul c).isSpecialSemimartingale hc.stronglyAdapted hc.isCadlag (hA.const_smul c)

/-- The opposite of a special semimartingale is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.neg (hX : IsSpecialSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

/-- A process is a special semimartingale iff its opposite is. -/
@[simp]
theorem isSpecialSemimartingale_neg_iff :
    IsSpecialSemimartingale (-X) 𝓕 P ↔ IsSpecialSemimartingale X 𝓕 P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

variable [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- The sum of two special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.add (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) : IsSpecialSemimartingale (X + Y) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have ⟨_, _, h', hB⟩ := hY.exists_hasLocallyIntegrableVariation
  have hs := hX.isSemimartingale.add hY.isSemimartingale
  (h.add h').isSpecialSemimartingale hs.stronglyAdapted hs.isCadlag <|
    hA.add hB fun t ↦ ((h.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable

/-- The difference of two special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.sub (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) : IsSpecialSemimartingale (X - Y) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A finite sum of special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.finsetSum {κ : Type*} {s : Finset κ}
    {Z : κ → ι → Ω → F} (h : ∀ k ∈ s, IsSpecialSemimartingale (Z k) 𝓕 P) :
    IsSpecialSemimartingale (∑ k ∈ s, Z k) 𝓕 P :=
  Finset.sum_induction Z (IsSpecialSemimartingale · 𝓕 P) (fun _ _ ↦ .add)
    isSpecialSemimartingale_zero h

end Linear

/-! ### Stopping -/

section Stopping

variable [CompleteSpace F] [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- A special semimartingale stopped at a stopping time is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.stoppedProcess (hX : IsSpecialSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSpecialSemimartingale (stoppedProcess X τ) 𝓕 P :=
  have ⟨_, A, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have hs := hX.isSemimartingale.stoppedProcess hτ
  (h.stoppedProcess hτ).isSpecialSemimartingale hs.stronglyAdapted hs.isCadlag <|
    isStable_iff_stopIndicator.1 (𝓕.isStable_hasLocallyIntegrableVariation P) A hA τ hτ

/-- For a special semimartingale `X` and a stopping time `τ`, the process `1_{τ > ⊥} X^τ` is a
special semimartingale. -/
protected theorem IsSpecialSemimartingale.stopIndicator (hX : IsSpecialSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSpecialSemimartingale (stopIndicator τ X) 𝓕 P :=
  have ⟨_, A, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have hs := hX.isSemimartingale.stopIndicator hτ
  (h.stopIndicator hτ).isSpecialSemimartingale hs.stronglyAdapted hs.isCadlag <|
    isStable_iff_stopIndicator.1 (𝓕.isStable_hasLocallyIntegrableVariation P) A hA τ hτ

/-- Special semimartingales form a stable class. -/
theorem isStable_isSpecialSemimartingale :
    IsStable 𝓕 fun X : ι → Ω → F ↦ IsSpecialSemimartingale X 𝓕 P :=
  isStable_iff_stopIndicator.2 fun _ hX _ hτ ↦ hX.stopIndicator hτ

end Stopping

/-! ### Jumps along a decomposition -/

/-- Along a semimartingale decomposition `X = X ⊥ + M + A`, with values in a Banach space, the jump
of `X` is the sum of the jumps of `M` and of `A`, provided that the path of `M` is càdlàg. -/
theorem IsSemimartingaleDecomposition.jump_eq_add [CompleteSpace F]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) {ω : Ω} (hM : IsCadlag (M · ω)) (t : ι) :
    X t ω - leftLimProcess X t ω =
      (M t ω - leftLimProcess M t ω) + (A t ω - leftLimProcess A t ω) := by
  have hX : X = (fun _ ↦ X ⊥) + M + A := funext₂ h.eq_add
  have hA := (h.isCadlag_finiteVariation ω).tendsto_nhdsLT t
  have h0 : ∃ l, Filter.Tendsto (fun _ : ι ↦ X ⊥ ω) (nhdsWithin t (Set.Iio t)) (nhds l) :=
    ⟨_, tendsto_const_nhds⟩
  have h0M : ∃ l, Filter.Tendsto (((fun _ ↦ X ⊥) + M : ι → Ω → F) · ω)
      (nhdsWithin t (Set.Iio t)) (nhds l) :=
    have ⟨_, hl⟩ := hM.tendsto_nhdsLT t
    ⟨_, tendsto_const_nhds.add hl⟩
  have hleft : leftLimProcess X t ω = X ⊥ ω + leftLimProcess M t ω + leftLimProcess A t ω := by
    refine (congrArg (leftLimProcess · t ω) hX).trans ?_
    rw [leftLimProcess_add h0M hA, leftLimProcess_add (X := fun _ ↦ X ⊥) h0 (hM.tendsto_nhdsLT t),
      leftLimProcess_const]
  rw [h.eq_add t ω, hleft]
  abel

/-! ### Characterization by the supremum -/

section Characterization

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ}
  [SigmaFiniteFiltration P 𝓕] [CompleteSpace F] {X M A : ι → Ω → F}

/-- Let `X = X ⊥ + M + A` be a semimartingale decomposition. Then `A` has locally integrable
variation if and only if `X - X ⊥` has locally integrable supremum. -/
theorem IsSemimartingaleDecomposition.hasLocallyIntegrableVariation_iff_hasLocallyIntegrableSup
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    HasLocallyIntegrableVariation A 𝓕 P ↔ HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  have hM := h.isLocalMartingale.hasLocallyIntegrableSup
  have hsum : M + A = X - fun _ ↦ X ⊥ := by rw [h.localMartingale_eq, sub_add_cancel]
  have hmeas {Z : ι → Ω → F} (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsRightContinuous (Z · ω)) :
      HasStronglyMeasurableSupProcess Z :=
    hasStronglyMeasurableSupProcess_iff.2 <|
      hZ.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous hZc
  have hAc := h.hasFiniteVariation.isRightContinuous
  -- `M` need not be adapted or càdlàg, but its stages along a localizing sequence are.
  have hMA : Locally HasStronglyMeasurableSupProcess 𝓕 (M + A) P := by
    obtain ⟨σ, hσ, hY⟩ :=
      locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 h.isLocalMartingale)
    refine locally_iff_stopIndicator.2 ⟨σ, hσ, fun n ↦ ?_⟩
    have hAσ := h.stronglyAdapted.stopIndicator hAc (hσ.isStoppingTime n)
    rw [stopIndicator_add]
    exact hmeas ((hY n).1.stronglyAdapted.add hAσ)
      fun ω ↦ ((hY n).2 ω).isRightContinuous.add (hAc ω).stopIndicator
  rw [h.hasFiniteVariation.hasLocallyIntegrableVariation_iff_locally_lintegral_eVariationOn_lt_top,
    ← h.stronglyAdapted.hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top
      h.hasFiniteVariation, ← hsum]
  refine ⟨fun hA ↦ hM.add hA hMA, fun hS ↦ ?_⟩
  simpa only [add_sub_cancel_left] using
    hS.sub hM (.of_prop <| by
      simpa only [add_sub_cancel_left] using hmeas h.stronglyAdapted hAc)

/-- **Characterization of special semimartingales**: a semimartingale with values in a Banach space
is special if and only if `X - X ⊥` has locally integrable supremum. The filtration is σ-finite and
need not be right-continuous. -/
theorem IsSemimartingale.isSpecialSemimartingale_iff (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔ HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨M, A, hMA, hA⟩ := h.exists_hasLocallyIntegrableVariation
    exact hMA.hasLocallyIntegrableVariation_iff_hasLocallyIntegrableSup.1 hA
  · obtain ⟨M, A, hMA⟩ := hX.exists_isSemimartingaleDecomposition
    exact hMA.isSpecialSemimartingale hX.stronglyAdapted hX.isCadlag <|
      hMA.hasLocallyIntegrableVariation_iff_hasLocallyIntegrableSup.2 h

/-- A semimartingale whose jumps are almost surely bounded by a constant is special. The filtration
is σ-finite and need not be right-continuous. -/
theorem IsSemimartingale.isSpecialSemimartingale_of_jump_le (hX : IsSemimartingale X 𝓕 P) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale_iff.2 <|
    hX.stronglyAdapted.hasLocallyIntegrableSup_sub_bot_of_jump_le hX.isCadlag hjump

end Characterization

/-! ### Decompositions with a predictable finite variation part -/

section Predictable

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {X M N A B : ι → Ω → F}

/-- A strongly adapted process with càdlàg paths which has a semimartingale decomposition with a
predictable finite variation part is a special semimartingale. The filtration is right-continuous
and the measure is σ-finite on `𝓕 ⊥`. -/
theorem IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable
    [SigmaFinite (P.trim (𝓕.le ⊥))] [𝓕.IsRightContinuous]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hA : IsStronglyPredictable 𝓕 A) :
    IsSpecialSemimartingale X 𝓕 P :=
  h.isSpecialSemimartingale hX hXc (hA.hasLocallyIntegrableVariation h.hasFiniteVariation)

/-- **Uniqueness of the canonical decomposition**: two semimartingale decompositions of a process,
with values in a Banach space, whose finite variation parts are predictable have indistinguishable
finite variation parts and indistinguishable local martingale parts. No integrability of the finite
variation parts is assumed. -/
theorem IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable [CompleteSpace F]
    [SigmaFiniteFiltration P 𝓕] (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (h' : IsSemimartingaleDecomposition X N B 𝓕 P)
    (hB : IsStronglyPredictable 𝓕 B) : A ≡ᵐ[P] B ∧ M ≡ᵐ[P] N := by
  have hsum : M + A = N + B := by
    rw [h.localMartingale_eq, h'.localMartingale_eq, sub_add_cancel, sub_add_cancel]
  refine doob_meyer_unique_of_isLocalMartingale (.of_forall fun ω t ↦ by rw [hsum])
    h.isLocalMartingale h'.isLocalMartingale hA h.hasFiniteVariation.isRightContinuous
    h.hasFiniteVariation.locallyBoundedVariationOn hB h'.hasFiniteVariation.isRightContinuous
    h'.hasFiniteVariation.locallyBoundedVariationOn ?_
  rw [h.finiteVariation_bot, h'.finiteVariation_bot]

end Predictable

end TauCeti
