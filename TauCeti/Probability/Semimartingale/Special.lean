/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Compensator.Basic
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Semimartingale.Stability
import TauCeti.Probability.Martingale.Local.FiniteVariation
import TauCeti.Probability.Martingale.Local.IntegrableSup
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.IntegrableSup.Criteria
import TauCeti.Probability.Process.IntegrableSup.Variation
import TauCeti.Probability.Process.Predictable.IntegrableVariation
import TauCeti.Probability.Process.SupremumProcess

/-!
# Special semimartingales

A semimartingale `X` is *special* when it has a semimartingale decomposition `X = X ⊥ + M + A`
(`TauCeti.IsSemimartingaleDecomposition`) whose finite variation part `A` has locally integrable
variation (`TauCeti.HasLocallyIntegrableVariation`). Among its decompositions, at most one has a
predictable finite variation part, up to indistinguishability: this is the *canonical decomposition*
of `X`. It is what identifies the drift of a special semimartingale, for instance of a
quasimartingale or of a real local submartingale, whose canonical decomposition is its Doob–Meyer
decomposition.

A semimartingale is special if and only if `X - X ⊥` has locally integrable supremum. In particular,
a semimartingale is special if, up to each time, its jumps are almost surely bounded by a constant
plus an integrable random variable. Neither statement needs the filtration to be
right-continuous. For a right-continuous filtration, a semimartingale which has a decomposition with
a predictable finite variation part is special. These three statements assume that the measure is
σ-finite on the filtration.

## Main definitions

* `TauCeti.IsSpecialSemimartingale X 𝓕 P`: `X` is a special semimartingale.

## Main statements

* `TauCeti.IsSpecialSemimartingale.isSemimartingale`: a special semimartingale is a semimartingale.
* `TauCeti.HasLocallyIntegrableVariation.isSpecialSemimartingale`,
  `ProbabilityTheory.IsLocalMartingale.isSpecialSemimartingale`: for values in a Banach space,
  strongly adapted processes of finite variation and locally integrable variation, and strongly
  adapted local martingales with càdlàg paths, are special semimartingales.
* `MeasureTheory.StronglyAdapted.isSpecialSemimartingale_of_integrable_succ_sub`: on a locally
  finite successor order such as `ℕ`, a strongly adapted process with integrable increments is a
  special semimartingale.
* `TauCeti.IsSpecialSemimartingale.add`, `TauCeti.IsSpecialSemimartingale.continuousLinearMap_comp`,
  `TauCeti.IsSpecialSemimartingale.stopIndicator`, `TauCeti.isStable_isSpecialSemimartingale` and
  their relatives: special semimartingales form a vector space and a stable class.
* `TauCeti.IsSemimartingale.isSpecialSemimartingale_iff`: a semimartingale is special iff
  `X - X ⊥` has locally integrable supremum.
* `TauCeti.IsSemimartingale.isSpecialSemimartingale_of_jump_le_integrable` and
  `TauCeti.IsSemimartingale.isSpecialSemimartingale_of_jump_le`: a semimartingale whose jumps up to
  each time are almost surely bounded by a constant plus an integrable random variable, in
  particular one whose jumps are bounded by a deterministic constant, is special.
* `TauCeti.IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable`: a
  semimartingale with a predictable finite variation part is special.
* `TauCeti.IsSemimartingaleDecomposition.indist_finiteVariation_of_isStronglyPredictable` and
  `TauCeti.IsSemimartingaleDecomposition.indist_localMartingale_of_isStronglyPredictable`:
  **uniqueness of the canonical decomposition**. Two decompositions of a process with predictable
  finite variation parts are indistinguishable. No integrability of the variation and no usual
  conditions are needed.
* `TauCeti.IsSemimartingaleDecomposition.compensator`: replacing the finite variation part `A` of a
  decomposition by a compensator `C` of `A` gives the decomposition `X = X ⊥ + (M + (A - C)) + C`,
  whose finite variation part is predictable.
* `MeasureTheory.StronglyAdapted.isSemimartingaleDecomposition_predictablePart` and
  `TauCeti.IsSemimartingaleDecomposition.indist_predictablePart`: in discrete time, the canonical
  decomposition of an adapted integrable process is its Doob decomposition.

## Implementation notes

The definition asks for a decomposition with the everywhere equalities of
`TauCeti.IsSemimartingaleDecomposition`, exactly as `TauCeti.IsSemimartingale` does, and adds
locally integrable variation of the finite variation part. It does not ask that part to be
predictable: that such a decomposition exists for every special semimartingale is a consequence of
the existence of compensators of processes of locally integrable variation, through
`TauCeti.IsSemimartingaleDecomposition.compensator`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4c.

## Provenance

The definition `IsSpecialSemimartingale` is that of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Special.lean` by Rémy Degenne.

The characterization by the supremum and the theorem on bounded jumps are also formalized in that
file, as `IsSemimartingale.isSpecialSemimartingale_iff` and
`IsSemimartingale.isSpecialSemimartingale_of_jump_le`, and the criterion by a predictable finite
variation part in `BrownianMotion/Semimartingale/Canonical.lean`, Copyright (c) 2026 Rémy Degenne,
by Rémy Degenne, as
`IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable`. The filtrations
there satisfy the usual conditions. The proofs follow the same plan. No code was copied.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι Ω F F' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {X Y M N A B C : ι → Ω → F} {τ : Ω → WithTop ι}

/-- A **special semimartingale** is a strongly adapted process with càdlàg paths which has a
semimartingale decomposition `X = X ⊥ + M + A` (see `TauCeti.IsSemimartingaleDecomposition`) whose
finite variation part `A` has locally integrable variation. -/
structure IsSpecialSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    Prop where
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
  have ⟨_, _, h, _⟩ := hX.exists_hasLocallyIntegrableVariation
  ⟨hX.stronglyAdapted, hX.isCadlag, _, _, h⟩

/-- A semimartingale with a decomposition whose finite variation part has locally integrable
variation is a special semimartingale. -/
theorem IsSemimartingale.isSpecialSemimartingale (hX : IsSemimartingale X 𝓕 P)
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : HasLocallyIntegrableVariation A 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P :=
  ⟨hX.stronglyAdapted, hX.isCadlag, M, A, h, hA⟩

/-- A process is a special semimartingale iff it is a semimartingale with a decomposition whose
finite variation part has locally integrable variation. -/
theorem isSpecialSemimartingale_iff :
    IsSpecialSemimartingale X 𝓕 P ↔ IsSemimartingale X 𝓕 P ∧
      ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ HasLocallyIntegrableVariation A 𝓕 P :=
  ⟨fun h ↦ ⟨h.isSemimartingale, h.exists_hasLocallyIntegrableVariation⟩,
    fun ⟨h, _, _, hMA, hA⟩ ↦ h.isSpecialSemimartingale hMA hA⟩

/-! ### Examples -/

/-- A strongly adapted process of finite variation and locally integrable variation, with values in
a Banach space, is a special semimartingale. -/
theorem HasLocallyIntegrableVariation.isSpecialSemimartingale [CompleteSpace F]
    (hA : HasLocallyIntegrableVariation A 𝓕 P) (hv : HasFiniteVariation A)
    (hA_adapted : StronglyAdapted 𝓕 A) : IsSpecialSemimartingale A 𝓕 P :=
  (hv.isSemimartingale hA_adapted).isSpecialSemimartingale
    (hv.isSemimartingaleDecomposition hA_adapted) (hA.sub_const (A ⊥))

/-- The zero process is a special semimartingale. -/
@[simp]
theorem isSpecialSemimartingale_zero : IsSpecialSemimartingale (0 : ι → Ω → F) 𝓕 P :=
  isSemimartingale_zero.isSpecialSemimartingale isSemimartingaleDecomposition_zero
    hasLocallyIntegrableVariation_zero

/-- A strongly adapted local martingale with càdlàg paths, with values in a Banach space, is a
special semimartingale: its decomposition `X = X ⊥ + (X - X ⊥) + 0` has the finite variation part
`0`. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isSpecialSemimartingale [CompleteSpace F]
    (hM : IsLocalMartingale X 𝓕 P) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  (hM.isSemimartingale hX hXc).isSpecialSemimartingale hM.isSemimartingaleDecomposition
    hasLocallyIntegrableVariation_zero

/-- **Special semimartingales in discrete time.** On a locally finite successor order, such as `ℕ`,
a strongly adapted process with integrable increments is a special semimartingale: the finite
variation part of its decomposition `X = X ⊥ + 0 + (X - X ⊥)` has locally integrable variation. The
initial value need not be integrable. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSpecialSemimartingale_of_integrable_succ_sub
    [SuccOrder ι] [LocallyFiniteOrder ι] (hX : StronglyAdapted 𝓕 X)
    (hX_int : ∀ t, Integrable (X (Order.succ t) - X t) P) : IsSpecialSemimartingale X 𝓕 P :=
  (hX.isSemimartingale_of_locallyFiniteOrder (P := P)).isSpecialSemimartingale
    hX.isSemimartingaleDecomposition_of_locallyFiniteOrder
    ((hasLocallyIntegrableVariation_of_integrable_succ_sub 𝓕 hX_int).sub_const (X ⊥))

/-! ### Linear operations and stopping -/

section Stability

variable [CompleteSpace F] [CompleteSpace F']

/-- The image of a special semimartingale by a continuous linear map between Banach spaces is a
special semimartingale. -/
theorem IsSpecialSemimartingale.continuousLinearMap_comp (hX : IsSpecialSemimartingale X 𝓕 P)
    (L : F →L[ℝ] F') : IsSpecialSemimartingale (fun t ω ↦ L (X t ω)) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  (hX.isSemimartingale.continuousLinearMap_comp L).isSpecialSemimartingale
    (h.continuousLinearMap_comp L) (hA.continuousLinearMap_comp L)

/-- A real multiple of a special semimartingale is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.const_smul (hX : IsSpecialSemimartingale X 𝓕 P)
    (c : ℝ) : IsSpecialSemimartingale (c • X) 𝓕 P := by
  simpa only [Pi.smul_def, smul_apply, ContinuousLinearMap.id_apply] using
    hX.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ F)

/-- The opposite of a special semimartingale is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.neg (hX : IsSpecialSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

omit [CompleteSpace F'] in
/-- A process is a special semimartingale iff its opposite is. -/
@[simp]
theorem isSpecialSemimartingale_neg_iff :
    IsSpecialSemimartingale (-X) 𝓕 P ↔ IsSpecialSemimartingale X 𝓕 P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

variable [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

omit [CompleteSpace F'] in
/-- The sum of two special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.add (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) : IsSpecialSemimartingale (X + Y) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have ⟨_, _, h', hB⟩ := hY.exists_hasLocallyIntegrableVariation
  (hX.isSemimartingale.add hY.isSemimartingale).isSpecialSemimartingale (h.add h')
    (hA.add hB fun t ↦ ((h.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable)

omit [CompleteSpace F'] in
/-- The difference of two special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.sub (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) : IsSpecialSemimartingale (X - Y) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

omit [CompleteSpace F'] in
/-- A finite sum of special semimartingales is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.finsetSum {κ : Type*} {s : Finset κ}
    {Z : κ → ι → Ω → F} (h : ∀ k ∈ s, IsSpecialSemimartingale (Z k) 𝓕 P) :
    IsSpecialSemimartingale (∑ k ∈ s, Z k) 𝓕 P :=
  Finset.sum_induction Z (IsSpecialSemimartingale · 𝓕 P) (fun _ _ ↦ .add)
    isSpecialSemimartingale_zero h

omit [CompleteSpace F'] in
/-- A special semimartingale stopped at a stopping time is a special semimartingale. -/
protected theorem IsSpecialSemimartingale.stoppedProcess (hX : IsSpecialSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSpecialSemimartingale (stoppedProcess X τ) 𝓕 P :=
  have ⟨_, A, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  (hX.isSemimartingale.stoppedProcess hτ).isSpecialSemimartingale (h.stoppedProcess hτ)
    (isStable_iff_stopIndicator.1 (𝓕.isStable_hasLocallyIntegrableVariation P) A hA τ hτ)

omit [CompleteSpace F'] in
/-- For a special semimartingale `X` and a stopping time `τ`, the process `1_{τ > ⊥} X^τ` is a
special semimartingale. -/
protected theorem IsSpecialSemimartingale.stopIndicator (hX : IsSpecialSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSpecialSemimartingale (stopIndicator τ X) 𝓕 P :=
  have ⟨_, A, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  (hX.isSemimartingale.stopIndicator hτ).isSpecialSemimartingale (h.stopIndicator hτ)
    (isStable_iff_stopIndicator.1 (𝓕.isStable_hasLocallyIntegrableVariation P) A hA τ hτ)

omit [CompleteSpace F'] in
/-- Special semimartingales form a stable class. -/
theorem isStable_isSpecialSemimartingale :
    IsStable 𝓕 fun X : ι → Ω → F ↦ IsSpecialSemimartingale X 𝓕 P :=
  isStable_iff_stopIndicator.2 fun _ hX _ hτ ↦ hX.stopIndicator hτ

end Stability

/-! ### The canonical decomposition -/

section Canonical

variable [CompleteSpace F] [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- **Canonical decomposition from a compensator.** If `X = X ⊥ + M + A` is a semimartingale
decomposition and `C` is a compensator of `A`, then `X = X ⊥ + (M + (A - C)) + C` is a
semimartingale decomposition, whose finite variation part `C` is predictable and of locally
integrable variation. -/
theorem IsSemimartingaleDecomposition.compensator (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hC : IsPredictableCompensator A C 𝓕 P) :
    IsSemimartingaleDecomposition X (M + (A - C)) C 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.add hC.isLocalMartingale_sub
  stronglyAdapted := hC.stronglyAdapted
  hasFiniteVariation := hC.hasFiniteVariation
  localMartingale_bot := by
    simp [h.localMartingale_bot, h.finiteVariation_bot, hC.bot_eq_zero]
  finiteVariation_bot := hC.bot_eq_zero
  eq_add t ω := by
    rw [h.eq_add t ω]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

end Canonical

section Uniqueness

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] [CompleteSpace F]
  {X M N A B : ι → Ω → F}

/-- **Uniqueness of the canonical decomposition**, for the finite variation part: if
`X = X ⊥ + M + A` and `X = X ⊥ + N + B` are two semimartingale decompositions whose finite variation
parts `A` and `B` are predictable, then `A` and `B` are indistinguishable. Neither locally
integrable variation nor the usual conditions are needed. -/
theorem IsSemimartingaleDecomposition.indist_finiteVariation_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (h' : IsSemimartingaleDecomposition X N B 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hB : IsStronglyPredictable 𝓕 B) : A ≡ᵐ[P] B :=
  (doob_meyer_unique_of_isLocalMartingale (M := M) (M' := N)
    (.of_forall fun ω t ↦ by
      have h₁ := h.eq_add t ω
      rw [h'.eq_add t ω, add_assoc, add_assoc] at h₁
      simpa only [Pi.add_apply] using (add_left_cancel h₁).symm)
    h.isLocalMartingale h'.isLocalMartingale hA h.hasFiniteVariation.isRightContinuous
    h.hasFiniteVariation.locallyBoundedVariationOn hB h'.hasFiniteVariation.isRightContinuous
    h'.hasFiniteVariation.locallyBoundedVariationOn
    (.of_forall fun ω ↦ by rw [h.finiteVariation_bot, h'.finiteVariation_bot])).1

/-- **Uniqueness of the canonical decomposition**, for the local martingale part: if
`X = X ⊥ + M + A` and `X = X ⊥ + N + B` are two semimartingale decompositions whose finite variation
parts `A` and `B` are predictable, then `M` and `N` are indistinguishable. -/
theorem IsSemimartingaleDecomposition.indist_localMartingale_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (h' : IsSemimartingaleDecomposition X N B 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hB : IsStronglyPredictable 𝓕 B) : M ≡ᵐ[P] N := by
  filter_upwards [h.indist_finiteVariation_of_isStronglyPredictable h' hA hB] with ω hω t
  rw [h.localMartingale_apply, h'.localMartingale_apply, hω t]

end Uniqueness

/-! ### Characterization by the supremum -/

section Characterization

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {𝓕 : Filtration ι mΩ}
  [SigmaFiniteFiltration P 𝓕] [CompleteSpace F] {X M A : ι → Ω → F}

/-- Let `X = X ⊥ + M + A` be a semimartingale decomposition. Then `A` has locally integrable
variation if and only if `X - X ⊥` has locally integrable supremum. -/
theorem IsSemimartingaleDecomposition.hasLocallyIntegrableVariation_iff_hasLocallyIntegrableSup
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    HasLocallyIntegrableVariation A 𝓕 P ↔ HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  have hsum : M + A = X - fun _ ↦ X ⊥ := by rw [h.localMartingale_eq, sub_add_cancel]
  have hAc := h.hasFiniteVariation.isRightContinuous
  -- `M` need not be adapted or càdlàg, but its stages along a localizing sequence are.
  have hMA : Locally (fun Y ↦ StronglyAdapted 𝓕 Y ∧ ∀ ω, IsRightContinuous (Y · ω)) 𝓕 (M + A) P :=
    Locally.map₂ 𝓕.isStable_martingale_isCadlag 𝓕.isStable_stronglyAdapted_hasFiniteVariation
      (isLocalMartingale_iff.1 h.isLocalMartingale)
      (.of_prop ⟨h.stronglyAdapted, h.hasFiniteVariation⟩) (· + ·) (add_zero 0)
      fun _ _ hY hZ ↦ ⟨hY.1.stronglyAdapted.add hZ.1,
        fun ω ↦ (hY.2 ω).isRightContinuous.add (hZ.2.isRightContinuous ω)⟩
  -- The local integrability of the supremum of `M + A` does not depend on the σ-algebra on time, so
  -- take the Borel one.
  rw [← hsum, hMA.hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top_of_isRightContinuous]
  let : MeasurableSpace ι := borel ι
  have : BorelSpace ι := ⟨rfl⟩
  rw [← hMA.hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top_of_isRightContinuous]
  have hM := h.isLocalMartingale.hasLocallyIntegrableSup
  have hmeas {Z : ι → Ω → F} (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsRightContinuous (Z · ω)) :
      HasStronglyMeasurableSupProcess Z :=
    hasStronglyMeasurableSupProcess_iff.2 <|
      hZ.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous hZc
  rw [h.hasFiniteVariation.hasLocallyIntegrableVariation_iff_locally_lintegral_eVariationOn_lt_top,
    ← h.stronglyAdapted.hasLocallyIntegrableSup_iff_locally_lintegral_eVariationOn_lt_top
      h.hasFiniteVariation]
  refine ⟨fun hA ↦ hM.add hA (hMA.mono fun _ hY ↦ hmeas hY.1 hY.2), fun hS ↦ ?_⟩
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
    exact hX.isSpecialSemimartingale hMA <|
      hMA.hasLocallyIntegrableVariation_iff_hasLocallyIntegrableSup.2 h

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] in
/-- A semimartingale is special if, up to each time `T`, its jumps are almost surely bounded by a
constant plus an integrable random variable, both of which may depend on `T`. The filtration is
σ-finite and need not be right-continuous. -/
theorem IsSemimartingale.isSpecialSemimartingale_of_jump_le_integrable
    (hX : IsSemimartingale X 𝓕 P)
    (hjump : ∀ T, ∃ (C : ℝ) (g : Ω → ℝ), Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω - leftLimProcess X t ω‖ ≤ C + g ω) :
    IsSpecialSemimartingale X 𝓕 P := by
  borelize ι
  exact hX.isSpecialSemimartingale_iff.2 <|
    hX.stronglyAdapted.hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable hX.isCadlag hjump

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] in
/-- A semimartingale whose jumps are almost surely bounded by a constant is special. The filtration
is σ-finite and need not be right-continuous. -/
theorem IsSemimartingale.isSpecialSemimartingale_of_jump_le (hX : IsSemimartingale X 𝓕 P) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale_of_jump_le_integrable fun _ ↦ ⟨C, 0, integrable_zero _ _ _,
    hjump.mono fun ω h t _ ↦ by simpa only [Pi.zero_apply, add_zero] using h t⟩

end Characterization

/-! ### Decompositions with a predictable finite variation part -/

section Predictable

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {X M A : ι → Ω → F}

/-- A semimartingale which has a semimartingale decomposition with a predictable finite variation
part is a special semimartingale. The filtration is right-continuous and the measure is σ-finite on
`𝓕 ⊥`. -/
theorem IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable
    [SigmaFinite (P.trim (𝓕.le ⊥))] [𝓕.IsRightContinuous]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hX : IsSemimartingale X 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) : IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale h (hA.hasLocallyIntegrableVariation h.hasFiniteVariation)

end Predictable

/-! ### Discrete time -/

section Discrete

variable {𝓕 : Filtration ℕ mΩ} [SigmaFiniteFiltration P 𝓕] [CompleteSpace F] {X M A : ℕ → Ω → F}

/-- **The canonical decomposition in discrete time.** For an adapted process `X` with integrable
values, `X = X 0 + (X - X 0 - Xᵖ) + Xᵖ` is a semimartingale decomposition, where
`Xᵖ n = ∑ k ∈ range n, P[X (k + 1) - X k | 𝓕 k]` is the predictable part of Doob's decomposition of
`X` (`MeasureTheory.predictablePart`). -/
theorem _root_.MeasureTheory.StronglyAdapted.isSemimartingaleDecomposition_predictablePart
    (hX : StronglyAdapted 𝓕 X) (hX_int : ∀ n, Integrable (X n) P) :
    IsSemimartingaleDecomposition X (X - (fun _ ↦ X 0) - predictablePart X 𝓕 P)
      (predictablePart X 𝓕 P) 𝓕 P := by
  have hC : IsPredictableCompensator (X - fun _ ↦ X ⊥) (predictablePart X 𝓕 P) 𝓕 P := by
    convert (hX.isPredictableCompensator_predictablePart hX_int).add_isLocalMartingale
      (isLocalMartingale_const_of_stronglyMeasurable (hX ⊥).neg) using 1
    ext n ω
    simp [sub_eq_add_neg]
  have h := (hX.isSemimartingaleDecomposition_of_locallyFiniteOrder (P := P)).compensator hC
  rwa [zero_add, Nat.bot_eq_zero] at h

/-- In discrete time, the predictable finite variation part of a semimartingale decomposition of an
adapted process with integrable values is indistinguishable from the predictable part of Doob's
decomposition (`MeasureTheory.predictablePart`). -/
theorem IsSemimartingaleDecomposition.indist_predictablePart
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hX : StronglyAdapted 𝓕 X) (hX_int : ∀ n, Integrable (X n) P) :
    A ≡ᵐ[P] predictablePart X 𝓕 P :=
  h.indist_finiteVariation_of_isStronglyPredictable
    (hX.isSemimartingaleDecomposition_predictablePart hX_int) hA
    (hX.isPredictableCompensator_predictablePart hX_int).isStronglyPredictable

end Discrete

end TauCeti
