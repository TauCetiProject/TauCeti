/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Semimartingale.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.PasteStop
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# Stability and localization of semimartingales

The image of a semimartingale by a continuous linear map between Banach spaces is a semimartingale.
When the topology of the time set is second countable and the filtration is σ-finite,
semimartingales with values in a Banach space form a vector space, which is stable under stopping.
If moreover the time set is a conditionally complete linear order and the filtration is complete and
right-continuous, being a semimartingale is a local property: a strongly adapted process with càdlàg
paths which is locally a semimartingale is a semimartingale.

The operations on semimartingales come with the corresponding operations on decompositions
`X = X ⊥ + M + A`, which act separately on the local martingale part `M` and on the finite variation
part `A`.

## Main statements

All the statements are for processes with values in a Banach space. Those on sums, coordinates,
stopping and localization assume that the topology of the time set is second countable and that the
filtration is σ-finite; linear maps, multiples and opposites need neither.

* `TauCeti.IsSemimartingale.add`, `TauCeti.IsSemimartingale.sub`, `TauCeti.IsSemimartingale.neg`,
  `TauCeti.IsSemimartingale.const_smul`, `TauCeti.IsSemimartingale.finsetSum`: semimartingales form
  a vector space.
* `TauCeti.IsSemimartingale.continuousLinearMap_comp`: the image of a semimartingale by a continuous
  linear map is a semimartingale.
* `Module.Basis.isSemimartingale_iff_forall_repr`: a process with values in a finite-dimensional
  space is a semimartingale iff its coordinates in a basis are.
* `TauCeti.IsSemimartingale.stopIndicator`, `TauCeti.IsSemimartingale.stoppedProcess`: stopped
  semimartingales are semimartingales. Hence semimartingales form a stable class
  (`TauCeti.isStable_isSemimartingale`).
* `MeasureTheory.StronglyAdapted.locally_isSemimartingale_iff`: on a conditionally complete time set
  and a complete right-continuous filtration, a strongly adapted process with càdlàg paths is
  locally a semimartingale iff it is a semimartingale.

## Implementation notes

If `X` is locally a semimartingale, the decompositions `1_{τ n > ⊥} (X - X ⊥)^{τ n} = M n + A n` of
the stages of `X - X ⊥` hold at every time and sample point, but they are not related to each other,
since decompositions are not unique. They are first replaced by compatible ones, by pasting them
along the times `τ n` (`ProbabilityTheory.Locally.exists_compatible_add`). After pasting, equalities
only hold up to indistinguishability: this is so for the decomposition of each stage as the sum of
its two parts, and for the compatibility of the parts of different stages. The finite variation
parts are then indistinguishable from the stages of one process
(`TauCeti.exists_hasFiniteVariation_patch_stopIndicator`), and the local martingale part is what
remains of `X - X ⊥`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.4.25.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Stability.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TauCeti

variable {ι Ω F F' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {X Y M N A B : ι → Ω → F} {τ : Ω → WithTop ι}

/-! ### Linear maps -/

/-- The image of a semimartingale decomposition by a continuous linear map is a semimartingale
decomposition. -/
theorem IsSemimartingaleDecomposition.continuousLinearMap_comp
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (L : F →L[ℝ] F') :
    IsSemimartingaleDecomposition (fun t ω ↦ L (X t ω)) (fun t ω ↦ L (M t ω))
      (fun t ω ↦ L (A t ω)) 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.continuousLinearMap_comp L
  stronglyAdapted t := L.continuous.comp_stronglyMeasurable (h.stronglyAdapted t)
  hasFiniteVariation := h.hasFiniteVariation.continuousLinearMap_comp L
  localMartingale_bot := by ext ω; simp [h.localMartingale_bot]
  finiteVariation_bot := by ext ω; simp [h.finiteVariation_bot]
  eq_add t ω := by rw [h.eq_add t ω, map_add, map_add]

/-- The image of a semimartingale by a continuous linear map between Banach spaces is a
semimartingale. -/
theorem IsSemimartingale.continuousLinearMap_comp (hX : IsSemimartingale X 𝓕 P) (L : F →L[ℝ] F') :
    IsSemimartingale (fun t ω ↦ L (X t ω)) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨fun t ↦ L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted t),
    fun ω ↦ (hX.isCadlag ω).continuous_comp L.continuous, _, _, h.continuousLinearMap_comp L⟩

/-- A real multiple of a semimartingale decomposition is a semimartingale decomposition. -/
protected theorem IsSemimartingaleDecomposition.const_smul
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (c : ℝ) :
    IsSemimartingaleDecomposition (c • X) (c • M) (c • A) 𝓕 P := by
  simpa only [Pi.smul_def, smul_apply, ContinuousLinearMap.id_apply] using
    h.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ F)

/-- A real multiple of a semimartingale is a semimartingale. -/
protected theorem IsSemimartingale.const_smul (hX : IsSemimartingale X 𝓕 P) (c : ℝ) :
    IsSemimartingale (c • X) 𝓕 P := by
  simpa only [Pi.smul_def, smul_apply, ContinuousLinearMap.id_apply] using
    hX.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ F)

/-- The opposite of a semimartingale decomposition is a semimartingale decomposition. -/
protected theorem IsSemimartingaleDecomposition.neg (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    IsSemimartingaleDecomposition (-X) (-M) (-A) 𝓕 P := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1)

/-- The opposite of a semimartingale is a semimartingale. -/
protected theorem IsSemimartingale.neg (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartingale (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

/-- A process is a semimartingale iff its opposite is. -/
@[simp]
theorem isSemimartingale_neg_iff : IsSemimartingale (-X) 𝓕 P ↔ IsSemimartingale X 𝓕 P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

/-! ### Sums -/

section Sums

variable [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- The sum of two semimartingale decompositions is a semimartingale decomposition. -/
protected theorem IsSemimartingaleDecomposition.add (hX : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hY : IsSemimartingaleDecomposition Y N B 𝓕 P) :
    IsSemimartingaleDecomposition (X + Y) (M + N) (A + B) 𝓕 P where
  isLocalMartingale := hX.isLocalMartingale.add hY.isLocalMartingale
  stronglyAdapted := hX.stronglyAdapted.add hY.stronglyAdapted
  hasFiniteVariation := hX.hasFiniteVariation.add hY.hasFiniteVariation
  localMartingale_bot := by simp [hX.localMartingale_bot, hY.localMartingale_bot]
  finiteVariation_bot := by simp [hX.finiteVariation_bot, hY.finiteVariation_bot]
  eq_add t ω := by
    simp only [Pi.add_apply]
    rw [hX.eq_add t ω, hY.eq_add t ω]
    abel

/-- A finite sum of semimartingale decompositions is a semimartingale decomposition. -/
protected theorem IsSemimartingaleDecomposition.finsetSum {κ : Type*} {s : Finset κ}
    {Z M A : κ → ι → Ω → F}
    (h : ∀ k ∈ s, IsSemimartingaleDecomposition (Z k) (M k) (A k) 𝓕 P) :
    IsSemimartingaleDecomposition (∑ k ∈ s, Z k) (∑ k ∈ s, M k) (∑ k ∈ s, A k) 𝓕 P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    simp only [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- The difference of two semimartingale decompositions is a semimartingale decomposition. -/
protected theorem IsSemimartingaleDecomposition.sub (hX : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hY : IsSemimartingaleDecomposition Y N B 𝓕 P) :
    IsSemimartingaleDecomposition (X - Y) (M - N) (A - B) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

namespace IsSemimartingale

/-- The sum of two semimartingales is a semimartingale. -/
protected theorem add (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    IsSemimartingale (X + Y) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  have ⟨_, _, h'⟩ := hY.exists_isSemimartingaleDecomposition
  ⟨hX.stronglyAdapted.add hY.stronglyAdapted, fun ω ↦ (hX.isCadlag ω).add (hY.isCadlag ω), _, _,
    h.add h'⟩

/-- The difference of two semimartingales is a semimartingale. -/
protected theorem sub (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    IsSemimartingale (X - Y) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A finite sum of semimartingales is a semimartingale. -/
protected theorem finsetSum {κ : Type*} {s : Finset κ} {Z : κ → ι → Ω → F}
    (h : ∀ k ∈ s, IsSemimartingale (Z k) 𝓕 P) : IsSemimartingale (∑ k ∈ s, Z k) 𝓕 P :=
  Finset.sum_induction Z (IsSemimartingale · 𝓕 P) (fun _ _ ↦ .add)
    isSemimartingale_zero h

end IsSemimartingale

omit [CompleteSpace F] in
/-- A process with values in a finite-dimensional space is a semimartingale iff its coordinates in
a basis are semimartingales. -/
theorem _root_.Module.Basis.isSemimartingale_iff_forall_repr {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ F) :
    IsSemimartingale X 𝓕 P ↔ ∀ k, IsSemimartingale (fun t ω ↦ b.repr (X t ω) k) 𝓕 P := by
  have := Fintype.ofFinite κ
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · simpa only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using
      h.continuousLinearMap_comp (b.coord k).toContinuousLinearMap
  have hX : X = ∑ k, fun t ω ↦ b.repr (X t ω) k • b k := by
    ext t ω
    simp only [Finset.sum_apply, b.sum_repr]
  rw [hX]
  refine .finsetSum fun k _ ↦ ?_
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
    (h k).continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b k))

end Sums

/-! ### Stopping -/

section Stopping

variable [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- Stopping the two parts of a semimartingale decomposition of `X` at a stopping time `τ` gives a
semimartingale decomposition of the stopped process `X^τ`. -/
protected theorem IsSemimartingaleDecomposition.stoppedProcess
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleDecomposition (stoppedProcess X τ) (stopIndicator τ M) (stopIndicator τ A)
      𝓕 P where
  isLocalMartingale := h.isLocalMartingale.stopIndicator hτ
  stronglyAdapted := h.stronglyAdapted.stopIndicator h.hasFiniteVariation.isRightContinuous hτ
  hasFiniteVariation := h.hasFiniteVariation.stopIndicator τ
  localMartingale_bot := by simp [h.localMartingale_bot]
  finiteVariation_bot := by simp [h.finiteVariation_bot]
  eq_add t ω := by
    rw [stoppedProcess_bot, stopIndicator_apply, stopIndicator_apply]
    split_ifs with hω
    · rw [stoppedProcess_apply]
      exact h.eq_add _ ω
    · rw [stoppedProcess_eq_of_ge (by simp [not_bot_lt_iff.1 hω]), not_bot_lt_iff.1 hω]
      simp [← WithTop.coe_bot]

/-- Stopping the two parts of a semimartingale decomposition of `X` at a stopping time `τ` gives a
semimartingale decomposition of the process `1_{τ > ⊥} X^τ`. -/
protected theorem IsSemimartingaleDecomposition.stopIndicator
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleDecomposition (stopIndicator τ X) (stopIndicator τ M) (stopIndicator τ A)
      𝓕 P where
  __ := h.stoppedProcess hτ
  eq_add t ω := by
    rw [stopIndicator_bot, indicator_apply]
    simp only [stopIndicator_apply, mem_ofPred_eq]
    split_ifs with hω
    · exact h.eq_add _ ω
    · simp

/-- A semimartingale stopped at a stopping time is a semimartingale. -/
protected theorem IsSemimartingale.stoppedProcess (hX : IsSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSemimartingale (stoppedProcess X τ) 𝓕 P := by
  borelize ι
  obtain ⟨M, A, h⟩ := hX.exists_isSemimartingaleDecomposition
  have hp := hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hX.isRightContinuous
  exact ⟨(hp.stoppedProcess hτ).stronglyAdapted, fun ω ↦ (hX.isCadlag ω).stoppedProcess, _, _,
    h.stoppedProcess hτ⟩

/-- For a semimartingale `X` and a stopping time `τ`, the process `1_{τ > ⊥} X^τ` is a
semimartingale. -/
protected theorem IsSemimartingale.stopIndicator (hX : IsSemimartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsSemimartingale (stopIndicator τ X) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨hX.stronglyAdapted.stopIndicator hX.isRightContinuous hτ,
    isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag X hX.isCadlag τ hτ, _, _, h.stopIndicator hτ⟩

/-- Semimartingales form a stable class. -/
theorem isStable_isSemimartingale : IsStable 𝓕 fun X : ι → Ω → F ↦ IsSemimartingale X 𝓕 P :=
  isStable_iff_stopIndicator.2 fun _ hX _ hτ ↦ hX.stopIndicator hτ

end Stopping

/-! ### Localization -/

section Localization

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- If `X` is locally a semimartingale, then along a localizing sequence `τ` the stages
`1_{τ n > ⊥} (X - X ⊥)^{τ n}` are, up to indistinguishability, sums `M n + A n` of a local
martingale and of a strongly adapted process of finite variation, where the processes `A n` are
compatible with each other: for `n ≤ m`, the process `1_{τ n > ⊥} (A m)^{τ n}` is
indistinguishable from `A n`. -/
private theorem exists_compatible_decomposition
    (h : Locally (fun Y ↦ IsSemimartingale Y 𝓕 P) 𝓕 X P) :
    ∃ (τ : ℕ → Ω → WithTop ι) (M A : ℕ → ι → Ω → F), IsLocalizingSequence 𝓕 τ P ∧
      (∀ n, IsLocalMartingale (M n) 𝓕 P) ∧
      (∀ n, StronglyAdapted 𝓕 (A n) ∧ HasFiniteVariation (A n)) ∧
      (∀ n, stopIndicator (τ n) (X - fun _ ↦ X ⊥) ≡ᵐ[P] M n + A n) ∧
      ∀ n m, n ≤ m → stopIndicator (τ n) (A m) ≡ᵐ[P] A n := by
  obtain ⟨τ, M, A, hτ, hM, hA, hMA, -, hAA⟩ := Locally.exists_compatible_add
    (p := fun Y ↦ IsLocalMartingale Y 𝓕 P)
    (q := fun Y ↦ StronglyAdapted 𝓕 Y ∧ HasFiniteVariation Y) (X := X - fun _ ↦ X ⊥)
    (by simpa only [isLocalMartingale_iff] using 𝓕.isStable_martingale_isCadlag.locally)
    (fun _ _ hY hZ ↦ hY.sub hZ) 𝓕.isStable_stronglyAdapted_hasFiniteVariation
    (fun _ _ hY hZ ↦ ⟨hY.1.sub hZ.1, hY.2.sub hZ.2⟩) <| by
    obtain ⟨τ, hτ, hτX⟩ := locally_iff_stopIndicator.1 h
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
    obtain ⟨M, A, hMA⟩ := (hτX n).exists_isSemimartingaleDecomposition
    refine ⟨M, A, hMA.isLocalMartingale,
      ⟨hMA.stronglyAdapted, hMA.hasFiniteVariation⟩, ae_of_all _ fun ω t ↦ ?_⟩
    rw [stopIndicator_sub, stopIndicator_const, ← stopIndicator_bot]
    simp only [Pi.sub_apply, Pi.add_apply, hMA.eq_add t ω]
    abel
  exact ⟨τ, M, A, hτ, hM, hA, hMA, hAA⟩

/-- **Being a semimartingale is a local property**: when the time set is a conditionally complete
linear order with second-countable topology and the filtration is σ-finite, complete and
right-continuous, a strongly adapted process with càdlàg paths which is locally a semimartingale is
a semimartingale. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSemimartingale_of_locally
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (h : Locally (fun Y ↦ IsSemimartingale Y 𝓕 P) 𝓕 X P) : IsSemimartingale X 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  obtain ⟨τ, M, A, hτ, hM, hA, hMA, hAA⟩ := exists_compatible_decomposition h
  -- The finite variation part of `X` is obtained by gluing the processes `A n`.
  obtain ⟨A₀, hA₀, hA₀v, -, hA₀A⟩ := exists_hasFiniteVariation_patch_stopIndicator
    hτ.tendsto_top (fun n ↦ (hA n).1) (fun n ↦ (hA n).2) hAA
  -- What remains of `X` is locally a local martingale, since its stages are the `M n`.
  let M₀ : ι → Ω → F := X - (fun _ ↦ X ⊥) - A₀
  have hM₀ : StronglyAdapted 𝓕 M₀ := (hX.sub fun _ ↦ hX.stronglyMeasurable_le bot_le).sub hA₀
  have hM₀c (ω : Ω) : IsCadlag (M₀ · ω) :=
    ((hXc ω).sub .const).sub (hA₀v.isCadlag ω)
  refine hX.isSemimartingale_of_ae_eq (M := M₀) hXc
    (𝓕.isStable_martingale_isCadlag.locally_locally_iff'.1
      (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ isLocalMartingale_iff.1 <|
        (hM n).congr
          (hM₀.stopIndicator (fun ω ↦ (hM₀c ω).isRightContinuous) (hτ.isStoppingTime n))
          (isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag M₀ hM₀c _ (hτ.isStoppingTime n))
          ?_⟩)).left hA₀ hA₀v
    (ae_of_all _ fun ω t ↦ by simp only [M₀, Pi.sub_apply]; abel)
  filter_upwards [hMA n, hA₀A n] with ω h₁ h₂ t
  rw [stopIndicator_sub, Pi.sub_apply, Pi.sub_apply, h₁ t, h₂ t]
  simp

/-- When the time set is a conditionally complete linear order with second-countable topology and
the filtration is σ-finite, complete and right-continuous, a strongly adapted process with càdlàg
paths is locally a semimartingale iff it is a semimartingale. -/
theorem _root_.MeasureTheory.StronglyAdapted.locally_isSemimartingale_iff
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ IsSemimartingale Y 𝓕 P) 𝓕 X P ↔ IsSemimartingale X 𝓕 P :=
  ⟨hX.isSemimartingale_of_locally hXc, fun h ↦ .of_prop h⟩

end Localization

end TauCeti
