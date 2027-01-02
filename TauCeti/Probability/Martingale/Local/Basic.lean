/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Continuity
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Topology.Order.Cadlag

/-!
# Local martingales and local submartingales

A process `X` is a *local martingale* if there are stopping times `τ_n` increasing to infinity
almost surely such that every `1_{τ_n > ⊥} X^{τ_n}` is a martingale all of whose paths are càdlàg.
The time index `ι` is any linear order with a least element and the order topology, so that
discrete time, `ℝ≥0` and compact intervals are treated together.

The path condition is part of the definition because martingales without path regularity are not
stable under stopping: if `U` is uniform on `[0, 1]`, then `X_t = 1_{t = U}` is a martingale for a
filtration for which `U` is a stopping time, but `X^U = 1_{U ≤ t}` is not. For a process whose
paths are càdlàg, the condition on the stopped processes is automatic, and one recovers
the property `Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P`
(`ProbabilityTheory.isLocalMartingale_iff_locally_martingale`).

No integrability is imposed on the initial value of a local martingale: a constant process whose
value is any `𝓕 ⊥`-measurable random variable, for example a Cauchy distributed one, is a local
martingale.

## Main definitions

* `ProbabilityTheory.IsLocalMartingale X 𝓕 P`: `X` is locally a martingale with càdlàg paths.
* `ProbabilityTheory.IsLocalSubmartingale X 𝓕 P`: `X` is locally a submartingale with càdlàg paths.

## Main statements

* `ProbabilityTheory.isLocalMartingale_zero`: the zero process is a local martingale.
* `ProbabilityTheory.isLocalMartingale_const_of_stronglyMeasurable`: a constant process with
  `𝓕 ⊥`-measurable value is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.congr`: an adapted process with càdlàg paths which is
  indistinguishable from a local martingale is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.exists_stronglyAdapted_isCadlag_indist`: for a complete
  filtration, a local martingale with values in a Banach space is indistinguishable from an adapted
  local martingale with càdlàg paths.
* `ProbabilityTheory.IsLocalSubmartingale.exists_stronglyAdapted_isCadlag_indist`: the same for a
  local submartingale, with values in a Banach space with a preorder.
* `ProbabilityTheory.locally_martingale_uniformIntegrable_iff`: for a finite measure and a time
  index on which `atTop` is countably generated, a process with càdlàg paths and values in a Banach
  space is a local martingale iff it is locally a uniformly integrable martingale.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:

* file `BrownianMotion/StochasticIntegral/LocalMartingale.lean` by Rémy Degenne, with code by
  Kexing Ying and Etienne Marion: the two definitions, `Martingale.IsLocalMartingale`,
  `Submartingale.IsLocalSubmartingale`, `sub_bot`, `exists_modification` (here
  `exists_stronglyAdapted_isCadlag_indist`), `locally_isStronglyProgressive`,
  `isLocalMartingale_const_of_stronglyMeasurable`, `continuousLinearMap_comp` and `congr`;
* file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn,
  Yongxi Lin, Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying:
  `locally_martingale_uniformIntegrable` and `locally_martingale_uniformIntegrable_iff`, there for
  real processes and with another proof.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §5.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : ι → Ω → E}

/-- A process is a local martingale if it is locally a martingale with càdlàg paths. -/
def IsLocalMartingale (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) :
    Prop :=
  Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P

/-- A process is a local submartingale if it is locally a submartingale with càdlàg paths. -/
def IsLocalSubmartingale [LE E] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Locally (fun Y ↦ Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P

/-- Unfolding the definition of a local martingale. -/
theorem isLocalMartingale_iff :
    IsLocalMartingale X 𝓕 P ↔
      Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P :=
  Iff.rfl

/-- Unfolding the definition of a local submartingale. -/
theorem isLocalSubmartingale_iff [LE E] :
    IsLocalSubmartingale X 𝓕 P ↔
      Locally (fun Y ↦ Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P :=
  Iff.rfl

/-- A martingale with càdlàg paths is a local martingale. -/
theorem _root_.MeasureTheory.Martingale.isLocalMartingale (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocalMartingale X 𝓕 P :=
  Locally.of_prop ⟨hX, hc⟩

/-- A submartingale with càdlàg paths is a local submartingale. -/
theorem _root_.MeasureTheory.Submartingale.isLocalSubmartingale [LE E] (hX : Submartingale X 𝓕 P)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocalSubmartingale X 𝓕 P :=
  Locally.of_prop ⟨hX, hc⟩

/-- A local martingale with values in a preordered space is a local submartingale. -/
theorem IsLocalMartingale.isLocalSubmartingale [Preorder E] (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalSubmartingale X 𝓕 P := by
  refine Locally.mono (fun Y h ↦ ⟨⟨h.1.stronglyAdapted, fun hij ↦ (h.1.condExp_ae_eq hij).symm.le,
    fun t ↦ ?_⟩, h.2⟩) hX
  -- `Martingale.submartingale` gets integrability from completeness of `E`, which is not needed:
  -- the conditional expectation of a function which is not integrable is zero.
  by_contra ht
  have h0 := h.1.condExp_ae_eq (le_refl t)
  rw [condExp_of_not_integrable ht] at h0
  exact ht ((integrable_zero Ω E P).congr h0)

/-! ### The path condition -/

/-- A process with càdlàg paths is a local martingale iff it is locally a martingale. In discrete
time every path is càdlàg, so there the two notions are the same. -/
theorem isLocalMartingale_iff_locally_martingale (hX : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 P ↔ Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P :=
  locally_and_isCadlag_iff hX

/-- A process with càdlàg paths is a local submartingale iff it is locally a submartingale. -/
theorem isLocalSubmartingale_iff_locally_submartingale [LE E] (hX : ∀ ω, IsCadlag (X · ω)) :
    IsLocalSubmartingale X 𝓕 P ↔ Locally (fun Y ↦ Submartingale Y 𝓕 P) 𝓕 X P :=
  locally_and_isCadlag_iff hX

/-- Almost every path of a local martingale is càdlàg. -/
theorem IsLocalMartingale.ae_isCadlag (hX : IsLocalMartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) :=
  Locally.ae_isCadlag hX.right

/-- Almost every path of a local submartingale is càdlàg. -/
theorem IsLocalSubmartingale.ae_isCadlag [LE E] (hX : IsLocalSubmartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) :=
  Locally.ae_isCadlag hX.right

/-! ### Constants, linear operations and initial value -/

/-- The zero process is a local martingale. -/
@[simp]
theorem isLocalMartingale_zero : IsLocalMartingale (0 : ι → Ω → E) 𝓕 P :=
  (martingale_zero E 𝓕 P).isLocalMartingale fun _ ↦ .const

/-- A process constant in time, whose value is strongly measurable at the initial time, is a local
martingale. The value need not be integrable. -/
theorem isLocalMartingale_const_of_stronglyMeasurable [CompleteSpace E]
    [SigmaFiniteFiltration P 𝓕] {ξ : Ω → E} (hξ : StronglyMeasurable[𝓕 ⊥] ξ) :
    IsLocalMartingale (fun _ ↦ ξ) 𝓕 P := by
  refine (isLocalMartingale_iff_locally_martingale (X := fun _ ↦ ξ) fun _ ↦ IsCadlag.const).2 ?_
  have h0 : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun _ _ ↦ (0 : E)) P :=
    .of_prop (martingale_zero E 𝓕 P)
  simpa only [zero_add] using h0.martingale_add_initial hξ

/-- The image of a local martingale by a continuous linear map between Banach spaces is a local
martingale. -/
theorem IsLocalMartingale.continuousLinearMap_comp [CompleteSpace E] [CompleteSpace F]
    (hX : IsLocalMartingale X 𝓕 P) (L : E →L[ℝ] F) :
    IsLocalMartingale (fun t ω ↦ L (X t ω)) 𝓕 P :=
  Locally.map hX L (map_zero L) fun _ h ↦
    ⟨L.martingale_comp h.1, fun ω ↦ (h.2 ω).continuous_comp L.continuous⟩

/-- A real multiple of a Banach-valued local martingale is a local martingale. -/
theorem IsLocalMartingale.const_smul [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) (c : ℝ) :
    IsLocalMartingale (c • X) 𝓕 P :=
  hX.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ E)

/-- A nonnegative multiple of a local submartingale with values in an ordered Banach space is a
local submartingale. -/
theorem IsLocalSubmartingale.const_smul [PartialOrder E] [IsOrderedAddMonoid E] [CompleteSpace E]
    [IsOrderedModule ℝ E] (hX : IsLocalSubmartingale X 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    IsLocalSubmartingale (c • X) 𝓕 P :=
  isLocalSubmartingale_iff.2 <| Locally.map (isLocalSubmartingale_iff.1 hX) (c • ·) (smul_zero c)
    fun _ h ↦ ⟨h.1.smul_nonneg hc, fun ω ↦ (h.2 ω).continuous_comp (continuous_const_smul c)⟩

/-- The negation of a Banach-valued local martingale is a local martingale. -/
theorem IsLocalMartingale.neg [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalMartingale (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

/-- A process is a local martingale iff its negation is. -/
@[simp]
theorem isLocalMartingale_neg_iff [CompleteSpace E] :
    IsLocalMartingale (-X) 𝓕 P ↔ IsLocalMartingale X 𝓕 P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

/-- A local martingale minus its initial value is a local martingale. The initial value need not
be integrable. -/
theorem IsLocalMartingale.sub_bot [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalMartingale (X - fun _ ↦ X ⊥) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_sub, stopIndicator_const, ← stopIndicator_bot]
  exact ⟨(h n).1.sub_bot, fun ω ↦ ((h n).2 ω).sub IsCadlag.const⟩

/-! ### Progressive measurability and versions -/

section Progressive

variable [SecondCountableTopology ι]

/-- A local martingale is locally strongly progressive. -/
theorem IsLocalMartingale.locally_isStronglyProgressive [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hX : IsLocalMartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ h ↦ h.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (h.2 ω).isRightContinuous) hX

/-- A local submartingale is locally strongly progressive. -/
theorem IsLocalSubmartingale.locally_isStronglyProgressive [LE E] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ h ↦ h.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (h.2 ω).isRightContinuous) hX

/-- An adapted process with càdlàg paths which is indistinguishable from a local martingale is a
local martingale. -/
theorem IsLocalMartingale.congr [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) (hXY : X ≡ᵐ[P] Y) :
    IsLocalMartingale Y 𝓕 P := by
  borelize ι
  have : MetrizableSpace ι := metrizableSpace_of_t3_secondCountable ι
  rw [isLocalMartingale_iff_locally_martingale hc]
  exact (hY.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hc ω).isRightContinuous).locally_martingale_of_indist hX.left hXY

end Progressive

omit [NormedSpace ℝ E] in
/-- For a complete filtration, let `X` locally have a property which implies adaptedness, and let
almost every path of `X` be càdlàg. Then there is an event of full measure in `𝓕 ⊥` on which the
paths of `X` are càdlàg and to which the restriction of `X` is adapted. -/
private lemma exists_measurableSet_bot_stronglyAdapted_indicator [𝓕.IsComplete P]
    {p : (ι → Ω → E) → Prop} (hX : Locally p 𝓕 X P) (hp : ∀ Y, p Y → StronglyAdapted 𝓕 Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ G : Set Ω, MeasurableSet[𝓕 ⊥] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ (∀ ω ∈ G, IsCadlag (X · ω)) ∧
      StronglyAdapted 𝓕 fun t ↦ G.indicator (X t) := by
  obtain ⟨Z, hZ, hZX⟩ := Locally.exists_stronglyAdapted_ae_eq hX hp
  -- `X` is càdlàg and equal to its adapted version `Z` on an event `G` of the initial σ-algebra.
  let G : Set Ω := {ω | IsCadlag (X · ω) ∧ ∀ t, Z t ω = X t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hc.and hZX
  have hG : MeasurableSet[𝓕 ⊥] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq MeasurableSet.univ (eventuallyEqSet_univ.2 hGae)
  refine ⟨G, hG, hGae, fun _ hω ↦ hω.1, fun t ↦ ?_⟩
  have hXZ : G.indicator (X t) = G.indicator (Z t) := indicator_congr fun ω hω ↦ (hω.2 t).symm
  simpa only [hXZ] using (hZ t).indicator (𝓕.mono bot_le _ hG)

/-- For a complete filtration, a local martingale with values in a Banach space is
indistinguishable from an adapted process with càdlàg paths, which is itself a local martingale. -/
theorem IsLocalMartingale.exists_stronglyAdapted_isCadlag_indist [CompleteSpace E] [𝓕.IsComplete P]
    (hX : IsLocalMartingale X 𝓕 P) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧ X ≡ᵐ[P] Y := by
  obtain ⟨G, hG, hGae, hGc, hGa⟩ := exists_measurableSet_bot_stronglyAdapted_indicator hX
    (fun _ h ↦ h.1.stronglyAdapted) hX.ae_isCadlag
  refine ⟨fun t ↦ G.indicator (X t), hGa, fun ω ↦ TauCeti.isCadlag_indicator (hGc ω), ?_, ?_⟩
  · exact isLocalMartingale_iff.2 <| (isLocalMartingale_iff.1 hX).indicator G fun _ h ↦
      ⟨h.1.indicator fun t ↦ 𝓕.mono bot_le _ hG,
        fun ω ↦ TauCeti.isCadlag_indicator fun _ ↦ h.2 ω⟩
  · filter_upwards [hGae] with ω hω t
    exact (indicator_of_mem hω _).symm

/-- For a complete filtration, a local submartingale with values in a Banach space with a preorder
is indistinguishable from an adapted process with càdlàg paths, which is itself a local
submartingale. -/
theorem IsLocalSubmartingale.exists_stronglyAdapted_isCadlag_indist [Preorder E] [CompleteSpace E]
    [𝓕.IsComplete P] (hX : IsLocalSubmartingale X 𝓕 P) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalSubmartingale Y 𝓕 P ∧ X ≡ᵐ[P] Y := by
  obtain ⟨G, hG, hGae, hGc, hGa⟩ := exists_measurableSet_bot_stronglyAdapted_indicator hX
    (fun _ h ↦ h.1.stronglyAdapted) hX.ae_isCadlag
  refine ⟨fun t ↦ G.indicator (X t), hGa, fun ω ↦ TauCeti.isCadlag_indicator (hGc ω), ?_, ?_⟩
  · exact isLocalSubmartingale_iff.2 <| (isLocalSubmartingale_iff.1 hX).indicator G fun _ h ↦
      ⟨h.1.indicator fun t ↦ 𝓕.mono bot_le _ hG,
        fun ω ↦ TauCeti.isCadlag_indicator fun _ ↦ h.2 ω⟩
  · filter_upwards [hGae] with ω hω t
    exact (indicator_of_mem hω _).symm

/-! ### Local uniform integrability -/

section UniformIntegrable

variable [CompleteSpace E] [IsFiniteMeasure P] [(atTop : Filter ι).IsCountablyGenerated]

/-- For a finite measure and a time index on which `atTop` is countably generated, a local
martingale with values in a Banach space is locally a uniformly integrable martingale. -/
theorem IsLocalMartingale.locally_martingale_uniformIntegrable (hX : IsLocalMartingale X 𝓕 P) :
    Locally (fun Y ↦ Martingale Y 𝓕 P ∧ UniformIntegrable Y 1 P) 𝓕 X P := by
  refine hX.mono_of_comp_min fun M hM w ↦ ?_
  -- The martingale frozen at time `w` is closed by its value `M w`.
  exact ⟨hM.1.const_min w, (hM.1.uniformIntegrable_Iic le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hM.1.integrable w))).comp fun t ↦ ⟨min w t, min_le_left w t⟩⟩

/-- For a finite measure and a time index on which `atTop` is countably generated, a process with
càdlàg paths and values in a Banach space is a local martingale iff it is locally a uniformly
integrable martingale. -/
theorem locally_martingale_uniformIntegrable_iff (hX : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ Martingale Y 𝓕 P ∧ UniformIntegrable Y 1 P) 𝓕 X P ↔
      IsLocalMartingale X 𝓕 P :=
  ⟨fun h ↦ (isLocalMartingale_iff_locally_martingale hX).2 h.left,
    fun h ↦ h.locally_martingale_uniformIntegrable⟩

end UniformIntegrable

end ProbabilityTheory
