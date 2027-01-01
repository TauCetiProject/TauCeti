/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Indistinguishable

/-!
# Almost everywhere strongly adapted processes

A process `X : ι → Ω → E` is *almost everywhere strongly adapted* to a filtration `𝓕` for a
measure `P` if it is indistinguishable from a strongly adapted process. This is the process
analogue of Mathlib's `MeasureTheory.AEStronglyMeasurable`: a single null set carries all the
times at which `X` differs from its adapted representative. A process that is only a modification
of an adapted one at each time need not have this property when the index is uncountable; on a
countable index the two notions agree.

Adaptedness itself is not invariant under indistinguishability in general. It is when the
filtration is complete, `E` is pseudometrizable and the values of the process at each time form a
separable set (see `TauCeti.AEStronglyAdapted.stronglyAdapted_of_isSeparable_range`), for example if
`E` is second-countable (see `TauCeti.AEStronglyAdapted.stronglyAdapted`). The weaker notion is thus
the natural hypothesis for operations defined up to indistinguishability, such as compensators,
brackets and stochastic integrals.

## Main definitions

* `TauCeti.AEStronglyAdapted X 𝓕 P`: `X` is indistinguishable from a strongly adapted process.
* `TauCeti.AEStronglyAdapted.mk`: a strongly adapted process indistinguishable from `X`.

## Main statements

* `TauCeti.AEStronglyAdapted.congr`: invariance under indistinguishability.
* `Continuous.comp_aestronglyAdapted`, `Continuous.comp_aestronglyAdapted₂`: images by continuous
  maps, from which the stability under sums, differences and scalar multiples follows.
* `TauCeti.aestronglyAdapted_iff_forall_aestronglyMeasurable`: on a countable index, `X` is a.e.
  strongly adapted iff every `X t` is a.e. equal to an `𝓕 t`-strongly measurable function.
* `TauCeti.AEStronglyAdapted.stronglyAdapted_of_isSeparable_range`: for a complete filtration, an
  a.e. strongly adapted process with separable ranges in a pseudometrizable space is strongly
  adapted.
* `TauCeti.aestronglyAdapted_iff_stronglyAdapted`: for a complete filtration and values in a
  second-countable pseudometrizable space, a.e. strongly adapted processes are strongly adapted.
* `MeasureTheory.StronglyAdapted.exists_indist_forall_of_ae`: for a complete filtration, an adapted
  process whose paths almost surely have a property satisfied by some path is indistinguishable from
  an adapted process all of whose paths have it.

## Provenance

The definition of `AEStronglyAdapted` is that of brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/Auxiliary/Adapted.lean`, by Yongxi Lin, Etienne Marion and Rémy Degenne. The
statements follow Mathlib's API for `MeasureTheory.AEStronglyMeasurable`, and the proofs were
written for this file.

`MeasureTheory.StronglyAdapted.exists_indist_forall_of_ae` generalizes
`exists_stronglyAdapted_isCadlag_ae_eq` of the same project and commit, file
`BrownianMotion/StochasticIntegral/Locally.lean`, by Rémy Degenne and Kexing Ying, from the càdlàg
property to any property of the paths. Its proof was written for this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace

namespace TauCeti

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {𝓕 𝓖 : Filtration ι mΩ}
  {P Q : Measure Ω} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {X Y : ι → Ω → E}

/-- A process is a.e. strongly adapted if it is indistinguishable from a strongly adapted
process. -/
def AEStronglyAdapted (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ Y, StronglyAdapted 𝓕 Y ∧ X ≡ᵐ[P] Y

theorem aestronglyAdapted_def :
    AEStronglyAdapted X 𝓕 P ↔ ∃ Y, StronglyAdapted 𝓕 Y ∧ X ≡ᵐ[P] Y :=
  Iff.rfl

/-- A strongly adapted process is a.e. strongly adapted. -/
theorem _root_.MeasureTheory.StronglyAdapted.aestronglyAdapted (hX : StronglyAdapted 𝓕 X) :
    AEStronglyAdapted X 𝓕 P :=
  ⟨X, hX, .rfl⟩

/-- A process that is constant in time and in `ω` is a.e. strongly adapted. -/
theorem aestronglyAdapted_const (c : E) : AEStronglyAdapted (fun _ _ ↦ c) 𝓕 P :=
  (stronglyAdapted_const 𝓕 c).aestronglyAdapted

namespace AEStronglyAdapted

/-- A strongly adapted process indistinguishable from an a.e. strongly adapted process. -/
protected noncomputable def mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) : ι → Ω → E :=
  hX.choose

/-- The representative `hX.mk X` is strongly adapted. -/
theorem stronglyAdapted_mk (hX : AEStronglyAdapted X 𝓕 P) : StronglyAdapted 𝓕 (hX.mk X) :=
  hX.choose_spec.1

/-- An a.e. strongly adapted process is indistinguishable from its representative `hX.mk X`. -/
theorem indist_mk (hX : AEStronglyAdapted X 𝓕 P) : X ≡ᵐ[P] hX.mk X :=
  hX.choose_spec.2

/-- Being a.e. strongly adapted is invariant under indistinguishability. -/
theorem congr (hX : AEStronglyAdapted X 𝓕 P) (h : X ≡ᵐ[P] Y) : AEStronglyAdapted Y 𝓕 P :=
  ⟨hX.mk X, hX.stronglyAdapted_mk, h.symm.trans hX.indist_mk⟩

/-- An a.e. strongly adapted process stays so for a larger filtration. -/
theorem mono (h : 𝓕 ≤ 𝓖) (hX : AEStronglyAdapted X 𝓕 P) : AEStronglyAdapted X 𝓖 P :=
  ⟨hX.mk X, fun t ↦ (hX.stronglyAdapted_mk t).mono (h t), hX.indist_mk⟩

/-- An a.e. strongly adapted process stays so for an absolutely continuous measure. -/
theorem mono_ac (h : Q ≪ P) (hX : AEStronglyAdapted X 𝓕 P) : AEStronglyAdapted X 𝓕 Q :=
  ⟨hX.mk X, hX.stronglyAdapted_mk, h.ae_le hX.indist_mk⟩

/-- The value at time `t` of an a.e. strongly adapted process is a.e. equal to an `𝓕 t`-strongly
measurable function. -/
protected theorem aestronglyMeasurable (hX : AEStronglyAdapted X 𝓕 P) (t : ι) :
    AEStronglyMeasurable[𝓕 t] (X t) P :=
  ⟨hX.mk X t, hX.stronglyAdapted_mk t, hX.indist_mk.ae_eq_eval t⟩

/-- The pair of two a.e. strongly adapted processes is a.e. strongly adapted. -/
protected theorem prodMk {Z : ι → Ω → F} (hX : AEStronglyAdapted X 𝓕 P)
    (hZ : AEStronglyAdapted Z 𝓕 P) : AEStronglyAdapted (fun t ω ↦ (X t ω, Z t ω)) 𝓕 P :=
  ⟨fun t ω ↦ (hX.mk X t ω, hZ.mk Z t ω),
    fun t ↦ (hX.stronglyAdapted_mk t).prodMk (hZ.stronglyAdapted_mk t),
    hX.indist_mk.prodMk hZ.indist_mk⟩

end AEStronglyAdapted

/-- Of two indistinguishable processes, one is a.e. strongly adapted iff the other is. -/
theorem aestronglyAdapted_congr (h : X ≡ᵐ[P] Y) :
    AEStronglyAdapted X 𝓕 P ↔ AEStronglyAdapted Y 𝓕 P :=
  ⟨fun hX ↦ hX.congr h, fun hY ↦ hY.congr h.symm⟩

/-- The image of an a.e. strongly adapted process by a continuous map is a.e. strongly adapted. -/
theorem _root_.Continuous.comp_aestronglyAdapted {g : E → F} (hg : Continuous g)
    (hX : AEStronglyAdapted X 𝓕 P) : AEStronglyAdapted (fun t ω ↦ g (X t ω)) 𝓕 P :=
  ⟨fun t ω ↦ g (hX.mk X t ω), fun t ↦ hg.comp_stronglyMeasurable (hX.stronglyAdapted_mk t),
    hX.indist_mk.fun_comp g⟩

/-- The image of two a.e. strongly adapted processes by a continuous map of two variables is a.e.
strongly adapted. -/
theorem _root_.Continuous.comp_aestronglyAdapted₂ {g : E → F → G}
    (hg : Continuous (Function.uncurry g)) {Z : ι → Ω → F} (hX : AEStronglyAdapted X 𝓕 P)
    (hZ : AEStronglyAdapted Z 𝓕 P) : AEStronglyAdapted (fun t ω ↦ g (X t ω) (Z t ω)) 𝓕 P :=
  hg.comp_aestronglyAdapted (hX.prodMk hZ)

namespace AEStronglyAdapted

protected theorem add [Add E] [ContinuousAdd E] (hX : AEStronglyAdapted X 𝓕 P)
    (hY : AEStronglyAdapted Y 𝓕 P) : AEStronglyAdapted (X + Y) 𝓕 P :=
  continuous_add.comp_aestronglyAdapted₂ hX hY

protected theorem neg [Neg E] [ContinuousNeg E] (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (-X) 𝓕 P :=
  continuous_neg.comp_aestronglyAdapted hX

protected theorem sub [Sub E] [ContinuousSub E] (hX : AEStronglyAdapted X 𝓕 P)
    (hY : AEStronglyAdapted Y 𝓕 P) : AEStronglyAdapted (X - Y) 𝓕 P :=
  continuous_sub.comp_aestronglyAdapted₂ hX hY

/-- The increments from `⊥` of an a.e. strongly adapted process are a.e. strongly adapted. -/
theorem sub_bot [OrderBot ι] [Sub E] [ContinuousSub E] (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (fun t ω ↦ X t ω - X ⊥ ω) 𝓕 P :=
  hX.sub ⟨fun _ ↦ hX.mk X ⊥, fun _ ↦ (hX.stronglyAdapted_mk ⊥).mono (𝓕.mono bot_le),
    hX.indist_mk.mono fun _ hω _ ↦ hω ⊥⟩

protected theorem const_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜)
    (hX : AEStronglyAdapted X 𝓕 P) : AEStronglyAdapted (c • X) 𝓕 P :=
  (continuous_const_smul c).comp_aestronglyAdapted hX

end AEStronglyAdapted

/-- On a countable index, a process is a.e. strongly adapted iff each of its values `X t` is a.e.
equal to an `𝓕 t`-strongly measurable function. -/
theorem aestronglyAdapted_iff_forall_aestronglyMeasurable [Countable ι] :
    AEStronglyAdapted X 𝓕 P ↔ ∀ t, AEStronglyMeasurable[𝓕 t] (X t) P :=
  ⟨fun hX ↦ hX.aestronglyMeasurable, fun hX ↦ ⟨fun t ↦ (hX t).mk (X t),
    fun t ↦ (hX t).stronglyMeasurable_mk, ae_all_iff.2 fun t ↦ (hX t).ae_eq_mk⟩⟩

/-- On a complete filtration, an a.e. strongly adapted process with values in a pseudometrizable
space is strongly adapted if its values at each time form a separable set. -/
theorem AEStronglyAdapted.stronglyAdapted_of_isSeparable_range [PseudoMetrizableSpace E]
    [𝓕.IsComplete P] (hX : AEStronglyAdapted X 𝓕 P) (hsep : ∀ t, IsSeparable (Set.range (X t))) :
    StronglyAdapted 𝓕 X := by
  borelize E
  intro t
  have hY := (hX.stronglyAdapted_mk t).measurable
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun s hs ↦ ?_, hsep t⟩
  exact Filtration.IsComplete.measurableSet_of_ae_eq (hY hs)
    ((hX.indist_mk.ae_eq_eval t).preimage s)

/-- On a complete filtration, an a.e. strongly adapted process with values in a second-countable
pseudometrizable space is strongly adapted. -/
theorem AEStronglyAdapted.stronglyAdapted [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [𝓕.IsComplete P] (hX : AEStronglyAdapted X 𝓕 P) : StronglyAdapted 𝓕 X :=
  hX.stronglyAdapted_of_isSeparable_range fun _ ↦ .of_separableSpace _

/-- For a complete filtration and values in a second-countable pseudometrizable space, being a.e.
strongly adapted and being strongly adapted are the same. -/
theorem aestronglyAdapted_iff_stronglyAdapted [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [𝓕.IsComplete P] :
    AEStronglyAdapted X 𝓕 P ↔ StronglyAdapted 𝓕 X :=
  ⟨fun hX ↦ hX.stronglyAdapted, fun hX ↦ hX.aestronglyAdapted⟩

/-- On a complete filtration, an adapted process whose paths almost surely have a property `p` which
some path has, such as being càdlàg or nondecreasing, is indistinguishable from an adapted process
all of whose paths have the property `p`. -/
theorem _root_.MeasureTheory.StronglyAdapted.exists_indist_forall_of_ae [𝓕.IsComplete P]
    {p : (ι → E) → Prop} (hX : StronglyAdapted 𝓕 X) (hp : ∃ f, p f) (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  classical
  obtain ⟨f, hf⟩ := hp
  have hG (t : ι) : MeasurableSet[𝓕 t] {ω | p (X · ω)} :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 h)
  refine ⟨fun t ω ↦ if p (X · ω) then X t ω else f t,
    fun t ↦ (hX t).ite (hG t) stronglyMeasurable_const, fun ω ↦ ?_, ?_⟩
  · by_cases hω : p (X · ω) <;> simp [hω, hf]
  · filter_upwards [h] with ω hω t
    simp [hω]

end TauCeti
