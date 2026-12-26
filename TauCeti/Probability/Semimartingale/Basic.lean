/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Semimartingales

A semimartingale is an adapted process `X` with càdlàg paths which is the sum of its initial value,
a local martingale `M` and an adapted process `A` whose paths are right-continuous and have locally
bounded variation, with `M` and `A` vanishing at the initial time. Semimartingales are the
integrators of stochastic calculus. The time set is a linear order with a least element, so that
`ℕ`, `ℝ≥0` and compact intervals are treated together, and the values are in a normed space.

A local martingale is here a process which is locally, in the sense of `ProbabilityTheory.Locally`,
a martingale with càdlàg paths. It is not required to be locally square integrable, so this is the
definition of He, Wang and Yan rather than the one of Métivier.

## Main definitions

* `TauCeti.IsSemimartingaleDecomposition X M A 𝓕 P`: `X = X ⊥ + M + A` is a decomposition of `X` as
  above. The equality holds everywhere, and so does `M ⊥ = A ⊥ = 0`, so `M` is determined by `X` and
  `A` (`TauCeti.IsSemimartingaleDecomposition.localMartingale_eq`). A process has in general many
  decompositions.
* `TauCeti.IsSemimartingale X 𝓕 P`: `X` is a semimartingale.

## Main statements

* `TauCeti.IsSemimartingale.of_ae_eq`: for an adapted process with càdlàg paths, a decomposition
  which holds up to indistinguishability, with arbitrary values of `M` and `A` at the initial time,
  is enough. In particular, an adapted process with càdlàg paths indistinguishable from a
  semimartingale is a semimartingale (`TauCeti.IsSemimartingale.of_indist`).
* `TauCeti.isSemimartingale_of_locallyBoundedVariationOn`,
  `TauCeti.isSemimartingale_of_locally_martingale` and `MeasureTheory.Martingale.isSemimartingale`:
  adapted processes with right-continuous paths of locally bounded variation, local martingales and
  martingales are semimartingales. In the first case the decomposition with zero local martingale
  part is given by `TauCeti.isSemimartingaleDecomposition_of_locallyBoundedVariationOn`.
* `TauCeti.isSemimartingale_of_locallyFiniteOrder`: in discrete time every adapted process is a
  semimartingale.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.7.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Basic.lean` by Rémy Degenne. The two definitions are those of that
file, with the conditions on `M` and `A` spelled out.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y M A : ι → Ω → F}

/-- `X = X ⊥ + M + A` is a **semimartingale decomposition** of the process `X`: `M` is a local
martingale, `A` is an adapted process with right-continuous paths of locally bounded variation,
both vanish at the initial time, and the equality holds at every time and every sample point. -/
structure IsSemimartingaleDecomposition (X M A : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop where
  /-- The process `M` is a local martingale: locally, a martingale with càdlàg paths. -/
  locally_martingale : Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 M P
  /-- The process `A` is adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 A
  /-- The paths of `A` are right-continuous. -/
  isRightContinuous : ∀ ω, IsRightContinuous (A · ω)
  /-- The paths of `A` have bounded variation on every interval `[a, b]`. -/
  locallyBoundedVariationOn : ∀ ω, LocallyBoundedVariationOn (A · ω) univ
  /-- The process `M` vanishes at the initial time. -/
  localMartingale_bot : M ⊥ = 0
  /-- The process `A` vanishes at the initial time. -/
  finiteVariation_bot : A ⊥ = 0
  /-- The process `X` is its initial value plus `M` plus `A`. -/
  eq_add : ∀ t ω, X t ω = X ⊥ ω + M t ω + A t ω

/-- A **semimartingale** is an adapted process with càdlàg paths which has a semimartingale
decomposition `X = X ⊥ + M + A`, where `M` is a local martingale and `A` is an adapted process with
right-continuous paths of locally bounded variation
(see `TauCeti.IsSemimartingaleDecomposition`). -/
structure IsSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  /-- A semimartingale is adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 X
  /-- A semimartingale has càdlàg paths. -/
  isCadlag : ∀ ω, IsCadlag (X · ω)
  /-- A semimartingale has a semimartingale decomposition. -/
  exists_isSemimartingaleDecomposition : ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P

namespace IsSemimartingaleDecomposition

/-- The value of the local martingale part of a semimartingale decomposition `X = X ⊥ + M + A` is
`M t ω = X t ω - X ⊥ ω - A t ω`. -/
theorem localMartingale_apply (h : IsSemimartingaleDecomposition X M A 𝓕 P) (t : ι) (ω : Ω) :
    M t ω = X t ω - X ⊥ ω - A t ω := by
  rw [h.eq_add t ω]
  abel

/-- The local martingale part of a semimartingale decomposition `X = X ⊥ + M + A` is
`X - X ⊥ - A`. -/
theorem localMartingale_eq (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    M = X - (fun _ ↦ X ⊥) - A :=
  funext₂ h.localMartingale_apply

/-- The local martingale part of a semimartingale decomposition of an adapted process is adapted. -/
theorem stronglyAdapted_localMartingale (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) : StronglyAdapted 𝓕 M := by
  rw [h.localMartingale_eq]
  exact (hX.sub fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)).sub h.stronglyAdapted

/-- The finite variation part of a semimartingale decomposition has càdlàg paths, when the values
are in a complete space. -/
theorem isCadlag_finiteVariation [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (ω : Ω) : IsCadlag (A · ω) :=
  (h.locallyBoundedVariationOn ω).isCadlag (h.isRightContinuous ω)

/-- The local martingale part of a semimartingale decomposition of a process with càdlàg paths has
càdlàg paths, when the values are in a complete space. -/
theorem isCadlag_localMartingale [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    {ω : Ω} (hX : IsCadlag (X · ω)) : IsCadlag (M · ω) := by
  rw [h.localMartingale_eq]
  exact (hX.sub .const).sub (h.isCadlag_finiteVariation ω)

end IsSemimartingaleDecomposition

/-- The paths of a semimartingale are right-continuous. -/
theorem IsSemimartingale.isRightContinuous (hX : IsSemimartingale X 𝓕 P) (ω : Ω) :
    IsRightContinuous (X · ω) :=
  (hX.isCadlag ω).isRightContinuous

/-- The values of a semimartingale are strongly measurable. -/
theorem IsSemimartingale.stronglyMeasurable (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    StronglyMeasurable (X t) :=
  (hX.stronglyAdapted t).mono (𝓕.le t)

/-! ### Processes of finite variation -/

/-- If `A` is an adapted process with right-continuous paths of locally bounded variation, with
arbitrary initial value, such that `X - A`, minus its initial value, is a local martingale, then
`X = X ⊥ + (X - X ⊥ - (A - A ⊥)) + (A - A ⊥)` is a semimartingale decomposition. -/
private theorem isSemimartingaleDecomposition_of_locally_sub (hA : StronglyAdapted 𝓕 A)
    (hAc : ∀ ω, IsRightContinuous (A · ω)) (hAv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕
      (X - (fun _ ↦ X ⊥) - (A - fun _ ↦ A ⊥)) P) :
    IsSemimartingaleDecomposition X (X - (fun _ ↦ X ⊥) - (A - fun _ ↦ A ⊥)) (A - fun _ ↦ A ⊥)
      𝓕 P where
  locally_martingale := hM
  stronglyAdapted := hA.sub fun _ ↦ (hA ⊥).mono (𝓕.mono bot_le)
  isRightContinuous ω := (hAc ω).sub .const
  locallyBoundedVariationOn ω := (hAv ω).sub (.const _ _)
  localMartingale_bot := by simp
  finiteVariation_bot := sub_self _
  eq_add t ω := by
    simp only [Pi.sub_apply]
    abel

/-- An adapted process `A` with right-continuous paths of locally bounded variation has the
semimartingale decomposition `A = A ⊥ + 0 + (A - A ⊥)`, whose local martingale part is zero. -/
theorem isSemimartingaleDecomposition_of_locallyBoundedVariationOn (hA : StronglyAdapted 𝓕 A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    IsSemimartingaleDecomposition A 0 (A - fun _ ↦ A ⊥) 𝓕 P := by
  have h := isSemimartingaleDecomposition_of_locally_sub (P := P) (X := A) hA hc hv <| by
    rw [sub_self]
    exact .of_prop ⟨martingale_zero F 𝓕 P, fun _ ↦ .const⟩
  rwa [sub_self] at h

/-- An adapted process with càdlàg paths of locally bounded variation is a semimartingale. When the
values are in a complete space, it is enough that the paths are right-continuous, see
`TauCeti.isSemimartingale_of_locallyBoundedVariationOn`. -/
theorem isSemimartingale_of_isCadlag_of_locallyBoundedVariationOn (hA : StronglyAdapted 𝓕 A)
    (hc : ∀ ω, IsCadlag (A · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    IsSemimartingale A 𝓕 P :=
  ⟨hA, hc, _, _, isSemimartingaleDecomposition_of_locallyBoundedVariationOn hA
    (fun ω ↦ (hc ω).isRightContinuous) hv⟩

/-- An adapted process with right-continuous paths of locally bounded variation, with values in a
Banach space, is a semimartingale. -/
theorem isSemimartingale_of_locallyBoundedVariationOn [CompleteSpace F] (hA : StronglyAdapted 𝓕 A)
    (hc : ∀ ω, IsRightContinuous (A · ω)) (hv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ) :
    IsSemimartingale A 𝓕 P :=
  isSemimartingale_of_isCadlag_of_locallyBoundedVariationOn hA (fun ω ↦ (hv ω).isCadlag (hc ω)) hv

/-- A process constant in time, whose value is strongly measurable at the initial time, is a
semimartingale. The value need not be integrable. -/
theorem isSemimartingale_const {ξ : Ω → F} (hξ : StronglyMeasurable[𝓕 ⊥] ξ) :
    IsSemimartingale (fun _ ↦ ξ) 𝓕 P :=
  isSemimartingale_of_isCadlag_of_locallyBoundedVariationOn (fun _ ↦ hξ.mono (𝓕.mono bot_le))
    (fun _ ↦ .const) fun _ ↦ .const _ _

omit [OrderBot ι] in
/-- The order topology of a locally finite linear order is discrete. -/
private theorem discreteTopology_of_locallyFiniteOrder [LocallyFiniteOrder ι] :
    DiscreteTopology ι :=
  let := LinearLocallyFiniteOrder.succOrder ι
  let := LinearLocallyFiniteOrder.predOrder ι
  .of_predOrder_succOrder

/-- If the time set is locally finite, for example `ℕ`, every adapted process `X` has the
semimartingale decomposition `X = X ⊥ + 0 + (X - X ⊥)`, whose local martingale part is zero. -/
theorem isSemimartingaleDecomposition_of_locallyFiniteOrder [LocallyFiniteOrder ι]
    (hX : StronglyAdapted 𝓕 X) :
    IsSemimartingaleDecomposition X 0 (X - fun _ ↦ X ⊥) 𝓕 P := by
  have := discreteTopology_of_locallyFiniteOrder (ι := ι)
  refine isSemimartingaleDecomposition_of_locallyBoundedVariationOn hX
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) fun _ a b _ _ ↦ ?_
  have : Finite (univ ∩ Icc a b : Set ι) := ((finite_Icc a b).inter_of_right univ).to_subtype
  exact .of_finite _ _

/-- **Semimartingales in discrete time.** If the time set is locally finite, for example `ℕ`, every
adapted process is a semimartingale. Its decomposition with zero local martingale part is given by
`TauCeti.isSemimartingaleDecomposition_of_locallyFiniteOrder`. -/
theorem isSemimartingale_of_locallyFiniteOrder [LocallyFiniteOrder ι] (hX : StronglyAdapted 𝓕 X) :
    IsSemimartingale X 𝓕 P :=
  have := discreteTopology_of_locallyFiniteOrder (ι := ι)
  ⟨hX, fun _ ↦ continuous_of_discreteTopology.isCadlag, _, _,
    isSemimartingaleDecomposition_of_locallyFiniteOrder hX⟩

/-! ### Local martingales -/

/-- An adapted process with càdlàg paths which is locally a martingale is a semimartingale. -/
theorem isSemimartingale_of_locally_martingale [CompleteSpace F] [SigmaFiniteFiltration P 𝓕]
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P) : IsSemimartingale X 𝓕 P := by
  refine ⟨hX, hXc, _, _, isSemimartingaleDecomposition_of_locally_sub (stronglyAdapted_zero F 𝓕)
    (fun _ ↦ .const) (fun _ ↦ .const 0 univ) ?_⟩
  have h0 : (0 : ι → Ω → F) - (fun _ ↦ (0 : ι → Ω → F) ⊥) = 0 := sub_self _
  rw [h0, sub_zero]
  exact (𝓕.isStable_isCadlag.locally_and_iff_of_prop fun ω ↦ (hXc ω).sub .const).2
    hM.martingale_sub_initialValue

/-- A martingale with càdlàg paths is a semimartingale. -/
theorem _root_.MeasureTheory.Martingale.isSemimartingale [CompleteSpace F]
    [SigmaFiniteFiltration P 𝓕] (hX : Martingale X 𝓕 P) (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  isSemimartingale_of_locally_martingale hX.stronglyAdapted hXc (.of_prop hX)

/-! ### Decompositions up to indistinguishability -/

section Indistinguishable

variable [SecondCountableTopology ι] [CompleteSpace F] [SigmaFiniteFiltration P 𝓕]

/-- An adapted process `X` with càdlàg paths is a semimartingale as soon as `X = X ⊥ + M + A` up to
indistinguishability, where `M` is locally a martingale and `A` is an adapted process with
right-continuous paths of locally bounded variation. The values of `M` and `A` at the initial time
are arbitrary, and nothing is asked of the paths of `M`. -/
theorem IsSemimartingale.of_ae_eq (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hA : StronglyAdapted 𝓕 A)
    (hAc : ∀ ω, IsRightContinuous (A · ω)) (hAv : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) : IsSemimartingale X 𝓕 P := by
  -- The process `X - X ⊥ - (A - A ⊥)` is indistinguishable from the local martingale `M - M ⊥`.
  refine ⟨hX, hXc, _, _, isSemimartingaleDecomposition_of_locally_sub hA hAc hAv <|
    ((hX.sub fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)).sub
      (hA.sub fun _ ↦ (hA ⊥).mono (𝓕.mono bot_le))).locally_martingale_isCadlag_of_indist
        (fun ω ↦ ((hXc ω).sub .const).sub (((hAv ω).isCadlag (hAc ω)).sub .const))
        hM.martingale_sub_initialValue ?_⟩
  filter_upwards [h] with ω hω t
  have h0 : M ⊥ ω + A ⊥ ω = 0 := by simpa [add_assoc] using hω ⊥
  simp only [Pi.sub_apply]
  rw [hω t, ← sub_eq_zero, ← neg_eq_zero, ← h0]
  abel

/-- An adapted process with càdlàg paths which is indistinguishable from a semimartingale is a
semimartingale. -/
theorem IsSemimartingale.of_indist (hY : IsSemimartingale Y 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (h : X ≡ᵐ[P] Y) : IsSemimartingale X 𝓕 P := by
  obtain ⟨M, A, hMA⟩ := hY.exists_isSemimartingaleDecomposition
  refine .of_ae_eq hX hXc hMA.locally_martingale.left hMA.stronglyAdapted hMA.isRightContinuous
    hMA.locallyBoundedVariationOn ?_
  filter_upwards [h] with ω hω t
  rw [hω t, hω ⊥, hMA.eq_add t ω]

end Indistinguishable

end TauCeti
