/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.LeftLimProcess
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.Cadlag

/-!
# Semimartingales

A semimartingale is a strongly adapted process `X` with càdlàg paths which is the sum of its initial
value, a local martingale `M` and a strongly adapted process `A` of finite variation
(`TauCeti.HasFiniteVariation`: its paths are right-continuous and have locally bounded variation),
with `M` and `A` vanishing at the initial time. Semimartingales are the integrators of stochastic
calculus. The time set is a linear order with a least element, so that `ℕ`, `ℝ≥0` and compact
intervals are treated together, and the values are in a normed space.

The local martingale (`ProbabilityTheory.IsLocalMartingale`) is not required to be locally square
integrable, so this is the definition of He, Wang and Yan rather than the one of Métivier.

## Main definitions

* `TauCeti.IsSemimartingaleDecomposition X M A 𝓕 P`: `X = X ⊥ + M + A` is a decomposition of `X` as
  above. The equality holds everywhere, and so does `M ⊥ = A ⊥ = 0`, so `M` is determined by `X` and
  `A` (`TauCeti.IsSemimartingaleDecomposition.localMartingale_eq`). A process has in general many
  decompositions.
* `TauCeti.IsSemimartingale X 𝓕 P`: `X` is a semimartingale.

## Main statements

* `TauCeti.IsSemimartingaleDecomposition.jump_eq_add`: along a decomposition, `ΔX = ΔM + ΔA` at
  every time at which `M` has a left limit.
* `MeasureTheory.StronglyAdapted.isSemimartingale_of_ae_eq`: for a strongly adapted process with
  càdlàg paths in a Banach space and a second-countable time set, a decomposition which holds up to
  indistinguishability, with arbitrary values of `M` and `A` at the initial time, is enough. In
  particular, such a process is a semimartingale as soon as it is indistinguishable from one
  (`TauCeti.IsSemimartingale.of_indist`).
* `TauCeti.HasFiniteVariation.isSemimartingale`,
  `ProbabilityTheory.IsLocalMartingale.isSemimartingale` and
  `MeasureTheory.Martingale.isSemimartingale`: for processes with values in a Banach space, strongly
  adapted processes of finite variation, strongly adapted local martingales with càdlàg paths, and
  martingales with càdlàg paths are semimartingales. In the first case the decomposition with zero
  local martingale part is given by `TauCeti.HasFiniteVariation.isSemimartingaleDecomposition`, in
  the second the decomposition with zero finite variation part by
  `ProbabilityTheory.IsLocalMartingale.isSemimartingaleDecomposition`.
* `MeasureTheory.StronglyAdapted.isSemimartingale_of_locallyFiniteOrder`: if the time set is locally
  finite, for example `ℕ`, every strongly adapted process is a semimartingale.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.7.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Basic.lean` by Rémy Degenne. The two definitions are those of that
file.

The additivity of jumps along a decomposition, `jump_eq_add`, is also formalized there, as
`IsSemimartingaleDecomposition.jump_eq_add` in `BrownianMotion/Semimartingale/Special.lean`,
Copyright (c) 2026 Rémy Degenne, by Rémy Degenne. No code was copied.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y M A : ι → Ω → F}

/-- `X = X ⊥ + M + A` is a **semimartingale decomposition** of the process `X`: `M` is a local
martingale, `A` is a strongly adapted process of finite variation, both vanish at the initial time,
and the equality holds at every time and every sample point. -/
structure IsSemimartingaleDecomposition (X M A : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop where
  /-- The process `M` is a local martingale. -/
  isLocalMartingale : IsLocalMartingale M 𝓕 P
  /-- The process `A` is strongly adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 A
  /-- The process `A` has finite variation. -/
  hasFiniteVariation : HasFiniteVariation A
  /-- The process `M` vanishes at the initial time. -/
  localMartingale_bot : M ⊥ = 0
  /-- The process `A` vanishes at the initial time. -/
  finiteVariation_bot : A ⊥ = 0
  /-- The process `X` is its initial value plus `M` plus `A`. -/
  eq_add : ∀ t ω, X t ω = X ⊥ ω + M t ω + A t ω

/-- A **semimartingale** is a strongly adapted process with càdlàg paths which has a semimartingale
decomposition `X = X ⊥ + M + A`, where `M` is a local martingale and `A` is a strongly adapted
process of finite variation (see `TauCeti.IsSemimartingaleDecomposition`). -/
structure IsSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  /-- A semimartingale is strongly adapted. -/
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

/-- The local martingale part of a semimartingale decomposition of a strongly adapted process is
strongly adapted. -/
theorem stronglyAdapted_localMartingale (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) : StronglyAdapted 𝓕 M := by
  rw [h.localMartingale_eq]
  exact (hX.sub fun _ ↦ hX.stronglyMeasurable_le bot_le).sub h.stronglyAdapted

/-- The finite variation part of a semimartingale decomposition has càdlàg paths, when the values
are in a complete space. -/
theorem isCadlag_finiteVariation [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (ω : Ω) : IsCadlag (A · ω) :=
  h.hasFiniteVariation.isCadlag ω

/-- The local martingale part of a semimartingale decomposition of a process with càdlàg paths has
càdlàg paths, when the values are in a complete space. -/
theorem isCadlag_localMartingale [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    {ω : Ω} (hX : IsCadlag (X · ω)) : IsCadlag (M · ω) := by
  rw [h.localMartingale_eq]
  exact (hX.sub .const).sub (h.isCadlag_finiteVariation ω)

/-- Along a semimartingale decomposition `X = X ⊥ + M + A`, with values in a Banach space, the jump
of `X` at `t` is the sum of the jumps of `M` and of `A`, provided that the path of `M` has a left
limit at `t`. -/
theorem jump_eq_add [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P) {ω : Ω} {t : ι}
    (hM : ∃ l, Filter.Tendsto (M · ω) (nhdsWithin t (Set.Iio t)) (nhds l)) :
    X t ω - leftLimProcess X t ω =
      (M t ω - leftLimProcess M t ω) + (A t ω - leftLimProcess A t ω) := by
  have hX : X = (fun _ ↦ X ⊥) + M + A := funext₂ h.eq_add
  have hA := (h.isCadlag_finiteVariation ω).tendsto_nhdsLT t
  have h0 : ∃ l, Filter.Tendsto (fun _ : ι ↦ X ⊥ ω) (nhdsWithin t (Set.Iio t)) (nhds l) :=
    ⟨_, tendsto_const_nhds⟩
  have h0M : ∃ l, Filter.Tendsto (((fun _ ↦ X ⊥) + M : ι → Ω → F) · ω)
      (nhdsWithin t (Set.Iio t)) (nhds l) :=
    have ⟨_, hl⟩ := hM
    ⟨_, tendsto_const_nhds.add hl⟩
  -- The constant initial value does not jump.
  have hsum := sub_leftLimProcess_add h0M hA
  rwa [sub_leftLimProcess_add (X := fun _ ↦ X ⊥) h0 hM, leftLimProcess_const, sub_self, zero_add,
    ← hX] at hsum

end IsSemimartingaleDecomposition

/-- The paths of a semimartingale are right-continuous. -/
theorem IsSemimartingale.isRightContinuous (hX : IsSemimartingale X 𝓕 P) (ω : Ω) :
    IsRightContinuous (X · ω) :=
  (hX.isCadlag ω).isRightContinuous

/-- The values of a semimartingale are strongly measurable. -/
theorem IsSemimartingale.stronglyMeasurable (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    StronglyMeasurable (X t) :=
  hX.stronglyAdapted.stronglyMeasurable

/-! ### Processes of finite variation -/

/-- If `A` is a strongly adapted process of finite variation, with arbitrary initial value, such
that `X - A`, minus its initial value, is a local martingale, then
`X = X ⊥ + (X - X ⊥ - (A - A ⊥)) + (A - A ⊥)` is a semimartingale decomposition. -/
private theorem isSemimartingaleDecomposition_of_locally_sub (hA : StronglyAdapted 𝓕 A)
    (hAv : HasFiniteVariation A)
    (hM : IsLocalMartingale (X - (fun _ ↦ X ⊥) - (A - fun _ ↦ A ⊥)) 𝓕 P) :
    IsSemimartingaleDecomposition X (X - (fun _ ↦ X ⊥) - (A - fun _ ↦ A ⊥)) (A - fun _ ↦ A ⊥)
      𝓕 P where
  isLocalMartingale := hM
  stronglyAdapted := hA.sub fun _ ↦ hA.stronglyMeasurable_le bot_le
  hasFiniteVariation := hAv.sub_const (A ⊥)
  localMartingale_bot := by simp
  finiteVariation_bot := sub_self _
  eq_add t ω := by
    simp only [Pi.sub_apply]
    abel

/-- A strongly adapted process `A` of finite variation has the semimartingale decomposition
`A = A ⊥ + 0 + (A - A ⊥)`, whose local martingale part is zero. -/
theorem HasFiniteVariation.isSemimartingaleDecomposition (hv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) :
    IsSemimartingaleDecomposition A 0 (A - fun _ ↦ A ⊥) 𝓕 P := by
  have h := isSemimartingaleDecomposition_of_locally_sub (P := P) (X := A) hA hv <| by
    rw [sub_self]
    exact isLocalMartingale_zero
  rwa [sub_self] at h

/-- The zero process has the semimartingale decomposition whose two parts are zero. -/
@[simp]
theorem isSemimartingaleDecomposition_zero :
    IsSemimartingaleDecomposition (0 : ι → Ω → F) 0 0 𝓕 P := by
  simpa only [Pi.zero_def, sub_self] using
    (hasFiniteVariation_zero (ι := ι) (Ω := Ω) (E := F)).isSemimartingaleDecomposition (P := P)
      (stronglyAdapted_zero F 𝓕)

/-- A strongly adapted process of finite variation with càdlàg paths is a semimartingale. When the
values are in a complete space, the paths are automatically càdlàg, see
`TauCeti.HasFiniteVariation.isSemimartingale`. -/
theorem HasFiniteVariation.isSemimartingale_of_isCadlag (hv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) (hc : ∀ ω, IsCadlag (A · ω)) : IsSemimartingale A 𝓕 P :=
  ⟨hA, hc, _, _, hv.isSemimartingaleDecomposition hA⟩

/-- A strongly adapted process of finite variation, with values in a Banach space, is a
semimartingale. -/
theorem HasFiniteVariation.isSemimartingale [CompleteSpace F] (hv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) : IsSemimartingale A 𝓕 P :=
  hv.isSemimartingale_of_isCadlag hA hv.isCadlag

/-- A process constant in time, whose value is strongly measurable at the initial time, is a
semimartingale. The value need not be integrable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isSemimartingale_const_fun {ξ : Ω → F}
    (hξ : StronglyMeasurable[𝓕 ⊥] ξ) : IsSemimartingale (fun _ ↦ ξ) 𝓕 P :=
  (hasFiniteVariation_const_fun ξ).isSemimartingale_of_isCadlag
    (fun _ ↦ hξ.mono (𝓕.mono bot_le)) fun _ ↦ .const

/-- The zero process is a semimartingale. -/
@[simp]
theorem isSemimartingale_zero : IsSemimartingale (0 : ι → Ω → F) 𝓕 P :=
  stronglyMeasurable_zero.isSemimartingale_const_fun

/-- If the time set is locally finite, for example `ℕ`, every strongly adapted process `X` has the
semimartingale decomposition `X = X ⊥ + 0 + (X - X ⊥)`, whose local martingale part is zero. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSemimartingaleDecomposition_of_locallyFiniteOrder
    [LocallyFiniteOrder ι] (hX : StronglyAdapted 𝓕 X) :
    IsSemimartingaleDecomposition X 0 (X - fun _ ↦ X ⊥) 𝓕 P :=
  (hasFiniteVariation_of_locallyFiniteOrder X).isSemimartingaleDecomposition hX

/-- **Semimartingales in discrete time.** If the time set is locally finite, for example `ℕ`, every
strongly adapted process is a semimartingale. Its decomposition with zero local martingale part is
given by `MeasureTheory.StronglyAdapted.isSemimartingaleDecomposition_of_locallyFiniteOrder`. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSemimartingale_of_locallyFiniteOrder
    [LocallyFiniteOrder ι] (hX : StronglyAdapted 𝓕 X) : IsSemimartingale X 𝓕 P :=
  ⟨hX, fun _ ↦ isCadlag_of_locallyFiniteOrder _, _, _,
    hX.isSemimartingaleDecomposition_of_locallyFiniteOrder⟩

/-! ### Local martingales -/

/-- A local martingale `X` with values in a Banach space has the semimartingale decomposition
`X = X ⊥ + (X - X ⊥) + 0`, whose finite variation part is zero. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isSemimartingaleDecomposition [CompleteSpace F]
    (hM : IsLocalMartingale X 𝓕 P) :
    IsSemimartingaleDecomposition X (X - fun _ ↦ X ⊥) 0 𝓕 P where
  isLocalMartingale := hM.sub_bot
  stronglyAdapted := stronglyAdapted_zero F 𝓕
  hasFiniteVariation := hasFiniteVariation_zero
  localMartingale_bot := sub_self _
  finiteVariation_bot := rfl
  eq_add t ω := by simp

/-- A strongly adapted local martingale with càdlàg paths is a semimartingale. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isSemimartingale [CompleteSpace F]
    (hM : IsLocalMartingale X 𝓕 P) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  ⟨hX, hXc, _, _, hM.isSemimartingaleDecomposition⟩

/-- A martingale with càdlàg paths is a semimartingale. -/
theorem _root_.MeasureTheory.Martingale.isSemimartingale [CompleteSpace F]
    (hX : Martingale X 𝓕 P) (hXc : ∀ ω, IsCadlag (X · ω)) : IsSemimartingale X 𝓕 P :=
  (hX.isLocalMartingale hXc).isSemimartingale hX.stronglyAdapted hXc

/-! ### Decompositions up to indistinguishability -/

section Indistinguishable

variable [SecondCountableTopology ι] [CompleteSpace F]

/-- A strongly adapted process `X` with càdlàg paths is a semimartingale as soon as
`X = X ⊥ + M + A` up to indistinguishability, where `M` is locally a martingale and `A` is a
strongly adapted process of finite variation. The values of `M` and `A` at the initial time are
arbitrary, and nothing is asked of the paths of `M`. The filtration need not be σ-finite. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSemimartingale_of_ae_eq
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hA : StronglyAdapted 𝓕 A)
    (hAv : HasFiniteVariation A)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) : IsSemimartingale X 𝓕 P := by
  borelize ι
  -- The process `Z = X - X ⊥ - (A - A ⊥)` is indistinguishable from the local martingale `M - M ⊥`.
  let Z : ι → Ω → F := X - (fun _ ↦ X ⊥) - (A - fun _ ↦ A ⊥)
  have hZ : StronglyAdapted 𝓕 Z := (hX.sub fun _ ↦ hX.stronglyMeasurable_le bot_le).sub
    (hA.sub fun _ ↦ hA.stronglyMeasurable_le bot_le)
  have hZc (ω : Ω) : IsCadlag (Z · ω) :=
    ((hXc ω).sub .const).sub ((hAv.isCadlag ω).sub .const)
  refine ⟨hX, hXc, _, _, isSemimartingaleDecomposition_of_locally_sub hA hAv <|
    (isLocalMartingale_iff_locally_martingale hZc).2 <|
      (hZ.isStronglyProgressive_of_isRightContinuous fun ω ↦
        (hZc ω).isRightContinuous).locally_martingale_of_indist hM.martingale_sub_initialValue ?_⟩
  filter_upwards [h] with ω hω t
  have h0 : M ⊥ ω + A ⊥ ω = 0 := by simpa [add_assoc] using hω ⊥
  simp only [Z, Pi.sub_apply]
  rw [hω t, ← sub_eq_zero, ← neg_eq_zero, ← h0]
  abel

/-- A strongly adapted process with càdlàg paths which is indistinguishable from a semimartingale is
a semimartingale. -/
theorem IsSemimartingale.of_indist (hY : IsSemimartingale Y 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (h : X ≡ᵐ[P] Y) : IsSemimartingale X 𝓕 P := by
  obtain ⟨M, A, hMA⟩ := hY.exists_isSemimartingaleDecomposition
  refine hX.isSemimartingale_of_ae_eq hXc (isLocalMartingale_iff.1 hMA.isLocalMartingale).left
    hMA.stronglyAdapted hMA.hasFiniteVariation ?_
  filter_upwards [h] with ω hω t
  rw [hω t, hω ⊥, hMA.eq_add t ω]

end Indistinguishable

end TauCeti
