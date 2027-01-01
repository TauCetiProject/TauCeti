/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Ergodicity of an action from one ergodic element

For an action of `M` on a measure space `(X, μ)` preserving `μ`, a set invariant up to null sets
under every `(m • ·)` is in particular invariant under a single `(m₀ • ·)`. So if one map
`(m₀ • ·)` is ergodic, the whole action is ergodic (`ErgodicSMul.of_ergodic_smul`). For a
measurable flow, an `AddAction ℝ X`, this says that ergodicity of one time-`t` map `(t +ᵥ ·)`
implies `ErgodicVAdd ℝ X μ` (`ErgodicVAdd.of_ergodic_vadd`). Each time-`t` map of a measurable
flow is an invertible system: Mathlib's `MeasurableEquiv.vadd t` has inverse
`MeasurableEquiv.vadd (-t)` (`MeasurableEquiv.symm_vadd`) and preserves every invariant measure
(`MeasureTheory.measurePreserving_vadd`).

Conversely, an action in which every element acts as the identity is not ergodic as soon as some
null-measurable set and its complement both have positive measure
(`not_ergodicSMul_of_forall_smul_eq`), while an invariant point mass is always ergodic
(`TauCeti.ergodicSMul_dirac`). If every `(m • ·)` is measurable, a point mass at a point fixed by
every element is invariant (`TauCeti.smulInvariantMeasure_dirac_of_forall_smul_eq`).

## Main results

* `ErgodicSMul.ergodic_of_zpowers` and `ErgodicVAdd.ergodic_of_zmultiples` give
  ergodicity of the generator of an ergodic cyclic action by measurable translations.
* `ErgodicSMul.of_ergodic_smul`, `ErgodicVAdd.of_ergodic_vadd`: an invariant measure for which one
  element of the acting monoid acts ergodically is ergodic for the action.
* `not_ergodicSMul_of_forall_smul_eq`, `not_ergodicVAdd_of_forall_vadd_eq`: the trivial action is
  not ergodic if some null-measurable set and its complement both have positive measure.
* `TauCeti.smulInvariantMeasure_dirac_of_forall_smul_eq`,
  `TauCeti.vaddInvariantMeasure_dirac_of_forall_vadd_eq`: for an action by measurable translations,
  a point mass at a fixed point is invariant.
* `TauCeti.ergodicSMul_dirac`, `TauCeti.ergodicVAdd_dirac`: an invariant point mass is ergodic.
-/

public section

open MeasureTheory Filter Set

variable {M X : Type*} [SMul M X] {_ : MeasurableSpace X} {μ : Measure X}

/-- **One ergodic element makes the action ergodic.** If `μ` is invariant under the action of `M`
and the map `(m • ·)` is ergodic for one `m : M`, then the action of `M` is ergodic. -/
@[to_additive /-- **One ergodic element makes the action ergodic.** If `μ` is invariant under the
action of `M` and the map `(m +ᵥ ·)` is ergodic for one `m : M`, then the action of `M` is
ergodic. For a measurable flow, ergodicity of one time-`t` map implies ergodicity of the flow. -/]
theorem ErgodicSMul.of_ergodic_smul [SMulInvariantMeasure M X μ] (m : M)
    (h : Ergodic (m • ·) μ) : ErgodicSMul M X μ where
  aeconst_of_forall_preimage_smul_ae_eq hs hinv :=
    h.quasiErgodic.aeconst_set hs.nullMeasurableSet (hinv m)

/-- **The trivial action is not ergodic.** If every element of `M` acts as the identity, and some
null-measurable set `s` and its complement both have positive measure, then the action is not
ergodic. -/
@[to_additive /-- **The trivial action is not ergodic.** If every element of `M` acts as the
identity, and some null-measurable set `s` and its complement both have positive measure, then
the action is not ergodic. -/]
theorem not_ergodicSMul_of_forall_smul_eq (h : ∀ (m : M) (x : X), m • x = x) {s : Set X}
    (hs : NullMeasurableSet s μ) (hs₀ : μ s ≠ 0) (hsc : μ sᶜ ≠ 0) : ¬ErgodicSMul M X μ := by
  intro hμ
  have hinv (m : M) : (m • ·) ⁻¹' s =ᵐ[μ] s := by
    rw [show (m • ·) ⁻¹' s = s by ext x; simp [h]]
  have hconst := aeconst_of_forall_preimage_smul_ae_eq M hs hinv
  rcases eventuallyEmptyOrUniv_iff'.mp hconst with h₀ | h₁
  · exact hs₀ (ae_eq_empty.mp h₀)
  · exact hsc (ae_eq_univ.mp h₁)

namespace TauCeti

/-- **Point masses at fixed points are invariant.** If every `(m • ·)` is measurable and every
`m : M` fixes `x`, the point mass `δ_x` is invariant under the action of `M`. -/
@[to_additive /-- **Point masses at fixed points are invariant.** If every `(m +ᵥ ·)` is measurable
and every `m : M` fixes `x`, the point mass `δ_x` is invariant under the action of `M`. -/]
theorem smulInvariantMeasure_dirac_of_forall_smul_eq [MeasurableConstSMul M X] {x : X}
    (h : ∀ m : M, m • x = x) : SMulInvariantMeasure M X (Measure.dirac x) :=
  ⟨fun m s hs => by
    rw [Measure.dirac_apply' _ (hs.preimage (measurable_const_smul m)), Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (by rwa [mem_preimage, h m])]
    · rw [indicator_of_notMem hx, indicator_of_notMem (by rwa [mem_preimage, h m])]⟩

/-- **Invariant point masses are ergodic.** Under the point mass `δ_x`, every measurable set has
measure `0` or `1`, so it is almost empty or almost everything. -/
@[to_additive /-- **Invariant point masses are ergodic.** Under the point mass `δ_x`, every
measurable set has measure `0` or `1`, so it is almost empty or almost everything. -/]
theorem ergodicSMul_dirac (x : X) [SMulInvariantMeasure M X (Measure.dirac x)] :
    ErgodicSMul M X (Measure.dirac x) where
  aeconst_of_forall_preimage_smul_ae_eq hs _ :=
    eventuallyEmptyOrUniv_ae_dirac hs.nullMeasurableSet

end TauCeti

section Cyclic

variable {H Y : Type*} [Group H] [MeasurableSpace Y] [MulAction H Y]
  [MeasurableConstSMul H Y] {ν : Measure Y} {b : H}

/-- Let a group act by measurable translations. If the action of the cyclic subgroup generated by
`b` is ergodic, so is the map `(b • ·)`. -/
@[to_additive /-- Let an additive group act by measurable translations. If the action of the integer
multiples of `b` is ergodic, so is the map `(b +ᵥ ·)`. -/]
theorem ErgodicSMul.ergodic_of_zpowers [ErgodicSMul (Subgroup.zpowers b) Y ν] :
    Ergodic (b • ·) ν := by
  let a : Subgroup.zpowers b := ⟨b, Subgroup.mem_zpowers b⟩
  -- Subgroup.smul_def identifies the action of a with that of its value b
  -- both in the measure preservation proof and in the preimage of s.
  refine ⟨measurePreserving_smul a ν, ⟨fun s hs hi ↦ ?_⟩⟩
  have ha : a⁻¹ ∈ MulAction.aestabilizer (Subgroup.zpowers b) ν s := by
    rw [MulAction.mem_aestabilizer, ← preimage_smul]
    exact hi
  apply MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq (Subgroup.zpowers b) hs
  intro c
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hc : a ^ k = c := Subtype.ext hk
  rw [preimage_smul, ← MulAction.mem_aestabilizer, ← hc, ← inv_zpow]
  exact Subgroup.zpow_mem _ ha k

end Cyclic
