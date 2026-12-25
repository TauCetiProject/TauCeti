/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Normed.Module.Ball.Radial.ProperExtension

/-!
# Proper self-maps of the unit disc agreeing with a map near a compact fibre

A positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) obeys a degree law only
for proper reparametrizations `θ : 𝔻 → 𝔻` of the open unit disc, while it is defined on every disc
whose preimage of its support is compact. This file supplies the bridge between the two: a
self-map `φ` of `𝔻` whose fibre `φ⁻¹(c)` is compact agrees, on a round disc `‖z‖ < s` with
`s < 1` containing that fibre, with a proper self-map `θ` of `𝔻` having the same fibre over `c`
(`TauCeti.Complex.UnitDisc.exists_isProperMap_eqOn_preimage_eq`).

Through a homeomorphism `𝔻 ≃ ℂ`, `φ` becomes a map `f` of `ℂ`, and the image of the closed disc
`‖z‖ ≤ s` lies in a ball `B(0, R)` of `ℂ`, on whose boundary sphere `f` stays at positive distance
from the image of `c`. The proper radial extension of `f` from the closed ball
(`ContinuousOn.exists_isProperMap_eqOn_closedBall_and_le_norm_sub`) is then carried back to `𝔻`.
When the fibre is a single isolated point this is
`TauCeti.Complex.UnitDisc.exists_isProperMap_eventuallyEq_preimage_eq`.

## Main results

* `TauCeti.Complex.UnitDisc.exists_isProperMap_eqOn_preimage_eq`: a self-map of `𝔻` with compact
  fibre over `c` agrees, on a round disc of radius less than `1` containing that fibre, with a
  proper self-map of `𝔻` with the same fibre over `c`.
-/

public section

noncomputable section

open Metric Set
open scoped Complex.UnitDisc
open Complex.UnitDisc

namespace TauCeti.Complex.UnitDisc

/-- **Proper extension of a disc map near a compact fibre.** If the fibre `φ⁻¹(c)` of a self-map
`φ` of the unit disc is compact, then it lies in a round disc `‖z‖ < s` with `0 < s < 1`, and `φ`
agrees on that disc with a proper self-map `θ` of the unit disc whose fibre over `c` is `φ⁻¹(c)`.
-/
theorem exists_isProperMap_eqOn_preimage_eq {φ : C(𝔻, 𝔻)} {c : 𝔻}
    (hK : IsCompact (φ ⁻¹' {c})) :
    ∃ s, 0 < s ∧ s < 1 ∧ (∀ z ∈ φ ⁻¹' {c}, ‖(z : ℂ)‖ < s) ∧
      ∃ θ : C(𝔻, 𝔻), IsProperMap θ ∧ (∀ z : 𝔻, ‖(z : ℂ)‖ < s → θ z = φ z) ∧
        θ ⁻¹' {c} = φ ⁻¹' {c} := by
  -- A round disc `‖z‖ < s` with `s < 1` containing the compact fibre.
  obtain ⟨s₀, s, hs₀, hs₀s, hs1, hKs₀⟩ := exists_forall_norm_lt_of_isCompact hK
  have hs0 : 0 < s := hs₀.trans_lt hs₀s
  have hKs (z : 𝔻) (hz : z ∈ φ ⁻¹' {c}) : ‖(z : ℂ)‖ < s := (hKs₀ z hz).trans hs₀s
  -- Transport `φ` to a self-map `f` of `ℂ` through a homeomorphism `k : 𝔻 ≃ ℂ`.
  let k : 𝔻 ≃ₜ ℂ := homeomorphBall.trans Homeomorph.unitBall.symm
  let f : C(ℂ, ℂ) := ⟨k ∘ φ ∘ k.symm, by fun_prop⟩
  have hfk (z : 𝔻) : f (k z) = k (φ z) := by simp [f]
  -- The closed disc `‖z‖ ≤ s` of `𝔻` is compact, so `k` maps it into a ball `B(0, R)`.
  obtain ⟨R, hR⟩ :=
    ((isCompact_setOf_norm_le hs1).image k.continuous).isBounded.subset_ball (0 : ℂ)
  set R' := max R 1
  have hR'0 : 0 < R' := lt_max_of_lt_right one_pos
  have hkC (z : 𝔻) (hz : ‖(z : ℂ)‖ ≤ s) : k z ∈ ball (0 : ℂ) R' :=
    ball_subset_ball (le_max_left _ _) (hR ⟨z, hz, rfl⟩)
  -- On the sphere of radius `R'`, `f` stays at positive distance from `k c`.
  have hsph : ∀ x ∈ sphere (0 : ℂ) R', 0 < ‖f x - k c‖ := by
    intro x hx
    refine norm_pos_iff.2 (sub_ne_zero.2 fun hfx ↦ ?_)
    have hz : φ (k.symm x) = c := k.injective (by rw [← hfk, k.apply_symm_apply, hfx])
    have hxb := hkC _ (hKs _ hz).le
    rw [k.apply_symm_apply, mem_ball, dist_zero_right] at hxb
    rw [mem_sphere, dist_zero_right] at hx
    exact hxb.ne hx
  obtain ⟨δ, hδ, hfδ⟩ := (isCompact_sphere (0 : ℂ) R').exists_forall_le'
    (f := fun x ↦ ‖f x - k c‖) (by fun_prop) hsph
  -- The proper radial extension `g` of `f` from the closed ball, carried back to `𝔻`.
  obtain ⟨g, hgp, hgf, hgout⟩ :=
    f.continuous.continuousOn.exists_isProperMap_eqOn_closedBall_and_le_norm_sub (x₀ := 0)
      (y₀ := k c) hR'0.le hδ hfδ
  have hgfib := hgf.preimage_singleton_eq_of_le_norm_sub hgout (y := k c) (by simpa using hδ)
  let θ : C(𝔻, 𝔻) := ⟨k.symm ∘ g ∘ k, by fun_prop⟩
  refine ⟨s, hs0, hs1, hKs, θ, k.symm.isProperMap.comp (hgp.comp k.isProperMap),
    fun z hz ↦ ?_, ?_⟩
  · simp only [θ, ContinuousMap.coe_mk, Function.comp_apply]
    rw [hgf (ball_subset_closedBall (hkC z hz.le)), hfk, k.symm_apply_apply]
  · ext z
    have hz := Set.ext_iff.1 hgfib (k z)
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, hfk, k.injective.eq_iff] at hz
    simp only [mem_preimage, mem_singleton_iff, θ, ContinuousMap.coe_mk, Function.comp_apply,
      Homeomorph.symm_apply_eq, hz]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hkC z (hKs z h).le, h⟩⟩

end TauCeti.Complex.UnitDisc
