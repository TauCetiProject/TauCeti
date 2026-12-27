/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.CrossedCocycle.CentralTwist
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuity of crossed cocycles

The continuous crossed cocycles are the subtype cut out by continuity of the underlying map.
Restriction along a continuous homomorphism, continuous equivariant change of coefficients and
continuous central twists preserve this subtype. When every action orbit map on the coefficient
group is continuous, the subtype is stable under gauge and inherits the gauge action. If the action
factors through a discrete group, gauge also preserves the crossed cocycles that are trivial on an
open subgroup.

With no topology on the coefficient group, a crossed cocycle is locally constant exactly when it is
trivial near `1` (`TauCeti.CrossedCocycle.isLocallyConstant_iff_eventually_eq_one`), for instance if
it is trivial on an open subgroup (`TauCeti.CrossedCocycle.isLocallyConstant_of_isOpen`).
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] [TopologicalSpace Γ] [TopologicalSpace H]
  {α : Γ →* MulAut H} {c : CrossedCocycle α}

/-- Restriction along a continuous homomorphism preserves continuity. -/
theorem continuous_comap {Δ : Type*} [Monoid Δ] [TopologicalSpace Δ] {f : Δ →* Γ}
    (hc : Continuous c) (hf : Continuous f) : Continuous (c.comap f) := by
  convert hc.comp hf using 1
  exact funext (comap_apply c f)

/-- Continuous equivariant change of coefficients preserves continuity. -/
theorem continuous_map {K : Type*} [Group K] [TopologicalSpace K] {β : Γ →* MulAut K}
    {u : H →* K} (hu : ∀ γ x, u (α γ x) = β γ (u x))
    (hc : Continuous c) (hu' : Continuous u) : Continuous (c.map u hu) := by
  convert hu'.comp hc using 1
  exact funext (map_apply u hu c)

/-- Change of coefficients along an equivariant isomorphism that is a homeomorphism preserves and
reflects continuity. -/
theorem continuous_mapEquiv_iff {K : Type*} [Group K] [TopologicalSpace K] {β : Γ →* MulAut K}
    {e : H ≃* K} (he : ∀ γ x, e (α γ x) = β γ (e x))
    (h : Continuous e) (h' : Continuous e.symm) :
    Continuous (mapEquiv e he c) ↔ Continuous c := by
  rw [funext (mapEquiv_apply e he c)]
  exact ⟨fun hc ↦ by simpa [Function.comp_def] using h'.comp hc, h.comp⟩

/-- A continuous central twist of a continuous crossed cocycle is continuous. -/
theorem continuous_centralTwist [ContinuousMul H] {a : CrossedCocycle α.centerAction}
    (hc : Continuous c) (ha : Continuous a) : Continuous (c.centralTwist a) := by
  rw [funext (centralTwist_apply c a)]
  exact (continuous_subtypeVal.comp ha).mul hc

section Gauge

variable [ContinuousMul H]

/-- Gauge by `h` preserves continuity when the action orbit map of `h⁻¹` is continuous. -/
theorem continuous_smul {h : H} (hc : Continuous c) (hh : Continuous fun γ ↦ α γ h⁻¹) :
    Continuous (h • c) := by
  rw [funext (smul_apply h c)]
  simp only [← map_inv]
  exact (hc.const_mul h).mul hh

/-- Continuous crossed cocycles as a subaction for gauge, with the inherited gauge action. -/
def continuousSubMulAction (α : Γ →* MulAut H)
    (hα : ∀ h : H, Continuous fun γ ↦ α γ h) : SubMulAction H (CrossedCocycle α) where
  carrier := {c | Continuous c}
  smul_mem' h _ hc := continuous_smul hc (hα h⁻¹)

@[simp]
theorem mem_continuousSubMulAction (hα : ∀ h : H, Continuous fun γ ↦ α γ h) :
    c ∈ continuousSubMulAction α hα ↔ Continuous c :=
  Iff.rfl

end Gauge

section OpenSubgroup

variable {W K Q : Type*} [Group W] [TopologicalSpace W] [Group K] [Monoid Q] [TopologicalSpace Q]
  [DiscreteTopology Q] {β : Q →* MulAut K}

/-- Let `W` act on `K` through a continuous homomorphism to a discrete monoid. If a crossed cocycle
is trivial on an open subgroup, then so is each of its gauge transforms. -/
theorem exists_openSubgroup_smul {η : W →ₜ* Q} (h : K) {c : CrossedCocycle (β.comp η.toMonoidHom)}
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    ∃ U : OpenSubgroup W, ∀ w ∈ U, (h • c) w = 1 := by
  obtain ⟨U, hU⟩ := hc
  obtain ⟨V, hV⟩ := η.exists_openSubgroup_map_eq_one
  refine ⟨U ⊓ V, fun w hw ↦ ?_⟩
  simp [hU w hw.1, hV w hw.2]

end OpenSubgroup

section LocallyConstant

variable {W K : Type*} [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W] [Group K]
  {β : W →* MulAut K} {c : CrossedCocycle β}

/-- A crossed cocycle is locally constant exactly when it is trivial near `1`. There is no condition
on the action. -/
theorem isLocallyConstant_iff_eventually_eq_one :
    IsLocallyConstant c ↔ ∀ᶠ w in nhds (1 : W), c w = 1 := by
  refine ⟨fun hc ↦ by simpa using hc.eventually_eq 1, fun hc ↦ ?_⟩
  have hker : IsOpen (c.ker : Set W) :=
    c.ker.isOpen_of_mem_nhds (g := 1) (hc.mono fun _ ↦ mem_ker.2)
  exact isLocallyConstant_of_isOpen_rightTranslationStabilizer <| Subgroup.isOpen_mono
    (fun _ hu ↦ mem_rightTranslationStabilizer.2 fun w ↦ by
      rw [c.apply_mul, mem_ker.1 hu, _root_.map_one, mul_one]) hker

/-- A crossed cocycle that is trivial on an open subgroup is locally constant. -/
theorem isLocallyConstant_of_isOpen {U : Subgroup W} (hU : IsOpen (U : Set W))
    (hc : ∀ u ∈ U, c u = 1) : IsLocallyConstant c :=
  isLocallyConstant_iff_eventually_eq_one.2 (Filter.mem_of_superset (hU.mem_nhds U.one_mem) hc)

end LocallyConstant

end TauCeti.CrossedCocycle
