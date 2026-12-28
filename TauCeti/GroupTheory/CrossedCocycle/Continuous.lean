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
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Continuity of crossed cocycles

The continuous crossed cocycles are the subtype cut out by continuity of the underlying map.
Restriction along a continuous homomorphism, continuous equivariant change of coefficients and
continuous central twists preserve this subtype. When every action orbit map on the coefficient
group is continuous, the subtype is stable under gauge and inherits the gauge action. If the action
factors through a discrete group, gauge also preserves the crossed cocycles that are trivial on an
open subgroup. If the action factors through a homomorphism with open kernel, a crossed cocycle is
continuous exactly when its restriction to this kernel is
(`TauCeti.CrossedCocycle.continuous_kerHom_iff`).

Without a topology on the coefficient group, a crossed cocycle on a topological group is locally
constant if and only if its kernel is open
(`TauCeti.CrossedCocycle.isLocallyConstant_iff_isOpen_ker`). If the action has open kernel, gauge
preserves and reflects local constancy (`TauCeti.CrossedCocycle.isLocallyConstant_smul_iff`).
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

section KerHom

variable {Γ Q H : Type*} [Group Γ] [MulOneClass Q] [Group H] {β : Q →* MulAut H} {η : Γ →* Q}

/-- If the kernel of `η` is open, a crossed cocycle is continuous exactly when its restriction to
the kernel is continuous. -/
theorem continuous_kerHom_iff [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (hη : IsOpen (η.ker : Set Γ))
    {c : CrossedCocycle (β.comp η)} : Continuous c.kerHom ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦
    (hc.comp continuous_subtypeVal).congr fun n ↦ (c.kerHom_apply n).symm⟩
  rw [η.ker.continuous_iff_forall_continuous_mul_of_isOpen hη]
  intro x
  refine (hc.mul_const (c x)).congr fun n ↦ ?_
  simp [c.apply_mul, MonoidHom.mem_ker.mp n.property]

end KerHom

section LocallyConstant

variable {Θ N : Type*} [Group Θ] [TopologicalSpace Θ] [SeparatelyContinuousMul Θ] [Group N]
  {β : Θ →* MulAut N} {c : CrossedCocycle β}

/-- A crossed cocycle on a topological group is locally constant if and only if its kernel is
open. -/
theorem isLocallyConstant_iff_isOpen_ker : IsLocallyConstant c ↔ IsOpen (c.ker : Set Θ) := by
  have hker : (c.ker : Set Θ) = {θ | c θ = 1} := Set.ext fun _ ↦ mem_ker
  refine ⟨fun h ↦ hker ▸ h.isOpen_fiber 1, fun h ↦
    isLocallyConstant_of_isOpen_rightTranslationStabilizer (Subgroup.isOpen_mono ?_ h)⟩
  exact fun θ hθ ↦ mem_rightTranslationStabilizer.2 fun δ ↦ by
    rw [c.apply_mul, mem_ker.1 hθ, _root_.map_one, mul_one]

/-- If the action has open kernel, the gauge transforms of a locally constant crossed cocycle are
locally constant. -/
theorem isLocallyConstant_smul (hc : IsLocallyConstant c) (hβ : IsOpen (β.ker : Set Θ)) (h : N) :
    IsLocallyConstant (h • c) := by
  rw [isLocallyConstant_iff_isOpen_ker] at hc ⊢
  refine Subgroup.isOpen_mono (H₁ := c.ker ⊓ β.ker) (fun θ hθ ↦ ?_) (hc.inter hβ)
  simp [mem_ker, mem_ker.1 hθ.1, MonoidHom.mem_ker.1 hθ.2]

/-- If the action has open kernel, a crossed cocycle is locally constant if and only if one of its
gauge transforms is. -/
theorem isLocallyConstant_smul_iff (hβ : IsOpen (β.ker : Set Θ)) (h : N) :
    IsLocallyConstant (h • c) ↔ IsLocallyConstant c :=
  ⟨fun hc ↦ by simpa using isLocallyConstant_smul hc hβ h⁻¹,
    fun hc ↦ isLocallyConstant_smul hc hβ h⟩

end LocallyConstant

end TauCeti.CrossedCocycle
