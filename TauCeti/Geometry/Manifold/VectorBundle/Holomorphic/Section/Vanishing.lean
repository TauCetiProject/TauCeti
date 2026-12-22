/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Section.PreferredChartReading
public import Mathlib.Analysis.Analytic.Order
import TauCeti.Order.Directed
import TauCeti.Topology.Connected.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Vanishing of holomorphic sections to prescribed orders

For a complex vector bundle on a curve and a multiplicity function `D : X → ℕ`,
`ContMDiffSection.vanishingSubmodule F V D` consists of the global analytic sections
whose preferred chart readings vanish to order at least `D x` at each `x`.

The intersection of the submodules for `n • D` consists exactly of the sections that vanish
on every connected component meeting the support of `D`. If the global section space is
finite-dimensional, the submodules reach that intersection at a single finite stage.
In particular, on a compact Hausdorff complex curve with a finite-rank holomorphic bundle,
`ContMDiffSection.eventually_vanishingSubmodule_eq_bot` applies whenever the support meets
every component. This is the section-space step in the high-twist vanishing argument.

The proofs use only the preferred charts, so no compatibility of distinct charts is required.
The multiplicities need no finite-support hypothesis.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §§14–16, 29.
-/

public noncomputable section

open Bundle Filter TauCeti
open scoped Manifold ContDiff Topology

namespace ContMDiffSection

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A global analytic section has infinite order at a point exactly when the section vanishes
on that point's connected component. -/
theorem analyticOrderAt_preferredChartReading_eq_top_iff
    (s : Cₛ^ω⟮𝓘(ℂ); F, V⟯) (x : X) :
    analyticOrderAt (preferredChartReading ℂ F s x) (chartAt ℂ x x) = ⊤ ↔
      ∀ y ∈ connectedComponent x, s y = 0 := by
  rw [analyticOrderAt_eq_top, (chartAt ℂ x).eventually_nhds _ (mem_chart_source ℂ x),
    eventually_congr (s.eventually_preferredChartReading_eq_zero_iff x)]
  constructor
  · intro hx y hy
    have : PreconnectedSpace (connectedComponent x) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
    let z₀ : connectedComponent x := ⟨x, mem_connectedComponent⟩
    have hz : (fun z : connectedComponent x ↦ s z) = 0 := by
      refine eq_zero_of_eventually_eq_zero_of_forall_eventually
        (s := fun z : connectedComponent x ↦ s z) (fun z ↦ ?_)
        (x₀ := z₀) ((continuousAt_subtypeVal (x := z₀)).eventually (p := fun y ↦ s y = 0) hx)
      have ht := continuousAt_subtypeVal (x := z)
      have hne : Tendsto Subtype.val (𝓝[≠] z) (𝓝[≠] z.val) :=
        ht.continuousWithinAt.tendsto_nhdsWithin fun _ hw ↦ Subtype.val_injective.ne hw
      exact (s.eventually_eq_zero_or_eventually_ne_zero z).imp
        (ht.eventually (p := fun y ↦ s y = 0)) (hne.eventually (p := fun y ↦ s y ≠ 0))
    exact congrFun hz ⟨y, hy⟩
  · intro h
    have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
      with y hy using h y hy

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

variable (F V) in
/-- Global analytic sections vanishing to order at least `D x` at every `x`, measured in the
preferred chart and the preferred bundle trivialization. -/
def vanishingSubmodule (D : X → ℕ) : Submodule ℂ Cₛ^ω⟮𝓘(ℂ); F, V⟯ where
  carrier := {s | ∀ x, D x ≤ analyticOrderAt (preferredChartReading ℂ F s x) (chartAt ℂ x x)}
  zero_mem' x := by
    have hc := eventually_isLinearMap_preferredChartReading ℂ ℂ F V ω x
    rw [analyticOrderAt_eq_top.mpr (hc.mono fun _ h ↦ h.map_zero)]
    exact le_top
  add_mem' {s t} hs ht x := by
    have hc := eventually_isLinearMap_preferredChartReading ℂ ℂ F V ω x
    refine ((le_min (hs x) (ht x)).trans le_analyticOrderAt_add).trans_eq ?_
    exact analyticOrderAt_congr (hc.mono fun _ h ↦ (h.map_add s t).symm)
  smul_mem' c s hs x := by
    have hc := eventually_isLinearMap_preferredChartReading ℂ ℂ F V ω x
    have h := analyticOrderAt_smul (analyticAt_const (v := c))
      (s.analyticAt_preferredChartReading x)
    refine ((hs x).trans (le_add_self.trans_eq h.symm)).trans_eq ?_
    exact analyticOrderAt_congr (hc.mono fun _ h ↦ (h.map_smul c s).symm)

/-- Membership in the vanishing submodule in terms of the extended analytic order. -/
@[simp]
theorem mem_vanishingSubmodule {s : Cₛ^ω⟮𝓘(ℂ); F, V⟯} {D : X → ℕ} :
    s ∈ vanishingSubmodule F V D ↔
      ∀ x, D x ≤ analyticOrderAt (preferredChartReading ℂ F s x) (chartAt ℂ x x) :=
  Iff.rfl

variable (F V) in
/-- Zero multiplicities impose no conditions on a section. -/
@[simp]
theorem vanishingSubmodule_zero : vanishingSubmodule F V 0 = ⊤ := by
  ext s
  simp

variable (F V) in
/-- Increasing any of the prescribed orders decreases the submodule of sections. -/
theorem vanishingSubmodule_antitone : Antitone (vanishingSubmodule F V) :=
  fun _ _ h _ hs ↦ mem_vanishingSubmodule.mpr fun x ↦
    (Nat.cast_le.mpr (h x)).trans (mem_vanishingSubmodule.mp hs x)

/-- The sections surviving every multiple of `D` are exactly those vanishing on all connected
components that meet the support of `D`. -/
theorem mem_iInf_vanishingSubmodule_iff {s : Cₛ^ω⟮𝓘(ℂ); F, V⟯} {D : X → ℕ} :
    s ∈ ⨅ n : ℕ, vanishingSubmodule F V (n • D) ↔
      ∀ x, D x ≠ 0 → ∀ y ∈ connectedComponent x, s y = 0 := by
  simp only [Submodule.mem_iInf, mem_vanishingSubmodule, Pi.smul_apply, smul_eq_mul,
    ← analyticOrderAt_preferredChartReading_eq_top_iff, ENat.eq_top_iff_forall_ge]
  constructor
  · intro h x hx n
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hx))).trans (h n x)
  · intro h n x
    by_cases hx : D x = 0
    · simp [hx]
    exact h x hx _

variable [FiniteDimensional ℂ Cₛ^ω⟮𝓘(ℂ); F, V⟯]

variable (F V) in
/-- In finite dimension there is a uniform threshold for all sections. Beyond it, imposing
orders `n • D` amounts to vanishing on the components meeting the support of `D`. -/
theorem eventually_mem_vanishingSubmodule_iff (D : X → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Cₛ^ω⟮𝓘(ℂ); F, V⟯, s ∈ vanishingSubmodule F V (n • D) ↔
      ∀ x, D x ≠ 0 → ∀ y ∈ connectedComponent x, s y = 0 := by
  have ha : Antitone fun n : ℕ ↦ vanishingSubmodule F V (n • D) :=
    (vanishingSubmodule_antitone F V).comp_monotone fun _ _ h x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Nat.mul_le_mul_right _ h
  obtain ⟨n, hn⟩ := ha.directed_ge.exists_eq_iInf
  filter_upwards [eventually_ge_atTop n] with m hm s
  have heq : vanishingSubmodule F V (m • D) = ⨅ k : ℕ, vanishingSubmodule F V (k • D) :=
    le_antisymm ((ha hm).trans hn.le) (iInf_le _ m)
  rw [heq, mem_iInf_vanishingSubmodule_iff]

variable (F V) in
/-- If the multiplicities are positive somewhere on every component, then for all sufficiently
large `n` only the zero section vanishes to the prescribed orders `n • D`. -/
theorem eventually_vanishingSubmodule_eq_bot
    {D : X → ℕ} (hD : ∀ x, ∃ y ∈ connectedComponent x, D y ≠ 0) :
    ∀ᶠ n : ℕ in atTop, vanishingSubmodule F V (n • D) = ⊥ := by
  filter_upwards [eventually_mem_vanishingSubmodule_iff F V D] with n hn
  refine eq_bot_iff.mpr fun s hs ↦ (Submodule.mem_bot ℂ).mpr (ContMDiffSection.ext fun x ↦ ?_)
  obtain ⟨y, hy, h⟩ := hD x
  exact (hn s).mp hs y h x ((connectedComponent_eq hy) ▸ mem_connectedComponent)

end ContMDiffSection
