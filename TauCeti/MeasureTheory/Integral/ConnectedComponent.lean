/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Averages over connected components

Let `μ` be a measure on a topological space `X`. Replacing a function `f` by its average over the
connected component of each point,

`x ↦ ⨍ y in connectedComponent x, f y ∂μ`,

gives a function which is constant on every connected component, hence locally constant when `X`
is locally connected (`TauCeti.isLocallyConstant_setAverage_connectedComponent`). Subtracting it
normalizes `f` to have integral zero over every component of finite measure
(`TauCeti.setIntegral_connectedComponent_sub_setAverage`).

This normalization is unique among locally constant corrections: a locally constant function whose
integral over a component vanishes is zero there, provided that component has finite measure and
`μ` charges every nonempty open set
(`IsLocallyConstant.apply_eq_zero_of_setIntegral_connectedComponent_eq_zero`). So on a locally
connected space, for such `μ`, two functions which differ by a locally constant function and are
integrable on a component of finite measure agree on that component when their integrals over it
are equal.

On a space with a finite measure charging every nonempty open set, a single condition on the
integral over the whole space normalizes locally constant functions only when the space is
preconnected (`TauCeti.forall_isLocallyConstant_integral_eq_zero_imp_iff_preconnectedSpace`). If
`U` is a clopen set other than `∅` and `X`, the function equal to `μ(Uᶜ) v` on `U` and to
`-μ(U) v` off `U` is locally constant, nonzero for `v ≠ 0`, and has integral zero.

These are the measure-theoretic steps in normalizing the primitive of an exact one-form on a
compact manifold, or a Hamiltonian, to have mean zero on each component.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure X}

/-- The average of a function over the connected component of a point is locally constant in the
point, on a locally connected space. -/
theorem isLocallyConstant_setAverage_connectedComponent [LocallyConnectedSpace X] (f : X → E) :
    IsLocallyConstant fun x ↦ ⨍ y in connectedComponent x, f y ∂μ :=
  IsLocallyConstant.of_constant_on_connected_components fun _ _ hy ↦ by
    rw [connectedComponent_eq hy]

/-- Subtracting from `f` its average over the connected component of each point leaves a function
with integral zero over every connected component of finite measure. -/
theorem setIntegral_connectedComponent_sub_setAverage [OpensMeasurableSpace X] [CompleteSpace E]
    {x : X} (hx : μ (connectedComponent x) ≠ ∞) (f : X → E) :
    ∫ y in connectedComponent x, (f y - ⨍ z in connectedComponent y, f z ∂μ) ∂μ = 0 := by
  rw [setIntegral_congr_fun isClosed_connectedComponent.measurableSet fun y hy ↦ by
    rw [← connectedComponent_eq hy]]
  exact setAverage_sub_setAverage hx f

/-- A locally constant function whose integral over the connected component of `x` vanishes is
zero at `x`, when that component has finite measure and `μ` charges every nonempty open set. -/
theorem _root_.IsLocallyConstant.apply_eq_zero_of_setIntegral_connectedComponent_eq_zero
    [LocallyConnectedSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [CompleteSpace E]
    {g : X → E} (hg : IsLocallyConstant g) {x : X} (hx : μ (connectedComponent x) ≠ ∞)
    (h : ∫ y in connectedComponent x, g y ∂μ = 0) : g x = 0 := by
  rw [setIntegral_congr_fun isClosed_connectedComponent.measurableSet fun y hy ↦
    hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent,
    setIntegral_const] at h
  refine (smul_eq_zero.mp h).resolve_left ?_
  exact ENNReal.toReal_ne_zero.mpr
    ⟨(isOpen_connectedComponent.measure_pos μ ⟨x, mem_connectedComponent⟩).ne', hx⟩

/-- A function with integral zero over every connected component has integral zero, when the
connected components are countably many, for instance on a compact locally connected space. -/
theorem integral_eq_zero_of_forall_setIntegral_connectedComponent_eq_zero
    [Countable (ConnectedComponents X)] [OpensMeasurableSpace X] {f : X → E}
    (hf : Integrable f μ) (h : ∀ x, ∫ y in connectedComponent x, f y ∂μ = 0) :
    ∫ x, f x ∂μ = 0 := by
  have hU : (⋃ i : ConnectedComponents X, ConnectedComponents.mk ⁻¹' {i}) = univ := by
    rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ]
  have hm (i : ConnectedComponents X) : MeasurableSet (ConnectedComponents.mk ⁻¹' {i}) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent.measurableSet
  have hd : Pairwise (Function.onFun Disjoint
      fun i : ConnectedComponents X ↦ ConnectedComponents.mk ⁻¹' {i}) :=
    fun i j hij ↦ (disjoint_singleton.2 hij).preimage _
  rw [← setIntegral_univ, ← hU, integral_iUnion hm hd (hU ▸ hf.integrableOn)]
  refine (tsum_congr fun i ↦ ?_).trans tsum_zero
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [connectedComponents_preimage_singleton, h x]

/-- **A global integral condition normalizes locally constant functions only on a preconnected
space.** For a finite measure charging every nonempty open set, the only locally constant function
with integral zero over `X` is zero exactly when `X` is preconnected. Otherwise `X` has a clopen
subset `U` other than `∅` and `X`, and for `v ≠ 0` the function equal to `μ(Uᶜ) v` on `U` and to
`-μ(U) v` off `U` is a nonzero locally constant function with integral zero. -/
theorem forall_isLocallyConstant_integral_eq_zero_imp_iff_preconnectedSpace
    [OpensMeasurableSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [CompleteSpace E]
    [Nontrivial E] :
    (∀ g : X → E, IsLocallyConstant g → ∫ x, g x ∂μ = 0 → g = 0) ↔ PreconnectedSpace X := by
  refine ⟨fun h ↦ preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_, fun _ g hg hint ↦ ?_⟩
  · classical
    rw [or_iff_not_imp_left, ← Ne, ne_empty_iff_nonempty, ← compl_empty_iff,
      ← not_nonempty_iff_eq_empty]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hpos {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) : μ.real s ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(hs.measure_pos μ hne).ne', measure_ne_top μ s⟩
    set g : X → E := U.piecewise (fun _ ↦ μ.real Uᶜ • v) fun _ ↦ -(μ.real U • v) with hg_def
    have hg : IsLocallyConstant g := (IsLocallyConstant.iff_exists_open g).2 fun z ↦ by
      by_cases hz : z ∈ U
      · exact ⟨U, hU.isOpen, hz, fun w hw ↦ by simp [g, hz, hw]⟩
      · exact ⟨Uᶜ, hU.compl.isOpen, hz, fun w hw ↦ by simp [g, hz, show w ∉ U from hw]⟩
    have hint : ∫ z, g z ∂μ = 0 := by
      rw [hg_def, integral_piecewise hU.isOpen.measurableSet (integrable_const _).integrableOn
        (integrable_const _).integrableOn, setIntegral_const, setIntegral_const,
        smul_neg, smul_smul, smul_smul, mul_comm, add_neg_cancel]
    have hgx := congrFun (h g hg hint) x
    simp only [g, Set.piecewise_eq_of_mem _ _ _ hx, Pi.zero_apply, smul_eq_zero] at hgx
    exact hgx.elim (hpos hU.compl.isOpen ⟨y, hy⟩) hv
  · funext x
    have hconst (y : X) : g y = g x :=
      hg.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ x)
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const] at hint
    refine (smul_eq_zero.mp hint).resolve_left ?_
    exact ENNReal.toReal_ne_zero.mpr
      ⟨(isOpen_univ.measure_pos μ ⟨x, mem_univ x⟩).ne', measure_ne_top μ _⟩

end TauCeti
