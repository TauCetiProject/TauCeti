/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Families of fibre maps that are smooth in trivializations

Let `E₁ → B₁` and `E₂ → B₂` be vector bundles over `𝕜 = ℝ` or `ℂ`, with `E₁` of finite rank, and
let `A p : E₁ (f p) → E₂ (h p)` be continuous linear maps between their fibres, indexed by the
points `p` of a manifold `N`. The family `A` is `C^n` in trivializations when for all
trivializations `t` of `E₁` and `t'` of `E₂` in the atlases and every vector `v` of the model fibre
of `E₁` the chart expression `p ↦ t' (A p (t⁻¹ v))` is `C^n` where it is defined. Because `E₁` has
finite rank, smoothness at each fixed vector `v` gives smoothness of the operator-valued chart
expression. The base maps `f` and `h` may differ, so `A` need not be a section of a bundle of
homomorphisms over one base. This is the form in which a group action on a vector bundle gives
fibre maps `E (g⁻¹ x) → E x`.

* `TauCeti.contMDiff_totalSpaceMk_apply_of_forall_contMDiffOn`: if `A` is `C^n` in trivializations
  and `s p ∈ E₁ (f p)` depends `C^n` on `p`, then so does `A p (s p) ∈ E₂ (h p)`.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EB₁ HB₁ : Type*} [NormedAddCommGroup EB₁] [NormedSpace ℝ EB₁] [TopologicalSpace HB₁]
  {I₁ : ModelWithCorners ℝ EB₁ HB₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace HB₁ B₁]
  {EB₂ HB₂ : Type*} [NormedAddCommGroup EB₂] [NormedSpace ℝ EB₂] [TopologicalSpace HB₂]
  {I₂ : ModelWithCorners ℝ EB₂ HB₂} {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace HB₂ B₂]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace ℝ F₁]
  [IsScalarTower ℝ 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B₁ → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace ℝ F₂]
  [IsScalarTower ℝ 𝕜 F₂]
  {E₂ : B₂ → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {n : ℕ∞ω} {f : N → B₁} {h : N → B₂}

/-- **Fibre maps that are smooth in trivializations preserve smoothness.** Let the continuous linear
maps `A p : E₁ (f p) → E₂ (h p)` between fibres of vector bundles over `𝕜 = ℝ` or `ℂ`, with `E₁` of
finite rank, be `C^n` in trivializations: `p ↦ t' (A p (t⁻¹ v))` is `C^n` where it is defined, for
all trivializations `t` of `E₁` and `t'` of `E₂` and every vector `v`. Finite rank is what lets
smoothness at each fixed vector `v` suffice. If `p ↦ s p ∈ E₁ (f p)` is `C^n` as a map to the total
space, and `h` is `C^n`, then `p ↦ A p (s p) ∈ E₂ (h p)` is `C^n` as a map to the total space. -/
theorem contMDiff_totalSpaceMk_apply_of_forall_contMDiffOn {A : ∀ p, E₁ (f p) →L[𝕜] E₂ (h p)}
    (hA : ∀ (t : Trivialization F₁ (π F₁ E₁)) [MemTrivializationAtlas t]
      (t' : Trivialization F₂ (π F₂ E₂)) [MemTrivializationAtlas t'] (v : F₁),
      ContMDiffOn IN 𝓘(ℝ, F₂) n
        (fun p ↦ t'.continuousLinearMapAt 𝕜 (h p) (A p (t.symmL 𝕜 (f p) v)))
        {p | h p ∈ t'.baseSet ∧ f p ∈ t.baseSet})
    (hh : ContMDiff IN I₂ n h) {s : ∀ p, E₁ (f p)}
    (hs : ContMDiff IN (I₁.prod 𝓘(ℝ, F₁)) n fun p ↦ TotalSpace.mk' F₁ (f p) (s p)) :
    ContMDiff IN (I₂.prod 𝓘(ℝ, F₂)) n fun p ↦ TotalSpace.mk' F₂ (h p) (A p (s p)) := by
  intro p₀
  refine contMDiffAt_totalSpace_iff.2 ⟨hh p₀, ?_⟩
  set t := trivializationAt F₁ E₁ (f p₀)
  set t' := trivializationAt F₂ E₂ (h p₀)
  -- The coordinates of `s` in the trivialization `t`.
  set w : N → F₁ := fun p ↦ (t (TotalSpace.mk' F₁ (f p) (s p))).2
  have hsp := contMDiffAt_totalSpace_iff.1 (hs p₀)
  have hw : ContMDiffAt IN 𝓘(ℝ, F₁) n w p₀ := hsp.2
  have hU : {p | h p ∈ t'.baseSet ∧ f p ∈ t.baseSet} ∈ nhds p₀ :=
    ((hh p₀).continuousAt.eventually_mem
      (t'.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F₂ E₂ _))).and
      (hsp.1.continuousAt.eventually_mem
        (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F₁ E₁ _)))
  -- The chart expressions of the fibre maps, as real-linear maps, depend smoothly on `p` because
  -- their values at each fixed vector do.
  have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ 𝕜 F₁
  let X : N → F₁ →L[ℝ] F₂ := fun p ↦
    (t'.continuousLinearMapAt 𝕜 (h p) ∘L A p ∘L t.symmL 𝕜 (f p)).restrictScalars ℝ
  have hXv (p : N) (v : F₁) :
      X p v = t'.continuousLinearMapAt 𝕜 (h p) (A p (t.symmL 𝕜 (f p) v)) := by
    simp only [X, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  have hX : ContMDiffAt IN 𝓘(ℝ, F₁ →L[ℝ] F₂) n X p₀ :=
    contMDiffAt_clm_apply.2 fun v ↦ by simpa only [hXv] using (hA t t' v).contMDiffAt hU
  refine (hX.clm_apply hw).congr_of_eventuallyEq ?_
  filter_upwards [hU] with p hp
  -- In the chart `t'`, the image is the chart expression of `A p` applied to `w p`.
  have hsw : s p = t.symmL 𝕜 (f p) (w p) := by
    rw [t.symmL_apply hp.2]
    exact (t.symm_apply_apply_mk hp.2 _).symm
  rw [← t'.continuousLinearMapAt_apply_of_mem 𝕜 hp.1, hXv, ← hsw]

end TauCeti
