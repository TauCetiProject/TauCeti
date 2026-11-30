/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Semicontinuity.Lindelof

/-!
# Countable norming subsets of the continuous dual

On a separable subset of a seminormed space, any prescribed family of continuous linear
functionals recovering the norm has a countable subfamily with the same property.
The family need not be norm separable, and the space need not be complete.

The extraction uses Mathlib's `exists_countable_lowerSemicontinuous_isLUB`.
This is useful for reducing scalar measurability tests to countably many functions.
Applied to the differences of points of a separable set in a real or complex normed space, it
gives a sequence of functionals of norm at most one separating the points of that set
(`TopologicalSpace.IsSeparable.exists_seq_dual_injOn`).

A norming subspace of the dual also admits, for each `t < 1`, a choice of norm-one-bounded
functionals almost attaining the norm at every point (`TauCeti.exists_norming_selection`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §1.1, especially Corollary 1.1.10.
-/

public section

open Set TopologicalSpace

section Extraction

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A family of dual tests recovering the norm on a separable set contains a countable
subfamily recovering the norm on that same set. In particular, a prescribed 1-norming
subset of the dual unit ball admits countable norming tests. -/
theorem TopologicalSpace.IsSeparable.exists_countable_dual_norming_subset
    {s : Set E} (hs : IsSeparable s) {D : Set (StrongDual 𝕜 E)}
    (hD : ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D) ‖x‖) :
    ∃ D' ⊆ D, D'.Countable ∧
      ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D') ‖x‖ := by
  classical
  have := hs.secondCountableTopology
  let F : StrongDual 𝕜 E → s → ℝ := fun φ x ↦ ‖φ x‖
  have hF : IsLUB (F '' D) (fun x : s ↦ ‖(x : E)‖) := by
    rw [isLUB_pi]
    intro x
    simpa only [← image_comp, Function.comp_def, F] using hD x x.property
  obtain ⟨G, hGD, hGc, hG⟩ := exists_countable_lowerSemicontinuous_isLUB
    (𝓕 := F '' D) (by
      rintro _ ⟨φ, -, rfl⟩
      exact (φ.continuous.comp continuous_subtypeVal).norm.lowerSemicontinuous) hF
  choose φ hφD hφ using fun g : G ↦ hGD g.property
  have : Countable G := hGc.to_subtype
  have himage : F '' range φ = G := by
    ext g
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hφ u ▸ u.property
    · intro hg
      exact ⟨φ ⟨g, hg⟩, mem_range_self _, hφ ⟨g, hg⟩⟩
  refine ⟨range φ, range_subset_iff.mpr hφD, countable_range _, ?_⟩
  intro x hx
  have := (isLUB_pi.mp hG) (⟨x, hx⟩ : s)
  rw [← himage] at this
  simpa only [← image_comp, Function.comp_def, F] using this

end Extraction

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The dual unit ball contains countably many tests recovering the norm on any separable
set in a real or complex seminormed space. No completeness assumption is needed. -/
theorem TopologicalSpace.IsSeparable.exists_countable_dual_norming
    {s : Set E} (hs : IsSeparable s) :
    ∃ D : Set (StrongDual 𝕜 E), D.Countable ∧ (∀ φ ∈ D, ‖φ‖ ≤ 1) ∧
      ∀ x ∈ s, IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' D) ‖x‖ := by
  have hnorm (x : E) :
      IsLUB ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' {φ | ‖φ‖ ≤ 1}) ‖x‖ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      simpa using φ.le_of_opNorm_le hφ x
    · intro r hr
      obtain ⟨φ, hφ, hx⟩ := exists_dual_vector'' 𝕜 x
      have := hr (mem_image_of_mem (fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) hφ)
      simpa [hx] using this
  obtain ⟨D, hD, hDc, hDn⟩ := hs.exists_countable_dual_norming_subset (fun x _ ↦ hnorm x)
  exact ⟨D, hDc, hD, hDn⟩

variable (𝕜) in
/-- Countably many continuous linear functionals of norm at most one separate the points of a
norm-separable set in a real or complex normed space. -/
theorem TopologicalSpace.IsSeparable.exists_seq_dual_injOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {s : Set F} (hs : IsSeparable s) :
    ∃ f : ℕ → StrongDual 𝕜 F, (∀ n, ‖f n‖ ≤ 1) ∧ InjOn (fun x n ↦ f n x) s := by
  -- Functionals norming the separable set of differences `x - y` separate the points of `s`.
  obtain ⟨D, hDc, hD, hDn⟩ :=
    ((hs.prod hs).image (continuous_fst.sub continuous_snd)).exists_countable_dual_norming (𝕜 := 𝕜)
  obtain ⟨f, hf⟩ := (hDc.insert 0).exists_eq_range (insert_nonempty 0 D)
  have hf1 : ∀ φ ∈ range f, ‖φ‖ ≤ 1 := hf ▸ forall_mem_insert.2 ⟨by simp, hD⟩
  refine ⟨f, forall_mem_range.1 hf1, fun x hx y hy hxy ↦ ?_⟩
  have hxy0 : ‖x - y‖ ≤ 0 := (hDn _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).2 <| by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨n, rfl⟩ : φ ∈ range f := hf ▸ mem_insert_of_mem 0 hφ
    simp [congrFun hxy n]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hxy0)

end RCLike

section Selection

namespace TauCeti

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- A norming subspace `Y` admits, for each `t < 1`, a choice of functionals `ψ c ∈ Y` of norm
at most one with `t ‖c‖ ≤ ‖ψ c c‖`, and `ψ 0 = 0`. -/
theorem exists_norming_selection
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {t : ℝ} (ht : t < 1) :
    ∃ ψ : X → StrongDual 𝕜 X, ψ 0 = 0 ∧ ∀ c, ψ c ∈ Y ∧ ‖ψ c‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖ψ c c‖ := by
  classical
  have H (c : X) (hc : c ≠ 0) : ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ t * ‖c‖ ≤ ‖y c‖ := by
    obtain ⟨y, hy, hy1, hlt⟩ := hY c (t * ‖c‖) (by nlinarith [norm_pos_iff.2 hc])
    exact ⟨y, hy, hy1, hlt.le⟩
  choose ψ hψY hψ1 hψ using H
  refine ⟨fun c ↦ if hc : c = 0 then 0 else ψ c hc, by simp, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · simpa [hc] using ⟨hψY c hc, hψ1 c hc, hψ c hc⟩

end TauCeti

end Selection
