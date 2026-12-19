/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
public import TauCeti.Analysis.Holder.OpenSet.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Extension of Hölder functions near a compact subset

A smooth cutoff supported inside an open set extends its bounded Hölder functions to the whole
space. A single continuous linear operator agrees with every input near a prescribed compact
subset `K`, and all its outputs are supported in one fixed compact subset `S` of the open set,
independent of the input. For data defined near a sphere, restriction gives an operator into the
Hölder space on its open ball whose continuous extension to the closure agrees with the input
on the sphere.
-/

public noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {K : Set E}

/-- Extend bounded Hölder functions on `Ω` while preserving them near a compact subset `K`.
The compact support bound and the neighborhood of agreement are uniform in the input. -/
theorem exists_extensionL_eventuallyEq_extend_of_isCompact (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hα : α ≤ 1) :
    ∃ (L : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpace k α E F) (S : Set E),
      IsCompact S ∧ S ⊆ Ω ∧ (∀ f, tsupport (L f) ⊆ S) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ f, L f y = f.extend y := by
  obtain ⟨χ, hχ, -, hχ₁, hc, hS⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hKΩ
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_thickening_subset_open Ω.isOpen hS
  have hd : ContDiff ℝ (k + 1) χ := hχ.of_le (by simp)
  obtain ⟨N, hN, hb⟩ := hc.exists_bound_iteratedFDeriv_of_contDiff (n := k + 1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hd)
  let d := NNReal.mk δ hδ.le
  let C := NNReal.mk N hN
  have hd₀ : 0 < d := by
    simpa only [← NNReal.coe_pos, d, NNReal.coe_mk] using hδ
  have hdΩ : thickening (d : ℝ) (tsupport χ) ⊆ Ω := by
    simpa only [d, NNReal.coe_mk] using hδΩ
  have hC : ∀ i ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ C := by
    simpa only [C, NNReal.coe_mk] using hb
  refine ⟨cutoffSMulL (F := F) hd hd₀ hdΩ hα hC, tsupport χ, hc.isCompact, hS,
    fun f ↦ tsupport_cutoffSMulL_subset hd hd₀ hdΩ hα hC f, fun x hx ↦ ?_⟩
  filter_upwards [hχ₁ x hx] with y hy f
  rw [cutoffSMulL_apply, hy, one_smul]

/-- Extend a Hölder function on a neighborhood of the sphere to the open ball with the
prescribed pointwise boundary values. The same operator works for every input function. -/
theorem exists_ballExtensionL_of_sphere_subset {c : E} {r : ℝ} (hr : 0 < r)
    (hΩ : sphere c r ⊆ Ω) (hα : α ≤ 1) :
    ∃ L : CkHolderSpaceOn k α Ω F →L[ℝ]
        CkHolderSpaceOn k α (Opens.mk (ball c r) isOpen_ball) F,
      ∀ φ x, x ∈ sphere c r → (L φ).closureExtend x = φ.extend x := by
  obtain ⟨A, _, -, -, -, hA⟩ :=
    exists_extensionL_eventuallyEq_extend_of_isCompact (F := F) (k := k)
      (isCompact_sphere c r) hΩ hα
  let D : Opens E := ⟨ball c r, isOpen_ball⟩
  refine ⟨(CkHolderSpace.restrictOnL D).comp A, fun φ x hx ↦ ?_⟩
  refine ((CkHolderSpace.restrictOnL D (A φ)).closureExtend_eq_of_continuousWithinAt
    (g := A φ) (CkHolderSpace.restrictOnL_apply D (A φ)) ?_
    (A φ).contDiff.continuous.continuousWithinAt).trans ?_
  · simp only [D, Opens.coe_mk, closure_ball c hr.ne']
    exact sphere_subset_closedBall hx
  · exact (hA x hx).self_of_nhds φ

end TauCeti.CkHolderSpaceOn
