/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Exterior derivatives taming a field of endomorphisms

Let `β` be a one-form on a finite-dimensional real normed space `V`, and `J` a field of
endomorphisms of `V`. The exterior derivative `dβ` *tames* `J` at a point `y` if
`dβ_y(v, J y v) > 0` for every nonzero `v`. This is an open condition when `β` is `C¹` and `J` is
continuous, and near a compact set it holds with one constant
(`IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le_extDeriv`): if `dβ` tames `J` along
a compact set, then `c ‖v‖² ≤ dβ_q(v, J q v)` on a closed thickening of it, for some `c > 0`. This
is how the energy of a `J`-holomorphic curve near the compact set is bounded by an integral of `β`
over the boundary of its domain.

One-forms are written `ContinuousAlternatingMap.ofSubsingletonLIE 0 ∘ L` for a field `L` of
covectors.
-/

public section

open Metric

/-- **Uniform taming near a compact set.** Let `L` be a `C¹` field of covectors and `J` a continuous
field of endomorphisms on an open set `U` of a finite-dimensional real normed space. If the exterior
derivative of the one-form `β` given by `L` satisfies `dβ_y(v, J y v) > 0`, for every nonzero `v`,
at each point `y` of a compact set `K ⊆ U`, then on some closed thickening of `K` inside `U` one
constant `c > 0` gives `c ‖v‖² ≤ dβ_q(v, J q v)`. -/
theorem IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le_extDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {L : V → V →L[ℝ] ℝ}
    {J : V → V →L[ℝ] V} {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hL : ContDiffOn ℝ 1 L U) (hJ : ContinuousOn J U)
    (hpos : ∀ y ∈ K, ∀ v, v ≠ 0 →
      0 < extDeriv (fun q ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L q)) y
        ![v, J y v]) :
    ∃ δ > 0, cthickening δ K ⊆ U ∧ ∃ c > 0, ∀ q ∈ cthickening δ K, ∀ v, c * ‖v‖ ^ 2 ≤
      extDeriv (fun q ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L q)) q
        ![v, J q v] := by
  -- The bilinear forms `b q (v, w) = dβ_q(v, J q w)`, continuous on `U`.
  set D := fderiv ℝ L
  set b : V → V →L[ℝ] V →L[ℝ] ℝ := fun q ↦
    ((ContinuousLinearMap.compL ℝ V V ℝ).flip (J q)).comp (D q - (D q).flip)
  have hb (q v : V) : b q v v =
      extDeriv (fun q ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L q)) q
        ![v, J q v] := by
    rw [TauCeti.extDeriv_ofSubsingletonLIE_apply_pair]
    simp [b, D]
  have hbc : ContinuousOn b U := by
    -- Supply the existing topological instance for the nested operator space explicitly.
    let : ContinuousSub (V →L[ℝ] V →L[ℝ] ℝ) :=
      IsTopologicalAddGroup.to_continuousSub (G := V →L[ℝ] V →L[ℝ] ℝ)
    have hD : ContinuousOn D U := hL.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn hJ).clm_comp
      (hD.sub ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hD))
  obtain ⟨δ, hδ, hsub, c, hc, hle⟩ := hK.exists_pos_cthickening_subset_forall_mul_norm_sq_le hU
    hKU hbc fun y hy v hv ↦ by simpa [hb y] using hpos y hy v hv
  exact ⟨δ, hδ, hsub, c, hc, fun q hq v ↦ by simpa [hb q] using hle q hq v⟩
