/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Approximation by maps without zeros

A continuous map from a closed subset of a finite-dimensional real normed space `X` to a real normed
space `F` of larger dimension is uniformly close to the restriction of a continuous map `X → F`
without zeros (`ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`). Indeed the map extends to
`X` by the Tietze extension theorem, the extension is uniformly close to a differentiable map, and
the range of a differentiable map `X → F` has dense complement, so that a small translation moves it
off zero.

## Main results

* `ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`: approximation by maps without zeros.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 2 and 3.
-/

public section

open Module

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Approximation by nowhere-zero maps.** Let `X` and `F` be real normed spaces, with `X`
finite-dimensional and `dim X < dim F`. A continuous map from a closed subset `C` of `X` to `F` is
uniformly close, to any precision, to the restriction to `C` of a continuous map `X → F` without
zeros. -/
theorem ContinuousOn.exists_continuous_forall_ne_zero_dist_lt
    (hdim : finrank ℝ X < finrank ℝ F) {C : Set X} (hC : IsClosed C) {g : X → F}
    (hg : ContinuousOn g C) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X → F, Continuous h ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ C, dist (h x) (g x) < ε := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (pos_of_gt hdim)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hC ⟨C.domRestrict g, hg.domRestrict⟩
  obtain ⟨k, hk, hkG, -⟩ := G.continuous.exists_contDiff_approx 1
    (ε := fun _ ↦ ε / 2) continuous_const fun _ ↦ half_pos hε
  obtain ⟨c, hc, hcε⟩ := (hk.differentiable one_ne_zero
    |>.dense_compl_range_of_finrank_lt_finrank hdim).exists_dist_lt 0 (half_pos hε)
  refine ⟨fun x ↦ k x - c, hk.continuous.sub continuous_const,
    fun x hx ↦ hc ⟨x, sub_eq_zero.1 hx⟩, fun x hx ↦ ?_⟩
  have hGx : G x = g x := DFunLike.congr_fun hG ⟨x, hx⟩
  calc dist (k x - c) (g x) ≤ dist (k x - c) (k x) + dist (k x) (g x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hcε) (hGx ▸ hkG x)
    _ = ε := add_halves ε
