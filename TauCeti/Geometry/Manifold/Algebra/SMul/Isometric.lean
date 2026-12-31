/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Isometric actions on normed spaces are smooth

By the Mazur–Ulam theorem every isometry of a real normed space onto itself is affine, so a group
acting by isometries on a real normed space acts by smooth maps
(`TauCeti.instContMDiffConstSMulOfIsIsometricSMul`).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

/-- A group action by isometries on a real normed space is smooth. -/
@[to_additive /-- An additive group action by isometries on a real normed space is smooth. -/]
instance instContMDiffConstSMulOfIsIsometricSMul {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MulAction Γ V] [IsIsometricSMul Γ V] (k : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℝ, V) k Γ V where
  contMDiff_const_smul γ := by
    have h : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) k
        (IsometryEquiv.constSMul γ : V ≃ᵢ V).toRealAffineIsometryEquiv :=
      (IsometryEquiv.constSMul γ : V ≃ᵢ V).toRealAffineIsometryEquiv.toAffineIsometry
        |>.toContinuousAffineMap.contDiff.contMDiff
    exact h.congr fun x ↦ by simp

end TauCeti
