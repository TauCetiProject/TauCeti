/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
public import Mathlib.Algebra.Order.Star.Real

/-!
# Scalar transport as a symmetric hyperbolic system

The transport equation `∂ₜu + a ∂ₓu = 0` is the quasilinear symmetric hyperbolic system with one
state and one space dimension, time coefficient `1`, spatial coefficient `a` and no source. The
travelling field `u(t, x) = x - a t` is a classical solution. Every positive-speed round cone
centered at the transport speed dominates, while for `a = 3` the cone of speed one centered at
zero does not.
-/

public section

open Set Matrix ContinuousLinearMap
open scoped Matrix.Norms.Elementwise

namespace TauCeti

namespace QuasilinearSystem

/-- The scalar transport equation `∂ₜu + a ∂ₓu = 0` as a quasilinear symmetric hyperbolic
system on all states. -/
@[expose, simps]
noncomputable def scalarTransport (a : ℝ) : QuasilinearSystem 1 1 where
  domain := univ
  isOpen_domain := isOpen_univ
  timeCoefficient _ := 1
  spaceCoefficient _ _ := a • 1
  source _ := 0
  contDiffOn_timeCoefficient := contDiffOn_const
  contDiffOn_spaceCoefficient _ := contDiffOn_const
  contDiffOn_source := contDiffOn_const
  posDef_timeCoefficient _ _ := PosDef.one
  isHermitian_spaceCoefficient _ _ _ := isHermitian_one.smul (IsSelfAdjoint.all a)
  timeCoefficient_of_notMem _ hu := absurd (mem_univ _) hu
  spaceCoefficient_of_notMem _ _ hu := absurd (mem_univ _) hu
  source_of_notMem _ hu := absurd (mem_univ _) hu

/-- The symbol of scalar transport is the covector evaluated at `(1, a)`. -/
theorem scalarTransport_symbol (a : ℝ) (U : EuclideanSpace ℝ (Fin 1))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) :
    (scalarTransport a).symbol U ζ = ζ (1, EuclideanSpace.single 0 a) • 1 := by
  have h : ((1 : ℝ), EuclideanSpace.single (0 : Fin 1) a) =
      (1, 0) + a • (0, EuclideanSpace.single 0 1) := by
    ext <;> simp
  rw [h, map_add, map_smul, symbol_apply]
  simp [smul_smul, add_smul, mul_comm]

/-- The travelling field `u(t, x) = x - a t` solves scalar transport classically everywhere. -/
theorem scalarTransport_isClassicalSolution (a : ℝ) :
    (scalarTransport a).IsClassicalSolution univ
      (fun z ↦ z.2 - z.1 • EuclideanSpace.single 0 a) := by
  let L : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    snd ℝ ℝ _ - (fst ℝ ℝ _).smulRight (EuclideanSpace.single 0 a)
  have hL : (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 - z.1 • EuclideanSpace.single 0 a) = L := by
    funext z
    simp [L]
  refine ⟨uniqueDiffOn_univ, ?_, mapsTo_univ _ _, fun z _ ↦ ?_⟩
  · rw [hL]
    exact L.contDiff.contDiffOn
  · rw [fderivWithin_univ, hL, L.fderiv]
    ext i
    fin_cases i
    simp [L, ofLp_principalPart]

/-- Every positive-speed round cone centered at the transport speed dominates scalar transport. -/
theorem scalarTransport_dominates (a : ℝ) (U : EuclideanSpace ℝ (Fin 1)) {c : ℝ} (hc : 0 < c) :
    (scalarTransport a).Dominates U c (EuclideanSpace.single 0 a) := by
  refine (dominates_iff _ _ _ _).mpr ⟨hc, fun ζ hζ ↦ ?_⟩
  rw [scalarTransport_symbol]
  exact PosSemidef.one.smul
    (le_trans (mul_nonneg hc.le (norm_nonneg _)) hζ)

/-- For transport speed `3` the round cone of speed one centered at zero does not dominate: the
covector `(1, -1)` lies in its dual cone but has a negative symbol. -/
theorem not_scalarTransport_three_dominates (U : EuclideanSpace ℝ (Fin 1)) :
    ¬(scalarTransport 3).Dominates U 1 0 := by
  rw [dominates_iff]
  rintro ⟨-, h⟩
  let ζ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    fst ℝ ℝ _ - (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (snd ℝ ℝ _)
  have hnorm : ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 1)))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [ζ] using PiLp.norm_apply_le x 0
  have hpsd := h ζ (by simpa [ζ] using hnorm)
  rw [scalarTransport_symbol] at hpsd
  have := hpsd.diag_nonneg (i := 0)
  norm_num [ζ] at this

end QuasilinearSystem

end TauCeti
