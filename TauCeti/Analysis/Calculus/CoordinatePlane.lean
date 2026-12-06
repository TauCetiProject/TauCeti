/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.LinearAlgebra.ExtendByZero

/-!
# Calculus on affine coordinate planes

For an injective index map `e : κ → ι` and a point `p` of `ℝ^ι`, the map
`y ↦ p + Function.ExtendByZero.linearMap ℝ ℝ e y` parametrises the affine coordinate plane through
`p` spanned by the coordinate directions `e i`. This file records its elementary calculus.

* It is a closed embedding (`TauCeti.isClosedEmbedding_add_extendByZero`), so compactly supported
  functions on `ℝ^ι` restrict to compactly supported functions on the plane.
* The derivative of a restriction to the plane in the coordinate direction `i` is the partial
  derivative `∂_{e i}` of the function (`TauCeti.fderiv_comp_add_extendByZero_apply_single`).
* **Stokes' theorem on a coordinate plane**: a partial derivative `∂_{e i}` of a compactly supported
  `C¹` function, in a direction of the plane, is integrable over the plane
  (`TauCeti.integrable_fderiv_add_extendByZero_apply_single`) and integrates to zero
  (`TauCeti.integral_fderiv_add_extendByZero_apply_single_eq_zero`).
* A point of the plane outside the ball of radius `ρ > 0` around `p` has a plane coordinate of
  modulus at least `ρ` (`TauCeti.exists_le_abs_of_add_extendByZero_notMem_ball`).
-/

public section

namespace TauCeti

open Filter Function MeasureTheory Metric Topology

variable {ι κ : Type*} {e : κ → ι}

/-- The parametrisation `y ↦ p + y` of an affine coordinate plane of `ℝ^ι`, with `ℝ^κ` included
by extension by zero along an injective index map, is a closed embedding. -/
theorem isClosedEmbedding_add_extendByZero [Finite ι] (he : Injective e) (p : ι → ℝ) :
    IsClosedEmbedding fun y : κ → ℝ ↦ p + ExtendByZero.linearMap ℝ ℝ e y :=
  have := Finite.of_injective e he
  (Homeomorph.addLeft p).isClosedEmbedding.comp <| LinearMap.isClosedEmbedding_of_injective <|
    LinearMap.ker_eq_bot.2 fun y z h ↦ funext fun i ↦ by
      rw [← ExtendByZero.linearMap_apply_of_injective ℝ he y i, h,
        ExtendByZero.linearMap_apply_of_injective ℝ he z i]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function restricted to the affine coordinate plane `p + ℝ^κ`, in the
direction of the coordinate `i`, is its partial derivative `∂_{e i}`. -/
theorem fderiv_comp_add_extendByZero_apply_single [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {g : (ι → ℝ) → V} (he : Injective e) (p : ι → ℝ) (i : κ) {y : κ → ℝ}
    (hg : DifferentiableAt ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y)) :
    fderiv ℝ (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y)) y (Pi.single i 1) =
      fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set E := LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ e)
  have hg' : DifferentiableAt ℝ g (p + E y) := hg
  have h : HasFDerivAt (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y))
      ((fderiv ℝ g (p + E y)).comp E) y :=
    hg'.hasFDerivAt.comp y (E.hasFDerivAt.const_add p)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp only [E, LinearMap.coe_toContinuousLinearMap', ExtendByZero.linearMap_single ℝ he]

variable [Fintype ι] [Fintype κ] {g : (ι → ℝ) → V}

/-- The restriction of a compactly supported `C¹` function to an affine coordinate plane is a
compactly supported `C¹` function on the plane. -/
private theorem contDiff_and_hasCompactSupport_comp_add_extendByZero (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) :
    ContDiff ℝ 1 (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y)) ∧
      HasCompactSupport fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y) :=
  ⟨hg.comp (contDiff_const.add
    (LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ e)).contDiff),
    hgc.comp_isClosedEmbedding (isClosedEmbedding_add_extendByZero he p)⟩

/-- A partial derivative `∂_{e i}` of a compactly supported `C¹` function, in a direction of the
affine coordinate plane `p + ℝ^κ`, is integrable over the plane. -/
theorem integrable_fderiv_add_extendByZero_apply_single [DecidableEq ι] (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) (i : κ) :
    Integrable fun y : κ → ℝ ↦
      fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) := by
  classical
  obtain ⟨hh, hhc⟩ := contDiff_and_hasCompactSupport_comp_add_extendByZero hg hgc he p
  refine (integrable_fderiv_apply_of_hasCompactSupport hh hhc (Pi.single i 1)).congr
    (Eventually.of_forall fun y ↦ ?_)
  exact fderiv_comp_add_extendByZero_apply_single he p i (hg.differentiable one_ne_zero _)

/-- **Stokes' theorem on a coordinate plane**: a partial derivative `∂_{e i}` of a compactly
supported `C¹` function, in a direction of the affine coordinate plane `p + ℝ^κ`, integrates to
zero over the plane. -/
theorem integral_fderiv_add_extendByZero_apply_single_eq_zero [DecidableEq ι] (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) (i : κ) :
    ∫ y : κ → ℝ, fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) = 0 := by
  classical
  obtain ⟨hh, hhc⟩ := contDiff_and_hasCompactSupport_comp_add_extendByZero hg hgc he p
  rw [← integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hh hhc (Pi.single i 1)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    (fderiv_comp_add_extendByZero_apply_single he p i (hg.differentiable one_ne_zero _)).symm)

omit [Fintype κ] in
/-- A point of the affine coordinate plane `p + ℝ^κ` outside the ball of radius `ρ > 0` around `p`
has a coordinate `i` with `ρ ≤ |yᵢ|`. -/
theorem exists_le_abs_of_add_extendByZero_notMem_ball (he : Injective e) {p : ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {y : κ → ℝ} (hy : p + ExtendByZero.linearMap ℝ ℝ e y ∉ ball p ρ) :
    ∃ i, ρ ≤ |y i| := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hρ] at hy
  simp only [not_forall, not_lt] at hy
  obtain ⟨j, hj⟩ := hy
  by_cases hs : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hs
    exact ⟨i, by rwa [ExtendByZero.linearMap_apply_of_injective ℝ he, Real.norm_eq_abs] at hj⟩
  · rw [ExtendByZero.linearMap_apply_of_notMem_range ℝ y hs, norm_zero] at hj
    exact absurd hj (not_le.2 hρ)

end TauCeti
