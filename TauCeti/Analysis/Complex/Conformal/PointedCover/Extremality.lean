/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz

/-!
# Equality in the extremality of pointed covers

Let `F` be a pointed holomorphic universal cover of a plane domain `Ω` at `a`. A holomorphic
map `f` from the unit disc into `Ω` with `f 0 = a` has derivative norm at most that of `F`.
Equality holds precisely when its based lift through `F` is a rotation, or equivalently when
`f` itself represents a pointed cover. All comparisons of scalar representatives are on the
open unit disc; their values outside it are irrelevant.

The equality case of Schwarz's lemma is supplied by
`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`. The nonzero derivative of `F` allows
cancellation in the derivative chain rule, reducing cover extremality to that equality case.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, §5.1, p. 668 (normalization of the universal cover).
-/

public section

open Complex Metric Set Filter
open scoped Topology

namespace TauCeti.PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- Composing a pointed cover with an origin-fixing holomorphic disc map preserves its
derivative norm exactly when that disc map is a rotation. Its rotation factor is its
derivative at zero. -/
theorem norm_deriv_comp_zero_eq_iff {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l (ball 0 1)) (hlm : MapsTo l (ball 0 1) (ball 0 1))
    (hl₀ : l 0 = 0) :
    ‖deriv (F.toFun ∘ l) 0‖ = ‖deriv F.toFun 0‖ ↔
      ‖deriv l 0‖ = 1 ∧ EqOn l (fun z ↦ deriv l 0 * z) (ball 0 1) := by
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hd : deriv (F.toFun ∘ l) 0 = deriv F.toFun 0 * deriv l 0 := by
    rw [deriv_comp 0 (by rw [hl₀]; exact F.differentiableOn.differentiableAt hmem)
      (hl.differentiableAt hmem), hl₀]
  have hpos : 0 < ‖deriv F.toFun 0‖ := norm_pos_iff.mpr (F.deriv_ne_zero (mem_ball_self one_pos))
  rw [hd, norm_mul]
  constructor
  · intro he
    have hnorm : ‖deriv l 0‖ = 1 := (mul_eq_left₀ hpos.ne').mp he
    have hmaps : MapsTo l (ball 0 1) (closedBall (l 0) 1) := by
      rw [hl₀]
      exact hlm.mono_right ball_subset_closedBall
    have haff := affine_of_mapsTo_ball_of_norm_dslope_eq_div hl hmaps
      (mem_ball_self one_pos) (by simpa only [dslope_same, div_self one_ne_zero] using hnorm)
    exact ⟨hnorm, fun z hz ↦ by simpa [hl₀, mul_comm] using haff hz⟩
  · rintro ⟨hnorm, -⟩
    rw [hnorm, mul_one]

/-- A holomorphic map of the unit disc into `Ω`, based at `a`, attains the derivative norm
of a pointed cover `F` exactly when it is `F` precomposed with a rotation. -/
theorem norm_deriv_zero_eq_iff_exists_eqOn_comp_const_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfΩ : MapsTo f (ball 0 1) Ω) (hf₀ : f 0 = a) :
    ‖deriv f 0‖ = ‖deriv F.toFun 0‖ ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ EqOn f (fun z ↦ F.toFun (ζ * z)) (ball 0 1) := by
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  constructor
  · intro he
    obtain ⟨l, hl, hlm, hl₀, hFl⟩ := F.exists_differentiableOn_lift_ball hf hfΩ hf₀
    have hd : deriv (F.toFun ∘ l) 0 = deriv f 0 :=
      (eventuallyEq_of_mem hmem hFl).deriv_eq
    obtain ⟨hnorm, hrot⟩ :=
      (F.norm_deriv_comp_zero_eq_iff hl hlm hl₀).mp ((congrArg norm hd).trans he)
    exact ⟨deriv l 0, hnorm, fun z hz ↦ (hFl hz).symm.trans (congrArg F.toFun (hrot hz))⟩
  · rintro ⟨ζ, hζ, he⟩
    have hd := (eventuallyEq_of_mem hmem he).deriv_eq
    have hcomp := F.norm_deriv_comp_zero_eq_iff
      (l := fun z ↦ ζ * z) (by fun_prop)
      (fun z hz ↦ balanced_ball_zero.smul_mem hζ.le hz) (by simp)
    rw [hd]
    exact hcomp.mpr ⟨by simpa using hζ, by simpa using eqOn_refl (fun z ↦ ζ * z) (ball 0 1)⟩

/-- Equality in cover extremality characterizes holomorphic universal covers: a based
holomorphic map attains the maximal derivative norm if and only if it agrees on the disc
with a pointed cover. This formulation permits any values outside the disc. -/
theorem norm_deriv_zero_eq_iff_exists_pointedCover {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfΩ : MapsTo f (ball 0 1) Ω) (hf₀ : f 0 = a) :
    ‖deriv f 0‖ = ‖deriv F.toFun 0‖ ↔
      ∃ G : PointedCover Ω a, EqOn f G.toFun (ball 0 1) := by
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  constructor
  · intro he
    obtain ⟨ζ, hζ, hrot⟩ :=
      (F.norm_deriv_zero_eq_iff_exists_eqOn_comp_const_mul hf hfΩ hf₀).mp he
    have hcircle : ζ ∈ Submonoid.unitSphere ℂ := by
      rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm]
      exact hζ
    let u : Circle := ⟨ζ, hcircle⟩
    have hu : (u : ℂ) = ζ := rfl
    refine ⟨F.rotate u, ?_⟩
    rw [F.rotate_toFun, hu]
    exact hrot
  · rintro ⟨G, hG⟩
    rw [(eventuallyEq_of_mem hmem hG).deriv_eq]
    exact F.norm_deriv_toFun_zero_eq G

end TauCeti.PointedCover
