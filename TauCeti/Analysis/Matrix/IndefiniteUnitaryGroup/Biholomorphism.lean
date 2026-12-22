/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CartanUniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The biholomorphisms of the unit ball are the maps of `PU(1, n)`

Let `B` be the open unit ball of `EuclideanSpace ℂ q`. Every `g` in the indefinite unitary group
`U(1, q)` acts on `B` by the fractional linear map `ballMap g w = (c + D w) / (a + bᵀ w)`, whose
denominator does not vanish on the closed ball; so `ballMap g` is holomorphic there
(`Matrix.GeneralLinearGroup.differentiableOn_ballMap_closedBall`) and is a biholomorphism of
`B` with inverse `ballMap g⁻¹` (`Matrix.GeneralLinearGroup.invOn_ballMap_ball`). This file proves
the converse: **every biholomorphism of `B` is the map of an element of `U(1, q)`, unique up to a
unit scalar**, so that `PU(1, q)`, the quotient of `U(1, q)` by its centre, is the group of
biholomorphisms of `B`.

The proof follows H. Cartan. Given a biholomorphism `f` of `B`, transitivity of `U(1, q)` on `B`
(`TauCeti.Matrix.indefiniteUnitaryGroup.exists_ballMap_zero_eq`) gives `h` with
`ballMap h 0 = f 0`. Then `ballMap h⁻¹ ∘ f` is a biholomorphism of `B` fixing `0`, so by Cartan's
linearity theorem (`AnalyticOnNhd.exists_linearIsometryEquiv_eqOn_ball`) it is the restriction of a
unitary linear map `L`. A unitary linear map is the action of the block-diagonal element
`diag(1, A)` of `U(1, q)`, where `A` is its unitary matrix
(`Matrix.UnitaryGroup.toLinearIsometryEquiv`,
`TauCeti.Matrix.indefiniteUnitaryGroup.exists_ballMap_eq_linearIsometryEquiv`), so `f` is the map
of `h * diag(1, A)` on `B`. Uniqueness up to a unit scalar is the computation of the kernel of the
action (`TauCeti.Matrix.indefiniteUnitaryGroup.ker_ballHomeomorph`).

## Main results

* `Matrix.GeneralLinearGroup.differentiableAt_ballMap`: the fractional linear map is complex
  differentiable wherever its denominator does not vanish, and
  `Matrix.GeneralLinearGroup.contDiffAt_ballMap`: it is smooth there.
* `Matrix.GeneralLinearGroup.differentiableOn_ballMap_closedBall`: for `g ∈ U(1, q)`, it is
  differentiable on the closed unit ball.
* `Matrix.GeneralLinearGroup.differentiableOn_ballMap_ball`: the same on the open unit ball.
* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`: every biholomorphism of
  the open unit ball of `EuclideanSpace ℂ q` agrees on it with the map of an element of `U(1, q)`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.biholomorphic_ball_iff`: **`PU(1, q)` is the
  biholomorphism group of the ball.** A map is a biholomorphism of the open unit ball exactly when
  it agrees there with the map of an element of `U(1, q)`, whose class in `PU(1, q)` is unique.

## References

* H. Cartan, *Sur les groupes de transformations analytiques*, Actualités scientifiques et
  industrielles 198, Hermann, Paris, 1935.
* W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*, Grundlehren 241, Springer, 1980,
  Theorem 2.2.5.
* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Metric Set Matrix

namespace Matrix.GeneralLinearGroup

open TauCeti.Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {w : EuclideanSpace 𝕜 q}

/-- The lifted map `w ↦ g (1, w)` is smooth: it is affine. -/
private theorem contDiff_mulVec_sumElim_one (g : GL (Fin 1 ⊕ q) 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n fun w : EuclideanSpace 𝕜 q =>
      (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ Sum.elim 1 w.ofLp := by
  have hlift : ContDiff 𝕜 n fun w : EuclideanSpace 𝕜 q =>
      (Sum.elim 1 w.ofLp : Fin 1 ⊕ q → 𝕜) :=
    contDiff_pi.2 fun j => by
      rcases j with j | j
      · exact contDiff_const
      · exact contDiff_piLp_apply (p := 2) (E := fun _ : q => 𝕜)
  exact (LinearMap.toContinuousLinearMap
    (mulVecLin (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜))).contDiff.comp hlift

/-- The denominator `w ↦ a + bᵀ w` is smooth. -/
theorem contDiff_ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (ballMapDenom g) := by
  have h := (contDiff_apply (𝕜 := 𝕜) (n := n) (F' := fun _ : Fin 1 ⊕ q => 𝕜)
    (Sum.inl 0)).comp (contDiff_mulVec_sumElim_one g)
  rwa [show ballMapDenom g = _ from funext (ballMapDenom_def g)]

/-- The fractional linear map is smooth wherever its denominator does not vanish. -/
theorem contDiffAt_ballMap (hw : ballMapDenom g w ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt 𝕜 n (ballMap g) w := by
  refine (contDiffAt_piLp 2).2 fun i => ?_
  simp only [ballMap_apply, div_eq_mul_inv]
  exact ((contDiff_apply (𝕜 := 𝕜) (F' := fun _ : Fin 1 ⊕ q => 𝕜) (Sum.inr i)).comp
    (contDiff_mulVec_sumElim_one g)).contDiffAt.mul
    ((contDiff_ballMapDenom g).contDiffAt.inv hw)

/-- The denominator `w ↦ a + bᵀ w` is differentiable. -/
theorem differentiable_ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) :
    Differentiable 𝕜 (ballMapDenom g) :=
  (contDiff_ballMapDenom g (n := 1)).differentiable one_ne_zero

/-- The fractional linear map is differentiable wherever its denominator does not vanish. -/
theorem differentiableAt_ballMap (hw : ballMapDenom g w ≠ 0) :
    DifferentiableAt 𝕜 (ballMap g) w :=
  (contDiffAt_ballMap hw (n := 1)).differentiableAt one_ne_zero

/-- An element of `U(1, q)` acts on the closed unit ball by a differentiable map. -/
theorem differentiableOn_ballMap_closedBall (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    DifferentiableOn 𝕜 (ballMap g) (closedBall 0 1) := fun _ hw =>
  (differentiableAt_ballMap
    (ballMapDenom_ne_zero hg (mem_closedBall_zero_iff.mp hw))).differentiableWithinAt

/-- An element of `U(1, q)` acts on the open unit ball by a differentiable map. -/
theorem differentiableOn_ballMap_ball (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    DifferentiableOn 𝕜 (ballMap g) (ball 0 1) :=
  (differentiableOn_ballMap_closedBall hg).mono ball_subset_closedBall

end Matrix.GeneralLinearGroup

namespace TauCeti.Matrix.indefiniteUnitaryGroup

open Matrix.GeneralLinearGroup

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **Every biholomorphism of the ball is a fractional linear map.** A map `f` of
`EuclideanSpace ℂ q` that restricts to a biholomorphism of the open unit ball, with inverse `f'`,
agrees on the ball with the fractional linear map of an element of `U(1, q)`. -/
theorem exists_eqOn_ballMap_of_invOn {f f' : EuclideanSpace ℂ q → EuclideanSpace ℂ q}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf' : DifferentiableOn ℂ f' (ball 0 1))
    (hfB : MapsTo f (ball 0 1) (ball 0 1)) (hf'B : MapsTo f' (ball 0 1) (ball 0 1))
    (hinv : InvOn f' f (ball 0 1) (ball 0 1)) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
      EqOn f (ballMap (g : GL (Fin 1 ⊕ q) ℂ)) (ball 0 1) := by
  -- Move `f 0` back to the origin by an element `h` of `U(1, q)`.
  obtain ⟨h, hh⟩ := exists_ballMap_zero_eq (mem_ball_zero_iff.mp (hfB (mem_ball_self one_pos)))
  have hG : (h : GL (Fin 1 ⊕ q) ℂ) ∈ indefiniteUnitaryGroup (Fin 1) q ℂ := h.property
  have hI := invOn_ballMap_ball hG
  -- `φ = ballMap h⁻¹ ∘ f` is a biholomorphism of the ball fixing `0`, with inverse
  -- `ψ = f' ∘ ballMap h`.
  have hφ0 : (ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ ∘ f) 0 = 0 := by
    rw [Function.comp_apply, ← hh, hI.1 (mem_ball_self one_pos)]
  -- By Cartan's linearity theorem `φ` is a unitary linear map `L`, the map of some `k ∈ U(1, q)`.
  obtain ⟨L, hL⟩ := (((differentiableOn_ballMap_ball (inv_mem hG)).comp hf hfB)
    |>.analyticOnNhd_of_finiteDimensional isOpen_ball).exists_linearIsometryEquiv_eqOn_ball
      ((hf'.comp (differentiableOn_ballMap_ball hG) (mapsTo_ballMap_ball hG))
        |>.analyticOnNhd_of_finiteDimensional isOpen_ball)
      ((mapsTo_ballMap_ball (inv_mem hG)).comp hfB) (hf'B.comp (mapsTo_ballMap_ball hG))
      (hinv.comp hI.symm hfB (mapsTo_ballMap_ball hG)) hφ0
  obtain ⟨k, hk⟩ := exists_ballMap_eq_linearIsometryEquiv L
  refine ⟨h * k, fun w hw => ?_⟩
  rw [Subgroup.coe_mul, ballMap_mul_of_mem k.property (mem_ball_zero_iff.mp hw).le, hk, ← hL hw,
    Function.comp_apply, hI.2 (hfB hw)]

/-- **`PU(1, q)` is the biholomorphism group of the ball.** A map `f` of `EuclideanSpace ℂ q`
restricts to a biholomorphism of the open unit ball `B` (it maps `B` into `B`, is complex
differentiable on `B`, and has an inverse on `B` with the same two properties) exactly when it
agrees on `B` with the fractional linear map of an element of `U(1, q)`, and the class of that
element in `PU(1, q)` is unique. -/
theorem biholomorphic_ball_iff (f : EuclideanSpace ℂ q → EuclideanSpace ℂ q) :
    (MapsTo f (ball 0 1) (ball 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ f' : EuclideanSpace ℂ q → EuclideanSpace ℂ q, MapsTo f' (ball 0 1) (ball 0 1) ∧
        DifferentiableOn ℂ f' (ball 0 1) ∧ InvOn f' f (ball 0 1) (ball 0 1)) ↔
      ∃! γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ, ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = γ ∧
          EqOn f (ballMap (g : GL (Fin 1 ⊕ q) ℂ)) (ball 0 1) := by
  constructor
  · rintro ⟨hfB, hf, f', hf'B, hf', hinv⟩
    obtain ⟨g, hg⟩ := exists_eqOn_ballMap_of_invOn hf hf' hfB hf'B hinv
    refine ⟨g, ⟨g, rfl, hg⟩, ?_⟩
    rintro γ ⟨g', rfl, hg'⟩
    exact eqOn_ballMap_ball_iff.mp (hg'.symm.trans hg)
  · rintro ⟨-, ⟨g, -, hg⟩, -⟩
    have hI := invOn_ballMap_ball g.property
    exact ⟨fun w hw => hg hw ▸ mapsTo_ballMap_ball g.property hw,
      (differentiableOn_ballMap_ball g.property).congr hg,
      ballMap (g : GL (Fin 1 ⊕ q) ℂ)⁻¹, mapsTo_ballMap_ball (inv_mem g.property),
      differentiableOn_ballMap_ball (inv_mem g.property), hI.1.congr_right hg.symm,
      hI.2.congr_right (mapsTo_ballMap_ball (inv_mem g.property)) hg.symm⟩

end TauCeti.Matrix.indefiniteUnitaryGroup
