/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Viscosity solutions of second-order equations on a set

Let `K` be a subset of a real normed space `E` and
`F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ`. A function `u : E → ℝ` is a *viscosity
subsolution* of `F(x, u, Du, D²u) = 0` on `K` if `F(x₀, u(x₀), Dφ(x₀), D²φ(x₀)) ≤ 0` whenever `φ`
is smooth and `u - φ` has a local maximum relative to `K` at a point `x₀ ∈ K`; for a
*supersolution* the maximum is replaced by a minimum and the inequality is reversed.

The convention is that of Crandall, Ishii and Lions: `F` is nonincreasing in the Hessian, as in
`F = -Δu - f` for Poisson's equation. Neither this monotonicity nor any regularity of `u`, `F` or
`K` is part of the predicates. The set `K` need not be open: extrema are relative to `K`, so at
the points of `K` that are not interior more test functions touch `u`, and there `F` encodes the
boundary condition in the generalized sense.

First-order equations, tested with `C¹` functions at interior extrema, are treated in
`TauCeti.Analysis.PDE.Viscosity.Basic`.

## Main definitions

* `TauCeti.IsViscositySubsolutionOn F K u`, `TauCeti.IsViscositySupersolutionOn F K u`: viscosity
  sub- and supersolutions of `F(x, u, Du, D²u) = 0` on `K`.

## Main statements

* `TauCeti.isViscositySupersolutionOn_neg_iff`, `TauCeti.isViscositySubsolutionOn_neg_iff`: `u` is
  a subsolution for `F` exactly when `-u` is a supersolution for `-F(x, -r, -p, -X)`, and dually.
* `TauCeti.IsViscositySubsolutionOn.congr`, `TauCeti.IsViscositySubsolutionOn.inter_isOpen`,
  `TauCeti.IsViscositySubsolutionOn.mono_operator` and their counterparts for supersolutions:
  dependence on the values of `u` on `K`, restriction to relatively open subsets, and monotonicity
  in `F`.

## References

* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §2 and §7.
* M. Neilan, A. J. Salgado and W. Zhang, *Numerical analysis of strongly nonlinear PDEs*, Acta
  Numerica 26 (2017), Definitions 2.43 and 2.53.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Viscosity subsolution** of the second-order equation `F(x, u, Du, D²u) = 0` on the set `K`:
at every point `x₀ ∈ K` where `u - φ` has a local maximum relative to `K`, for a smooth function
`φ`, one has `F(x₀, u(x₀), Dφ(x₀), D²φ(x₀)) ≤ 0`. -/
structure IsViscositySubsolutionOn (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (K : Set E) (u : E → ℝ) : Prop where
  /-- The viscosity inequality `F(x₀, u(x₀), Dφ(x₀), D²φ(x₀)) ≤ 0` for a smooth function `φ` such
  that `u - φ` has a local maximum relative to `K` at `x₀ ∈ K`. -/
  le_zero ⦃x₀ : E⦄ (hx₀ : x₀ ∈ K) ⦃φ : E → ℝ⦄ (hφ : ContDiff ℝ ∞ φ)
    (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) K x₀) :
    F x₀ (u x₀) (fderiv ℝ φ x₀) (fderiv ℝ (fderiv ℝ φ) x₀) ≤ 0

/-- **Viscosity supersolution** of the second-order equation `F(x, u, Du, D²u) = 0` on the set
`K`: at every point `x₀ ∈ K` where `u - φ` has a local minimum relative to `K`, for a smooth
function `φ`, one has `0 ≤ F(x₀, u(x₀), Dφ(x₀), D²φ(x₀))`. -/
structure IsViscositySupersolutionOn (F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (K : Set E) (u : E → ℝ) : Prop where
  /-- The viscosity inequality `0 ≤ F(x₀, u(x₀), Dφ(x₀), D²φ(x₀))` for a smooth function `φ` such
  that `u - φ` has a local minimum relative to `K` at `x₀ ∈ K`. -/
  zero_le ⦃x₀ : E⦄ (hx₀ : x₀ ∈ K) ⦃φ : E → ℝ⦄ (hφ : ContDiff ℝ ∞ φ)
    (hmin : IsLocalMinOn (fun x ↦ u x - φ x) K x₀) :
    0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) (fderiv ℝ (fderiv ℝ φ) x₀)

variable {F G : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ} {K U : Set E} {u v : E → ℝ}

/-- **Sign duality**: `-u` is a viscosity supersolution of `-F(x, -r, -p, -X) = 0` on `K` exactly
when `u` is a viscosity subsolution of `F = 0` on `K`. -/
theorem isViscositySupersolutionOn_neg_iff :
    IsViscositySupersolutionOn (fun x r p X ↦ -F x (-r) (-p) (-X)) K (fun x ↦ -u x) ↔
      IsViscositySubsolutionOn F K u := by
  have hneg (X : E →L[ℝ] E →L[ℝ] ℝ) : - -X = X := neg_neg X
  refine ⟨fun h ↦ ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩⟩
  · have := h.zero_le hx₀ (φ := -φ) hφ.neg
      (by simpa only [Pi.neg_apply, neg_sub'] using hmax.neg)
    simpa only [fderiv_fderiv_neg, fderiv_neg, neg_neg, hneg, neg_nonneg] using this
  · have := h.le_zero hx₀ (φ := -φ) hφ.neg
      (by simpa only [Pi.neg_apply, neg_sub', neg_neg] using hmin.neg)
    simpa only [fderiv_fderiv_neg, fderiv_neg, neg_neg, neg_nonneg] using this

/-- **Sign duality**: `-u` is a viscosity subsolution of `-F(x, -r, -p, -X) = 0` on `K` exactly
when `u` is a viscosity supersolution of `F = 0` on `K`. -/
theorem isViscositySubsolutionOn_neg_iff :
    IsViscositySubsolutionOn (fun x r p X ↦ -F x (-r) (-p) (-X)) K (fun x ↦ -u x) ↔
      IsViscositySupersolutionOn F K u := by
  have hneg (X : E →L[ℝ] E →L[ℝ] ℝ) : - -X = X := neg_neg X
  simpa only [neg_neg, hneg] using
    (isViscositySupersolutionOn_neg_iff (F := fun x r p X ↦ -F x (-r) (-p) (-X)) (K := K)
      (u := fun x ↦ -u x)).symm

namespace IsViscositySubsolutionOn

/-- Being a viscosity subsolution on `K` depends only on the values of the function on `K`. -/
theorem congr (h : IsViscositySubsolutionOn F K u) (huv : EqOn u v K) :
    IsViscositySubsolutionOn F K v where
  le_zero x₀ hx₀ φ hφ hmax := by
    rw [← huv hx₀]
    refine h.le_zero hx₀ hφ ?_
    exact hmax.congr (huv.symm.eventuallyEq_nhdsWithin.sub EventuallyEq.rfl) hx₀

/-- A viscosity subsolution on `K` is one on `K ∩ U`, for `U` open. For a set `U` that is not open
this can fail because `u - φ` may have more local maxima relative to `K ∩ U`. -/
theorem inter_isOpen (h : IsViscositySubsolutionOn F K u) (hU : IsOpen U) :
    IsViscositySubsolutionOn F (K ∩ U) u where
  le_zero x₀ hx₀ φ hφ hmax := h.le_zero hx₀.1 hφ <| by
    rwa [IsLocalMaxOn, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx₀.2))]
      at hmax

/-- A viscosity subsolution for `F` is one for every `G ≤ F`. -/
theorem mono_operator (h : IsViscositySubsolutionOn F K u)
    (hGF : ∀ x ∈ K, ∀ r p X, G x r p X ≤ F x r p X) : IsViscositySubsolutionOn G K u where
  le_zero x₀ hx₀ _ hφ hmax := (hGF x₀ hx₀ _ _ _).trans (h.le_zero hx₀ hφ hmax)

end IsViscositySubsolutionOn

namespace IsViscositySupersolutionOn

/-- Being a viscosity supersolution on `K` depends only on the values of the function on `K`. -/
theorem congr (h : IsViscositySupersolutionOn F K u) (huv : EqOn u v K) :
    IsViscositySupersolutionOn F K v :=
  isViscositySubsolutionOn_neg_iff.1
    ((isViscositySubsolutionOn_neg_iff.2 h).congr fun _ hx ↦ congrArg Neg.neg (huv hx))

/-- A viscosity supersolution on `K` is one on `K ∩ U`, for `U` open. -/
theorem inter_isOpen (h : IsViscositySupersolutionOn F K u) (hU : IsOpen U) :
    IsViscositySupersolutionOn F (K ∩ U) u :=
  isViscositySubsolutionOn_neg_iff.1 ((isViscositySubsolutionOn_neg_iff.2 h).inter_isOpen hU)

/-- A viscosity supersolution for `F` is one for every `G ≥ F`. -/
theorem mono_operator (h : IsViscositySupersolutionOn F K u)
    (hFG : ∀ x ∈ K, ∀ r p X, F x r p X ≤ G x r p X) : IsViscositySupersolutionOn G K u where
  zero_le x₀ hx₀ _ hφ hmin := (h.zero_le hx₀ hφ hmin).trans (hFG x₀ hx₀ _ _ _)

end IsViscositySupersolutionOn

end TauCeti
