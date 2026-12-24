/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Analytic diffeomorphisms of complex manifolds

A holomorphic map between complex manifolds modelled without boundary on finite-dimensional
complex normed spaces (in particular on `ℂ`) is `C^n` for every `n`, including `n = ω`
(`MDifferentiable.contMDiff`). Consequently a holomorphic diffeomorphism of such complex manifolds
of any positive smoothness class `n ≠ 0` is an analytic (`C^ω`) diffeomorphism, and in particular
an infinitely differentiable one (`C^∞`). This is the smoothness upgrade needed to turn the
biholomorphisms produced by the compact-genus-zero classification into the `ω`-diffeomorphisms
appearing in the uniformization statement.

## Main results

* `Diffeomorph.contMDiff_omega`: a holomorphic diffeomorphism of positive smoothness class
  between complex manifolds modelled without boundary on finite-dimensional complex normed spaces
  is `C^ω` in the forward direction.
* `Diffeomorph.toAnalytic`: a holomorphic diffeomorphism of positive smoothness class between
  such complex manifolds is an analytic (`C^ω`) diffeomorphism.
* `Diffeomorph.toAnalytic_toEquiv`, `Diffeomorph.coe_toAnalytic`,
  `Diffeomorph.coe_toAnalytic_symm`: `φ.toAnalytic hn` has the underlying equivalence, the
  forward map and the inverse map of `φ`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

omit [J.Boundaryless] [FiniteDimensional ℂ F] in
/-- **A holomorphic diffeomorphism of complex manifolds is analytic.** A C^n diffeomorphism
with 
 ≠ 0 between complex manifolds modelled without boundary on complex normed spaces with
complete target (in particular finite-dimensional complex normed spaces, or ℂ) is holomorphic,
hence C^ω in the forward direction. -/
theorem _root_.Diffeomorph.contMDiff_omega [CompleteSpace F] {n : ℕ∞ω}
    (φ : X ≃ₘ^n⟮I, J⟯ Y) (hn : n ≠ 0) :
    ContMDiff I J ω (φ : X → Y) :=
  (φ.mdifferentiable hn).contMDiff

/-- **Smoothness upgrade for holomorphic diffeomorphisms.** A holomorphic diffeomorphism of
complex manifolds modelled without boundary on finite-dimensional complex normed spaces (in
particular on `ℂ`) of any positive smoothness class `n ≠ 0` is an analytic (`C^ω`)
diffeomorphism. In particular a biholomorphism (`C^∞`) is a `C^ω` diffeomorphism. -/
def _root_.Diffeomorph.toAnalytic {n : ℕ∞ω} (φ : X ≃ₘ^n⟮I, J⟯ Y) (hn : n ≠ 0) :
    X ≃ₘ^ω⟮I, J⟯ Y := by
  haveI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  haveI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact
    { toEquiv := φ.toEquiv
      contMDiff_toFun := φ.contMDiff_omega hn
      contMDiff_invFun := φ.symm.contMDiff_omega hn }

/-- The underlying equivalence of `φ.toAnalytic hn` is that of `φ`. -/
@[simp]
theorem _root_.Diffeomorph.toAnalytic_toEquiv {n : ℕ∞ω} (φ : X ≃ₘ^n⟮I, J⟯ Y) (hn : n ≠ 0) :
    (φ.toAnalytic hn).toEquiv = φ.toEquiv :=
  (rfl)

/-- The forward map of `φ.toAnalytic hn` is that of `φ`. -/
@[simp]
theorem _root_.Diffeomorph.coe_toAnalytic {n : ℕ∞ω} (φ : X ≃ₘ^n⟮I, J⟯ Y) (hn : n ≠ 0) :
    ⇑(φ.toAnalytic hn) = φ :=
  (rfl)

/-- The inverse map of `φ.toAnalytic hn` is that of `φ`. -/
@[simp]
theorem _root_.Diffeomorph.coe_toAnalytic_symm {n : ℕ∞ω} (φ : X ≃ₘ^n⟮I, J⟯ Y) (hn : n ≠ 0) :
    ⇑((φ.toAnalytic hn).symm) = φ.symm :=
  (rfl)

end TauCeti
