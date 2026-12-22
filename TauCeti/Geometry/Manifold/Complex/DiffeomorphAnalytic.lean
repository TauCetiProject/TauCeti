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

A holomorphic map between complex manifolds is `C^n` for every `n`, including `n = ω`
(`MDifferentiable.contMDiff`). Consequently a holomorphic diffeomorphism of complex manifolds of
any positive smoothness class `n ≠ 0` is an analytic (`C^ω`) diffeomorphism, and in particular an
infinitely differentiable one (`C^∞`). This is the smoothness upgrade needed to turn the
biholomorphisms produced by the compact-genus-zero classification into the `ω`-diffeomorphisms
appearing in the uniformization statement.

## Main results

* `Diffeomorph.contMDiff_omega`: a holomorphic diffeomorphism of positive smoothness
  class between complex manifolds is `C^ω` in the forward direction.
* `Diffeomorph.contMDiff_symm_omega`: the same for the inverse.
* `Diffeomorph.ofAnalytic`: a holomorphic diffeomorphism of positive smoothness class
  is an analytic (`C^ω`) diffeomorphism.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- **A holomorphic diffeomorphism of complex manifolds is analytic.** A `C^n` diffeomorphism with
`n ≠ 0` between complex manifolds is holomorphic, hence `C^ω` in the forward direction. -/
theorem _root_.Diffeomorph.contMDiff_omega {n : ℕ∞ω} (φ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (φ : X → Y) :=
  (φ.contMDiff.mdifferentiable hn).contMDiff

/-- **A holomorphic diffeomorphism of complex manifolds is analytic in the inverse direction.**
A `C^n` diffeomorphism with `n ≠ 0` between complex manifolds has a holomorphic, hence `C^ω`,
inverse. -/
theorem _root_.Diffeomorph.contMDiff_symm_omega {n : ℕ∞ω} (φ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (hn : n ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (φ.symm : Y → X) :=
  (φ.symm.contMDiff.mdifferentiable hn).contMDiff

/-- **Smoothness upgrade for holomorphic diffeomorphisms.** A holomorphic diffeomorphism of
complex manifolds of any positive smoothness class `n ≠ 0` is an analytic (`C^ω`)
diffeomorphism. In particular a biholomorphism (`C^∞`) is a `C^ω` diffeomorphism. -/
def _root_.Diffeomorph.ofAnalytic {n : ℕ∞ω} (φ : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) :
    X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y where
  toEquiv := φ.toEquiv
  contMDiff_toFun := φ.contMDiff_omega hn
  contMDiff_invFun := φ.contMDiff_symm_omega hn

end TauCeti
