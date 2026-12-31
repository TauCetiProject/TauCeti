/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde

import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Fitting ideal sheaves of associated sheaves

Let `N` be a finite module over a commutative ring `A`. The Fitting ideal sheaves of the
quasi-coherent sheaf `N~` on `Spec A` are the ideal sheaves of the Fitting ideals of `N`
(`AlgebraicGeometry.Scheme.Modules.fittingIdeal_tilde`).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- On `Spec A`, the `k`-th Fitting ideal sheaf of `N~` is the ideal sheaf of the `k`-th Fitting
ideal of `N`. -/
@[simp]
theorem fittingIdeal_tilde {A : CommRingCat.{u}} (N : ModuleCat.{u} A) [Module.Finite A N]
    (hN : ∀ U : (Spec A).affineOpens, Module.Finite Γ(Spec A, U) Γ(tilde N, U)) (k : ℕ) :
    (tilde N).fittingIdeal hN k = .ofIdealSpec (TauCeti.fittingIdeal A N k) := by
  -- `moduleSpecΓFunctor.obj (tilde N)` and `Γ(tilde N, ⊤)` are the same `A`-module by definition.
  let e : N ≃ₗ[A] Γ(tilde N, ⊤) := moduleSpecΓLinearEquivOfTildeIso (Iso.refl _)
  have := Module.Finite.equiv e
  rw [fittingIdeal_Spec, ← TauCeti.fittingIdeal_congr e k]

end AlgebraicGeometry.Scheme.Modules
