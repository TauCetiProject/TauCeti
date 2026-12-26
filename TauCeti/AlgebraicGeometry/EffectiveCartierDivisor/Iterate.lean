/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Iterate
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Effective Cartier divisors under iterated pullback

A product of iterated pullbacks is effective Cartier exactly when each factor is.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- The iterated divisor is effective Cartier precisely when each factor is. -/
@[simp]
theorem isEffectiveCartier_iterIdeal_iff (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (I.iterIdeal σ n).IsEffectiveCartier ↔
      ∀ k < n, (I.comap ((End.of σ) ^ k).asHom).IsEffectiveCartier := by
  simp only [iterIdeal_def, TauCeti.isEffectiveCartier_prod_iff, Finset.mem_range]

/-- If `I` is effective Cartier and `σ` is flat, each `I.iterIdeal σ n` is effective Cartier. -/
theorem IsEffectiveCartier.iterIdeal {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (σ : X ⟶ X) [Flat σ] (n : ℕ) : (I.iterIdeal σ n).IsEffectiveCartier := by
  rw [iterIdeal_def]
  exact TauCeti.isEffectiveCartier_prod (fun k _ ↦ hI.comap ((End.of σ) ^ k).asHom)

end AlgebraicGeometry.Scheme.IdealSheafData
