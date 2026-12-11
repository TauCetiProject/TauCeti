/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FiniteField.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.Frobenius.Rank

/-!
# Degree of the Frobenius isogeny

The arithmetic Frobenius of an abelian variety of dimension `g` over a field of order `q`
has degree `q ^ g`, computed as the rank of the finite flat morphism.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-- Arithmetic Frobenius of a `g`-dimensional abelian variety over a finite field
has degree `(Nat.card K) ^ g`. -/
theorem deg_frobenius {K : Type u} [Field K] [Finite K] (A : AbelianVariety K) {g : ℕ}
    (h : A.dim = g) : deg A.frobenius.toHom = Nat.card K ^ g := by
  let : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let : SmoothOfRelativeDimension g A.toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom h
  rw [deg_eq_finrank (isIsogeny_frobenius A) A.zeroPoint, toSchemeHom_frobenius]
  exact congrFun (A.toOver.hom.finrank_qPowerFrobenius_of_smoothOfRelativeDimension _
    (FiniteField.natCard_eq_ringChar_pow_log K) g) A.zeroPoint

end TauCeti.AlgebraicGeometry.AbelianVariety
