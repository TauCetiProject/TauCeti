/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Stationary inner products

When inner products depend only on the lag, their lag matrices are Gram matrices,
even for irregularly spaced indices. See Brockwell and Davis, *Time Series: Theory and
Methods*, Theorem 4.1.1.
-/

public section

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TauCeti

variable {G : Type*} [AddGroup G]

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {X : G → H}

/-- The inner product of two observations depends only on the difference of their indices. -/
def IsInnerStationary (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (X : G → H) : Prop :=
  ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜

theorem isInnerStationary_iff :
    IsInnerStationary 𝕜 X ↔ ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜 :=
  Iff.rfl

/-- Reversing the lag conjugates the stationary inner product. -/
theorem IsInnerStationary.inner_neg (h : IsInnerStationary 𝕜 X) (t : G) :
    ⟪X 0, X (-t)⟫_𝕜 = conj ⟪X 0, X t⟫_𝕜 := by
  simpa only [inner_conj_symm, zero_sub] using (h t 0).symm

/-- The lag matrix of a stationary family is positive semidefinite on any set of indices. -/
theorem IsInnerStationary.posSemidef (h : IsInnerStationary 𝕜 X) {ι : Type*} (t : ι → G) :
    (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜) = Matrix.gram 𝕜 (X ∘ t) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.gram_apply, Function.comp_apply]
    exact (h (t i) (t j)).symm
  rw [heq]
  exact Matrix.posSemidef_gram _ _

/-- The complex lag function of a stationary family is positive definite. -/
theorem IsInnerStationary.isPositiveDefiniteSub {G : Type*} [AddCommGroup G]
    [InnerProductSpace ℂ H] {X : G → H}
    (h : IsInnerStationary ℂ X) : IsPositiveDefiniteSub (fun t ↦ ⟪X 0, X t⟫_ℂ) := by
  -- The subtraction convention for positive definiteness reverses the two Gram indices.
  have heq : (Matrix.of fun i j : G ↦ ⟪X 0, X (id j - id i)⟫_ℂ).transpose =
      fun a b : G ↦ ⟪X 0, X (a - b)⟫_ℂ := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, id_eq]
  apply isPositiveDefiniteSub_iff_posSemidef.mpr
  rw [← heq]
  exact (h.posSemidef id).transpose

end TauCeti
