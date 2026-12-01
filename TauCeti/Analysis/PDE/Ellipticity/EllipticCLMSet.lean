/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Elementary properties of the elliptic operators

The set `TauCeti.PDE.ellipticCLMSet λ Λ` of operators on `EuclideanSpace ℝ n` which are elliptic
with constant `λ` and bounded by `Λ` is defined in `TauCeti.Analysis.PDE.Ellipticity.Basic`. This
file collects further elementary facts about it.

## Main declarations

* `TauCeti.PDE.le_of_mem_ellipticCLMSet`: an operator on a nonzero Euclidean space which is
  elliptic with constant `λ` and bounded by `Λ` has `λ ≤ Λ`.
-/

public section

namespace TauCeti

namespace PDE

open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [Nonempty n]

/-- An operator on a nonzero Euclidean space which is elliptic with constant `λ` and bounded by
`Λ` has `λ ≤ Λ`: test both conditions on a unit vector. -/
theorem le_of_mem_ellipticCLMSet {lam Lam : ℝ}
    {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} (hM : M ∈ ellipticCLMSet lam Lam) :
    lam ≤ Lam := by
  classical
  obtain ⟨hlow, hup⟩ := mem_ellipticCLMSet_iff.1 hM
  set ξ : EuclideanSpace ℝ n := EuclideanSpace.single (Classical.arbitrary n) 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have h₁ := hlow ξ
  have h₂ := hup ξ ξ
  rw [hξ] at h₁ h₂
  linarith [le_abs_self ⟪ξ, M ξ⟫_ℝ]

end PDE

end TauCeti
