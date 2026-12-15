/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.BoundedDegree.Basic
public import TauCeti.LinearAlgebra.Determinant.Block

/-!
# Degree of a projected determinant

Suppose every matrix coefficient of a family of endomorphisms has degree at most `d`.
The determinant of its projection to a submodule `D` then has degree at most
`finrank 𝕜 D * d`. Without a finite basis the determinant is constant by definition.
-/

public section

open Module

namespace TauCeti.IsPolynomialDegLE

variable {E G I 𝕜 : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Projection to `D` multiplies the bound on the degrees of the matrix coefficients
by at most the rank of `D` when taking the determinant. -/
theorem blockDet {D : Submodule 𝕜 E} (π : E →ₗ[𝕜] D)
    {c : G → I → 𝕜} {d : ℕ} {A : G → Module.End 𝕜 E}
    (h : ∀ v ∈ D, ∀ l : D →ₗ[𝕜] 𝕜, IsPolynomialDegLE c d (fun g ↦ l (π (A g v)))) :
    IsPolynomialDegLE c (finrank 𝕜 D * d) (fun g ↦ π.blockDet (A g)) := by
  classical
  cases subsingleton_or_nontrivial 𝕜
  · exact isPolynomialDegLE_iff.mpr ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  by_cases hb : ∃ s : Finset D, Nonempty (Basis s 𝕜 D)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    simp only [LinearMap.blockDet_def, ← LinearMap.det_toMatrix b, finrank_eq_card_basis b]
    apply det
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact h _ (b j).property (b.coord i)
  · simp only [LinearMap.blockDet_def, LinearMap.coe_det, dite_eq_right hb]
    exact (const 1).mono (Nat.zero_le _)

end TauCeti.IsPolynomialDegLE
