/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Basic

/-!
# A realization of a matrix on an index type of any cardinality

`TauCeti.CartanRealization.ofSupplement` realizes a square matrix over a finite index type. This
file realizes a matrix `A : Matrix I I K` over an index type of any cardinality, on
`(I →₀ K) × (I →₀ K)`: the coroot `hᵢ` is `(eᵢ, 0)` and the root `αⱼ` is
`(u, v) ↦ Σᵢ uᵢ aᵢⱼ + vⱼ`. The second factor makes the roots independent whatever the rank of `A`.
The realization is not minimal, but it is enough to transport statements about realizations, such
as the faithfulness of the Weyl group action, to an arbitrary index type.

## Main definitions

* `TauCeti.CartanRealization.ofFinsupp`: the realization of a matrix on `(I →₀ K) × (I →₀ K)`.
-/

public section

namespace TauCeti

namespace CartanRealization

variable {I K : Type*} [Field K] (A : Matrix I I K)

/-- The **realization of a matrix on `(I →₀ K) × (I →₀ K)`**, for an index type of any
cardinality: the coroot `hᵢ` is `(eᵢ, 0)` and the root `αⱼ` is `(u, v) ↦ Σᵢ uᵢ aᵢⱼ + vⱼ`. -/
noncomputable def ofFinsupp : CartanRealization A ((I →₀ K) × (I →₀ K)) where
  coroot i := (Finsupp.single i 1, 0)
  root j := Finsupp.linearCombination K (fun i ↦ A i j) ∘ₗ LinearMap.fst K _ _ +
    Finsupp.basisSingleOne.coord j ∘ₗ LinearMap.snd K _ _
  coroot_linearIndependent := by
    have := (Finsupp.basisSingleOne (R := K) (ι := I)).linearIndependent.map'
      (LinearMap.inl K (I →₀ K) (I →₀ K)) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
    convert this using 1
    ext i : 1
    simp
  root_linearIndependent := by
    classical
    refine LinearIndependent.of_comp (LinearMap.inr K (I →₀ K) (I →₀ K)).dualMap ?_
    refine linearIndependent_iff'.mpr fun s g hg k hk ↦ ?_
    simpa [Finsupp.single_apply, hk] using LinearMap.congr_fun hg (Finsupp.single k 1)
  root_coroot i j := by simp

@[simp]
theorem ofFinsupp_coroot (i : I) : (ofFinsupp A).coroot i = (Finsupp.single i 1, 0) :=
  (rfl)

@[simp]
theorem ofFinsupp_root_apply (j : I) (h : (I →₀ K) × (I →₀ K)) :
    (ofFinsupp A).root j h = Finsupp.linearCombination K (fun i ↦ A i j) h.1 + h.2 j := by
  simp [ofFinsupp]

end CartanRealization

end TauCeti
