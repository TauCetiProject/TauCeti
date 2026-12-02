/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DotProduct
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The weights of the standard representation of `SO_{2n}`

The split group `SO_{2n}`, with root datum `TauCeti.DynkinType.typeDClassicalRootDatum` on
`X = X^∨ = ℤⁿ` (`Fin n → ℤ`), paired by the dot product, is its own dual. Its standard
representation, on the `2n`-dimensional quadratic space in which the diagonal torus
`diag(t₁, …, tₙ, tₙ⁻¹, …, t₁⁻¹)` acts, has the weights `±eₐ`, each once
(`TauCeti.DynkinType.typeDClassicalStandardWeights`). These are the integral vectors of norm
one, so they are permuted by the Weyl group, whose reflections `y ↦ y - (y ⬝ᵥ x) x` in the roots
`x` of norm two preserve the dot product. They number `2n`, the degree of the standard
representation, and they sum to zero: the determinant of the standard representation is trivial
on the torus.

For `n = 1` there are no roots, and the two weights `±e₀` of `SO₂ ≅ 𝔾ₘ` lie in different Weyl
orbits.

## Main definitions

* `TauCeti.DynkinType.typeDClassicalStandardWeights`: the weights `±eₐ` of the standard
  representation of `SO_{2n}`.

## Main results

* `TauCeti.DynkinType.mem_typeDClassicalStandardWeights`: they are the vectors `±eₐ`.
* `TauCeti.DynkinType.mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one`: they are the
  vectors of norm one.
* `TauCeti.DynkinType.weylGroup_smul_mem_typeDClassicalStandardWeights_iff`: they are permuted by
  the Weyl group.
* `TauCeti.DynkinType.card_typeDClassicalStandardWeights`: there are `2n` of them.
* `TauCeti.DynkinType.sum_typeDClassicalStandardWeights`: they sum to zero.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, part 2 (1979), §2 and §I.2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 7–9*, Ch. VIII, §13.4.
-/

public section

open Finset Matrix

namespace TauCeti.DynkinType

variable (n : ℕ)

/-- The weights `±eₐ` of the standard representation of `SO_{2n}`, in the character lattice
`ℤⁿ` of its diagonal torus: the signed coordinate vectors. -/
def typeDClassicalStandardWeights : Finset (Fin n → ℤ) :=
  signedCoordinateVectors (Fin n)

/-- The standard weights of `SO_{2n}` are the signed coordinate vectors. -/
theorem typeDClassicalStandardWeights_def :
    typeDClassicalStandardWeights n = signedCoordinateVectors (Fin n) :=
  (rfl)

variable {n}

/-- The standard weights of `SO_{2n}` are the vectors `eₐ` and `-eₐ`. -/
theorem mem_typeDClassicalStandardWeights {y : Fin n → ℤ} :
    y ∈ typeDClassicalStandardWeights n ↔ ∃ a, y = Pi.single a 1 ∨ y = -Pi.single a 1 :=
  mem_signedCoordinateVectors

/-- The standard weights of `SO_{2n}` are the integral vectors of norm one. -/
theorem mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one {y : Fin n → ℤ} :
    y ∈ typeDClassicalStandardWeights n ↔ y ⬝ᵥ y = 1 :=
  mem_signedCoordinateVectors_iff_dotProduct_self_eq_one

/-- The vector `eₐ` is a standard weight of `SO_{2n}`. -/
@[simp]
theorem single_mem_typeDClassicalStandardWeights (a : Fin n) :
    Pi.single a 1 ∈ typeDClassicalStandardWeights n :=
  mem_typeDClassicalStandardWeights.2 ⟨a, .inl rfl⟩

/-- The vector `-eₐ` is a standard weight of `SO_{2n}`. -/
@[simp]
theorem neg_single_mem_typeDClassicalStandardWeights (a : Fin n) :
    -Pi.single a 1 ∈ typeDClassicalStandardWeights n :=
  mem_typeDClassicalStandardWeights.2 ⟨a, .inr rfl⟩

/-- **The degree of the standard representation of `SO_{2n}` is `2n`.** -/
@[simp]
theorem card_typeDClassicalStandardWeights : #(typeDClassicalStandardWeights n) = 2 * n := by
  rw [typeDClassicalStandardWeights, card_signedCoordinateVectors, Fintype.card_fin]

/-- **The standard representation of `SO_{2n}` has trivial determinant**: its weights sum to
zero. -/
@[simp]
theorem sum_typeDClassicalStandardWeights : ∑ y ∈ typeDClassicalStandardWeights n, y = 0 :=
  sum_signedCoordinateVectors

/-- The reflection of `SO_{2n}` in a root `x` is `y ↦ y - (y ⬝ᵥ x) x`. -/
theorem typeDClassicalRootDatum_reflection_apply (x : TypeDRoot n) (y : Fin n → ℤ) :
    (typeDClassicalRootDatum n).reflection x y = y - (y ⬝ᵥ x.val) • x.val := by
  simp [RootPairing.reflection_apply]

/-- The reflections of `SO_{2n}` preserve the dot product: the Weyl group is orthogonal. -/
@[simp]
theorem dotProduct_self_typeDClassicalRootDatum_reflection (x : TypeDRoot n) (y : Fin n → ℤ) :
    (typeDClassicalRootDatum n).reflection x y ⬝ᵥ (typeDClassicalRootDatum n).reflection x y =
      y ⬝ᵥ y := by
  have h := reflect_vecMul_dotProduct_self (M := 1) isSymm_one (u := x.val)
    (by rw [vecMul_one]; exact x.property) y
  simpa only [vecMul_one, typeDClassicalRootDatum_reflection_apply] using h

/-- **The Weyl group of `SO_{2n}` permutes the weights of its standard representation.** -/
@[simp]
theorem weylGroup_smul_mem_typeDClassicalStandardWeights_iff
    (w : (typeDClassicalRootDatum n).weylGroup) {y : Fin n → ℤ} :
    w • y ∈ typeDClassicalStandardWeights n ↔ y ∈ typeDClassicalStandardWeights n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (typeDClassicalStandardWeights n : Set (Fin n → ℤ)))
    (fun x y hy ↦ ?_) w
  simp only [mem_coe, mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one,
    dotProduct_self_typeDClassicalRootDatum_reflection] at hy ⊢
  exact hy

/-! ### Checks -/

/-- `SO₄` has a standard representation of degree `4`. -/
example : #(typeDClassicalStandardWeights 2) = 4 := by simp

/-- The weight `e₀ + e₁` is not a standard weight of `SO₄`: it has norm two, it is a root. -/
example : (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℤ) ∉ typeDClassicalStandardWeights 2 := by
  rw [mem_typeDClassicalStandardWeights_iff_dotProduct_self_eq_one]
  decide

end TauCeti.DynkinType
