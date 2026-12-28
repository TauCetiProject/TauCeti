/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The incidence algebra of a finite linear order

An element `f` of the incidence algebra of a finite linear order `α` is a function on pairs with
`f a b = 0` unless `a ≤ b`, that is, an upper triangular `α × α` matrix, and the convolution
`(f * g) a c = ∑_{a ≤ b ≤ c} f a b * g b c` is the matrix product, since the terms with `b` outside
the interval `[a, c]` vanish. So the incidence algebra of `α` is the algebra of upper triangular
matrices, Mathlib's `Matrix.blockTriangularSubalgebra` for the identity ordering of `α`. This holds
as `𝕜`-algebras for coefficients in any commutative `𝕜`-algebra `𝕝`. For `α = Fin n` and `𝕝 = 𝕜`
this is the algebra `Tₙ(𝕜)` of upper triangular `n × n` matrices.

## Main definitions

* `IncidenceAlgebra.upperTriangularAlgEquiv 𝕜 𝕝 α`: the incidence algebra of a finite linear order
  `α` with coefficients in `𝕝` as the `𝕜`-algebra of upper triangular `α × α` matrices over `𝕝`,
  keeping every entry.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §7, Example 1, p. 33 (for
  a totally ordered set of `n` elements, the incidence algebra is the ring of `n × n` triangular
  matrices).
-/

public section

namespace IncidenceAlgebra

variable (𝕜 𝕝 α : Type*) [CommSemiring 𝕜] [CommSemiring 𝕝] [Algebra 𝕜 𝕝] [LinearOrder α]
  [Fintype α] [LocallyFiniteOrder α]

/-- **The incidence algebra of a finite linear order is the algebra of upper triangular
matrices.** An element `f` of the incidence algebra goes to the matrix with entries `f a b`, which
vanish below the diagonal. -/
noncomputable def upperTriangularAlgEquiv :
    IncidenceAlgebra 𝕝 α ≃ₐ[𝕜] Matrix.blockTriangularSubalgebra 𝕜 𝕝 (id : α → α) where
  toFun f := ⟨Matrix.of fun a b ↦ f a b, fun _ _ h ↦ f.apply_eq_zero_of_not_le (not_le.2 h)⟩
  invFun M := ⟨fun a b ↦ (M : Matrix α α 𝕝) a b, fun _ _ h ↦
    Matrix.mem_blockTriangularSubalgebra.1 M.property (not_le.1 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    refine Subtype.ext <| Matrix.ext fun a c ↦ ?_
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, Matrix.of_apply, mul_apply]
    -- The terms of the matrix product with `b` outside `[a, c]` vanish.
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
    rcases not_and_or.1 (Finset.mem_Icc.not.1 hb) with h | h
    · rw [f.apply_eq_zero_of_not_le h, zero_mul]
    · rw [g.apply_eq_zero_of_not_le h, mul_zero]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem upperTriangularAlgEquiv_apply (f : IncidenceAlgebra 𝕝 α) (a b : α) :
    (upperTriangularAlgEquiv 𝕜 𝕝 α f : Matrix α α 𝕝) a b = f a b :=
  (rfl)

@[simp]
theorem upperTriangularAlgEquiv_symm_apply (M : Matrix.blockTriangularSubalgebra 𝕜 𝕝 (id : α → α))
    (a b : α) : (upperTriangularAlgEquiv 𝕜 𝕝 α).symm M a b = (M : Matrix α α 𝕝) a b :=
  (rfl)

end IncidenceAlgebra
