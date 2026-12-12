/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.Dense
public import TauCeti.Geometry.Neuromanifold.Neurovariety
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Linear autoencoders and the determinantal variety

A linear autoencoder with input and output dimension `n` and hidden width `p` is the two-layer
network without biases or activations: an encoder `A : Matrix (Fin p) (Fin n) R` followed by a
decoder `B : Matrix (Fin n) (Fin p) R`. As a realization map it is the composite
`linearAutoencoder R n p = compose Matrix.mulVec Matrix.mulVec` of two bias-free dense layers, so
the pair `(A, B)` realizes `x ↦ (B * A) *ᵥ x` (`linearAutoencoder_apply`).

Over a field `K`, a matrix is a product `B * A` through `Fin p` exactly when its rank is at most
`p`. Hence the realized maps of the linear autoencoder are the maps `x ↦ M *ᵥ x` with
`rank M ≤ p` (`realizedFunctions_linearAutoencoder`); when `n ≤ p` every linear map is realized.

The coefficient map `productCoefficients K n p` records the entries of `B * A`. Its image, the
matrices of rank at most `p`, is the determinantal variety: the zero locus of the ideal of
`(p + 1) × (p + 1)` minors of the generic `n × n` matrix (`range_productCoefficients`). In
particular the image is Zariski closed, so it is its own neurovariety
(`isAlgebraicImage_productCoefficients`). This contrasts with the scalar model `w ↦ w² x`, whose
image is not algebraic (`not_isAlgebraicImage_const_sq`).

The description of the realized maps and of the coefficient image as the determinantal variety
is stated, for real matrices, in Marchetti–Shahverdi–Mereta–Trager–Kohn, *Algebra Unveils Deep
Learning — An Invitation to Neuroalgebraic Geometry*,
[arXiv:2501.18915v2](https://arxiv.org/abs/2501.18915v2), Appendix A, p. 13.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix MvPolynomial

section Semiring

variable (R : Type*) (n p : ℕ)

/-- The linear autoencoder with input and output dimension `n` and hidden width `p`: the
composite of the bias-free dense layers `Matrix.mulVec`, with parameters the pairs `(A, B)` of an
encoder `A : Matrix (Fin p) (Fin n) R` and a decoder `B : Matrix (Fin n) (Fin p) R`. The pair
realizes `x ↦ B *ᵥ (A *ᵥ x)`. -/
def linearAutoencoder [NonUnitalNonAssocSemiring R] :
    Matrix (Fin p) (Fin n) R × Matrix (Fin n) (Fin p) R → (Fin n → R) → Fin n → R :=
  compose (Matrix.mulVec : Matrix (Fin p) (Fin n) R → (Fin n → R) → Fin p → R)
    (Matrix.mulVec : Matrix (Fin n) (Fin p) R → (Fin p → R) → Fin n → R)

/-- The linear autoencoder is the composite of two bias-free dense layers. -/
theorem linearAutoencoder_def [NonUnitalNonAssocSemiring R] :
    linearAutoencoder R n p =
      compose (Matrix.mulVec : Matrix (Fin p) (Fin n) R → (Fin n → R) → Fin p → R)
        (Matrix.mulVec : Matrix (Fin n) (Fin p) R → (Fin p → R) → Fin n → R) := (rfl)

variable {R n p}

/-- The pair `(A, B)` realizes multiplication by the product `B * A`. -/
@[simp] theorem linearAutoencoder_apply [NonUnitalSemiring R]
    (q : Matrix (Fin p) (Fin n) R × Matrix (Fin n) (Fin p) R) :
    linearAutoencoder R n p q = (q.2 * q.1).mulVec := by
  rw [linearAutoencoder_def, compose_mulVec_mulVec]

end Semiring

section Field

variable {K : Type*} [Field K] {n p : ℕ}

/-- The realized maps of the linear autoencoder of hidden width `p` are the maps `x ↦ M *ᵥ x`
with `M` of rank at most `p`. -/
theorem realizedFunctions_linearAutoencoder :
    realizedFunctions (linearAutoencoder K n p) = Matrix.mulVec '' {M | M.rank ≤ p} := by
  rw [linearAutoencoder_def, realizedFunctions_compose_mulVec_mulVec]
  congr 1
  ext M
  simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq, rank_le_iff_exists_eq_mul, eq_comm]
  exact exists_comm

/-- When the hidden width is at least the input dimension, the linear autoencoder realizes every
linear map. -/
theorem realizedFunctions_linearAutoencoder_of_le (h : n ≤ p) :
    realizedFunctions (linearAutoencoder K n p) = Set.range Matrix.mulVec := by
  rw [realizedFunctions_linearAutoencoder, ← Set.image_univ]
  congr 1
  exact Set.eq_univ_of_forall fun M ↦ M.rank_le_width.trans (by simpa using h)

variable (K n p) in
/-- The coefficient map of the linear autoencoder: the parameter `(A, B)` goes to the entries of
the product `B * A`, indexed by `Fin n × Fin n`. -/
def productCoefficients (q : Matrix (Fin p) (Fin n) K × Matrix (Fin n) (Fin p) K) :
    Fin n × Fin n → K :=
  Function.uncurry (q.2 * q.1)

/-- The coefficients at `(A, B)` are the entries of `B * A`. -/
@[simp] theorem productCoefficients_apply
    (q : Matrix (Fin p) (Fin n) K × Matrix (Fin n) (Fin p) K) (ij : Fin n × Fin n) :
    productCoefficients K n p q ij = (q.2 * q.1) ij.1 ij.2 := (rfl)

/-- A matrix, read as its family of entries, is a coefficient vector of the linear autoencoder of
hidden width `p` exactly when its rank is at most `p`. -/
theorem uncurry_mem_range_productCoefficients_iff {M : Matrix (Fin n) (Fin n) K} :
    Function.uncurry M ∈ Set.range (productCoefficients K n p) ↔ M.rank ≤ p := by
  simp only [Set.mem_range, productCoefficients, Prod.exists, rank_le_iff_exists_eq_mul]
  exact ⟨fun ⟨A, B, h⟩ ↦ ⟨B, A, (Function.uncurry_injective h).symm⟩,
    fun ⟨B, A, h⟩ ↦ ⟨A, B, congrArg Function.uncurry h.symm⟩⟩

/-- The coefficient image of the linear autoencoder of hidden width `p` is the determinantal
variety: the zero locus of the ideal generated by the `(p + 1) × (p + 1)` minors of the generic
`n × n` matrix. -/
theorem range_productCoefficients :
    Set.range (productCoefficients K n p) =
      zeroLocus K (determinantalIdeal K (Fin n) (Fin n) (Fin (p + 1))) := by
  ext z
  -- Read the coefficient vector `z` as the matrix of its entries.
  obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin n) (Fin n) K, Function.uncurry M = z :=
    ⟨Function.curry z, Function.uncurry_curry z⟩
  rw [uncurry_mem_range_productCoefficients_iff, uncurry_mem_zeroLocus_determinantalIdeal_iff,
    Fintype.card_fin, Nat.lt_succ_iff]

/-- The coefficient image of the linear autoencoder is algebraic: it is Zariski closed, hence
equal to its neurovariety. -/
theorem isAlgebraicImage_productCoefficients : IsAlgebraicImage (productCoefficients K n p) :=
  isAlgebraicImage_iff_exists_zeroLocus.2 ⟨_, range_productCoefficients.symm⟩

/-- The neurovariety of the linear autoencoder of hidden width `p` is the determinantal variety of
`n × n` matrices of rank at most `p`. -/
theorem neurovariety_productCoefficients :
    neurovariety (productCoefficients K n p) =
      zeroLocus K (determinantalIdeal K (Fin n) (Fin n) (Fin (p + 1))) :=
  (isAlgebraicImage_iff.1 isAlgebraicImage_productCoefficients).trans range_productCoefficients

end Field

end TauCeti.Neuromanifold
