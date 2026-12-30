/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Heisenberg
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Mode

/-!
# The affine λ-bracket

Let `L` be a Lie algebra over a commutative ring `k` with a basis `b` indexed by `ι`, and let `κ` be
a bilinear form on `L`. An element `x` of `L` defines a linear differential polynomial `J_x` in the
indeterminates `yᵢ = J_(b i)`. The *affine λ-bracket* is the λ-bracket with

`{J_x λ J_y} = J_[x,y] + κ(x, y) λ`.

If `κ` is invariant and symmetric, then the functions on formal connections `d + A dt` carry the
affine Poisson bracket `TauCeti.CurrentAlgebra.affinePoisson`. A connection has the coordinates
`q_i = κ(A, b i)`, and the modes of a differential polynomial `P` are the functions
`A ↦ Res tᵐ P(q) dt`. In particular the modes of `J_x` are the linear functions
`A ↦ Res tᵐ κ(A, x) dt` of the currents `tᵐ ⊗ x`. This file proves that the affine Poisson bracket
of the modes of any two differential polynomials is given by the affine λ-bracket.

## Main definitions

* `TauCeti.CurrentAlgebra.currentPolynomial b`: the linear map `x ↦ J_x`.
* `TauCeti.CurrentAlgebra.affineMatrix b κ`: the matrix of the affine λ-bracket.

## Main results

* `TauCeti.CurrentAlgebra.lambdaBracket_affineMatrix_currentPolynomial`: the formula for the bracket
  of `J_x` and `J_y`.
* `TauCeti.CurrentAlgebra.formalAdjoint_affineMatrix`: for a symmetric form `κ` the matrix is
  skew-adjoint. Hence the λ-bracket is skew-symmetric, by
  `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket`.
* `TauCeti.CurrentAlgebra.isModeBracket_affinePoisson`: the affine Poisson bracket is the mode
  bracket of the affine λ-bracket. The formulas for the brackets of modes follow, for example
  `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`.
* `TauCeti.CurrentAlgebra.affineMatrix_of_isLieAbelian`: for an abelian Lie algebra the affine
  λ-bracket is a Heisenberg λ-bracket.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.3.2.
-/

public section

noncomputable section

open HahnSeries (single)
open Module MvPolynomial
open scoped LaurentSeries TensorProduct

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra.CompletedLaurentSeries (coeff_mul_iterate_derivative_single
  coeff_ofLaurentSeries_single_mul)
open Derivation.OperatorRing OreExtension DifferentialPolynomial LaurentCoordinateAlgebra

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)
  (κ : LinearMap.BilinForm k L)

/-- **The differential polynomial `J_x` of an element `x` of the Lie algebra**: the linear map
with `J_(b i) = yᵢ`. -/
def currentPolynomial : L →ₗ[k] DifferentialPolynomial k ι :=
  b.constr k fun i ↦ X (i, 0)

/-- The differential polynomials of the basis vectors are the indeterminates. -/
@[simp]
theorem currentPolynomial_basis (i : ι) : currentPolynomial b (b i) = X (i, 0) :=
  b.constr_basis k _ i

/-- **The modes of `J_x`** are the linear functions of the currents `tᵐ ⊗ x`. -/
@[simp]
theorem mode_currentPolynomial (m : ℤ) (x : L) :
    mode m (currentPolynomial b x) = hamiltonian b (single m 1 ⊗ₜ x) := by
  have h : mode m ∘ₗ currentPolynomial b =
      hamiltonian b ∘ₗ TensorProduct.mk k k⸨X⸩ L (single m 1) := b.ext fun i ↦ by
    simpa using (hamiltonian_single_tmul b i (-1 - m)).symm
  exact LinearMap.congr_fun h x

/-- **The matrix of the affine λ-bracket** `{yᵢ_λ yⱼ} = J_[b i, b j] + κ(b i, b j) λ`. The bracket
itself is `lambdaBracket (affineMatrix b κ)`. -/
def affineMatrix : Matrix ι ι (deriv k ι).OperatorRing :=
  .of fun i j ↦ OreExtension.C (currentPolynomial b ⁅b i, b j⁆) + κ (b i) (b j) • OreExtension.X

/-- The entries of the matrix of the affine λ-bracket. -/
@[simp]
theorem affineMatrix_apply (i j : ι) : affineMatrix b κ i j =
    OreExtension.C (currentPolynomial b ⁅b i, b j⁆) + κ (b i) (b j) • OreExtension.X :=
  (rfl)

/-- For an abelian Lie algebra the affine λ-bracket is the Heisenberg λ-bracket of the matrix of
the form `κ`. -/
theorem affineMatrix_of_isLieAbelian [IsLieAbelian L] :
    affineMatrix b κ = heisenbergMatrix (.of fun i j ↦ κ (b i) (b j)) := by
  ext i j : 2
  simp [trivial_lie_zero]

/-- **The affine λ-bracket** of linear differential polynomials:
`{J_x λ J_y} = J_[x,y] + κ(x, y) λ`. -/
@[simp]
theorem lambdaBracket_affineMatrix_currentPolynomial (x y : L) :
    lambdaBracket (affineMatrix b κ) (currentPolynomial b x) (currentPolynomial b y) =
      OreExtension.C (currentPolynomial b ⁅x, y⁆) + κ x y • OreExtension.X := by
  let β : L →ₗ[k] L →ₗ[k] (deriv k ι).OperatorRing := .mk₂ k
    (fun x y ↦ lambdaBracket (affineMatrix b κ) (currentPolynomial b x) (currentPolynomial b y))
    (by simp) (by simp) (by simp) (by simp)
  let γ : L →ₗ[k] L →ₗ[k] (deriv k ι).OperatorRing := .mk₂ k
    (fun x y ↦ OreExtension.C (currentPolynomial b ⁅x, y⁆) + κ x y • OreExtension.X)
    (by simp [add_smul, add_add_add_comm]) (by simp [mul_smul])
    (by simp [add_smul, add_add_add_comm]) (by simp [mul_smul])
  have h : β = γ := LinearMap.ext_basis b b fun i j ↦ by simp [β, γ]
  simpa [β, γ] using LinearMap.congr_fun₂ h x y

variable {κ}

/-- The matrix of the affine λ-bracket of a symmetric form is skew-adjoint. -/
theorem formalAdjoint_affineMatrix (hκs : κ.IsSymm) (i j : ι) :
    formalAdjoint (affineMatrix b κ i j) = -affineMatrix b κ j i := by
  rw [affineMatrix_apply, affineMatrix_apply, ← lie_skew (b i) (b j), map_neg, hκs.eq (b i) (b j)]
  simp [add_comm]

/-- **The affine Poisson bracket is the mode bracket of the affine λ-bracket.** So the brackets of
the functions `Res tᵐ P(q) dt` of a connection, for differential polynomials `P` in its coordinates
`q`, are computed by the affine λ-bracket. -/
theorem isModeBracket_affinePoisson (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) :
    IsModeBracket (affineMatrix b κ) (affinePoisson b hκ hκs) where
  continuous_apply f := (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f)
  coord_coord i j m n := by
    -- the coefficients of `d/dt tᵐ`
    have hX := coeff_mul_iterate_derivative_single (ι := ι) (k := k) 1 m n 1
    rw [one_mul, Function.iterate_one, CompletedLaurentSeries.coeff_one] at hX
    rw [affinePoisson_coord_coord, affineMatrix_apply, map_add, universalOperator_C,
      universalOperator_smul, universalOperator_X, add_smul, C_smul, smul_assoc, X_smul,
      Derivation.coe_restrictScalars, map_add, LinearMap.map_smul_of_tower (R := k), hX,
      smul_eq_mul, mul_comm (universalValue k ι _), coeff_ofLaurentSeries_single_mul,
      coeff_universalValue, mode_currentPolynomial,
      show (-2 - (-1 - m) - n : ℤ) = -1 - (n - m) by ring]
    congr 1
    obtain rfl | hn := eq_or_ne m (n + 1)
    · simp [Algebra.smul_def, mul_comm, add_comm, show n + (-1 - (n + 1)) = -2 by ring]
    · simp [show ¬n - m + 1 = 0 by omega, show ¬-1 - m + n = -2 by omega]

end TauCeti.CurrentAlgebra
