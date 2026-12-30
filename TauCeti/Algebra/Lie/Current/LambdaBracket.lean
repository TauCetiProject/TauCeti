/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Affine
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Mode

/-!
# The affine Poisson bracket and the affine λ-bracket

Let `L` be a Lie algebra over a commutative ring `k` with a basis `b` indexed by `ι`, and let `κ` be
an invariant symmetric bilinear form on `L`. The affine Poisson bracket
`TauCeti.CurrentAlgebra.affinePoisson` is a bracket on the topological algebra
`TauCeti.LaurentCoordinateAlgebra ι k` of functions on `ι`-tuples `q` of Laurent series. This file
proves that it is the bracket of modes of the affine λ-bracket

`{J_x λ J_y} = J_[x,y] + κ(x, y) λ`

on the differential polynomials in the indeterminates `yᵢ = J_(b i)`. So the brackets of the
functions `q ↦ Res tᵐ P(q) dt`, for differential polynomials `P`, are computed by the affine
λ-bracket.

A formal connection `d + A dt` with values in `L` has the coordinates `q_i = κ(A, b i)`, and
functions on tuples are evaluated at the connection through them. The value of the mode of `J_x` is
`Res tᵐ κ(A, x) dt`, the linear function of the current `tᵐ ⊗ x`. If `κ` identifies `L` with its
dual, then connections correspond to tuples, and the result describes the brackets of functions on
the space of connections. For other forms, such as `κ = 0`, a tuple need not come from a connection.

## Main results

* `TauCeti.CurrentAlgebra.mode_currentPolynomial`: the modes of `J_x` are the linear functions of
  the currents `tᵐ ⊗ x`.
* `TauCeti.CurrentAlgebra.isModeBracket_affinePoisson`: the affine Poisson bracket is the mode
  bracket of the affine λ-bracket. The formulas for the brackets of modes follow, for example
  `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.3.2.
-/

public section

open HahnSeries (single)
open Module
open scoped LaurentSeries TensorProduct

namespace TauCeti.CurrentAlgebra

open DifferentialPolynomial LaurentCoordinateAlgebra

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)

/-- **The modes of `J_x`** are the linear functions of the currents `tᵐ ⊗ x`. -/
@[simp]
theorem mode_currentPolynomial (m : ℤ) (x : L) :
    mode m (currentPolynomial b x) = hamiltonian b (single m 1 ⊗ₜ x) := by
  have h : mode m ∘ₗ currentPolynomial b =
      hamiltonian b ∘ₗ TensorProduct.mk k k⸨X⸩ L (single m 1) := b.ext fun i ↦ by
    simpa using (hamiltonian_single_tmul b i (-1 - m)).symm
  exact LinearMap.congr_fun h x

variable {κ : LinearMap.BilinForm k L}

/-- **The affine Poisson bracket is the mode bracket of the affine λ-bracket.** So the brackets of
the functions `q ↦ Res tᵐ P(q) dt` on tuples of Laurent series, for differential polynomials `P`,
are computed by the affine λ-bracket. If `κ` identifies `L` with its dual, then the tuples are the
coordinates `q_i = κ(A, b i)` of the formal connections `d + A dt`. -/
theorem isModeBracket_affinePoisson (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) :
    IsModeBracket (affineMatrix b κ) (affinePoisson b hκ hκs) where
  continuous_apply f := (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f)
  coord_coord i j m n := by
    simp only [affineMatrix_apply, ← OreExtension.monomial_zero_left, OreExtension.X_eq_monomial,
      map_add, map_smul, add_smul, smul_assoc, LinearMap.map_smul_of_tower,
      coeff_universalOperator_monomial_smul_single, affinePoisson_coord_coord]
    rw [coeff_universalValue, mode_currentPolynomial, map_one (universalValue k ι),
      CompletedLaurentSeries.coeff_one,
      show (-1 - (n - m + (0 : ℕ)) : ℤ) = -2 - (-1 - m) - n by push_cast; ring]
    obtain rfl | hn := eq_or_ne m (n + 1)
    · simp [Algebra.smul_def, mul_comm, add_comm, show n + (-1 - (n + 1)) = -2 by ring]
    · simp [show ¬n - m + 1 = 0 by omega, show ¬-1 - m + n = -2 by omega]

end TauCeti.CurrentAlgebra
