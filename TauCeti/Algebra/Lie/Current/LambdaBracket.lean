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

If `κ` identifies `L` with its dual, there is also a universal connection over the differential
polynomials, whose coordinates are the indeterminates `yᵢ`. Every connection over a commutative
differential `k`-algebra is a specialization of it. This holds for every module `L` with a finite
basis, and does not use a Lie bracket.

## Main definitions

* `TauCeti.CurrentAlgebra.polynomialConnection`: the universal connection.

## Main results

* `TauCeti.CurrentAlgebra.mode_currentPolynomial`: the modes of `J_x` are the linear functions of
  the currents `tᵐ ⊗ x`.
* `TauCeti.CurrentAlgebra.isModeBracket_affinePoisson`: the affine Poisson bracket is the mode
  bracket of the affine λ-bracket. The formulas for the brackets of modes follow, for example
  `TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`.
* `TauCeti.CurrentAlgebra.rTensor_polynomialConnection`,
  `TauCeti.CurrentAlgebra.eq_lift_baseChange_rTensor_polynomialConnection`: every connection is a
  specialization of the universal connection, in a unique way.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.3.2.
-/

public section

open HahnSeries (single)
open Module
open MvPolynomial (X)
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

/-! ### The universal connection -/

section Universal

section Semiring

variable {ι k V : Type*} [Fintype ι] [CommSemiring k] [AddCommMonoid V] [Module k V]
  (c : Basis ι k V) {κ : LinearMap.BilinForm k V} (hκb : Function.Bijective κ)

/-- **The universal connection over the differential polynomials** in the coordinates `y_i`: the
connection `∑ i, y_i ⊗ c' i`, for the basis `c'` of `V` which is dual to `c` with respect to `κ`. -/
noncomputable def polynomialConnection : DifferentialPolynomial k ι ⊗[k] V :=
  ∑ i, X (i, 0) ⊗ₜ (LinearEquiv.ofBijective κ hκb).symm (c.coord i)

/-- The defining formula of the universal connection. -/
theorem polynomialConnection_def : polynomialConnection c hκb =
    ∑ i, X (i, 0) ⊗ₜ (LinearEquiv.ofBijective κ hκb).symm (c.coord i) :=
  (rfl)

/-- The coordinates of the image of the universal connection under a homomorphism are the images of
the indeterminates. -/
@[simp]
theorem baseChange_rTensor_polynomialConnection {B : Type*} [CommSemiring B] [Algebra k B]
    (φ : DifferentialPolynomial k ι →ₐ[k] B) (i : ι) :
    LinearMap.BilinForm.baseChange B κ (φ.toLinearMap.rTensor V (polynomialConnection c hκb))
      (1 ⊗ₜ c i) = φ (X (i, 0)) := by
  classical
  have h (j : ι) : κ ((LinearEquiv.ofBijective κ hκb).symm (c.coord j)) = c.coord j :=
    (LinearEquiv.ofBijective κ hκb).apply_symm_apply _
  simp [polynomialConnection, LinearMap.BilinForm.baseChange_tmul, h, Finsupp.single_apply]

/-- The coordinates of the universal connection are the indeterminates. -/
@[simp]
theorem baseChange_polynomialConnection (i : ι) :
    LinearMap.BilinForm.baseChange (DifferentialPolynomial k ι) κ (polynomialConnection c hκb)
      (1 ⊗ₜ c i) = X (i, 0) := by
  simpa using baseChange_rTensor_polynomialConnection c hκb (AlgHom.id k _) i

/-- **Every connection is a specialization of the universal one.** Let `B` be a commutative
`k`-algebra with a derivation `D`, and `A` a connection with coefficients in `B`. The substitution
of the coordinates `κ(A, c i)` for the indeterminates `y_i` carries the universal connection
to `A`. -/
theorem rTensor_polynomialConnection {B : Type*} [CommSemiring B] [Algebra k B]
    (D : Derivation k B B) (A : B ⊗[k] V) :
    (DifferentialPolynomial.lift D fun i ↦
      LinearMap.BilinForm.baseChange B κ A (1 ⊗ₜ c i)).toLinearMap.rTensor V
        (polynomialConnection c hκb) = A := by
  simp only [polynomialConnection, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    lift_X, Function.iterate_zero_apply]
  induction A using TensorProduct.inductionOn with
  | add A A' hA hA' =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hA,
      hA']
  | tmul s x =>
    -- The coefficients of `x` in the basis dual to `c` are `κ(x, c i)`.
    have hx : ∑ i, κ x (c i) • (LinearEquiv.ofBijective κ hκb).symm (c.coord i) = x := by
      simp_rw [← map_smul, ← map_sum]
      rw [c.sum_dual_apply_smul_coord (κ x), LinearEquiv.symm_apply_eq,
        LinearEquiv.ofBijective_apply]
    simp only [LinearMap.BilinForm.baseChange_tmul, mul_one, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, hx]

/-- **The specialization is unique**: a homomorphism `φ` of differential algebras out of the
differential polynomials is the substitution of the coordinates of the connection to which it
carries the universal one. -/
theorem eq_lift_baseChange_rTensor_polynomialConnection {B : Type*} [CommSemiring B] [Algebra k B]
    {D : Derivation k B B} {φ : DifferentialPolynomial k ι →ₐ[k] B}
    (hφ : ∀ P, φ (deriv k ι P) = D (φ P)) :
    φ = DifferentialPolynomial.lift D fun i ↦ LinearMap.BilinForm.baseChange B κ
      (φ.toLinearMap.rTensor V (polynomialConnection c hκb)) (1 ⊗ₜ c i) :=
  eq_lift hφ fun i ↦ (baseChange_rTensor_polynomialConnection c hκb φ i).symm

end Semiring

variable {ι k V : Type*} [Fintype ι] [CommRing k] [AddCommGroup V] [Module k V] (c : Basis ι k V)
  {κ : LinearMap.BilinForm k V} (hκb : Function.Bijective κ)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- Every formal connection `d + A dt` is a specialization of the universal connection, along the
substitution of its coordinates for the indeterminates. -/
theorem rTensor_lift_connectionCoordinates_polynomialConnection {S : Type*} [CommRing S]
    [Algebra k S] (A : S⸨X⸩ ⊗[k] V) :
    (DifferentialPolynomial.lift (relativeLaurentSeriesDerivation k S)
      (connectionCoordinates c κ A)).toLinearMap.rTensor V (polynomialConnection c hκb) = A := by
  rw [_root_.funext (connectionCoordinates_apply c κ A)]
  exact rTensor_polynomialConnection c hκb _ A

end Universal

end TauCeti.CurrentAlgebra
