/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# The universal connection over the differential polynomials

Let `V` be a module over a commutative semiring `k` with a basis `c`, for example a Lie algebra, and
let `κ` be a bilinear form on `V` which identifies `V` with its dual. A formal connection
`d + A dt` with values in `V` is determined by its coordinates `κ(A, c i)`. This file constructs a
connection over the differential polynomials in indeterminates `yᵢ` whose coordinates are the `yᵢ`.
Every connection over a commutative differential `k`-algebra is a specialization of it, in a unique
way. No Lie bracket on `V` is used.

## Main definitions

* `TauCeti.CurrentAlgebra.polynomialConnection`: the universal connection.

## Main results

* `TauCeti.CurrentAlgebra.baseChange_polynomialConnection`: its coordinates are the indeterminates.
* `TauCeti.CurrentAlgebra.rTensor_polynomialConnection`,
  `TauCeti.CurrentAlgebra.eq_lift_baseChange_rTensor_polynomialConnection`: every connection is a
  specialization of the universal connection, in a unique way.
* `TauCeti.CurrentAlgebra.rTensor_lift_connectionCoordinates_polynomialConnection`: the case of
  formal connections, over Laurent series.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.3.2.
-/

public section

open Module
open MvPolynomial (X)
open scoped LaurentSeries TensorProduct

namespace TauCeti.CurrentAlgebra

open DifferentialPolynomial LaurentCoordinateAlgebra

section Semiring

variable {ι k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  (c : Basis ι k V) {κ : LinearMap.BilinForm k V} (hκb : Function.Bijective κ)

/-- **The universal connection over the differential polynomials** in the coordinates `y_i`: the
connection `∑ i, y_i ⊗ c' i`, for the basis `c'` of `V` which is dual to `c` with respect to `κ`.
The sum is a `finsum`, so that no finiteness of `ι` has to be assumed: if `k` is nontrivial, it
follows from the hypothesis on `κ`, by `Module.Basis.finite_of_surjective_dual`. -/
noncomputable def polynomialConnection : DifferentialPolynomial k ι ⊗[k] V :=
  ∑ᶠ i, X (i, 0) ⊗ₜ (LinearEquiv.ofBijective κ hκb).symm (c.coord i)

/-- The defining formula of the universal connection. -/
theorem polynomialConnection_def : polynomialConnection c hκb =
    ∑ᶠ i, X (i, 0) ⊗ₜ (LinearEquiv.ofBijective κ hκb).symm (c.coord i) :=
  (rfl)

/-- The coordinates of the universal connection are the indeterminates. -/
@[simp]
theorem baseChange_polynomialConnection (i : ι) :
    LinearMap.BilinForm.baseChange (DifferentialPolynomial k ι) κ (polynomialConnection c hκb)
      (1 ⊗ₜ c i) = X (i, 0) := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (DifferentialPolynomial k ι)
    exact Subsingleton.elim _ _
  have := c.finite_of_surjective_dual hκb.surjective
  have := Fintype.ofFinite ι
  have h (j : ι) : κ ((LinearEquiv.ofBijective κ hκb).symm (c.coord j)) = c.coord j :=
    (LinearEquiv.ofBijective κ hκb).apply_symm_apply _
  simp [polynomialConnection, finsum_eq_sum_of_fintype, LinearMap.BilinForm.baseChange_tmul, h,
    Finsupp.single_apply]

/-- **Every connection is a specialization of the universal one.** Let `B` be a commutative
`k`-algebra with a derivation `D`, and `A` a connection with coefficients in `B`. The substitution
of the coordinates `κ(A, c i)` for the indeterminates `y_i` carries the universal connection
to `A`. -/
theorem rTensor_polynomialConnection {B : Type*} [CommSemiring B] [Algebra k B]
    (D : Derivation k B B) (A : B ⊗[k] V) :
    (DifferentialPolynomial.lift D fun i ↦
      LinearMap.BilinForm.baseChange B κ A (1 ⊗ₜ c i)).toLinearMap.rTensor V
        (polynomialConnection c hκb) = A := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (B ⊗[k] V)
    exact Subsingleton.elim _ _
  have := c.finite_of_surjective_dual hκb.surjective
  have := Module.Finite.of_basis c
  have := Module.Projective.of_basis c
  -- The extended form is a perfect pairing, so it suffices to compare the coordinates.
  have h := κ.bijective_baseChangePairing B hκb
  rw [← LinearMap.BilinForm.baseChange_eq_baseChangePairing] at h
  refine h.injective ((c.baseChange B).ext fun i ↦ ?_)
  rw [Basis.baseChange_apply, LinearMap.BilinForm.baseChange_rTensor_one_tmul,
    baseChange_polynomialConnection, lift_X, Function.iterate_zero_apply]

/-- **The specialization is unique**: a homomorphism `φ` of differential algebras out of the
differential polynomials is the substitution of the coordinates of the connection to which it
carries the universal one. -/
theorem eq_lift_baseChange_rTensor_polynomialConnection {B : Type*} [CommSemiring B] [Algebra k B]
    {D : Derivation k B B} {φ : DifferentialPolynomial k ι →ₐ[k] B}
    (hφ : ∀ P, φ (deriv k ι P) = D (φ P)) :
    φ = DifferentialPolynomial.lift D fun i ↦ LinearMap.BilinForm.baseChange B κ
      (φ.toLinearMap.rTensor V (polynomialConnection c hκb)) (1 ⊗ₜ c i) :=
  eq_lift hφ fun i ↦ by
    rw [LinearMap.BilinForm.baseChange_rTensor_one_tmul, baseChange_polynomialConnection]

end Semiring

variable {ι k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (c : Basis ι k V)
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

end TauCeti.CurrentAlgebra
