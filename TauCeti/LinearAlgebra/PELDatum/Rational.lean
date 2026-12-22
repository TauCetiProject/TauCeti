/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PELDatum.Basic
public import TauCeti.RingTheory.IntegralOrder.Star.Rationalization

/-!
# Rational PEL data and promotion of integral data

An integral PEL datum whose rationalized action is faithful determines a rational PEL datum.
The rational datum remembers the finite-dimensional faithful rational representation, its
nondegenerate alternating form, and its compatible complex action. The lattice and its order
can be forgotten. The rational algebra is canonically the rationalization of the star-order
(`StarOrder.rationalizationAlgEquiv`), and the underlying vector space is canonically the
rationalization of the integer lattice (`Submodule.rationalizationEquiv`).

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Remark 1.2.1.4.
* R. Kottwitz, *Points on some Shimura varieties over finite fields*, §5.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

/-- A rational PEL datum with faithful rational representation `V` of a finite-dimensional
semisimple rational algebra `B`. The complex action is on the realification, commutes with the
coefficient-algebra action, and satisfies conjugate adjointness and positivity for the pairing. -/
structure RationalPELDatum (B V : Type*) [Ring B] [StarRing B] [Algebra ℚ B]
    [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V] where
  /-- The algebra is finite-dimensional over the rationals. -/
  finiteAlgebra : FiniteDimensional ℚ B
  /-- The algebra is semisimple. -/
  semisimple : IsSemisimpleRing B
  /-- The rational representation is finite-dimensional. -/
  finiteModule : FiniteDimensional ℚ V
  /-- The rational action is faithful. -/
  faithful : FaithfulSMul B V
  /-- Positivity of the involution. -/
  star_pos : ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)
  /-- The rational alternating pairing. -/
  pairing : LinearMap.BilinForm ℚ V
  /-- The rational pairing is alternating. -/
  isAlt : pairing.IsAlt
  /-- The rational pairing is nondegenerate. -/
  nondegenerate : pairing.Nondegenerate
  /-- The involution gives the adjoints of the coefficient-algebra action. -/
  adjoint : ∀ (b : B) (x y : V), pairing (b • x) y = pairing x (star b • y)
  /-- The complex action on the realification. -/
  h : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V)
  /-- The complex action commutes with the realified coefficient-algebra action. -/
  h_commute : ∀ z b, Commute (h z) (baseChangeToModuleEnd ℚ ℝ B V b)
  /-- Complex conjugation gives the adjoint of the complex action. -/
  h_adjoint : ∀ z x y, pairing.baseChange ℝ (h z x) y =
    pairing.baseChange ℝ x (h (star z) y)
  /-- Positivity in the scalar convention `ψ(x, h(i)x) > 0`. -/
  pos : ∀ x, x ≠ 0 → 0 < pairing.baseChange ℝ x (h Complex.I x)

variable (B V : Type*) [Ring B] [StarRing B] [Algebra ℚ B]
  [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

namespace RationalPELDatum

variable {B V}

/-- For fixed algebra and representation the form and complex action determine the datum. -/
@[ext]
theorem ext {D D' : RationalPELDatum B V} (hp : D.pairing = D'.pairing) (hh : D.h = D'.h) :
    D = D' := by
  cases D
  cases D'
  cases hp
  cases hh
  rfl

end RationalPELDatum

namespace IntegralPELDatum

variable {B V} {O O' : StarOrder B} (D : IntegralPELDatum O V)

/-- Forget the order and lattice of an integral datum with faithful rationalized action.
The rational form and complex action are retained under the ambient-space rationalization. -/
def toRational (hf : FaithfulSMul B V) : RationalPELDatum B V where
  finiteAlgebra := by
    have : Submodule.IsFullLattice ℚ O.toSubalgebra.toSubmodule :=
      IntegralOrder.isOrder_iff_isFullLattice.mp O.isOrder
    exact Module.Finite.of_isFullLattice O.toSubalgebra.toSubmodule
  semisimple := D.isSemisimpleRing
  finiteModule := D.finiteDimensional
  faithful := hf
  star_pos := D.star_pos
  pairing := D.lattice.pairing
  isAlt := D.lattice.isAlt
  nondegenerate := D.lattice.nondegenerate
  adjoint := D.lattice.adjoint_algebra
  h := D.h
  h_commute := D.h_commute
  h_adjoint z x y := by simpa only [SymplecticOLattice.realForm_toBilinForm] using D.h_adjoint z x y
  pos x hx := by simpa only [D.h_I, SymplecticOLattice.realForm_toBilinForm] using D.pos hx

@[simp]
theorem toRational_pairing (hf : FaithfulSMul B V) :
    (D.toRational hf).pairing = D.lattice.pairing := (rfl)

@[simp]
theorem toRational_h (hf : FaithfulSMul B V) : (D.toRational hf).h = D.h := (rfl)

/-- Restricting the integral order has no effect on the rational datum. -/
@[simp]
theorem toRational_ofSubOrder (hO : O' ≤ O) (hf : FaithfulSMul B V) :
    (D.ofSubOrder hO).toRational hf = D.toRational hf := by
  ext <;> simp

end IntegralPELDatum

end TauCeti
