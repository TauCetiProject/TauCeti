/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.RingTheory.MvPolynomial.FormInvariants
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PointSeparation
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Finite generation of the invariants of forms

Over a field `K` of characteristic `0`, the invariants of forms of degree `d` in `n` variables
under `SLₙ(K)` form a finitely generated algebra (Gordan, Hilbert). The proof identifies them with
the coinvariants of a comodule algebra over the coordinate Hopf algebra `O(SLₙ)` and applies
Tau Ceti's theorem of Hilbert and Nagata (`TauCeti.ComoduleAlgebra.finiteType_coinvariants`)
together with the linear reductivity of `SLₙ` in characteristic `0`
(`TauCeti.SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`).

* The forms of degree `d` are a subcomodule `TauCeti.SpecialLinear.forms K n d` of the polynomial
  functions on the standard representation of `SLₙ`, with the monomial basis. The polynomials in
  their coefficients are the polynomial functions on this comodule, a comodule algebra
  (`TauCeti.SpecialLinear.formsComoduleAlgebra`), on which a point `g` of `SLₙ(K)` acts by the
  substitution `TauCeti.formAction` of its matrix.
* Over an infinite field the points of `SLₙ(K)` detect the invariant vectors of a comodule
  (`TauCeti.SpecialLinear.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq`). Hence the
  coinvariants are exactly the polynomials fixed by every point of `SLₙ(K)`, that is, the
  invariants.

## Main definitions

* `TauCeti.SpecialLinear.forms K n d`: the forms of degree `d` in `n` variables, as a
  subcomodule.
* `TauCeti.SpecialLinear.formsBasis K n d`: their monomial basis.
* `TauCeti.SpecialLinear.formsComoduleAlgebra K n d`: the polynomials in the coefficients, as a
  comodule algebra over `O(SLₙ)`.

## Main results

* `TauCeti.SpecialLinear.basePointsRepresentation_formsComoduleAlgebra`: points act by
  `TauCeti.formAction`.
* `TauCeti.SpecialLinear.formInvariants_eq_coinvariants`: over an infinite field the invariants
  are the coinvariants.
* `TauCeti.fg_formInvariants`: finite generation in characteristic `0`.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., Springer, 2008, Corollary 4.4.1,
  p. 162.
* P. J. Olver, *Classical Invariant Theory*, Cambridge University Press, 1999, Theorem 2.42,
  p. 40.
* Adapted from B. Braams, `lean-POLY`, file `POLY/Invariants/FormInvariantsFG.lean`
  (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open WithConv MvPolynomial
open scoped TensorProduct

namespace TauCeti

namespace SpecialLinear

section CommRing

variable (K : Type*) [CommRing K] (n d : ℕ)

local notation "OSL" => coordinateHopfAlgebra K n

attribute [local instance] standardComodule polynomialComodule

/-- The forms of degree `d` in `n` variables, as a subcomodule of the polynomial functions on
the standard representation of `SLₙ`. -/
noncomputable def forms : Subcomodule K OSL (MvPolynomial (Fin n) K) :=
  Comodule.polynomialHomogeneousSubcomodule OSL (Pi.basisFun K (Fin n)) d

variable {K n d} in
/-- The forms of degree `d` are the homogeneous polynomials of degree `d`. -/
@[simp]
theorem mem_forms {f : MvPolynomial (Fin n) K} : f ∈ forms K n d ↔ f.IsHomogeneous d :=
  Comodule.mem_polynomialHomogeneousSubcomodule _

/-- The monomial basis of the forms of degree `d`, indexed by the exponents of degree `d`. -/
noncomputable def formsBasis : Module.Basis (FormIndex n d) K (forms K n d) :=
  .ofEquivFun
    { toFun v := formCoeffs K n d v
      map_add' v w := funext fun e ↦ by simp
      map_smul' c v := funext fun e ↦ by simp
      invFun c := ⟨formOf K n d c, mem_forms.2
        ((mem_homogeneousSubmodule _ _).1 (formOf_mem_homogeneousSubmodule c))⟩
      left_inv v := Subtype.ext (formOf_formCoeffs ((mem_homogeneousSubmodule _ _).2
        (mem_forms.1 v.property)))
      right_inv c := formCoeffs_formOf c }

/-- The coordinate functionals of the monomial basis are the coefficients. -/
theorem formsBasis_coord (e : FormIndex n d) :
    (formsBasis K n d).coord e =
      (lcoeff K e.val).comp (Subcomodule.subtype (forms K n d)).toLinearMap := by
  ext v
  simp [formsBasis]

/-- The monomial basis consists of the monomials. -/
theorem coe_formsBasis (e : FormIndex n d) :
    ((formsBasis K n d e : forms K n d) : MvPolynomial (Fin n) K) = monomial e.val 1 := by
  classical
  simp only [formsBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk', formOf_def]
  rw [Finset.sum_eq_single e (fun e' _ he' ↦ by rw [Pi.single_eq_of_ne he', map_zero])
    (fun h ↦ absurd (Finset.mem_univ e) h), Pi.single_eq_same]

variable {K n} in
/-- A point of `SLₙ(K)` acts on the polynomial functions on the standard representation by the
substitution of its inverse. -/
theorem basePointsRepresentation_polynomialComodule (g : WithConv (OSL →ₐ[K] K))
    (f : MvPolynomial (Fin n) K) :
    Comodule.basePointsRepresentation (MvPolynomial (Fin n) K) g f =
      linearSubst ((pointsMulEquiv (A := K) K n g)⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) f := by
  rw [Comodule.basePointsRepresentation_apply, ← algebraTensorAlgEquiv_self_apply,
    algebraTensorAlgEquiv_endOfPoint_polynomialComodule, linearSubst_eq_aeval]

variable {K n d} in
/-- A point of `SLₙ(K)` evaluated at the antipode of a matrix coefficient of the forms of
degree `d` is a coefficient of the substituted monomial. -/
private theorem apply_antipode_matrixCoefficient_formsBasis (g : WithConv (OSL →ₐ[K] K))
    (e e' : FormIndex n d) :
    g.ofConv (HopfAlgebra.antipode K (Comodule.matrixCoefficient (C := OSL)
      ((formsBasis K n d).coord e) (formsBasis K n d e'))) =
      (linearSubst (pointsMulEquiv (A := K) K n g : Matrix.SpecialLinearGroup (Fin n) K)
        (monomial e'.val 1)).coeff e.val := by
  rw [← WithConv.algHom_inv_apply, formsBasis_coord, ← Comodule.matrixCoefficient_map,
    Comodule.apply_matrixCoefficient, basePointsRepresentation_polynomialComodule, map_inv,
    inv_inv, lcoeff_apply, Subcomodule.subtype_apply, coe_formsBasis]

/-- The polynomials in the coefficients of forms of degree `d`, as a comodule algebra over
`O(SLₙ)`: the polynomial functions on the forms of degree `d`. -/
@[implicit_reducible]
noncomputable def formsComoduleAlgebra :
    ComoduleAlgebra K OSL (MvPolynomial (FormIndex n d) K) :=
  ComoduleAlgebra.polynomial OSL (formsBasis K n d)

variable {K n d} in
/-- A point of `SLₙ(K)` acts on the polynomials in the coefficients of forms of degree `d` by
`TauCeti.formAction` of its matrix. -/
theorem basePointsRepresentation_formsComoduleAlgebra (g : WithConv (OSL →ₐ[K] K))
    (P : MvPolynomial (FormIndex n d) K) :
    letI := formsComoduleAlgebra K n d
    Comodule.basePointsRepresentation (MvPolynomial (FormIndex n d) K) g P =
      formAction K n d (pointsMulEquiv (A := K) K n g : Matrix.SpecialLinearGroup (Fin n) K) P := by
  let _ := formsComoduleAlgebra K n d
  rw [Comodule.basePointsRepresentation_apply, ← algebraTensorAlgEquiv_self_apply,
    Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun e ↦ ?_) P
  rw [aeval_X, formAction_X]
  exact Finset.sum_congr rfl fun e' _ ↦ by rw [apply_antipode_matrixCoefficient_formsBasis]

end CommRing

variable (K : Type*) [Field K] (n d : ℕ)

local notation "OSL" => coordinateHopfAlgebra K n

attribute [local instance] standardComodule polynomialComodule

/-- **Invariants of forms as coinvariants.** Over an infinite field, the invariants of forms of
degree `d` in `n` variables are the coinvariants of the comodule algebra of polynomials in the
coefficients. -/
theorem formInvariants_eq_coinvariants [Infinite K] :
    letI := formsComoduleAlgebra K n d
    formInvariants K n d = ComoduleAlgebra.coinvariants K OSL (MvPolynomial (FormIndex n d) K) := by
  let _ := formsComoduleAlgebra K n d
  ext P
  rw [ComoduleAlgebra.mem_coinvariants, coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq,
    mem_formInvariants_iff_formAction]
  refine ⟨fun h g ↦ ?_, fun h N ↦ ?_⟩
  · rw [basePointsRepresentation_formsComoduleAlgebra, h]
  · obtain ⟨g, rfl⟩ := (pointsMulEquiv (A := K) K n).surjective N
    rw [← basePointsRepresentation_formsComoduleAlgebra, h]

end SpecialLinear

/-- **Hilbert's finiteness theorem for forms.** Over a field of characteristic `0`, the invariants
of forms of degree `d` in `n` variables under `SLₙ(K)` form a finitely generated algebra. -/
theorem fg_formInvariants (K : Type*) [Field K] [CharZero K] (n d : ℕ) :
    (formInvariants K n d).FG := by
  let _ := SpecialLinear.formsComoduleAlgebra K n d
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have hH : Coalgebra.IsLinearlyReductive K (SpecialLinear.coordinateHopfAlgebra K n) :=
    (linearlyReductiveCommHopfAlgProperty_iff K _).1
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)
  rw [SpecialLinear.formInvariants_eq_coinvariants, Subalgebra.fg_iff_finiteType]
  exact ComoduleAlgebra.finiteType_coinvariants hH

end TauCeti
