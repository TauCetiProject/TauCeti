/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Spanning
public import TauCeti.Algebra.NilHecke.Polynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Demazure.Independent
public import Mathlib.RingTheory.AlgebraTower
import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase

/-!
# The nilHecke basis and faithful polynomial representation

The presented nilHecke algebra is free as a left module over its dot-polynomial ring, with
basis the reduced crossing products `dPerm w`. Combining this with the polynomial monomial
basis gives the coefficient-ring basis `x^a dPerm w`. The polynomial representation is
faithful over every commutative ring, including rings with zero divisors. Consequently the
crossing of the longest permutation is a left multiple of every crossing.

The polynomial scalar action is left multiplication through `polynomialMap`. It is a module
action: dot polynomials need not be central in the nilHecke algebra.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke basis and faithful polynomial action.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A reduced crossing product acts by its permutation divided difference. -/
@[simp]
theorem polynomialRepresentation_dPerm (w : Equiv.Perm (Fin n)) :
    polynomialRepresentation R n (dPerm w) = demazurePerm R w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [dPerm_wordProd ω hω, demazurePerm_wordProd R hω, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, polynomialRepresentation_d]
  congr 1 <;> apply Fin.ext <;> simp

private def polynomialActionLinear : NilHeckeAlgebra R n →ₗ[MvPolynomial (Fin n) R]
    (MvPolynomial (Fin n) R → MvPolynomial (Fin n) R) where
  toFun a := polynomialRepresentation R n a
  map_add' a b := by funext f; simp
  map_smul' p a := by
    funext f
    simp [polynomial_smul_def, map_mul, mul_apply_eq_comp]

private theorem linearIndependent_polynomialActionLinear_dPerm :
    LinearIndependent (MvPolynomial (Fin n) R)
      (polynomialActionLinear ∘ dPerm (R := R) (n := n)) := by
  simpa only [Function.comp_def, polynomialActionLinear, LinearMap.coe_mk,
    AddHom.coe_mk, polynomialRepresentation_dPerm] using
    (linearIndependent_demazurePerm (R := R) (n := n))

/-- Reduced crossing products are independent over the dot-polynomial ring. -/
theorem linearIndependent_dPerm :
    LinearIndependent (MvPolynomial (Fin n) R) (dPerm (R := R) (n := n)) :=
  LinearIndependent.of_comp polynomialActionLinear linearIndependent_polynomialActionLinear_dPerm

/-- Dot-polynomial multiples of reduced crossing products span the presented algebra. -/
theorem span_range_dPerm_polynomial :
    Submodule.span (MvPolynomial (Fin n) R) (Set.range (dPerm (R := R) (n := n))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun a => ?_
  have ha : a ∈ Submodule.span (Algebra.adjoin R (Set.range (x (R := R) (n := n))))
      (Set.range dPerm) := by rw [span_range_dPerm]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ha
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have hc : c.val ∈ (polynomialMap R n).range := by
      rw [range_polynomialMap]
      exact c.property
    obtain ⟨p, hp⟩ := (AlgHom.mem_range (polynomialMap R n)).mp hc
    simpa only [polynomial_smul_def, Subalgebra.smul_def, smul_eq_mul, hp] using
      (Submodule.span (MvPolynomial (Fin n) R) (Set.range (dPerm (R := R) (n := n)))).smul_mem p ha

/-- The polynomial-module nilHecke basis consists of the reduced crossing products. -/
def polynomialBasis : Module.Basis (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) R)
    (NilHeckeAlgebra R n) :=
  Module.Basis.mk linearIndependent_dPerm (by rw [span_range_dPerm_polynomial])

/-- The vector of the polynomial-module basis is the corresponding reduced crossing product. -/
@[simp]
theorem polynomialBasis_apply (w : Equiv.Perm (Fin n)) :
    polynomialBasis (R := R) w = dPerm w :=
  Module.Basis.mk_apply _ _ w

/-- The coefficient-ring nilHecke basis is indexed by exponent vectors and permutations. -/
def basis : Module.Basis ((Fin n →₀ ℕ) × Equiv.Perm (Fin n)) R (NilHeckeAlgebra R n) :=
  (MvPolynomial.basisMonomials (Fin n) R).smulTower polynomialBasis

/-- A nilHecke basis vector is a dot monomial followed by a reduced crossing product. -/
@[simp]
theorem basis_apply (a : Fin n →₀ ℕ) (w : Equiv.Perm (Fin n)) :
    basis (R := R) (a, w) = polynomialMap R n (monomial a 1) * dPerm w := by
  simp [basis, polynomial_smul_def, MvPolynomial.coe_basisMonomials]

/-- The presented nilHecke algebra is free over its coefficient ring. -/
instance : Module.Free R (NilHeckeAlgebra R n) := .of_basis basis

/-- The presented nilHecke algebra is free over its dot-polynomial ring. -/
instance : Module.Free (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
  .of_basis polynomialBasis

/-- The nilHecke algebra is finite as a left module over its dot-polynomial ring. -/
instance : Module.Finite (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
  .of_basis polynomialBasis

/-- The polynomial representation of the presented nilHecke algebra is faithful. -/
theorem polynomialRepresentation_injective : Function.Injective (polynomialRepresentation R n) := by
  have hli : LinearIndependent (MvPolynomial (Fin n) R)
      (polynomialActionLinear ∘ polynomialBasis (R := R) (n := n)) := by
    simpa only [Function.comp_def, polynomialBasis_apply] using
      (linearIndependent_polynomialActionLinear_dPerm (R := R) (n := n))
  have hinj := LinearMap.injective_of_linearIndependent polynomialBasis.span_eq hli
  intro a b hab
  exact hinj (by simpa only [polynomialActionLinear, LinearMap.coe_mk, AddHom.coe_mk]
    using congrArg DFunLike.coe hab)

/-- The crossing of the longest permutation is a left multiple of every crossing. -/
theorem dPerm_revPerm_eq_mul (r : Fin (n - 1)) :
    (dPerm Fin.revPerm : NilHeckeAlgebra R n) =
      dPerm (Fin.revPerm * BraidGroup.transposition r) * d r := by
  apply polynomialRepresentation_injective
  rw [← dPerm_transposition, map_mul]
  simp only [polynomialRepresentation_dPerm, demazurePerm_transposition]
  exact demazurePerm_revPerm_eq_mul r

end TauCeti.NilHeckeAlgebra
