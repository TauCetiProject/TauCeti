/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.SymmetricPower.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Matrix coefficients of the symmetric powers of the standard representation

Let `b = (Pi.basisFun R (Fin n)).symmetricPower d` be the basis of `Symᵈ(Rⁿ)` by the pure
symmetric tensors of standard basis vectors, indexed by the unordered `d`-tuples `s` of indices.
Multiplying out (`TauCeti.symPowerRepEquivPolynomialRep`) sends the basis vector at `s` to the
monomial `Xˢ` with exponent vector `Multiset.toFinsupp s`, so the coordinates of a symmetric tensor
are coefficients of a form, and the matrix coefficients of `g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)` are
the coefficients of the substituted monomials `Xᵗ(g)`: polynomials with integer coefficients in
the entries of `g`.

Two consequences make the symmetric powers *integral* and *continuous*. A ring homomorphism
`f : R → S` maps the matrix of `g` on `Symᵈ(Rⁿ)` to the matrix of `f(g)` on `Symᵈ(Sⁿ)`; for
`ℤ_p → K` this says that `GL_n(ℤ_p)` preserves the lattice `Symᵈ(ℤ_pⁿ)` of `Symᵈ(Kⁿ)`. And over a
topological ring the matrix of `g` depends continuously on `g`.

## Main results

* `TauCeti.toMatrix_symPowerRep`: the matrix of `g` on the symmetric power is
  `Matrix.symmetricPower g d`, so that `Matrix.symmetricPower_map` changes the coefficient ring.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun`: the basis vector at `s`
  multiplies out to the monomial with exponent vector `Multiset.toFinsupp s`.
* `TauCeti.coeff_symPowerRepEquivPolynomialRep`: the coordinate of a symmetric tensor at `s` is
  the coefficient of that monomial.
* `Matrix.symmetricPower_apply_eq_coeff_polynomialAction`: the entries of
  `Matrix.symmetricPower g d` are the coefficients of the substituted monomials.
* `Matrix.continuous_symmetricPower`: over a topological semiring `Matrix.symmetricPower g d` is
  continuous in `g`.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

/-- **The matrix of `g ∈ GL_n(R)` acting on `Symᵈ(Rⁿ)`**, in the basis of pure symmetric tensors of
standard basis vectors, is the symmetric power `Matrix.symmetricPower g d`. -/
theorem toMatrix_symPowerRep {R : Type*} [CommSemiring R] {n d : ℕ} (g : GL (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) =
      (g : Matrix (Fin n) (Fin n) R).symmetricPower d := by
  rw [Representation.symmetricPower_apply, stdRep_apply, symmetricPower_def]

variable {R : Type} [CommRing R] {n d : ℕ}

/-- The basis vector of `Symᵈ(Rⁿ)` indexed by an unordered `d`-tuple `s` of indices multiplies out
to the monomial with exponent vector `Multiset.toFinsupp s`, the product of the variables listed
by `s`. -/
theorem coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d ((Pi.basisFun R (Fin n)).symmetricPower d s) :
        MvPolynomial (Fin n) R) =
      monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1 := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  simp only [Pi.basisFun_apply, coe_symPowerRepEquivPolynomialRep_tprod_single, Sym.coe_ofFn,
    ← Fin.univ_val_map, ← prod_map_X_eq_monomial, Multiset.map_map, Finset.prod_eq_multiset_prod,
    Function.comp_def]

/-- **The coordinates of a symmetric tensor are coefficients of a form.** The coordinate at `s`
of `x ∈ Symᵈ(Rⁿ)` in the basis `(Pi.basisFun R (Fin n)).symmetricPower d` is the coefficient,
in the form that `x` multiplies out to, of the monomial with exponent vector
`Multiset.toFinsupp s`. -/
theorem coeff_symPowerRepEquivPolynomialRep (x : Sym[R]^d(Fin n → R)) (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d x : MvPolynomial (Fin n) R).coeff
        (Multiset.toFinsupp (s : Multiset (Fin n))) =
      ((Pi.basisFun R (Fin n)).symmetricPower d).repr x s := by
  classical
  let b := (Pi.basisFun R (Fin n)).symmetricPower d
  let L : Sym[R]^d(Fin n → R) →ₗ[R] R := (lcoeff R (Multiset.toFinsupp (s : Multiset (Fin n)))).comp
    ((Submodule.subtype _).comp (symPowerRepEquivPolynomialRep R n d).toLinearMap)
  have hL : L = b.coord s := b.ext fun t ↦ by
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Representation.Equiv.coe_toLinearMap,
      Submodule.coe_subtype, coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun,
      lcoeff_apply, coeff_monomial, Module.Basis.coord_apply, b, Module.Basis.repr_self,
      Finsupp.single_apply, Multiset.toFinsupp.injective.eq_iff, Sym.coe_inj]
  exact LinearMap.congr_fun hL x

/-- **The entries of a symmetric power are coefficients of substituted monomials.** The entry at
`(s, t)` of the `d`-th symmetric power of a square matrix `A`, which for `A ∈ GL_n(R)` is a matrix
coefficient of `Symᵈ(Rⁿ)`, is the coefficient of `Xˢ` in `Xᵗ(A)`, the monomial `Xᵗ` with the
standard vectors substituted by their images under `A`, where `Xˢ` and `Xᵗ` are the monomials with
exponent vectors `Multiset.toFinsupp s` and `Multiset.toFinsupp t`. -/
theorem _root_.Matrix.symmetricPower_apply_eq_coeff_polynomialAction {R σ : Type*} [CommSemiring R]
    [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) {d : ℕ} (s t : Sym σ d) :
    A.symmetricPower d s t =
      (polynomialAction A (monomial (Multiset.toFinsupp (t : Multiset σ)) 1)).coeff
        (Multiset.toFinsupp (s : Multiset σ)) := by
  have hX (p : Fin d → σ) :
      monomial (Multiset.toFinsupp (Sym.ofFn p : Multiset σ)) (1 : R) = ∏ i, X (p i) := by
    rw [← prod_map_X_eq_monomial]
    simp [List.prod_ofFn]
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  -- Multiply out `∏ i, ∑ j, A j (q i) * X j`; the terms with the monomial `Xˢ` are those of the
  -- orderings of `s`.
  simp only [symmetricPower_apply_ofFn, hX, map_prod, polynomialAction_X, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← map_prod, coeff_C_mul, ← hX, coeff_monomial]
  simp [Multiset.toFinsupp.injective.eq_iff, -Sym.coe_ofFn, eq_comm]

/-- **Symmetric powers of matrices are continuous.** Over a topological semiring the symmetric power
`A.symmetricPower d` depends continuously on `A`: its entries are polynomials in those of `A`. -/
@[fun_prop]
theorem _root_.Matrix.continuous_symmetricPower {R ι κ : Type*} [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [Finite ι] [Fintype κ] [DecidableEq κ] (d : ℕ) :
    Continuous fun A : Matrix ι κ R ↦ A.symmetricPower d := by
  classical
  have := Fintype.ofFinite ι
  refine continuous_matrix fun s t ↦ ?_
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  simp only [symmetricPower_apply_ofFn]
  fun_prop

end TauCeti
