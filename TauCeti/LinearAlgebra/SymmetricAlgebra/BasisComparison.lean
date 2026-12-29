/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.Data.Sym.NatCard
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Sym.Card
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Homogeneous symmetric polynomials in a basis

A basis identifies a symmetric algebra with a multivariate polynomial ring. The augmentation
becomes the constant coefficient in these coordinates. This file records that
the equivalence sends a generator to the linear form with the same coordinates, and that it carries
each homogeneous submodule of the symmetric algebra to the corresponding total-degree submodule of
the polynomial ring. A linear map permuting basis vectors, such as a permutation representation,
acts on the polynomial ring by renaming variables, and in finite bases every linear map acts by the
linear substitution given by its matrix. The generators of basis vectors behave like
variables: they are nonzerodivisors, and a power of one of them divides a product with a power of
another only through the remaining factor. Changes between two chosen bases substitute each
variable by its finite coordinate sum. The general two-basis comparison applies to any module;
the Finsupp specialization also retains an arbitrary unchanged index type.

## Main results

* `Module.Basis.equivMvPolynomial_symm_eq_aeval`: the comparison of any two bases is
  evaluation at the new coordinate linear forms on all polynomials.
* `Module.Basis.changeOfBasisLinearForm_apply`: the change-of-basis linear form is its finite
  coordinate sum.
* `Module.Basis.equivMvPolynomial_finsuppBasis_symm_X`,
  `Module.Basis.equivMvPolynomial_finsuppBasis_symm_eq_aeval`: changing chosen-basis
  polynomial coordinates evaluates at the new linear forms on generators and all states.

* `SymmetricAlgebra.equivMvPolynomial_ι`: the basis-induced equivalence sends the generator of `x`
  to the linear form `∑ᵢ (b.repr x i) Xᵢ`. For the standard basis of `ι →₀ R` it sends
  `single i 1` to `Xᵢ` (`SymmetricAlgebra.equivMvPolynomial_basisSingleOne_ι_single`).
* `map_homogeneousSubmodule_equivMvPolynomial`: the basis-induced equivalence carries the degree
  `n` part of a symmetric algebra to the degree `n` part of a multivariate polynomial ring.
* `SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff`: the degreewise form of that comparison.
* `SymmetricAlgebra.equivMvPolynomialGraded`, `SymmetricAlgebra.equivMvPolynomialSymmGraded`: the
  equivalence and its inverse as graded ring homomorphisms.
* `Module.Basis.equivMvPolynomial_symmetricAlgebra_apply`: the basis-induced equivalence sends the
  basis vector `b.symmetricAlgebra d` to the monomial `xᵈ`; these basis vectors are homogeneous of
  degree `d.degree` and multiply by adding exponents.
* `Module.Basis.symmetricAlgebra_eq_prod`: the basis vector `b.symmetricAlgebra d` is the monomial
  `∏ᵢ (b i) ^ d i` in the generators of the basis vectors.
* `SymmetricAlgebra.equivMvPolynomial_map`: a linear map carrying basis vectors to basis vectors
  acts on the polynomial rings by renaming variables.
* `SymmetricAlgebra.equivMvPolynomial_map_eq_aeval`: in arbitrary bases, a linear map acts on
  polynomial coordinates by evaluation at the coordinate linear forms of its images.
* `SymmetricAlgebra.equivMvPolynomial_map_eq_polynomialAction_toMatrix`: in finite bases with a
  common index type, a linear map acts on the polynomial rings by the substitution of standard
  vectors by its matrix.
* `Module.Basis.symmetricAlgebra_reindex`: reindexing a basis reindexes the monomial basis of the
  symmetric algebra along the induced map on exponent vectors.
* `SymmetricAlgebra.isRegular_ι_basis`: the generators of basis vectors are nonzerodivisors.
* `SymmetricAlgebra.ι_basis_pow_dvd_ι_basis_pow_mul_iff`: for distinct basis vectors `b i` and
  `b j`, a power of `b i` divides a power of `b j` times `a` exactly when it divides `a`.
* `Sym.equivFinsuppDegree`: degree-`n` multisets are exponent vectors of total degree `n`.
* `Module.Basis.symmetricAlgebraHomogeneous`: the monomial basis of a homogeneous component of a
  symmetric algebra induced by a basis of the generating module.
* `Module.Basis.coe_symmetricAlgebraHomogeneous_apply`: the monomial basis vector indexed by a
  multiset of basis indices is the product of the corresponding generators.
* `TauCeti.SymmetricAlgebra.instModuleFreeHomogeneousSubmodule`,
  `TauCeti.SymmetricAlgebra.instModuleFiniteHomogeneousSubmodule`: the homogeneous components of
  the symmetric algebra of a finite free module are finite free.
* `TauCeti.SymmetricAlgebra.finrank_homogeneousSubmodule`: the rank of its degree-`n` component
  is `(Module.finrank R M).multichoose n`.
-/

public section

namespace TauCeti.SymmetricAlgebra

open Module

universe u v w

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

variable {R M} in
/-- The algebra equivalence induced by a basis sends the generator of `x` to the linear form with
the coordinates of `x`. -/
@[simp]
theorem _root_.SymmetricAlgebra.equivMvPolynomial_ι {ι : Type w} (b : Basis ι R M) (x : M) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R M x) =
      b.constr R MvPolynomial.X x := by
  have : (SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ SymmetricAlgebra.ι R M =
      b.constr R MvPolynomial.X := b.ext fun i ↦ by simp
  exact LinearMap.congr_fun this x

variable {R} in
/-- The algebra equivalence induced by the standard basis of `ι →₀ R` sends the generator of the
basis vector `single i 1` to the variable `X i`. It has high priority so that `simp` uses it before
the general `SymmetricAlgebra.equivMvPolynomial_ι`. -/
@[simp high]
theorem _root_.SymmetricAlgebra.equivMvPolynomial_basisSingleOne_ι_single {ι : Type*} (i : ι) :
    SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
        (SymmetricAlgebra.ι R (ι →₀ R) (Finsupp.single i 1)) = MvPolynomial.X i := by
  rw [← congrFun Finsupp.coe_basisSingleOne i, SymmetricAlgebra.equivMvPolynomial_ι_apply]

variable {R M} in
/-- In the polynomial coordinates induced by a basis, the augmentation of the symmetric algebra
is the constant coefficient. -/
@[simp]
theorem _root_.Module.Basis.algebraMapInv_equivMvPolynomial_symm {ι : Type w}
    (b : Basis ι R M) (p : MvPolynomial ι R) :
    SymmetricAlgebra.algebraMapInv ((SymmetricAlgebra.equivMvPolynomial b).symm p) =
      MvPolynomial.constantCoeff p := by
  have h := MvPolynomial.aeval_unique (SymmetricAlgebra.algebraMapInv.comp
    (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom)
  simpa [Function.comp_def, SymmetricAlgebra.algebraMapInv_ι] using AlgHom.congr_fun h p

/-- The algebra equivalence induced by a basis preserves homogeneous degree. -/
@[simp]
theorem map_homogeneousSubmodule_equivMvPolynomial {ι : Type w} (b : Basis ι R M) (n : ℕ) :
    (homogeneousSubmodule R M n).map
        (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.homogeneousSubmodule ι R n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, ← AlgEquiv.toLinearEquiv_toLinearMap,
    ← AlgEquiv.toAlgHom_toLinearMap,
    Submodule.map_pow (LinearMap.range (SymmetricAlgebra.ι R M))
      (SymmetricAlgebra.equivMvPolynomial b).toAlgHom n]
  congr 1
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, LinearMap.range_eq_map, ← b.span_eq,
    Submodule.map_span, Submodule.map_span, ← Set.image_comp, ← Set.range_comp]
  simp only [Function.comp_def, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- An element of a symmetric algebra is homogeneous of degree `n` exactly when its image under
the polynomial equivalence induced by a basis is. -/
@[simp]
theorem _root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff {ι : Type w}
    (b : Basis ι R M) (n : ℕ) (p : SymmetricAlgebra R M) :
    (SymmetricAlgebra.equivMvPolynomial b p).IsHomogeneous n ↔ p ∈ homogeneousSubmodule R M n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, ← map_homogeneousSubmodule_equivMvPolynomial R M b n,
    Submodule.mem_map_equiv (e := (SymmetricAlgebra.equivMvPolynomial b).toLinearEquiv)]
  simp

variable {R M} in
/-- The preimage of a polynomial homogeneous of degree `n` under the polynomial equivalence induced
by a basis is homogeneous of degree `n`. -/
theorem _root_.SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule {ι : Type w}
    (b : Basis ι R M) {n : ℕ} {p : MvPolynomial ι R} (hp : p.IsHomogeneous n) :
    (SymmetricAlgebra.equivMvPolynomial b).symm p ∈ homogeneousSubmodule R M n := by
  rwa [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b, AlgEquiv.apply_symm_apply]

variable {R M} in
/-- The polynomial equivalence induced by a basis, as a graded ring homomorphism from the symmetric
algebra to the polynomial ring graded by total degree. -/
noncomputable def _root_.SymmetricAlgebra.equivMvPolynomialGraded {ι : Type w} (b : Basis ι R M) :
    homogeneousSubmodule R M →+*ᵍ MvPolynomial.homogeneousSubmodule ι R where
  __ := (SymmetricAlgebra.equivMvPolynomial b).toRingHom
  map_mem ha := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).mpr ha)

variable {R M} in
/-- The graded form of the polynomial equivalence has the same value as the equivalence. -/
@[simp]
theorem _root_.SymmetricAlgebra.equivMvPolynomialGraded_apply {ι : Type w} (b : Basis ι R M)
    (a : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomialGraded b a = SymmetricAlgebra.equivMvPolynomial b a :=
  (rfl)

variable {R M} in
/-- The inverse of the polynomial equivalence induced by a basis, as a graded ring homomorphism
from the polynomial ring graded by total degree to the symmetric algebra. -/
noncomputable def _root_.SymmetricAlgebra.equivMvPolynomialSymmGraded {ι : Type w}
    (b : Basis ι R M) :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ homogeneousSubmodule R M where
  __ := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
  map_mem hp := SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule b
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)

variable {R M} in
/-- The graded form of the inverse polynomial equivalence has the same value as the inverse. -/
@[simp]
theorem _root_.SymmetricAlgebra.equivMvPolynomialSymmGraded_apply {ι : Type w} (b : Basis ι R M)
    (p : MvPolynomial ι R) :
    SymmetricAlgebra.equivMvPolynomialSymmGraded b p =
      (SymmetricAlgebra.equivMvPolynomial b).symm p :=
  (rfl)

variable {R M} in
/-- Under the polynomial equivalence induced by `b`, the basis vector `b.symmetricAlgebra d` is the
monomial `xᵈ`. -/
@[simp]
theorem _root_.Module.Basis.equivMvPolynomial_symmetricAlgebra_apply {ι : Type w}
    (b : Basis ι R M) (d : ι →₀ ℕ) :
    SymmetricAlgebra.equivMvPolynomial b (b.symmetricAlgebra d) = MvPolynomial.monomial d 1 := by
  simp [Basis.symmetricAlgebra]

variable {R M} in
/-- The basis vector `b.symmetricAlgebra d` is homogeneous of degree `d.degree`. -/
theorem _root_.Module.Basis.symmetricAlgebra_mem_homogeneousSubmodule {ι : Type w}
    (b : Basis ι R M) (d : ι →₀ ℕ) : b.symmetricAlgebra d ∈ homogeneousSubmodule R M d.degree :=
  (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).1 (by
    simpa using MvPolynomial.isHomogeneous_monomial (1 : R) rfl)

variable {R M} in
/-- The basis vectors `b.symmetricAlgebra d` multiply by adding exponents. -/
theorem _root_.Module.Basis.symmetricAlgebra_add {ι : Type w} (b : Basis ι R M)
    (d d' : ι →₀ ℕ) :
    b.symmetricAlgebra (d + d') = b.symmetricAlgebra d * b.symmetricAlgebra d' :=
  (SymmetricAlgebra.equivMvPolynomial b).injective <| by
    simp [MvPolynomial.monomial_mul_monomial]

variable {R M} in
/-- A power of the basis vector `b.symmetricAlgebra d` multiplies its exponent. -/
theorem _root_.Module.Basis.symmetricAlgebra_pow {ι : Type w} (b : Basis ι R M)
    (d : ι →₀ ℕ) (k : ℕ) :
    b.symmetricAlgebra d ^ k = b.symmetricAlgebra (k • d) :=
  (SymmetricAlgebra.equivMvPolynomial b).injective <| by
    simp [MvPolynomial.monomial_pow]

variable {R M} in
/-- The basis vector `b.symmetricAlgebra d` is the monomial `∏ᵢ (b i) ^ d i` in the generators of
the basis vectors. The algebra is commutative, so no order on `ι` is needed; for an ordered index
type, `Multiset.prod_map_sort` rewrites it as a product over the sorted support, the form of
`Module.Basis.exteriorAlgebra_eq_prod_map_sort`. -/
theorem _root_.Module.Basis.symmetricAlgebra_eq_prod {ι : Type w} (b : Basis ι R M)
    (d : ι →₀ ℕ) :
    b.symmetricAlgebra d = d.prod fun i k ↦ SymmetricAlgebra.ι R M (b i) ^ k := by
  simp [Basis.symmetricAlgebra, MvPolynomial.monomial_eq, map_finsuppProd]

/-- The restriction of the polynomial equivalence induced by `b` to homogeneous components. -/
noncomputable def homogeneousSubmoduleEquivMvPolynomial {ι : Type w} (b : Basis ι R M) (n : ℕ) :
    homogeneousSubmodule R M n ≃ₗ[R] MvPolynomial.homogeneousSubmodule ι R n :=
  (Submodule.equivMapOfInjective (SymmetricAlgebra.equivMvPolynomial b).toLinearMap
      (SymmetricAlgebra.equivMvPolynomial b).injective _).trans
    (LinearEquiv.ofEq _ _ (map_homogeneousSubmodule_equivMvPolynomial R M b n))

/-- The homogeneous-component equivalence is the restriction of
`SymmetricAlgebra.equivMvPolynomial`. -/
@[simp]
theorem coe_homogeneousSubmoduleEquivMvPolynomial_apply {ι : Type w} (b : Basis ι R M)
    (n : ℕ) (x : homogeneousSubmodule R M n) :
    ((homogeneousSubmoduleEquivMvPolynomial R M b n x :
      MvPolynomial.homogeneousSubmodule ι R n) : MvPolynomial ι R) =
        SymmetricAlgebra.equivMvPolynomial b x := by
  rfl

/-- Degree-`n` multisets of basis indices are equivalent to exponent vectors of total degree
`n`. -/
noncomputable def _root_.Sym.equivFinsuppDegree (ι : Type w) (n : ℕ) :
    Sym ι n ≃ {d : ι →₀ ℕ // d.degree = n} := by
  classical
  exact (Sym.equivNatSum ι n).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun d => by
      simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Function.id_def]))

/-- The exponent vector of a degree-`n` multiset is its multiplicity function. -/
@[simp]
theorem _root_.Sym.coe_equivFinsuppDegree_apply {ι : Type w} [DecidableEq ι] (n : ℕ)
    (s : Sym ι n) :
    ((Sym.equivFinsuppDegree ι n s : {d : ι →₀ ℕ // d.degree = n}) : ι →₀ ℕ) =
      Multiset.toFinsupp (s : Multiset ι) := by
  ext i
  -- `Sym.equivFinsuppDegree` is built with classical decidable equality.
  simp only [Sym.equivFinsuppDegree, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Sym.coe_equivNatSum_apply_apply, Equiv.refl_apply, Multiset.toFinsupp_apply]
  convert rfl

variable {R M} in
/-- A basis of a module induces the monomial basis on each homogeneous component of its
symmetric algebra. The basis vectors are indexed by degree-`n` multisets of basis indices. -/
noncomputable def _root_.Module.Basis.symmetricAlgebraHomogeneous {ι : Type w}
    (b : Basis ι R M) (n : ℕ) :
    Basis (Sym ι n) R (homogeneousSubmodule R M n) := by
  exact ((TauCeti.homogeneousMonomialBasis (R := R) n).map
    (homogeneousSubmoduleEquivMvPolynomial R M b n).symm).reindex
      (Sym.equivFinsuppDegree ι n).symm

/-- Under the polynomial equivalence, a homogeneous symmetric-algebra basis vector is the
corresponding monomial. -/
@[simp]
theorem equivMvPolynomial_symmetricAlgebraHomogeneous_apply {ι : Type w}
    (b : Basis ι R M) (n : ℕ)
    (d : Sym ι n) :
    SymmetricAlgebra.equivMvPolynomial b
        (Module.Basis.symmetricAlgebraHomogeneous b n d : SymmetricAlgebra R M) =
      MvPolynomial.monomial (Sym.equivFinsuppDegree ι n d).val 1 := by
  classical
  rw [← coe_homogeneousSubmoduleEquivMvPolynomial_apply R M b n]
  simp [Module.Basis.symmetricAlgebraHomogeneous]

variable {R M} in
/-- The monomial basis vector of `Symⁿ M` indexed by a degree-`n` multiset `s` of basis indices
is the product of the generators `ι (b i)` for `i ∈ s`, counted with multiplicity. -/
theorem _root_.Module.Basis.coe_symmetricAlgebraHomogeneous_apply {ι : Type w}
    (b : Basis ι R M) (n : ℕ) (s : Sym ι n) :
    (b.symmetricAlgebraHomogeneous n s : SymmetricAlgebra R M) =
      ((s : Multiset ι).map fun i ↦ SymmetricAlgebra.ι R M (b i)).prod := by
  classical
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  rw [equivMvPolynomial_symmetricAlgebraHomogeneous_apply, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rw [TauCeti.prod_map_X_eq_monomial, Sym.coe_equivFinsuppDegree_apply]

variable {R M} in
/-- In arbitrary bases `b` of `M` and `c` of `N`, the algebra map of a linear map `f` acts on
polynomial coordinates by substituting the coordinate linear form of `f (b i)` for each variable.
The bases may have different, infinite index types. -/
theorem _root_.SymmetricAlgebra.equivMvPolynomial_map_eq_aeval
    {N : Type*} [AddCommMonoid N] [Module R N] {ι κ : Type*}
    (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.map R f x) =
      MvPolynomial.aeval (fun i ↦ c.constr R MvPolynomial.X (f (b i)))
        (SymmetricAlgebra.equivMvPolynomial b x) := by
  have : (SymmetricAlgebra.equivMvPolynomial c).toAlgHom.comp (SymmetricAlgebra.map R f) =
      (MvPolynomial.aeval (fun i ↦ c.constr R MvPolynomial.X (f (b i)))).comp
        (SymmetricAlgebra.equivMvPolynomial b).toAlgHom :=
    SymmetricAlgebra.algHom_ext <| b.ext fun i ↦ by simp
  exact AlgHom.congr_fun this x

variable {R M} in
/-- A linear map carrying each basis vector `b i` to a basis vector `c (e i)` acts on the
polynomial rings of the two bases by renaming the variables along `e`. -/
theorem _root_.SymmetricAlgebra.equivMvPolynomial_map {N : Type*} [AddCommMonoid N] [Module R N]
    {ι κ : Type*} (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) (e : ι → κ)
    (h : ∀ i, f (b i) = c (e i)) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.map R f x) =
      MvPolynomial.rename e (SymmetricAlgebra.equivMvPolynomial b x) := by
  rw [SymmetricAlgebra.equivMvPolynomial_map_eq_aeval b c f, MvPolynomial.rename_eq_aeval]
  simp [h, Function.comp_def]

variable {R M} in
/-- In the polynomial coordinates of finite bases `b` of `M` and `c` of `N` with the same index
type, the algebra map of a linear map `f : M →ₗ[R] N` is the substitution of standard vectors by
the matrix of `f` in `b` and `c`: the variable `Xⱼ` goes to `∑ᵢ (toMatrix b c f)ᵢⱼ Xᵢ`, the
coordinates of `f (b j)` in `c`. -/
theorem _root_.SymmetricAlgebra.equivMvPolynomial_map_eq_polynomialAction_toMatrix
    {N : Type*} [AddCommMonoid N] [Module R N] {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) (c : Basis ι R N) (f : M →ₗ[R] N) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.map R f x) =
      polynomialAction (LinearMap.toMatrix b c f) (SymmetricAlgebra.equivMvPolynomial b x) := by
  rw [SymmetricAlgebra.equivMvPolynomial_map_eq_aeval b c f]
  congr 1
  ext j
  simp [polynomialAction_X, LinearMap.toMatrix_apply, Basis.constr_apply_fintype,
    MvPolynomial.smul_eq_C_mul]

variable {R M} in
/-- The monomial basis of the symmetric algebra of a reindexed basis is the monomial basis of the
original basis, reindexed on exponent vectors. -/
theorem _root_.Module.Basis.symmetricAlgebra_reindex {ι κ : Type*} (b : Basis ι R M)
    (e : ι ≃ κ) :
    (b.reindex e).symmetricAlgebra = b.symmetricAlgebra.reindex (Finsupp.equivCongrLeft e) := by
  refine Basis.eq_of_apply_eq fun d ↦
    (SymmetricAlgebra.equivMvPolynomial (b.reindex e)).injective ?_
  have h := SymmetricAlgebra.equivMvPolynomial_map b (b.reindex e) LinearMap.id e (by simp)
    (b.symmetricAlgebra ((Finsupp.equivCongrLeft e).symm d))
  rw [SymmetricAlgebra.map_id, AlgHom.id_apply] at h
  rw [Module.Basis.equivMvPolynomial_symmetricAlgebra_apply, Basis.reindex_apply, h]
  simp [MvPolynomial.rename_monomial, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]

variable {R M} in
/-- The generator of a basis vector is a nonzerodivisor in the symmetric algebra: the polynomial
equivalence induced by the basis sends it to a variable. -/
theorem _root_.SymmetricAlgebra.isRegular_ι_basis {ι : Type w} (b : Basis ι R M) (i : ι) :
    IsRegular (SymmetricAlgebra.ι R M (b i)) := by
  refine (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun a a' h ↦ ?_
  refine (SymmetricAlgebra.equivMvPolynomial b).injective
    ((MvPolynomial.isRegular_X (n := i)).left ?_)
  simpa using congrArg (SymmetricAlgebra.equivMvPolynomial b) h

variable {R M} in
/-- For distinct basis vectors `b i` and `b j`, a power of the generator of `b i` divides the
product of a power of the generator of `b j` with `a` exactly when it divides `a`. -/
theorem _root_.SymmetricAlgebra.ι_basis_pow_dvd_ι_basis_pow_mul_iff {ι : Type w}
    (b : Basis ι R M) {i j : ι} (hij : i ≠ j) {k l : ℕ} {a : SymmetricAlgebra R M} :
    SymmetricAlgebra.ι R M (b i) ^ k ∣ SymmetricAlgebra.ι R M (b j) ^ l * a ↔
      SymmetricAlgebra.ι R M (b i) ^ k ∣ a := by
  rw [← map_dvd_iff (SymmetricAlgebra.equivMvPolynomial b),
    ← map_dvd_iff (SymmetricAlgebra.equivMvPolynomial b)]
  simpa using MvPolynomial.X_pow_dvd_X_pow_mul_iff hij

section Semilinear

variable {S : Type*} [CommSemiring S] {N : Type*} [AddCommMonoid N] [Module S N]
  {φ : R →+* S}

/-- A semilinear map carrying one basis to another acts on their symmetric algebras by applying
the scalar homomorphism to polynomial coefficients. -/
theorem _root_.SymmetricAlgebra.equivMvPolynomial_mapₛₗ {ι : Type w}
    (b : Basis ι R M) (c : Basis ι S N)
    (f : M →ₛₗ[φ] N) (h : ∀ i, f (b i) = c i) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.mapₛₗ f x) =
      MvPolynomial.map φ (SymmetricAlgebra.equivMvPolynomial b x) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
      rw [SymmetricAlgebra.mapₛₗ_ι, SymmetricAlgebra.equivMvPolynomial_ι,
        SymmetricAlgebra.equivMvPolynomial_ι]
      let lhs : M →ₛₗ[φ] MvPolynomial ι S :=
        { toFun := fun y ↦ c.constr S MvPolynomial.X (f y)
          map_add' := fun y z ↦ by simp
          map_smul' := fun r y ↦ by simp }
      let rhs : M →ₛₗ[φ] MvPolynomial ι S :=
        { toFun := fun y ↦ MvPolynomial.map φ (b.constr R MvPolynomial.X y)
          map_add' := fun y z ↦ by simp
          map_smul' := fun r y ↦ by simp [Algebra.smul_def] }
      have hmaps : lhs = rhs := b.ext fun i ↦ by
        simp [lhs, rhs, h i]
      exact DFunLike.congr_fun hmaps x
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

/-- A semilinear map carrying one basis to another carries each induced homogeneous basis vector
to the basis vector with the same exponent vector. -/
theorem homogeneousSubmoduleMapₛₗ_symmetricAlgebraHomogeneous {ι : Type w}
    (b : Basis ι R M)
    (c : Basis ι S N) (f : M →ₛₗ[φ] N) (h : ∀ i, f (b i) = c i) (n : ℕ)
    (d : Sym ι n) :
    homogeneousSubmoduleMapₛₗ f n (Module.Basis.symmetricAlgebraHomogeneous b n d) =
      Module.Basis.symmetricAlgebraHomogeneous c n d := by
  apply Subtype.ext
  apply (SymmetricAlgebra.equivMvPolynomial c).injective
  rw [coe_homogeneousSubmoduleMapₛₗ_apply,
    SymmetricAlgebra.equivMvPolynomial_mapₛₗ (R := R) (M := M) b c f h,
    equivMvPolynomial_symmetricAlgebraHomogeneous_apply,
    equivMvPolynomial_symmetricAlgebraHomogeneous_apply]
  simp

end Semilinear

/-- Each homogeneous component of the symmetric algebra of a free module is free, with the
monomial basis `Module.Basis.symmetricAlgebraHomogeneous`. -/
instance instModuleFreeHomogeneousSubmodule [Module.Free R M] (n : ℕ) :
    Module.Free R (homogeneousSubmodule R M n) :=
  .of_basis ((Module.Free.chooseBasis R M).symmetricAlgebraHomogeneous n)

/-- Each homogeneous component of the symmetric algebra of a finite free module is finite: its
monomial basis is indexed by the degree-`n` multisets of a finite basis. -/
instance instModuleFiniteHomogeneousSubmodule [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    Module.Finite R (homogeneousSubmodule R M n) :=
  .of_basis ((Module.Free.chooseBasis R M).symmetricAlgebraHomogeneous n)

variable [StrongRankCondition R] [Module.Free R M] [Module.Finite R M]

/-- The rank of the degree-`n` symmetric power of a finite free module is the number
of degree-`n` multisets of its basis indices. The multichoose expression also applies
when the module has rank zero. -/
@[simp]
theorem finrank_homogeneousSubmodule (n : ℕ) :
    Module.finrank R (homogeneousSubmodule R M n) =
      (Module.finrank R M).multichoose n := by
  classical
  rw [Module.finrank_eq_card_basis
    ((Module.Free.chooseBasis R M).symmetricAlgebraHomogeneous n),
    Sym.card_sym_eq_multichoose,
    ← Module.finrank_eq_card_basis (Module.Free.chooseBasis R M)]

end TauCeti.SymmetricAlgebra

noncomputable section

namespace Module.Basis

section BasisChange

variable {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Changing between two basis-induced polynomial coordinates substitutes each variable
by its linear form in the new basis, on every polynomial. -/
theorem equivMvPolynomial_symm_eq_aeval (b : Module.Basis ι R M) (c : Module.Basis κ R M)
    (p : MvPolynomial ι R) :
    SymmetricAlgebra.equivMvPolynomial c ((SymmetricAlgebra.equivMvPolynomial b).symm p) =
      MvPolynomial.aeval (fun i ↦ c.constr R MvPolynomial.X (b i)) p := by
  simpa using SymmetricAlgebra.equivMvPolynomial_map_eq_aeval b c LinearMap.id
    ((SymmetricAlgebra.equivMvPolynomial b).symm p)

end BasisChange

variable {R H J ι κ : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]
  (b : Module.Basis ι R H) (c : Module.Basis κ R H)

/-- The linear form replacing a variable in `b` by its coordinates in `c`.
Its coefficients are the entries of `c.toMatrix b`; the auxiliary index is unchanged. -/
def changeOfBasisLinearForm (z : J × ι) : MvPolynomial (J × κ) R :=
  c.constr R (fun k ↦ MvPolynomial.X (z.1, k)) (b z.2)

/-- The change-of-basis linear form is the finite coordinate sum in the new basis. -/
theorem changeOfBasisLinearForm_apply (z : J × ι) :
    changeOfBasisLinearForm b c z =
      (c.repr (b z.2)).sum (fun a r ↦ r • MvPolynomial.X (z.1, a)) := by
  exact c.constr_apply R _ _

/-- The Finsupp basis comparison sends each variable to its change-of-basis linear form. -/
theorem equivMvPolynomial_finsuppBasis_symm_X (j : J) (a : ι) :
    MvPolynomial.rename (Equiv.sigmaEquivProd J κ)
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : J => c)
        ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : J => b)).symm
          (MvPolynomial.rename (Equiv.sigmaEquivProd J ι).symm (MvPolynomial.X (j, a))))) =
      changeOfBasisLinearForm b c (j, a) := by
  let f : H →ₗ[R] MvPolynomial (J × κ) R :=
    (MvPolynomial.rename (Equiv.sigmaEquivProd J κ)).toLinearMap ∘ₗ
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : J => c)).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R (J →₀ H) ∘ₗ Finsupp.lsingle j
  have hf : c.constr R (fun k ↦ MvPolynomial.X (j, k)) = f :=
    c.constr_eq R fun k ↦ by
      simp only [f, LinearMap.comp_apply, Finsupp.lsingle_apply,
        AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
      simpa only [Finsupp.coe_basis, MvPolynomial.rename_X,
        Equiv.sigmaEquivProd_apply] using (congrArg
          (MvPolynomial.rename (Equiv.sigmaEquivProd J κ))
          (SymmetricAlgebra.equivMvPolynomial_ι_apply
            (Finsupp.basis fun _ : J => c) ⟨j, k⟩)).symm
  rw [MvPolynomial.rename_X, Equiv.sigmaEquivProd_symm_apply,
    SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis, changeOfBasisLinearForm]
  dsimp only
  simpa only [f, LinearMap.comp_apply, Finsupp.lsingle_apply,
    AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply] using
      (LinearMap.congr_fun hf (b a)).symm

/-- The Finsupp basis comparison on every polynomial is evaluation at the new linear forms. -/
theorem equivMvPolynomial_finsuppBasis_symm_eq_aeval (p : MvPolynomial (J × ι) R) :
    MvPolynomial.rename (Equiv.sigmaEquivProd J κ)
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : J => c)
        ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : J => b)).symm
          (MvPolynomial.rename (Equiv.sigmaEquivProd J ι).symm p))) =
      MvPolynomial.aeval (changeOfBasisLinearForm b c) p := by
  rw [equivMvPolynomial_symm_eq_aeval, MvPolynomial.rename_aeval, MvPolynomial.aeval_rename]
  congr 2
  funext ⟨j, a⟩
  simpa only [equivMvPolynomial_symm_eq_aeval, MvPolynomial.rename_X,
    MvPolynomial.aeval_X, Function.comp_apply] using
    equivMvPolynomial_finsuppBasis_symm_X b c j a

end Module.Basis
