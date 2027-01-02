/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertIdeal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.Trace.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Trace-power polynomials of a Lie module

Let `L` be a Lie algebra over a commutative ring `R` and `M` a Lie module which is free of finite
rank over `R`. The symmetric algebra `S(L*)` of the dual of `L` is the algebra of polynomial
functions on `L`: a point `x : L` evaluates `p : S(L*)` through
`SymmetricAlgebra.lift (Module.Dual.eval R L x)`. For each natural number `m`, the function
`x ↦ tr (ρ_M(x) ^ m)` is such a polynomial function, the **trace-power polynomial**
`TauCeti.tracePowerPolynomial R L M m`, homogeneous of degree `m`.

It is built from the **generic action matrix** of a basis `c` of `M`
(`TauCeti.genericActionMatrix`): the matrix over `S(L*)` whose `(p, q)` entry is the linear
function `x ↦ (matrix of ρ_M(x) in c) p q`. Evaluating it at `x` gives the matrix of `ρ_M(x)`, so
the trace of its `m`-th power evaluates to `tr (ρ_M(x) ^ m)`. Changing the basis conjugates the
generic action matrix by constant matrices, so this trace does not depend on the basis.

The trace-power polynomials are **invariant** under the coadjoint action of `L` on `S(L*)`: they
lie in `S(L*)^L` (`TauCeti.tracePowerPolynomial_mem_lieInvariants`). This is the polynomial form of
`tr (ρ(x) ^ m) = tr (ρ(g x) ^ m)` for inner automorphisms `g`, and it holds over every commutative
ring: the coadjoint derivation of `y : L`, applied entrywise, sends the generic action matrix `A`
to the commutator `A ρ(y) - ρ(y) A`, hence each power `A ^ m` to `A ^ m ρ(y) - ρ(y) A ^ m`, whose
trace vanishes.

The same holds for the coefficients of the characteristic polynomial of the generic action matrix
(`TauCeti.charpoly_coeff_genericActionMatrix_mem_lieInvariants`), the polynomial functions sending
`x` to the characteristic coefficients of `ρ_M(x)`: the coadjoint derivations act on the matrix by
commutators, which kill every characteristic coefficient. All of them except the leading one
vanish at the origin (`TauCeti.algebraMapInv_charpoly_coeff_genericActionMatrix_of_lt`).

They are also invariant under a group `K` acting on `L` and on `M` compatibly, that is with
`g ⁅x, m⁆ = ⁅g x, g m⁆`
(`TauCeti.charpoly_coeff_genericActionMatrix_mem_symmetricAlgebraInvariants`): translating the
generic action matrix by `g` amounts to changing the basis of `M`.

For a semisimple Lie algebra over an algebraically closed field of characteristic zero, the
trace-power polynomials restrict on a Cartan subalgebra to the power sums of the weights of `M`,
and they are the invariant polynomial functions used in the surjectivity half of Chevalley's
restriction theorem and of the Harish-Chandra isomorphism.

If the trace form of `M` is nondegenerate, it identifies `L` with `L*`. Modulo an ideal of `S(L)`
containing the invariants without constant term, the characteristic coefficients below the leading
one vanish, so the generic action matrix is nilpotent. If it also commutes with the matrix of an
element `x` of `L`, then the product of the two matrices is nilpotent, and its trace `x` is
nilpotent modulo the ideal
(`TauCeti.SymmetricAlgebra.ι_mem_radical_of_commute_toEnd`).

## Main definitions

* `TauCeti.genericActionMatrix R L c`: the generic action matrix of `L` on `M` in the basis `c`.
* `TauCeti.tracePowerPolynomial R L M m`: the polynomial function `x ↦ tr (ρ_M(x) ^ m)` on `L`, as
  an element of `S(L*)`.

## Main results

* `TauCeti.map_lift_eval_genericActionMatrix`: evaluating the generic action matrix at `x` gives
  the matrix of `ρ_M(x)`.
* `TauCeti.genericActionMatrix_eq_map_toMatrix_mul_mul`: change of basis conjugates the generic
  action matrix.
* `TauCeti.charpoly_coeff_genericActionMatrix_mem_lieInvariants`: the characteristic coefficients
  of the generic action matrix are invariant under the coadjoint action.
* `TauCeti.charpoly_coeff_map_genericActionMatrix_mem_lieInvariants`: so are those of its image
  under a homomorphism of Lie modules `L* → N`.
* `TauCeti.charpoly_genericActionMatrix_eq`: its characteristic polynomial does not depend on the
  basis.
* `TauCeti.map_dualMap_genericActionMatrix`: pullback of the generic action matrix along a linear
  map `L' → L` compatible with an isomorphism of modules.
* `TauCeti.map_genericActionMatrix_eq_diagonal`: the restriction of the generic action matrix to a
  subspace acting diagonally is diagonal.
* `TauCeti.charpoly_coeff_genericActionMatrix_mem_symmetricAlgebraInvariants`: the characteristic
  coefficients are invariant under a group acting compatibly on `L` and `M`.
* `TauCeti.algebraMapInv_charpoly_coeff_genericActionMatrix_of_lt`: those below the leading one
  vanish at the origin.
* `TauCeti.charpoly_map_genericActionMatrix_eq_X_pow_of_symmetricAlgebraHilbertIdeal_le_ker`: after
  a ring homomorphism that kills the invariants without constant term, the characteristic polynomial
  of the generic action matrix is a power of `X`.
* `TauCeti.tracePowerPolynomial_eq_trace_pow_genericActionMatrix`: the trace-power polynomial is
  the trace of the `m`-th power of the generic action matrix in any basis.
* `TauCeti.lift_eval_tracePowerPolynomial`: the value of the trace-power polynomial at `x` is
  `tr (ρ_M(x) ^ m)`.
* `TauCeti.tracePowerPolynomial_mem_homogeneousSubmodule`: it is homogeneous of degree `m`.
* `TauCeti.tracePowerPolynomial_mem_lieInvariants`: it is invariant under the coadjoint action.
* `TauCeti.map_genericActionMatrix_pow_card_eq_zero`: a ring homomorphism into a commutative ring
  without additive torsion that kills the trace-power polynomials of degrees `1, …, d = rank M`
  sends the generic action matrix to a matrix whose `d`-th power vanishes.
* `TauCeti.isNilpotent_toEnd_of_forall_lift_eval_eq_zero`: over a field of characteristic zero, if
  every invariant polynomial function with zero constant term vanishes at `x`, then `x` acts
  nilpotently on every finite-dimensional module, by the trace criterion.
* `TauCeti.SymmetricAlgebra.ι_mem_radical_of_commute_toEnd`: a criterion for an element of `L` to
  be nilpotent modulo an ideal of `S(L)` containing the invariants without constant term, for `L`
  with a nondegenerate trace form.
* `TauCeti.SymmetricAlgebra.ι_mem_radical_of_sup_eq_top`: this holds for all elements of `L`, if
  `L` is the sum of a commuting subspace and a subspace orthogonal to it and contained in the ideal.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1, where
  the functions `x ↦ tr (ρ(x) ^ m)` are the invariant polynomial functions used to prove the
  surjectivity of the restriction to a Cartan subalgebra.
-/

public section

namespace TauCeti

open Module _root_.SymmetricAlgebra TauCeti.SymmetricAlgebra

variable (R L : Type*) {M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M]
  [Module R M] [LieRingModule L M] [LieModule R L M]

local notation "S" => SymmetricAlgebra R (Dual R L)
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The generic action matrix -/

section GenericActionMatrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The generic action matrix** of `L` on `M` in a basis `c` of `M`: the matrix over the algebra
`S(L*)` of polynomial functions on `L` whose `(p, q)` entry is the linear function
`x ↦ (matrix of ρ_M(x) in c) p q`. Evaluating it at `x : L` gives the matrix of `ρ_M(x)`
(`TauCeti.map_lift_eval_genericActionMatrix`). -/
noncomputable def genericActionMatrix (c : Basis κ R M) : Matrix κ κ S :=
  Matrix.of fun p q ↦ ι R (Dual R L) (Matrix.entryLinearMap R R p q ∘ₗ
    (LinearMap.toMatrix c c).toLinearMap ∘ₗ (LieModule.toEnd R L M).toLinearMap)

/-- The `(p, q)` entry of the generic action matrix is the generator of `S(L*)` given by the linear
function `x ↦ (matrix of ρ_M(x) in c) p q`. -/
theorem genericActionMatrix_apply (c : Basis κ R M) (p q : κ) :
    genericActionMatrix R L c p q = ι R (Dual R L) (Matrix.entryLinearMap R R p q ∘ₗ
      (LinearMap.toMatrix c c).toLinearMap ∘ₗ (LieModule.toEnd R L M).toLinearMap) :=
  (rfl)

/-- **Evaluating the generic action matrix** at `x : L` gives the matrix of `ρ_M(x)`. -/
@[simp]
theorem map_lift_eval_genericActionMatrix (c : Basis κ R M) (x : L) :
    (genericActionMatrix R L c).map (lift (Dual.eval R L x)) =
      LinearMap.toMatrix c c (LieModule.toEnd R L M x) := by
  ext p q
  simp [genericActionMatrix_apply]

/-- **Change of basis conjugates the generic action matrix** by the constant change-of-basis
matrices. -/
theorem genericActionMatrix_eq_map_toMatrix_mul_mul {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (c : Basis κ R M) (c' : Basis κ' R M) :
    genericActionMatrix R L c' = (c'.toMatrix c).map (algebraMap R S) * genericActionMatrix R L c *
      (c.toMatrix c').map (algebraMap R S) := by
  have hgen (a b : R) (f : Dual R L) : algebraMap R S a * ι R (Dual R L) f * algebraMap R S b =
      ι R (Dual R L) ((a * b) • f) := by
    rw [map_smul, Algebra.smul_def, map_mul]
    ring
  ext p q
  simp only [Matrix.mul_apply, Matrix.map_apply, genericActionMatrix_apply, Finset.sum_mul, hgen,
    ← map_sum]
  congr 1
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
    Matrix.entryLinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := c') (c := c') (b' := c)
    (c' := c)]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- The trace of a power of the generic action matrix does not depend on the basis. -/
theorem trace_pow_genericActionMatrix {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (c : Basis κ R M) (c' : Basis κ' R M) (m : ℕ) :
    (genericActionMatrix R L c' ^ m).trace = (genericActionMatrix R L c ^ m).trace := by
  set P := (c'.toMatrix c).map (algebraMap R S)
  set Q := (c.toMatrix c').map (algebraMap R S)
  set A := genericActionMatrix R L c
  have hPQ : P * Q = 1 := by
    rw [← Matrix.map_mul, c'.toMatrix_mul_toMatrix_flip c,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, c.toMatrix_mul_toMatrix_flip c',
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hpow (n : ℕ) : (P * A * Q) ^ n = P * A ^ n * Q := by
    induction n with
    | zero => simp [hPQ]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
  rw [genericActionMatrix_eq_map_toMatrix_mul_mul R L c c', hpow, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- The characteristic polynomial of the generic action matrix does not depend on the basis. -/
theorem charpoly_genericActionMatrix_eq {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (c : Basis κ R M) (c' : Basis κ' R M) :
    (genericActionMatrix R L c').charpoly = (genericActionMatrix R L c).charpoly := by
  nontriviality S
  have : Nontrivial R := Module.nontrivial R S
  have hcard : Fintype.card κ' = Fintype.card κ := Fintype.card_congr (c'.indexEquiv c)
  set P := (c'.toMatrix c).map (algebraMap R S)
  set Q := (c.toMatrix c').map (algebraMap R S)
  have hA : genericActionMatrix R L c' = P * (genericActionMatrix R L c * Q) := by
    rw [genericActionMatrix_eq_map_toMatrix_mul_mul R L c c', Matrix.mul_assoc]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, c.toMatrix_mul_toMatrix_flip c',
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h := Matrix.charpoly_mul_comm' P (genericActionMatrix R L c * Q)
  rw [← hA, Matrix.mul_assoc, hQP, Matrix.mul_one, hcard] at h
  exact (Polynomial.monic_X_pow _).isRegular.left h

variable {R L} in
/-- **Pullback of the generic action matrix.** If a linear map `f : L' → L` and an isomorphism
`T : N ≃ M` of a module over `L'` with a module over `L` satisfy `T ⁅x, n⁆ = ⁅f x, T n⁆`, then
restricting the entries of the generic action matrix of `M` along `f` gives that of `N`, in the
transported basis. -/
theorem map_dualMap_genericActionMatrix {L' N : Type*} [LieRing L'] [LieAlgebra R L']
    [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N] (f : L' →ₗ[R] L)
    (T : N ≃ₗ[R] M) (h : ∀ x n, T ⁅x, n⁆ = ⁅f x, T n⁆) (c : Basis κ R M) :
    (genericActionMatrix R L c).map (map R f.dualMap) =
      genericActionMatrix R L' (c.map T.symm) := by
  ext p q
  simp only [Matrix.map_apply, genericActionMatrix_apply, map_apply_ι]
  congr 1
  ext x
  simp [LinearMap.toMatrix_apply, h]

variable {R L} in
/-- If the elements `j q` of `L` act diagonally in the basis `c`, then the generic action matrix
becomes diagonal when its entries are mapped along a linear map `f` killing the linear forms on `L`
which vanish on the image of `j`. Its entries are then the images of the diagonal coefficients of
the action. -/
theorem map_genericActionMatrix_eq_diagonal {Q N : Type*} [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid N] [Module R N] (c : Basis κ R M) {j : Q →ₗ[R] L} {χ : κ → Q → R}
    (hc : ∀ q i, ⁅j q, c i⁆ = χ i q • c i) {f : Dual R L →ₗ[R] N}
    (hf : ∀ φ : Dual R L, φ ∘ₗ j = 0 → f φ = 0) :
    (genericActionMatrix R L c).map (map R f) = .diagonal fun i ↦
      ι R N (f (c.coord i ∘ₗ LinearMap.applyₗ (c i) ∘ₗ
        (LieModule.toEnd R L M : L →ₗ[R] End R M))) := by
  ext p q
  rw [Matrix.map_apply, genericActionMatrix_apply, map_apply_ι]
  obtain rfl | hpq := eq_or_ne p q
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    ext x
    simp [LinearMap.toMatrix_apply]
  · rw [Matrix.diagonal_apply_ne _ hpq, hf, map_zero]
    ext q'
    simp [LinearMap.toMatrix_apply, hc, hpq.symm]

/-- **The coadjoint action on the generic action matrix.** The derivation of `S(L*)` by which
`y : L` acts, applied entrywise, sends the generic action matrix `A` to the commutator
`A ρ_M(y) - ρ_M(y) A` with the constant matrix of `ρ_M(y)`. -/
theorem map_lieModuleDerivation_genericActionMatrix (c : Basis κ R M) (y : L) :
    (genericActionMatrix R L c).map (lieModuleDerivation R L (Dual R L) y) =
      genericActionMatrix R L c *
          (LinearMap.toMatrix c c (LieModule.toEnd R L M y)).map (algebraMap R S) -
        (LinearMap.toMatrix c c (LieModule.toEnd R L M y)).map (algebraMap R S) *
          genericActionMatrix R L c := by
  have hgen (a : R) (f : Dual R L) :
      ι R (Dual R L) f * algebraMap R S a = ι R (Dual R L) (a • f) := by
    rw [map_smul, Algebra.smul_def, mul_comm]
  have hgen' (a : R) (f : Dual R L) :
      algebraMap R S a * ι R (Dual R L) f = ι R (Dual R L) (a • f) := by
    rw [map_smul, Algebra.smul_def]
  ext p q
  simp only [Matrix.map_apply, genericActionMatrix_apply, lieModuleDerivation_ι, Matrix.sub_apply,
    Matrix.mul_apply, hgen, hgen', ← map_sum, ← map_sub]
  congr 1
  ext x
  simp only [Module.Dual.lie_apply, LinearMap.coe_comp, Function.comp_apply,
    LieHom.coe_toLinearMap, LieHom.map_lie, LinearEquiv.coe_toLinearMap,
        Matrix.entryLinearMap_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Ring.lie_def, LinearMap.toMatrix_mul, map_sub, Matrix.mul_apply]
  rw [neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **The characteristic coefficients of the generic action matrix are invariant** under the
coadjoint action of `L` on `S(L*)`. They are the polynomial functions on `L` sending `x` to the
coefficients of the characteristic polynomial of `ρ_M(x)`. -/
theorem charpoly_coeff_genericActionMatrix_mem_lieInvariants (c : Basis κ R M) (i : ℕ) :
    (genericActionMatrix R L c).charpoly.coeff i ∈ lieInvariants R L (Dual R L) := by
  refine mem_lieInvariants.mpr fun y ↦ ?_
  refine Derivation.map_charpoly_coeff_eq_zero_of_map_eq_mul_sub_mul _
    (B := -(LinearMap.toMatrix c c (LieModule.toEnd R L M y)).map (algebraMap R S)) ?_ i
  rw [map_lieModuleDerivation_genericActionMatrix]
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- Moving the generic action matrix from `S(L*)` to `S(N)` along a homomorphism of Lie modules
`L* → N` keeps the coefficients of its characteristic polynomial invariant. -/
theorem charpoly_coeff_map_genericActionMatrix_mem_lieInvariants {N : Type*} [AddCommGroup N]
    [Module R N] [LieRingModule L N] [LieModule R L N] (c : Basis κ R M)
    (f : Dual R L →ₗ⁅R,L⁆ N) (i : ℕ) :
    ((genericActionMatrix R L c).map
      (SymmetricAlgebra.map R (f : Dual R L →ₗ[R] N))).charpoly.coeff i ∈ lieInvariants R L N := by
  rw [← Matrix.map_charpoly_coeff]
  refine mem_lieInvariants.2 fun x ↦ ?_
  rw [← f.map_apply_lieModuleDerivation,
    mem_lieInvariants.1 (charpoly_coeff_genericActionMatrix_mem_lieInvariants R L c i), map_zero]

variable {R L} in
/-- **The characteristic coefficients of the generic action matrix are invariant under a group**
`K` acting on `L` by `Ad` and on `M` by `ρ`, if `ρ g ⁅x, m⁆ = ⁅Ad g x, ρ g m⁆`. The invariants are
those of the contragredient of `Ad` in `S(L*)`. -/
theorem charpoly_coeff_genericActionMatrix_mem_symmetricAlgebraInvariants {K : Type*} [Group K]
    {Ad : Representation R K L} {ρ : Representation R K M}
    (h : ∀ g x m, ρ g ⁅x, m⁆ = ⁅Ad g x, ρ g m⁆) (c : Basis κ R M) (i : ℕ) :
    (genericActionMatrix R L c).charpoly.coeff i ∈ Ad.dual.symmetricAlgebraInvariants := by
  refine (Representation.mem_symmetricAlgebraInvariants _ _).2 fun g ↦ ?_
  have hT := map_dualMap_genericActionMatrix (Ad g⁻¹)
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R M (ρ.asGroupHom g⁻¹))
    (fun x m ↦ by simpa only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
      Representation.asGroupHom_apply] using h g⁻¹ x m) c
  have hg : (genericActionMatrix R L c).charpoly.map (map R (Ad g⁻¹).dualMap : S →+* S) =
      (genericActionMatrix R L c).charpoly :=
    (Matrix.charpoly_map ..).symm.trans <|
      (congrArg Matrix.charpoly hT).trans (charpoly_genericActionMatrix_eq R L c _)
  rw [Representation.symmetricAlgebra_apply, Representation.dual_apply, ← LinearMap.dualMap_def]
  simpa only [Polynomial.coeff_map, RingHom.coe_coe] using congr(($hg).coeff i)

/-- **The lower characteristic coefficients of the generic action matrix vanish at the origin**:
every coefficient of its characteristic polynomial other than the leading one has zero constant
term, as the entries of the matrix do. -/
theorem algebraMapInv_charpoly_coeff_genericActionMatrix_of_lt (c : Basis κ R M) {i : ℕ}
    (hi : i < Fintype.card κ) :
    algebraMapInv ((genericActionMatrix R L c).charpoly.coeff i) = 0 := by
  have hentry (p q : κ) :
      genericActionMatrix R L c p q ∈ RingHom.ker ((algebraMapInv : S →ₐ[R] R) : S →+* R) := by
    rw [genericActionMatrix_apply, RingHom.mem_ker]
    exact algebraMapInv_ι _
  exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hi) (Matrix.coeff_charpoly_mem_ideal_pow hentry i)

variable {R L} in
/-- **The characteristic polynomial where the invariants vanish.** A ring homomorphism from `S(L*)`
to a commutative ring which kills the invariants without constant term sends the generic action
matrix of a module of rank `d` to a matrix with characteristic polynomial `X ^ d`. -/
theorem charpoly_map_genericActionMatrix_eq_X_pow_of_symmetricAlgebraHilbertIdeal_le_ker
    {B : Type*} [CommRing B] {f : S →+* B}
    (hf : (lieInvariants R L (Dual R L)).symmetricAlgebraHilbertIdeal ≤ RingHom.ker f)
    (c : Basis κ R M) :
    ((genericActionMatrix R L c).map f).charpoly = Polynomial.X ^ Fintype.card κ := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have := f.domain_nontrivial
  set A := genericActionMatrix R L c
  rw [Matrix.charpoly_map, ← A.charpoly_natDegree_eq_dim]
  refine A.charpoly_monic.map_eq_X_pow_of_map_coeff_eq_zero fun i hi ↦ hf ?_
  exact Subalgebra.mem_symmetricAlgebraHilbertIdeal_of_mem
    (charpoly_coeff_genericActionMatrix_mem_lieInvariants R L c i)
    (algebraMapInv_charpoly_coeff_genericActionMatrix_of_lt R L c
      (A.charpoly_natDegree_eq_dim ▸ hi))

end GenericActionMatrix

/-! ### The trace-power polynomials -/

section TracePowerPolynomial

variable (M) [Module.Free R M] [Module.Finite R M]

/-- **The trace-power polynomial** of the Lie module `M`: the polynomial function
`x ↦ tr (ρ_M(x) ^ m)` on `L`, as an element of the symmetric algebra `S(L*)`
(`TauCeti.lift_eval_tracePowerPolynomial`). It is the trace of the `m`-th power of the generic
action matrix of any basis of `M` (`TauCeti.tracePowerPolynomial_eq_trace_pow_genericActionMatrix`),
and it is invariant under the coadjoint action of `L`
(`TauCeti.tracePowerPolynomial_mem_lieInvariants`). -/
noncomputable def tracePowerPolynomial (m : ℕ) : S :=
  letI := Classical.decEq (Free.ChooseBasisIndex R M)
  (genericActionMatrix R L (Free.chooseBasis R M) ^ m).trace

variable {R L M}

/-- The trace-power polynomial is the trace of the `m`-th power of the generic action matrix in any
basis of `M`. -/
theorem tracePowerPolynomial_eq_trace_pow_genericActionMatrix {κ : Type*} [Fintype κ]
    [DecidableEq κ] (c : Basis κ R M) (m : ℕ) :
    tracePowerPolynomial R L M m = (genericActionMatrix R L c ^ m).trace := by
  let := Classical.decEq (Free.ChooseBasisIndex R M)
  exact trace_pow_genericActionMatrix R L c (Free.chooseBasis R M) m

/-- **The value of the trace-power polynomial** at `x : L` is `tr (ρ_M(x) ^ m)`. -/
@[simp]
theorem lift_eval_tracePowerPolynomial (x : L) (m : ℕ) :
    lift (Dual.eval R L x) (tracePowerPolynomial R L M m) =
      LinearMap.trace R M (LieModule.toEnd R L M x ^ m) := by
  classical
  let c := Free.chooseBasis R M
  rw [tracePowerPolynomial_eq_trace_pow_genericActionMatrix c, AddMonoidHom.map_trace,
    LinearMap.trace_eq_matrix_trace R c, ← LinearMap.toMatrix_pow,
    ← map_lift_eval_genericActionMatrix,
    ← AlgHom.mapMatrix_apply, map_pow, AlgHom.mapMatrix_apply]

/-- **The trace-power polynomial of degree `m` is homogeneous of degree `m`.** -/
theorem tracePowerPolynomial_mem_homogeneousSubmodule (m : ℕ) :
    tracePowerPolynomial R L M m ∈ homogeneousSubmodule R (Dual R L) m := by
  classical
  let c := Free.chooseBasis R M
  rw [tracePowerPolynomial_eq_trace_pow_genericActionMatrix c]
  -- every entry of the `n`-th power of the generic action matrix has degree `n`
  have hentry (n : ℕ) (p q : Free.ChooseBasisIndex R M) :
      (genericActionMatrix R L c ^ n) p q ∈ homogeneousSubmodule R (Dual R L) n := by
    induction n generalizing q with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split_ifs
      · exact SetLike.GradedOne.one_mem
      · exact Submodule.zero_mem _
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Submodule.sum_mem _ fun r _ ↦ SetLike.mul_mem_graded (ih r)
        (ι_mem_homogeneousSubmodule R (Dual R L) _)
  exact Submodule.sum_mem _ fun p _ ↦ hentry m p p

/-- **The trace-power polynomials are invariant** under the coadjoint action of `L` on `S(L*)`. -/
theorem tracePowerPolynomial_mem_lieInvariants (m : ℕ) :
    tracePowerPolynomial R L M m ∈ lieInvariants R L (Dual R L) := by
  classical
  let c := Free.chooseBasis R M
  refine mem_lieInvariants.mpr fun y ↦ ?_
  rw [tracePowerPolynomial_eq_trace_pow_genericActionMatrix c]
  refine Derivation.trace_pow_eq_zero_of_map_eq_mul_sub_mul _
    (B := -(LinearMap.toMatrix c c (LieModule.toEnd R L M y)).map (algebraMap R S)) ?_ m
  rw [map_lieModuleDerivation_genericActionMatrix, neg_mul, mul_neg, sub_neg_eq_add,
    neg_add_eq_sub]

/-- **The generic action matrix is nilpotent where the trace-power polynomials vanish.** Let `c` be
a basis of `M` of size `d`, with generic action matrix `A`, and let `φ : S(L*) → B` be a ring
homomorphism into a commutative ring without additive torsion which kills the trace-power
polynomials of degrees `1, …, d`. Then `(φ A) ^ d = 0`. -/
theorem map_genericActionMatrix_pow_card_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B F : Type*} [CommRing B] [IsAddTorsionFree B] [FunLike F S B] [RingHomClass F S B] (φ : F)
    (c : Basis κ R M)
    (hφ : ∀ j, 0 < j → j ≤ Fintype.card κ → φ (tracePowerPolynomial R L M j) = 0) :
    (genericActionMatrix R L c).map φ ^ Fintype.card κ = 0 := by
  refine Matrix.pow_card_eq_zero_of_trace_pow_eq_zero fun j hj hjκ ↦ ?_
  rw [← RingHom.coe_coe φ, ← Matrix.map_pow, ← AddMonoidHom.map_trace,
    ← tracePowerPolynomial_eq_trace_pow_genericActionMatrix c]
  exact hφ j hj hjκ

end TracePowerPolynomial

/-! ### Nilpotence from vanishing invariants -/

section Nilpotent

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

variable [CharZero K] in
/-- **Vanishing invariants force nilpotence in every finite-dimensional module.** If every
invariant polynomial function on `L` with zero constant term vanishes at `x`, then `x` acts
nilpotently on every finite-dimensional Lie module: the invariants include the trace-power
polynomials `x ↦ tr (ρ_M(x) ^ m)`. -/
theorem isNilpotent_toEnd_of_forall_lift_eval_eq_zero (M : Type*) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] {x : L}
    (h : ∀ p ∈ lieInvariants K L (Dual K L), algebraMapInv p = 0 → lift (Dual.eval K L x) p = 0) :
    IsNilpotent (LieModule.toEnd K L M x) := by
  refine LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.mpr fun m hm ↦ ?_
  rw [← lift_eval_tracePowerPolynomial]
  refine h _ (tracePowerPolynomial_mem_lieInvariants (M := M) m) ?_
  -- a homogeneous element of positive degree lies in the irrelevant ideal
  have hirr := HomogeneousIdeal.mem_irrelevant_of_mem _ hm
    (tracePowerPolynomial_mem_homogeneousSubmodule (R := K) (L := L) (M := M) m)
  exact mem_irrelevant_iff_algebraMapInv_eq_zero.mp hirr

/-- Modulo an ideal of `S(L)` containing the invariants without constant term, the generic action
matrix is nilpotent, once its entries are carried from `L*` to `L` by an isomorphism of Lie
modules. -/
private theorem isNilpotent_map_genericActionMatrix {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {I : Ideal (SymmetricAlgebra K L)}
    (hI : (lieInvariants K L L).symmetricAlgebraHilbertIdeal ≤ I) (e : L ≃ₗ⁅K,L⁆ Dual K L)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ K M) :
    IsNilpotent ((genericActionMatrix K L c).map
      ((Ideal.Quotient.mkₐ K I).comp (SymmetricAlgebra.map K (e.symm : Dual K L →ₗ[K] L)))) := by
  set φ := (Ideal.Quotient.mkₐ K I).comp (SymmetricAlgebra.map K (e.symm : Dual K L →ₗ[K] L))
  have hφ : (lieInvariants K L (Dual K L)).symmetricAlgebraHilbertIdeal ≤
      RingHom.ker (φ : SymmetricAlgebra K (Dual K L) →+* SymmetricAlgebra K L ⧸ I) :=
    Subalgebra.symmetricAlgebraHilbertIdeal_le_iff.2 fun p hp hp₀ ↦
      Ideal.Quotient.eq_zero_iff_mem.2 <| hI <|
        Subalgebra.mem_symmetricAlgebraHilbertIdeal_of_mem (e.symm.map_mem_lieInvariants_iff.2 hp)
          (by rw [RingHom.coe_coe, SymmetricAlgebra.algebraMapInv_map, hp₀])
  have h := Matrix.pow_eq_zero_of_charpoly_eq_X_pow
    (charpoly_map_genericActionMatrix_eq_X_pow_of_symmetricAlgebraHilbertIdeal_le_ker hφ c)
  rw [RingHom.coe_coe] at h
  exact ⟨_, h⟩

/-- Scalars act on the image of `L` in a quotient of `S(L)` through `L`. -/
private theorem algebraMap_mul_mk_ι (I : Ideal (SymmetricAlgebra K L)) (a : K) (v : L) :
    algebraMap K (SymmetricAlgebra K L ⧸ I) a * Ideal.Quotient.mk I (ι K L v) =
      Ideal.Quotient.mk I (ι K L (a • v)) := by
  rw [← Algebra.smul_def, map_smul, ← Ideal.Quotient.mkₐ_eq_mk K, map_smul]

section EntryDual

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ K M)

/-- The linear function `y ↦ (matrix of ρ_M(y) in c) p q` on `L`. -/
private noncomputable def entryDual (p q : κ) : Dual K L :=
  Matrix.entryLinearMap K K p q ∘ₗ
    (LinearMap.toMatrix c c).toLinearMap ∘ₗ (LieModule.toEnd K L M).toLinearMap

private theorem entryDual_apply (p q : κ) (y : L) :
    entryDual c p q y = LinearMap.toMatrix c c (LieModule.toEnd K L M y) p q := by
  simp [entryDual]

private theorem genericActionMatrix_apply_eq_ι_entryDual (p q : κ) :
    genericActionMatrix K L c p q = ι K (Dual K L) (entryDual c p q) := by
  rw [genericActionMatrix_apply, entryDual]

variable [FiniteDimensional K L] (hM : (LieModule.traceForm K L M).Nondegenerate)

/-- The trace of the matrix of `x` times the generic matrix corresponds to `x` under the trace
form. -/
private theorem lieModuleEquivDual_symm_sum_smul_entryDual (x : L) :
    ((LieModule.traceForm K L M).lieModuleEquivDual hM
      (LieModule.traceForm_lieInvariant K L M)).symm (∑ p, ∑ r,
        LinearMap.toMatrix c c (LieModule.toEnd K L M x) p r • entryDual c r p) = x := by
  rw [LieModuleEquiv.symm_apply_eq]
  ext y
  simp [entryDual_apply, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace K c,
    LinearMap.toMatrix_comp c c c, Matrix.trace, Matrix.mul_apply]

/-- If `x` commutes on `M` with the elements orthogonal to `W`, then the entries of the commutator
of the matrix of `x` with the generic matrix correspond to elements of `W` under the trace form. -/
private theorem lieModuleEquivDual_symm_commutator_mem {W : Submodule K L} {x : L}
    (hx : ∀ y ∈ (LieModule.traceForm K L M).orthogonal W,
      Commute (LieModule.toEnd K L M x) (LieModule.toEnd K L M y)) (p q : κ) :
    ((LieModule.traceForm K L M).lieModuleEquivDual hM
      (LieModule.traceForm_lieInvariant K L M)).symm
        (∑ r, LinearMap.toMatrix c c (LieModule.toEnd K L M x) p r • entryDual c r q -
          ∑ r, LinearMap.toMatrix c c (LieModule.toEnd K L M x) r q • entryDual c p r) ∈ W := by
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hM (LieModule.traceForm_isSymm K L M).isRefl W]
  refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy ↦ ?_
  have hxy := congrArg (fun g ↦ LinearMap.toMatrix c c g p q) (hx y hy).eq
  simp only [Module.End.mul_eq_comp, LinearMap.toMatrix_comp c c c, Matrix.mul_apply] at hxy
  rw [LieModule.traceForm_comm, LinearMap.BilinForm.apply_lieModuleEquivDual_symm_apply]
  simp [entryDual_apply, hxy, mul_comm]

end EntryDual

/-- **A nilpotence criterion modulo invariants.** Let `M` be a Lie module with nondegenerate trace
form `B`, and let `I` be an ideal of `S(L)` containing the invariants without constant term and a
subspace `W` of `L`. If `x` acts on `M` by an operator commuting with those of the elements of `Wᗮ`,
then `x` is nilpotent modulo `I`. -/
theorem SymmetricAlgebra.ι_mem_radical_of_commute_toEnd (M : Type*) [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M]
    (hM : (LieModule.traceForm K L M).Nondegenerate) {I : Ideal (SymmetricAlgebra K L)}
    (hI : (lieInvariants K L L).symmetricAlgebraHilbertIdeal ≤ I) {W : Submodule K L}
    (hW : ∀ w ∈ W, ι K L w ∈ I) {x : L}
    (hx : ∀ y ∈ (LieModule.traceForm K L M).orthogonal W,
      Commute (LieModule.toEnd K L M x) (LieModule.toEnd K L M y)) :
    ι K L x ∈ I.radical := by
  classical
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have : Nontrivial L := ⟨x, 0, hx0⟩
  obtain ⟨_, ⟨b⟩⟩ := exists_basis_of_traceForm_ne_zero hM.ne_zero
  have := Module.Finite.of_basis b
  have := finite_of_nondegenerate_traceForm hM
  let e := (LieModule.traceForm K L M).lieModuleEquivDual hM
    (LieModule.traceForm_lieInvariant K L M)
  let c := Free.chooseBasis K M
  let ψ : SymmetricAlgebra K (Dual K L) →ₐ[K] SymmetricAlgebra K L ⧸ I :=
    (Ideal.Quotient.mkₐ K I).comp (SymmetricAlgebra.map K (e.symm : Dual K L →ₗ[K] L))
  let A := (genericActionMatrix K L c).map ψ
  have hAf (p q) : A p q = Ideal.Quotient.mk I (ι K L (e.symm (entryDual c p q))) := by
    simp [A, ψ, genericActionMatrix_apply_eq_ι_entryDual]
  let t := LinearMap.toMatrix c c (LieModule.toEnd K L M x)
  let X := t.map (algebraMap K (SymmetricAlgebra K L ⧸ I))
  -- The generic action matrix is nilpotent modulo `I`.
  have hA : IsNilpotent A := isNilpotent_map_genericActionMatrix hI e c
  -- It commutes with the matrix of `x`, since the entries of the commutator come from `W`.
  have hXA : Commute X A := by
    ext p q
    simpa only [Matrix.mul_apply, X, Matrix.map_apply, hAf, mul_comm _ (algebraMap K _ _),
      algebraMap_mul_mk_ι, map_sub, map_sum, map_smul, sub_eq_zero] using
      Ideal.Quotient.eq_zero_iff_mem.2
        (hW _ (lieModuleEquivDual_symm_commutator_mem c hM hx p q))
  -- The trace of the product of the two matrices is `x`.
  have htr : (X * A).trace = Ideal.Quotient.mk I (ι K L x) := by
    have hx' : e.symm (∑ p, ∑ r, t p r • entryDual c r p) = x :=
      lieModuleEquivDual_symm_sum_smul_entryDual c hM x
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Matrix.map_apply, hAf,
      algebraMap_mul_mk_ι]
    simp only [← map_sum, ← map_smul, hx']
  obtain ⟨n, hn⟩ := htr ▸ Matrix.isNilpotent_trace_of_isNilpotent (hXA.isNilpotent_mul_left hA)
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow, hn])⟩

/-- **Nilpotence modulo invariants and a subspace `W` with `W + 𝔞 = L`.** Let `M` be a Lie
module with nondegenerate trace form, and let `L = W + 𝔞` for subspaces `W` and `𝔞` orthogonal
to each other, with the elements of `𝔞` acting on `M` by commuting operators. Then every element of
`L` is nilpotent modulo every ideal of `S(L)` containing `W` and the invariants without constant
term. -/
theorem SymmetricAlgebra.ι_mem_radical_of_sup_eq_top (M : Type*) [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M]
    (hM : (LieModule.traceForm K L M).Nondegenerate) {I : Ideal (SymmetricAlgebra K L)}
    (hI : (lieInvariants K L L).symmetricAlgebraHilbertIdeal ≤ I) {W 𝔞 : Submodule K L}
    (hW : ∀ w ∈ W, ι K L w ∈ I) (htop : W ⊔ 𝔞 = ⊤)
    (hort : ∀ w ∈ W, ∀ a ∈ 𝔞, LieModule.traceForm K L M w a = 0)
    (hcomm : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, Commute (LieModule.toEnd K L M a) (LieModule.toEnd K L M b))
    (x : L) : ι K L x ∈ I.radical := by
  have hspan (y : L) := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := y))
  obtain ⟨w, hw, a, ha, rfl⟩ := hspan x
  rw [map_add]
  refine add_mem (Ideal.le_radical (hW w hw)) <|
    SymmetricAlgebra.ι_mem_radical_of_commute_toEnd M hM hI hW fun y hy ↦ ?_
  -- The component in `W` of an element orthogonal to `W` is orthogonal to everything.
  obtain ⟨w', hw', b, hb, rfl⟩ := hspan y
  suffices w' = 0 by rw [this, zero_add]; exact hcomm a ha b hb
  refine hM.1 w' fun z ↦ ?_
  obtain ⟨u, hu, c, hc, rfl⟩ := hspan z
  have h : LieModule.traceForm K L M u (w' + b) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 hy u hu
  rw [map_add, hort u hu b hb, add_zero, LieModule.traceForm_comm] at h
  rw [map_add, h, hort w' hw' c hc, add_zero]

end Nilpotent

end TauCeti
