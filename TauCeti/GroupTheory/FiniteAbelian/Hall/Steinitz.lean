/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
import TauCeti.Combinatorics.Young.Partitions.Dominance
import TauCeti.LinearAlgebra.Finsupp.Unitriangular
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Steinitz's theorem

Let `p` be a prime. The Hall algebra of finite abelian `p`-groups, the free abelian group
`TauCeti.FinAbPGroupClass →₀ ℤ` on the partition classes with the Hall product
`TauCeti.hallMul p`, is the polynomial ring over `ℤ` in the classes `u_{(1^r)}`, `r ≥ 1`, of the
elementary abelian groups (Steinitz, Hall). The theorem is stated for the coefficient functions and
`TauCeti.hallMul p`, and as an isomorphism with the ring `TauCeti.PGroupHallAlgebra p`.

## Main definitions

* `TauCeti.monomialProduct p s`: the image of the monomial `∏_r X_r ^ (s r)`, the product of the
  classes `u_{(1^{r+1})}`, each taken `s r` times, multiplied from the left in increasing order
  of `r`, starting from the unit `u_∅`.
* `TauCeti.steinitzMap p`: the `ℤ`-linear map `ℤ[X_0, X_1, …] → (FinAbPGroupClass →₀ ℤ)` sending
  each monomial to its `monomialProduct`, so that `X_r ↦ u_{(1^{r+1})}`.
* `TauCeti.PGroupHallAlgebra.mvPolynomialEquiv p`: for `p` prime, the isomorphism of rings
  `ℤ[X_0, X_1, …] ≃ₐ[ℤ] PGroupHallAlgebra p` sending `X_r` to `u_{(1^{r+1})}`.

## Main results

* `TauCeti.steinitzMap_mul`: for `p` prime, `steinitzMap p` is multiplicative for the Hall
  product.
* `TauCeti.steinitzMap_bijective`: for `p` prime, `steinitzMap p` is bijective.
* `TauCeti.steinitzMap_bijective_mul`: **Steinitz's theorem**, the conjunction of the two.
* `TauCeti.PGroupHallAlgebra.algebraicIndependent_basis_columnClass` and
  `TauCeti.PGroupHallAlgebra.adjoin_range_basis_columnClass`: the classes `u_{(1^r)}`, `r ≥ 1`, are
  algebraically independent over `ℤ` and generate the Hall algebra as a ring.
* `TauCeti.PGroupHallAlgebra.mvPolynomialEquiv_mem_homogeneousSubmodule_iff`: when `X_r` has weight
  `r + 1`, the isomorphism matches the weighted homogeneous polynomials of weight `n` with the
  combinations of classes of size `n`.
* The Hall algebra is an integral domain and a unique factorization domain.

## Proof

Multiplicativity: the Hall product is commutative (`TauCeti.hallMul_comm`), associative
(`TauCeti.hallMul_assoc`) and unital (`TauCeti.hallMul_single_zero_left`), so an ordered product
of basis vectors does not depend on the order of its factors, and the product of the images of
two monomials is the image of their product.

Bijectivity: the monomial `∏_r X_r ^ (s r)` corresponds to the class `λ` whose conjugate has
`s r` parts equal to `r + 1` (`TauCeti.sigmaPartitionEquivFinsupp`, followed by conjugation), and
its image is the product `TauCeti.elementaryProduct p λ` of the classes `u_{(1^c)}` along the
columns of `λ`. By `TauCeti.elementaryProduct_unitriangular` this is `u_λ` plus classes of the
same size strictly dominated by `λ`, hence of smaller rank, where the rank of a class is the sum
`n(λ') = ∑ᵢ (λᵢ choose 2)` of the column indices of the cells of its Young diagram
(`Nat.Partition.StrictlyDominates.sum_cells_snd_lt`). So Steinitz's map, read in the basis of
monomials, is unitriangular for a well-founded ranking, hence bijective
(`Finsupp.bijective_of_isUnit_of_apply_lt_of_wellFoundedLT`).

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §2, (2.3).
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 ii) and its proof.
-/

public section

open Finsupp MvPolynomial

namespace TauCeti

open FinAbPGroupClass

/-- The image of the monomial `∏_r X_r ^ (s r)` in the Hall algebra: the product of the classes
`u_{(1^{r+1})}` of the elementary abelian groups, `u_{(1^{r+1})}` taken `s r` times, multiplied
from the left in increasing order of `r`, starting from the unit `u_∅`. -/
noncomputable def monomialProduct (p : ℕ) (s : ℕ →₀ ℕ) : FinAbPGroupClass →₀ ℤ :=
  columnProduct p ((s.toMultiset.sort (· ≤ ·)).map (· + 1))

/-- The image of the monomial `1` is the class `u_∅` of the trivial group. -/
@[simp]
theorem monomialProduct_zero (p : ℕ) : monomialProduct p 0 = single 0 1 := by
  simp [monomialProduct]

/-- The image of the variable `X_r` is the class `u_{(1^{r+1})}` of the elementary abelian group
of rank `r + 1`. -/
@[simp]
theorem monomialProduct_single_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    monomialProduct p (Finsupp.single r 1) = single (columnClass (r + 1)) 1 := by
  simp [monomialProduct, hp]

/-- **Steinitz's map** from the integer polynomial ring in the variables `X_0, X_1, …` to the
Hall algebra: the `ℤ`-linear map sending each monomial `∏_r X_r ^ (s r)` to the ordered Hall
product `monomialProduct p s`, so that `X_r ↦ u_{(1^{r+1})}`. -/
noncomputable def steinitzMap (p : ℕ) : MvPolynomial ℕ ℤ →ₗ[ℤ] FinAbPGroupClass →₀ ℤ :=
  (basisMonomials ℕ ℤ).constr ℤ (monomialProduct p)

/-- Steinitz's map on a monomial. -/
@[simp]
theorem steinitzMap_monomial (p : ℕ) (s : ℕ →₀ ℕ) (a : ℤ) :
    steinitzMap p (monomial s a) = a • monomialProduct p s := by
  rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul, mul_one]
  have h := (basisMonomials ℕ ℤ).constr_basis ℤ (monomialProduct p) s
  rw [coe_basisMonomials] at h
  rw [steinitzMap, h]

/-- Steinitz's map sends `1` to the class `u_∅` of the trivial group. -/
@[simp]
theorem steinitzMap_one (p : ℕ) : steinitzMap p 1 = single 0 1 := by
  rw [← C_1, C_apply, steinitzMap_monomial, one_smul, monomialProduct_zero]

/-- Steinitz's map sends the variable `X_r` to the class `u_{(1^{r+1})}` of the elementary
abelian group of rank `r + 1`. -/
@[simp]
theorem steinitzMap_X {p : ℕ} (hp : 1 < p) (r : ℕ) :
    steinitzMap p (X r) = single (columnClass (r + 1)) 1 := by
  rw [X, steinitzMap_monomial, one_smul, monomialProduct_single_one hp]

/-! ### Multiplicativity -/

section Multiplicativity

variable {p : ℕ}

/-- **Multiplicativity on monomials.** The image of a product of monomials is the Hall product of
their images. -/
theorem monomialProduct_add (hp : p.Prime) (s t : ℕ →₀ ℕ) :
    monomialProduct p (s + t) = hallMul p (monomialProduct p s) (monomialProduct p t) := by
  rw [monomialProduct, monomialProduct, monomialProduct, ← columnProduct_append hp,
    ← List.map_append]
  refine columnProduct_perm hp (List.Perm.map _ ?_)
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
    Multiset.sort_eq, toMultiset_add]

/-- **Multiplicativity of Steinitz's map.** For `p` prime, Steinitz's map sends products of
polynomials to Hall products. -/
theorem steinitzMap_mul (hp : p.Prime) (f g : MvPolynomial ℕ ℤ) :
    steinitzMap p (f * g) = hallMul p (steinitzMap p f) (steinitzMap p g) := by
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf', LinearMap.add_apply]
  | monomial s a =>
  induction g using MvPolynomial.induction_on' with
  | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']
  | monomial t b =>
  rw [monomial_mul_monomial, steinitzMap_monomial, steinitzMap_monomial, steinitzMap_monomial,
    monomialProduct_add hp, LinearMap.map_smul₂, map_smul, mul_smul]

end Multiplicativity

/-! ### Bijectivity -/

section Bijectivity

/-- The bijection between monomials and classes: the monomial `∏_r X_r ^ (s r)` corresponds to
the class whose conjugate has `s r` parts equal to `r + 1`. -/
private def monomialEquiv : (ℕ →₀ ℕ) ≃ FinAbPGroupClass :=
  sigmaPartitionEquivFinsupp.symm.trans <| Equiv.sigmaCongrRight fun _ ↦
    Function.Involutive.toPerm _ Nat.Partition.conjugate_conjugate

/-- The class corresponding to a monomial is the conjugate of the class given by the multiplicities
of its exponents. -/
private theorem monomialEquiv_apply (s : ℕ →₀ ℕ) :
    monomialEquiv s = ⟨_, (sigmaPartitionEquivFinsupp.symm s).2.conjugate⟩ :=
  rfl

/-- The class corresponding to the monomial `∏_r X_r ^ (s r)` has columns of lengths `r + 1`,
each repeated `s r` times. -/
private theorem conjugate_parts_monomialEquiv (s : ℕ →₀ ℕ) :
    (monomialEquiv s).2.conjugate.parts = (toMultiset s).map (· + 1) := by
  rw [monomialEquiv_apply, Nat.Partition.conjugate_conjugate,
    parts_sigmaPartitionEquivFinsupp_symm]

/-- The image of a monomial is the product of the classes `u_{(1^c)}` along the columns of the
corresponding class. -/
private theorem monomialProduct_eq_elementaryProduct {p : ℕ} (hp : p.Prime) (s : ℕ →₀ ℕ) :
    monomialProduct p s = elementaryProduct p (monomialEquiv s) := by
  rw [monomialProduct, elementaryProduct_eq_columnProduct]
  refine columnProduct_perm hp ?_
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.sort_eq,
    conjugate_parts_monomialEquiv]

/-- **Bijectivity of Steinitz's map.** For `p` prime, Steinitz's map is bijective. -/
theorem steinitzMap_bijective {p : ℕ} (hp : p.Prime) : Function.Bijective (steinitzMap p) := by
  -- In the basis of monomials, Steinitz's map sends a monomial to the column product of its class.
  have hf (s : ℕ →₀ ℕ) :
      (steinitzMap p ∘ₗ (basisMonomials ℕ ℤ).repr.symm.toLinearMap) (Finsupp.single s 1) =
        elementaryProduct p (monomialEquiv s) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_symm_single_one,
      coe_basisMonomials, steinitzMap_monomial, one_smul, monomialProduct_eq_elementaryProduct hp]
  -- The column products are unitriangular for the sum of the column indices of the cells.
  refine ((basisMonomials ℕ ℤ).repr.symm.bijective.of_comp_iff _).1 <|
    Finsupp.bijective_of_isUnit_of_apply_lt_of_wellFoundedLT
      (f := steinitzMap p ∘ₗ (basisMonomials ℕ ℤ).repr.symm.toLinearMap)
      (fun s ↦ ∑ c ∈ (YoungDiagram.ofPartition (monomialEquiv s).2).cells, c.2) monomialEquiv
      (fun s ↦ ?_) fun s t hst h ↦ ?_
  · rw [hf, (elementaryProduct_unitriangular hp _).1]
    exact isUnit_one
  · rw [hf] at h
    obtain ⟨hsize, hdom⟩ := (elementaryProduct_unitriangular hp _).2 _ h
    have hne := monomialEquiv.injective.ne hst
    generalize monomialEquiv s = A at *
    generalize monomialEquiv t = B at *
    obtain ⟨n, α⟩ := A
    obtain ⟨m, β⟩ := B
    obtain rfl : m = n := hsize
    exact (Nat.Partition.strictlyDominates_iff.2
      ⟨hdom, fun h ↦ hne (congrArg _ h)⟩).sum_cells_snd_lt

/-- **Steinitz's theorem.** For `p` prime, Steinitz's map is bijective and multiplicative: the
Hall algebra of finite abelian `p`-groups is the polynomial ring over `ℤ` in the classes
`u_{(1^r)}`, `r ≥ 1`, of the elementary abelian groups. -/
theorem steinitzMap_bijective_mul {p : ℕ} (hp : p.Prime) :
    Function.Bijective (steinitzMap p) ∧
      ∀ f g : MvPolynomial ℕ ℤ,
        steinitzMap p (f * g) = hallMul p (steinitzMap p f) (steinitzMap p g) :=
  ⟨steinitzMap_bijective hp, steinitzMap_mul hp⟩

end Bijectivity

/-! ### The Hall algebra as a polynomial ring -/

namespace PGroupHallAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- The value of a polynomial at the classes `u_{(1^{r+1})}`, computed in the ring
`TauCeti.PGroupHallAlgebra p`, has the coefficients given by Steinitz's map. -/
private theorem repr_aeval_columnClass (f : MvPolynomial ℕ ℤ) :
    (basis p).repr (aeval (fun r ↦ basis p (columnClass (r + 1))) f) = steinitzMap p f := by
  have hp : p.Prime := Fact.out
  induction f using MvPolynomial.induction_on with
  | C a => rw [C_eq_smul_one, map_smul, map_smul, map_smul, map_one, repr_one, steinitzMap_one]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f r hf =>
    rw [map_mul, repr_mul, hf, aeval_X, Module.Basis.repr_self, steinitzMap_mul hp,
      steinitzMap_X hp.one_lt]

/-- Evaluation of polynomials at the classes `u_{(1^{r+1})}` is bijective. -/
private theorem bijective_aeval_columnClass :
    Function.Bijective (aeval (R := ℤ) fun r ↦ basis p (columnClass (r + 1))) := by
  refine ((basis p).repr.bijective.of_comp_iff' _).1 ?_
  convert steinitzMap_bijective (Fact.out : p.Prime) using 1
  exact funext repr_aeval_columnClass

/-- **Steinitz's theorem**, as an isomorphism of rings: for `p` prime, the Hall algebra of finite
abelian `p`-groups is the polynomial ring `ℤ[X_0, X_1, …]`, the variable `X_r` corresponding to the
class `u_{(1^{r+1})}` of the elementary abelian group of rank `r + 1`. -/
noncomputable def mvPolynomialEquiv (p : ℕ) [Fact p.Prime] :
    MvPolynomial ℕ ℤ ≃ₐ[ℤ] PGroupHallAlgebra p :=
  AlgEquiv.ofBijective (aeval fun r ↦ basis p (columnClass (r + 1))) bijective_aeval_columnClass

/-- The isomorphism `ℤ[X_0, X_1, …] ≃ₐ[ℤ] PGroupHallAlgebra p` is evaluation at the classes
`u_{(1^{r+1})}`. -/
theorem mvPolynomialEquiv_apply (f : MvPolynomial ℕ ℤ) :
    mvPolynomialEquiv p f = aeval (fun r ↦ basis p (columnClass (r + 1))) f :=
  (rfl)

/-- The isomorphism `ℤ[X_0, X_1, …] ≃ₐ[ℤ] PGroupHallAlgebra p` sends `X_r` to `u_{(1^{r+1})}`. -/
@[simp]
theorem mvPolynomialEquiv_X (r : ℕ) :
    mvPolynomialEquiv p (X r) = basis p (columnClass (r + 1)) := by
  rw [mvPolynomialEquiv_apply, aeval_X]

/-- The inverse isomorphism sends `u_{(1^{r+1})}` to `X_r`. -/
@[simp]
theorem mvPolynomialEquiv_symm_basis_columnClass (r : ℕ) :
    (mvPolynomialEquiv p).symm (basis p (columnClass (r + 1))) = X r := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_X]

/-- The coefficients of the element of the Hall algebra corresponding to a polynomial are given by
Steinitz's map. -/
@[simp]
theorem repr_mvPolynomialEquiv (f : MvPolynomial ℕ ℤ) :
    (basis p).repr (mvPolynomialEquiv p f) = steinitzMap p f := by
  rw [mvPolynomialEquiv_apply, repr_aeval_columnClass]

/-- The classes `u_{(1^r)}`, `r ≥ 1`, of the elementary abelian groups are algebraically independent
over `ℤ` in the Hall algebra. -/
theorem algebraicIndependent_basis_columnClass (p : ℕ) [Fact p.Prime] :
    AlgebraicIndependent ℤ fun r ↦ basis p (columnClass (r + 1)) :=
  algebraicIndependent_iff_injective_aeval.2 bijective_aeval_columnClass.injective

/-- The classes `u_{(1^r)}`, `r ≥ 1`, of the elementary abelian groups generate the Hall algebra as
a ring. -/
theorem adjoin_range_basis_columnClass (p : ℕ) [Fact p.Prime] :
    Algebra.adjoin ℤ (Set.range fun r ↦ basis p (columnClass (r + 1))) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  exact bijective_aeval_columnClass.surjective

/-- A ring homomorphism out of the Hall algebra is determined by its values on the classes
`u_{(1^r)}`, `r ≥ 1`, of the elementary abelian groups. -/
@[ext]
theorem ringHom_ext {R : Type*} [Semiring R] {φ ψ : PGroupHallAlgebra p →+* R}
    (h : ∀ r, φ (basis p (columnClass (r + 1))) = ψ (basis p (columnClass (r + 1)))) : φ = ψ := by
  refine (RingHom.cancel_right (f := (mvPolynomialEquiv p : MvPolynomial ℕ ℤ →+* _))
    (mvPolynomialEquiv p).surjective).1 (ringHom_ext' (Subsingleton.elim _ _) fun r ↦ ?_)
  simpa using h r

/-- The Hall algebra of finite abelian `p`-groups is an integral domain. -/
instance : IsDomain (PGroupHallAlgebra p) :=
  (mvPolynomialEquiv p).symm.toMulEquiv.isDomain

/-- The Hall algebra of finite abelian `p`-groups is a unique factorization domain. -/
instance : UniqueFactorizationMonoid (PGroupHallAlgebra p) :=
  (mvPolynomialEquiv p).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- **Steinitz's theorem, graded**: give the variable `X_r` the weight `r + 1`. Then an element of
the Hall algebra is a combination of classes of size `n` exactly when the corresponding polynomial
is weighted homogeneous of weight `n`. -/
@[simp]
theorem mvPolynomialEquiv_mem_homogeneousSubmodule_iff {f : MvPolynomial ℕ ℤ} {n : ℕ} :
    mvPolynomialEquiv p f ∈ homogeneousSubmodule p n ↔
      f.IsWeightedHomogeneous (fun r ↦ r + 1) n := by
  have hX (r : ℕ) : basis p (columnClass (r + 1)) ∈ homogeneousSubmodule p (r + 1) := by
    simpa using basis_mem_homogeneousSubmodule p (columnClass (r + 1))
  rw [← map_aeval_weightedHomogeneousSubmodule (homogeneousSubmodule p) hX
    bijective_aeval_columnClass.surjective n, mvPolynomialEquiv_apply]
  simp [bijective_aeval_columnClass.injective.eq_iff]

end PGroupHallAlgebra

end TauCeti
