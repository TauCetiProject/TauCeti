/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Algebra
import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
import TauCeti.LinearAlgebra.Basis.OfTriangular

/-!
# Steinitz's theorem

Let `p` be a prime. The Hall algebra of finite abelian `p`-groups, the free abelian group
`TauCeti.FinAbPGroupClass →₀ ℤ` on the partition classes with the Hall product
`TauCeti.hallMul p`, is the polynomial ring over `ℤ` in the classes `u_{(1^r)}`, `r ≥ 1`, of the
elementary abelian groups (Steinitz, Hall).

## Main definitions

* `TauCeti.monomialProduct p s`: the image of the monomial `∏_r X_r ^ (s r)`, the product of the
  classes `u_{(1^{r+1})}`, each taken `s r` times, multiplied from the left in increasing order
  of `r`, starting from the unit `u_∅`.
* `TauCeti.steinitzMap p`: the `ℤ`-linear map `ℤ[X_0, X_1, …] → (FinAbPGroupClass →₀ ℤ)` sending
  each monomial to its `monomialProduct`, so that `X_r ↦ u_{(1^{r+1})}`.

## Main results

* `TauCeti.steinitzMap_mul`: for `p` prime, `steinitzMap p` is multiplicative for the Hall
  product.
* `TauCeti.steinitzMap_bijective`: for `p` prime, `steinitzMap p` is bijective.
* `TauCeti.steinitzMap_bijective_mul`: **Steinitz's theorem**, the conjunction of the two.

## Proof

Multiplicativity: the Hall product is commutative (`TauCeti.hallMul_comm`), associative
(`TauCeti.hallMul_assoc`) and unital (`TauCeti.hallMul_single_zero_left`), so an ordered product
of basis vectors does not depend on the order of its factors, and the product of the images of
two monomials is the image of their product.

Bijectivity: the monomial `∏_r X_r ^ (s r)` corresponds to the class `λ` whose conjugate has
`s r` parts equal to `r + 1` (`TauCeti.sigmaPartitionEquivFinsupp`, followed by conjugation), and
its image is the product `TauCeti.elementaryProduct p λ` of the classes `u_{(1^c)}` along the
columns of `λ`. By `TauCeti.elementaryProduct_unitriangular` this is `u_λ` plus classes of the
same size strictly dominated by `λ`, hence of smaller rank, where the rank of a class is the
number of partitions of its size that it strictly dominates. So the column products form a basis
(`Module.Basis.ofTriangular`), and Steinitz's map sends the basis of monomials onto it.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §3.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 ii) and its proof.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial

open FinAbPGroupClass

/-- The image of the monomial `∏_r X_r ^ (s r)` in the Hall algebra: the product of the classes
`u_{(1^{r+1})}` of the elementary abelian groups, `u_{(1^{r+1})}` taken `s r` times, multiplied
from the left in increasing order of `r`, starting from the unit `u_∅`. -/
noncomputable def monomialProduct (p : ℕ) (s : ℕ →₀ ℕ) : FinAbPGroupClass →₀ ℤ :=
  ((s.toMultiset.sort (· ≤ ·)).map fun r ↦ single (columnClass (r + 1)) (1 : ℤ)).foldl
    (fun f g ↦ hallMul p f g) (single 0 1)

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
  rw [← C_1, C_apply, steinitzMap_monomial, one_smul, monomialProduct]
  simp

/-- Steinitz's map sends the variable `X_r` to the class `u_{(1^{r+1})}` of the elementary
abelian group of rank `r + 1`. -/
@[simp]
theorem steinitzMap_X {p : ℕ} (hp : 1 < p) (r : ℕ) :
    steinitzMap p (X r) = single (columnClass (r + 1)) 1 := by
  rw [X, steinitzMap_monomial, one_smul, monomialProduct, toMultiset_single, one_smul,
    Multiset.sort_singleton]
  simp [hallMul_single_zero_left hp]

/-! ### Multiplicativity -/

section Multiplicativity

variable {p : ℕ}

/-- For `p` prime the Hall product is right-commutative, so ordered products of its factors do
not depend on their order. -/
private theorem rightCommutative_hallMul (hp : p.Prime) :
    RightCommutative fun f g : FinAbPGroupClass →₀ ℤ ↦ hallMul p f g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨fun a x y ↦ by rw [hallMul_assoc hp, hallMul_comm p x y, ← hallMul_assoc hp]⟩

/-- An ordered product starting from `a` is `a` times the ordered product starting from the
unit. -/
private theorem foldl_hallMul (hp : p.Prime) (a : FinAbPGroupClass →₀ ℤ)
    (l : List (FinAbPGroupClass →₀ ℤ)) :
    l.foldl (fun f g ↦ hallMul p f g) a =
      hallMul p a (l.foldl (fun f g ↦ hallMul p f g) (single 0 1)) := by
  induction l generalizing a with
  | nil => simp [hallMul_single_zero_right hp.one_lt]
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (hallMul p (single 0 1) x),
      hallMul_single_zero_left hp.one_lt, one_smul, hallMul_assoc hp]

/-- **Multiplicativity on monomials.** The image of a product of monomials is the Hall product of
their images. -/
theorem monomialProduct_add (hp : p.Prime) (s t : ℕ →₀ ℕ) :
    monomialProduct p (s + t) = hallMul p (monomialProduct p s) (monomialProduct p t) := by
  have := rightCommutative_hallMul hp
  have hperm : ((s + t).toMultiset.sort (· ≤ ·)).Perm
      (s.toMultiset.sort (· ≤ ·) ++ t.toMultiset.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.sort_eq, toMultiset_add]
  rw [monomialProduct, (hperm.map _).foldl_eq, List.map_append, List.foldl_append,
    foldl_hallMul hp, ← monomialProduct, ← monomialProduct]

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

/-- The class of the conjugate partition. -/
private def conjClass (A : FinAbPGroupClass) : FinAbPGroupClass :=
  ⟨A.1, A.2.conjugate⟩

private theorem conjClass_conjClass (A : FinAbPGroupClass) : conjClass (conjClass A) = A := by
  simp [conjClass]

/-- The bijection between monomials and classes: the monomial `∏_r X_r ^ (s r)` corresponds to
the class whose conjugate has `s r` parts equal to `r + 1`. -/
private def monomialEquiv : (ℕ →₀ ℕ) ≃ FinAbPGroupClass where
  toFun s := conjClass (sigmaPartitionEquivFinsupp.symm s)
  invFun A := sigmaPartitionEquivFinsupp (conjClass A)
  left_inv s := by simp [conjClass_conjClass]
  right_inv A := by simp [conjClass_conjClass]

private theorem monomialEquiv_apply (s : ℕ →₀ ℕ) :
    monomialEquiv s = conjClass (sigmaPartitionEquivFinsupp.symm s) :=
  rfl

/-- The class corresponding to the monomial `∏_r X_r ^ (s r)` has columns of lengths `r + 1`,
each repeated `s r` times. -/
private theorem conjugate_parts_monomialEquiv (s : ℕ →₀ ℕ) :
    (monomialEquiv s).2.conjugate.parts = (toMultiset s).map (· + 1) := by
  simp [monomialEquiv_apply, conjClass]

/-- The image of a monomial is the product of the classes `u_{(1^c)}` along the columns of the
corresponding class. -/
private theorem monomialProduct_eq_elementaryProduct {p : ℕ} (hp : p.Prime) (s : ℕ →₀ ℕ) :
    monomialProduct p s = elementaryProduct p (monomialEquiv s) := by
  have := rightCommutative_hallMul hp
  have hperm : ((s.toMultiset.sort (· ≤ ·)).map (· + 1)).Perm
      ((monomialEquiv s).2.conjugate.parts.sort (· ≥ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.sort_eq,
      conjugate_parts_monomialEquiv]
  rw [elementaryProduct_eq_foldl, ← (hperm.map _).foldl_eq, List.map_map, monomialProduct,
    Function.comp_def]

/-- The rank of a class: the number of partitions of the same size that it strictly dominates. -/
private noncomputable def dominanceRank (A : FinAbPGroupClass) : ℕ :=
  (Finset.univ.filter fun μ : Nat.Partition A.1 ↦ A.2.StrictlyDominates μ).card

/-- Strict dominance lowers the rank. -/
private theorem dominanceRank_lt {n : ℕ} {α β : n.Partition} (h : α.StrictlyDominates β) :
    dominanceRank ⟨n, β⟩ < dominanceRank ⟨n, α⟩ := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨β, ?_, ?_⟩)
  · exact Finset.monotone_filter_right _ fun μ _ hμ ↦ _root_.trans h hμ
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · exact fun hβ ↦ irrefl β (Finset.mem_filter.1 hβ).2

/-- The column product of `λ` is `u_λ` plus a combination of classes of lower rank. -/
private theorem elementaryProduct_sub_mem_span {p : ℕ} (hp : p.Prime) (A : FinAbPGroupClass) :
    elementaryProduct p A - (1 : ℤ) • Finsupp.basisSingleOne A ∈
      Submodule.span ℤ (Finsupp.basisSingleOne '' {B | dominanceRank B < dominanceRank A}) := by
  rw [Module.Basis.mem_span_image, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
  intro B hB
  rw [Finset.mem_coe, Finsupp.mem_support_iff, one_smul, Finsupp.coe_basisSingleOne,
    sub_apply, Finsupp.single_apply] at hB
  have hBA : B ≠ A := by
    rintro rfl
    simp [(elementaryProduct_unitriangular hp B).1] at hB
  simp only [hBA, ↓reduceIte, sub_zero] at hB
  obtain ⟨hsize, hdom⟩ := (elementaryProduct_unitriangular hp A).2 B hB
  obtain ⟨n, α⟩ := A
  obtain ⟨m, β⟩ := B
  obtain rfl : m = n := hsize
  exact dominanceRank_lt (Nat.Partition.strictlyDominates_iff.2
    ⟨hdom, fun h ↦ hBA (congrArg _ h.symm)⟩)

/-- **Bijectivity of Steinitz's map.** For `p` prime, Steinitz's map is bijective. -/
theorem steinitzMap_bijective {p : ℕ} (hp : p.Prime) : Function.Bijective (steinitzMap p) := by
  -- Steinitz's map sends a basis of monomials to the column products, which are unitriangular
  -- against the basis `u_λ`.
  set b := (basisMonomials ℕ ℤ).reindex monomialEquiv
  have hb (A : FinAbPGroupClass) : steinitzMap p (b A) = elementaryProduct p A := by
    rw [Module.Basis.reindex_apply, coe_basisMonomials, steinitzMap_monomial, one_smul,
      monomialProduct_eq_elementaryProduct hp, Equiv.apply_symm_apply]
  set e := (Finsupp.basisSingleOne (R := ℤ)).ofTriangular dominanceRank
    (v := elementaryProduct p) (u := fun _ ↦ 1) (fun _ ↦ isUnit_one)
    (elementaryProduct_sub_mem_span hp)
  have h : steinitzMap p = (b.equiv e (Equiv.refl _)).toLinearMap := by
    refine b.ext fun A ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.ofTriangular_apply, hb]
  rw [h]
  exact (b.equiv e (Equiv.refl _)).bijective

/-- **Steinitz's theorem.** For `p` prime, Steinitz's map is bijective and multiplicative: the
Hall algebra of finite abelian `p`-groups is the polynomial ring over `ℤ` in the classes
`u_{(1^r)}`, `r ≥ 1`, of the elementary abelian groups. -/
theorem steinitzMap_bijective_mul {p : ℕ} (hp : p.Prime) :
    Function.Bijective (steinitzMap p) ∧
      ∀ f g : MvPolynomial ℕ ℤ,
        steinitzMap p (f * g) = hallMul p (steinitzMap p f) (steinitzMap p g) :=
  ⟨steinitzMap_bijective hp, steinitzMap_mul hp⟩

end Bijectivity

end TauCeti
