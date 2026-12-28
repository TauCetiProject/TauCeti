/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Evaluation
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Ordered

/-!
# The ordered Poincaré--Birkhoff--Witt basis

For any ordered basis `b` of a Lie algebra over a commutative ring, the products of its canonical
generators in increasing order form a basis of the enveloping algebra. The indices are finitely
supported natural exponents. The value at an exponent is the corresponding ordered product,
with coefficient `1`, including the empty product `1`.

The evaluation of the polynomial representation gives a linear equivalence with multivariate
polynomials carrying these basis vectors to the usual monomials. This is an equivalence of
modules; the enveloping algebra need not be commutative.

## Main results

* `Module.Basis.pbwBasis`: the ordered monomial basis of the enveloping algebra.
* `Module.Basis.pbwBasis_eq_prod_pow`: its value as the increasing product of generator powers.
* `Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr`: the basis is adapted to the PBW filtration,
  which in degree `k` is spanned by the basis vectors of total degree at most `k`.
* `Module.Basis.pbwEquiv`: the linear equivalence with multivariate polynomials.
* `Module.Basis.map_pbwBasis_of_apply_eq_smul`, `Module.Basis.pbwBasis_repr_map_of_apply_eq_smul`:
  a Lie map sending `b' i` to `a i • b i` multiplies the PBW monomial `b'^α`, and the `α`-th PBW
  coordinate, by `∏ i, a i ^ α i`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.4.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

namespace Module.Basis

open MvPolynomial TauCeti.UniversalEnvelopingAlgebra

universe u v w

variable {R : Type u} {L : Type v} {ι : Type w}
  [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Basis ι R L)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- The ordered monomial with exponent vector `n`: repeat each generator `n i` times and
multiply the resulting word in increasing order. -/
private noncomputable def pbwBasisMonomial (n : ι →₀ ℕ) : U :=
  pbwMonomial R L b (n.toMultiset.sort (· ≤ ·))

/-- The ordered-word formula for a PBW basis monomial. -/
private theorem pbwBasisMonomial_def (n : ι →₀ ℕ) :
    b.pbwBasisMonomial n = pbwMonomial R L b (n.toMultiset.sort (· ≤ ·)) :=
  (rfl)

@[simp]
private theorem pbwBasisMonomial_zero : b.pbwBasisMonomial 0 = 1 := by
  simp [pbwBasisMonomial, Finsupp.toMultiset_zero]

/-- Ordered words are precisely the monomials indexed by their multiplicities. -/
private theorem pbwBasisMonomial_toFinsupp {word : List ι} (hword : word.Pairwise (· ≤ ·)) :
    b.pbwBasisMonomial (Multiset.toFinsupp (word : Multiset ι)) = pbwMonomial R L b word := by
  rw [pbwBasisMonomial_def, Multiset.toFinsupp_toMultiset, Multiset.coe_sort,
    List.mergeSort_eq_self (· ≤ ·) hword]

@[simp]
private theorem pbwEval_pbwBasisMonomial (n : ι →₀ ℕ) :
    b.pbwEval (b.pbwBasisMonomial n) = monomial n 1 := by
  rw [pbwBasisMonomial_def, pbwEval_pbwMonomial b (Multiset.pairwise_sort _ _),
    Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

/-- The ordered monomials in a basis are linearly independent. -/
private theorem linearIndependent_pbwBasisMonomial : LinearIndependent R b.pbwBasisMonomial := by
  apply LinearIndependent.of_comp b.pbwEval
  simpa [Function.comp_def] using (basisMonomials ι R).linearIndependent

/-- The ordered monomials in a basis span the enveloping algebra. -/
private theorem span_range_pbwBasisMonomial :
    Submodule.span R (Set.range b.pbwBasisMonomial) = ⊤ := by
  apply top_unique
  rw [← span_iUnion_orderedPBWMonomials_eq_top R L b b.span_eq]
  apply Submodule.span_mono
  intro a ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
  obtain ⟨word, hword, _, rfl⟩ := (mem_orderedPBWMonomials_iff R L b).1 hk
  exact ⟨Multiset.toFinsupp (word : Multiset ι), b.pbwBasisMonomial_toFinsupp hword⟩

/-- The Poincaré--Birkhoff--Witt basis: ordered monomials in a chosen basis of the Lie algebra,
over an arbitrary commutative ring. -/
noncomputable def pbwBasis : Basis (ι →₀ ℕ) R U :=
  Basis.mk b.linearIndependent_pbwBasisMonomial b.span_range_pbwBasisMonomial.ge

private theorem pbwBasis_apply_aux (n : ι →₀ ℕ) : b.pbwBasis n = b.pbwBasisMonomial n :=
  Basis.mk_apply _ _ n

/-- The basis vector at `n` is the word containing `n i` copies of each generator, sorted in
increasing order. -/
theorem pbwBasis_apply (n : ι →₀ ℕ) :
    b.pbwBasis n = pbwMonomial R L b (n.toMultiset.sort (· ≤ ·)) := by
  rw [pbwBasis_apply_aux, pbwBasisMonomial_def]

@[simp]
theorem pbwBasis_zero : b.pbwBasis 0 = 1 := by
  rw [pbwBasis_apply_aux, pbwBasisMonomial_zero]

/-- The ordered PBW monomials of word length at most `k` are exactly the PBW basis vectors whose
exponent vectors have total degree at most `k`. -/
theorem orderedPBWMonomials_eq_image_pbwBasis (k : ℕ) :
    orderedPBWMonomials R L b k = b.pbwBasis '' {n | n.degree ≤ k} := by
  ext a
  rw [mem_orderedPBWMonomials_iff]
  constructor
  · rintro ⟨word, hword, hk, rfl⟩
    refine ⟨Multiset.toFinsupp (word : Multiset ι), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← Finsupp.card_toMultiset_eq_degree,
        Multiset.toFinsupp_toMultiset]
      exact hk
    · rw [pbwBasis_apply_aux, b.pbwBasisMonomial_toFinsupp hword]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨_, Multiset.pairwise_sort _ _, ?_, (b.pbwBasis_apply n).symm⟩
    rwa [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]

/-- **The PBW basis is adapted to the PBW filtration.** Filtration degree `k` is spanned by the PBW
basis vectors of total degree at most `k`. -/
theorem span_image_pbwBasis_eq_pbwFiltration (k : ℕ) :
    Submodule.span R (b.pbwBasis '' {n | n.degree ≤ k}) = pbwFiltration R L k := by
  rw [← orderedPBWMonomials_eq_image_pbwBasis b, span_orderedPBWMonomials_eq_pbwFiltration R L (⇑b)
    b.span_eq]

/-- An element has PBW filtration degree at most `k` exactly when its PBW coordinates are
supported on exponent vectors of total degree at most `k`. -/
theorem mem_pbwFiltration_iff_pbwBasis_repr {k : ℕ} {a : U} :
    a ∈ pbwFiltration R L k ↔ ∀ n ∈ (b.pbwBasis.repr a).support, n.degree ≤ k := by
  rw [← span_image_pbwBasis_eq_pbwFiltration b, Basis.mem_span_image]
  simp [Set.subset_def]

/-- PBW evaluation sends each ordered basis vector to the corresponding polynomial monomial. -/
@[simp]
theorem pbwEval_pbwBasis (n : ι →₀ ℕ) : b.pbwEval (b.pbwBasis n) = monomial n 1 := by
  rw [pbwBasis_apply_aux, pbwEval_pbwBasisMonomial]

/-- The PBW evaluation is bijective: it carries the ordered basis to the polynomial basis. -/
theorem pbwEval_bijective : Function.Bijective b.pbwEval := by
  have h : b.pbwEval = b.pbwBasis.equiv (basisMonomials ι R) (Equiv.refl _) := by
    apply b.pbwBasis.ext
    intro n
    calc
      b.pbwEval (b.pbwBasis n) = basisMonomials ι R n := by simp
      _ = _ := (Basis.equiv_apply b.pbwBasis n (basisMonomials ι R) (Equiv.refl _)).symm
  rw [h]
  exact (b.pbwBasis.equiv (basisMonomials ι R) (Equiv.refl _)).bijective

/-- The linear PBW equivalence with polynomials, normalized by the ordered monomial basis. -/
noncomputable def pbwEquiv : U ≃ₗ[R] MvPolynomial ι R :=
  LinearEquiv.ofBijective b.pbwEval b.pbwEval_bijective

@[simp]
theorem pbwEquiv_apply (a : U) : b.pbwEquiv a = b.pbwEval a :=
  (rfl)

@[simp]
theorem pbwEquiv_symm_monomial (n : ι →₀ ℕ) :
    b.pbwEquiv.symm (monomial n 1) = b.pbwBasis n := by
  apply b.pbwEquiv.injective
  simp

/-- The basis vector at `n` is the product of `ι(b i) ^ n i`, with the support traversed in
increasing order. No commutativity of the enveloping algebra is assumed. -/
theorem pbwBasis_eq_prod_pow (n : ι →₀ ℕ) :
    b.pbwBasis n = ((n.support.sort (· ≤ ·)).map
      (fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ n i)).prod := by
  let indices := n.support.sort (· ≤ ·)
  let word := indices.flatMap fun i ↦ List.replicate (n i) i
  have hword : word.Pairwise (· ≤ ·) := by
    apply List.pairwise_flatMap.2
    refine ⟨fun i _ ↦ List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
    exact (Finset.pairwise_sort _ _).imp fun {i j} hij x hx y hy ↦ by
      simpa [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy] using hij
  have hmult : Multiset.toFinsupp (word : Multiset ι) = n := by
    have haux (l : List ι) :
        Multiset.toFinsupp ((l.flatMap fun i ↦ List.replicate (n i) i) : Multiset ι) =
          (l.map fun i ↦ Finsupp.single i (n i)).sum := by
      induction l with
      | nil => simp
      | cons i l ih =>
          rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.toFinsupp_add, ih,
            Multiset.coe_replicate, Multiset.toFinsupp_replicate]
          simp
    rw [haux, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    exact Finsupp.sum_single n
  have hprod : pbwMonomial R L b word = ((indices.map
      (fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ n i))).prod := by
    rw [pbwMonomial_def, List.map_map, List.map_flatMap]
    induction indices with
    | nil => simp
    | cons i indices ih =>
        rw [List.flatMap_cons, List.prod_append, ih]
        simp only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate,
          Function.comp_apply]
  rw [← hprod, ← b.pbwBasisMonomial_toFinsupp hword, hmult, pbwBasis_apply_aux]

/-- For a basis indexed by `Fin n`, the PBW vector is the product of generator powers in
index order, including the factors with exponent zero. -/
theorem pbwBasis_eq_prod_pow_fin {n : ℕ} (b : Basis (Fin n) R L) (c : Fin n → ℕ) :
    b.pbwBasis (Finsupp.equivFunOnFinite.symm c) =
      ((List.finRange n).map fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ c i).prod := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm c
  have hsort : ((List.finRange n).filter fun i ↦ i ∈ d.support) =
      d.support.sort (· ≤ ·) := by
    apply ((List.sortedLT_finRange n).pairwise.filter _).eq_of_mem_iff
      d.support.sortedLT_sort.pairwise
    simp
  have hprod (l : List (Fin n)) :
      ((l.filter fun i ↦ i ∈ d.support).map fun i ↦
        _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ d i).prod =
      (l.map fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ d i).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
        by_cases hi : i ∈ d.support
        · simp only [List.filter_cons, hi, decide_true, ite_true, List.map_cons,
            List.prod_cons, ih]
        · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, ite_false,
            List.map_cons, List.prod_cons, Finsupp.notMem_support_iff.mp hi, pow_zero,
            one_mul, ih]
  rw [pbwBasis_eq_prod_pow, ← hsort, hprod]
  simp only [d, Finsupp.coe_equivFunOnFinite_symm]

@[simp]
theorem pbwBasis_single (i : ι) (k : ℕ) :
    b.pbwBasis (Finsupp.single i k) = _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ k := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [pbwBasis_eq_prod_pow]
    simp [Finsupp.support_single _ hk]

end Module.Basis

namespace Module.Basis

open TauCeti.UniversalEnvelopingAlgebra

variable {R L M ι κ : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
  [LinearOrder ι] [LinearOrder κ]

/-- A Lie map taking an ordered basis into another ordered basis carries each PBW monomial to
the ambient monomial with its exponents extended by zero outside the embedded indices. -/
theorem map_pbwBasis (b : Basis ι R L) (c : Basis κ R M)
    (f : L →ₗ⁅R⁆ M) (e : ι ↪o κ) (h : ∀ i, f (b i) = c (e i)) (n : ι →₀ ℕ) :
    map R f (b.pbwBasis n) = c.pbwBasis (n.embDomain e.toEmbedding) := by
  have hsort : (n.toMultiset.sort (· ≤ ·)).map e =
      (n.embDomain e.toEmbedding).toMultiset.sort (· ≤ ·) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.toMultiset_map]
    exact Multiset.map_sort e n.toMultiset (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ ↦ e.le_iff_le.symm)
  rw [pbwBasis_apply, map_pbwMonomial, pbwBasis_apply, ← hsort]
  simp only [pbwMonomial_def, List.map_map, Function.comp_def, h]

section Rescale

variable (b : Basis ι R L) (b' : Basis ι R M) {f : M →ₗ⁅R⁆ L} {a : ι → R}

/-- **PBW monomials under a Lie map rescaling a basis.** If `f` sends the basis vector `b' i` to
`a i • b i`, it sends the PBW monomial `b'^α` to `(∏ i, a i ^ α i) • b^α`. -/
theorem map_pbwBasis_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i) (α : ι →₀ ℕ) :
    map R f (b'.pbwBasis α) = (α.prod fun i k => a i ^ k) • b.pbwBasis α := by
  rw [pbwBasis_apply, map_pbwMonomial, pbwBasis_apply]
  simp only [h]
  rw [pbwMonomial_smul, ← Finsupp.prod_map_toMultiset, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq]

/-- **PBW coordinates under a Lie map rescaling a basis.** If `f` sends `b' i` to `a i • b i`, the
`α`-th PBW coordinate of `f u` is `∏ i, a i ^ α i` times the `α`-th PBW coordinate of `u`. -/
theorem pbwBasis_repr_map_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i)
    (u : _root_.UniversalEnvelopingAlgebra R M) (α : ι →₀ ℕ) :
    b.pbwBasis.repr (map R f u) α = (α.prod fun i k => a i ^ k) * b'.pbwBasis.repr u α := by
  have key : (b.pbwBasis.coord α).comp (map R f).toLinearMap =
      (α.prod fun i k => a i ^ k) • b'.pbwBasis.coord α := b'.pbwBasis.ext fun β => by
    obtain rfl | hβ := eq_or_ne β α <;>
      simp [map_pbwBasis_of_apply_eq_smul b b' h, *]
  simpa using LinearMap.congr_fun key u

end Rescale

end Module.Basis
