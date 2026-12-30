/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.SchurAlgebra
public import TauCeti.Data.Sym.Content
import TauCeti.Data.Finsupp.MapDomain

/-!
# Word monomials in the matrix coordinates

For two words `I J : Fin n → ι`, the word monomial is `x_{I,J} = ∏ₜ X_{I t, J t}`, a homogeneous
matrix coordinate of degree `n`. Its exponent matrix is the matrix of letter-pair counts
`∑ₜ single (I t, J t) 1`. Every monomial of degree `n` arises this way, and two pairs of words
give the same monomial exactly when one is obtained from the other by permuting the places
simultaneously.

Since matrix comultiplication is multiplicative, `Δ x_{I,J} = ∑_K x_{I,K} ⊗ x_{K,J}` and
`ε x_{I,J} = δ_{I,J}`. Consequently the values of Schur-algebra elements on word monomials
multiply like matrices indexed by words, and the Schur basis element dual to a monomial is the
indicator of the pairs of words with its letter-pair counts. These are the formulas through
which the Schur algebra acts on tensor space in the word basis.

## Main declarations

* `TauCeti.MatrixMonoid.wordPairCount`: the letter-pair counts of two words.
* `TauCeti.MatrixMonoid.wordPairCount_eq_wordPairCount_iff`: two pairs of words have the same
  letter-pair counts exactly when they differ by a simultaneous place permutation.
* `TauCeti.MatrixMonoid.homogeneousWordMonomial`: the word monomial in the degree-`n`
  coordinate coalgebra.
* `TauCeti.MatrixMonoid.homogeneousWordMonomial_comp_perm`: it is unchanged by a simultaneous
  place permutation of the two words.
* `TauCeti.MatrixMonoid.comul_homogeneousWordMonomial` and
  `TauCeti.MatrixMonoid.counit_homogeneousWordMonomial`: its comultiplication and counit.
* `TauCeti.SchurAlgebra.mul_apply_homogeneousWordMonomial`: convolution evaluated on word
  monomials is matrix multiplication over words.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§2.1 and 2.3, the monomials `c_{i,j}` and
  the equivalence relation on pairs of multi-indices.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti

namespace MatrixMonoid

section WordPairCount

variable {ι : Type*} {n : ℕ}

/-- The letter-pair counts of two words `I J : Fin n → ι`: the entry at `(a, b)` is the number of
places `t` with `I t = a` and `J t = b`. It is the exponent matrix of `∏ₜ X_{I t, J t}`. -/
noncomputable def wordPairCount (I J : Fin n → ι) : (ι × ι) →₀ ℕ :=
  ∑ t, Finsupp.single (I t, J t) 1

/-- The letter-pair counts of two words, as a sum over places. -/
theorem wordPairCount_def (I J : Fin n → ι) :
    wordPairCount I J = ∑ t, Finsupp.single (I t, J t) 1 :=
  (rfl)

open scoped Finset in
/-- The entry of the letter-pair counts at `p` is the number of places `t` with
`(I t, J t) = p`. -/
@[simp]
theorem wordPairCount_apply [DecidableEq ι] (I J : Fin n → ι) (p : ι × ι) :
    wordPairCount I J p = #{t | (I t, J t) = p} := by
  simp only [wordPairCount, _root_.sum_apply, Finsupp.single_apply, Finset.card_filter,
    @eq_comm _ p]

/-- The letter-pair counts of two words of length `n` have total degree `n`. -/
@[simp]
theorem degree_wordPairCount (I J : Fin n → ι) : (wordPairCount I J).degree = n := by
  simp [wordPairCount]

/-- Every exponent matrix of total degree `n` is the letter-pair count of two words. -/
theorem exists_wordPairCount_eq {s : (ι × ι) →₀ ℕ} (hs : s.degree = n) :
    ∃ I J : Fin n → ι, wordPairCount I J = s := by
  obtain ⟨P, hP⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin n) s).mpr
    (hs.trans (Fintype.card_fin n).symm)
  exact ⟨fun t ↦ (P t).1, fun t ↦ (P t).2, hP⟩

/-- Two pairs of words have the same letter-pair counts exactly when one is obtained from the
other by permuting the places of both words simultaneously. -/
theorem wordPairCount_eq_wordPairCount_iff {I J I' J' : Fin n → ι} :
    wordPairCount I J = wordPairCount I' J' ↔
      ∃ σ : Equiv.Perm (Fin n), I ∘ σ = I' ∧ J ∘ σ = J' := by
  rw [wordPairCount, wordPairCount,
    Sym.sum_single_eq_sum_single_iff_exists_perm (f := fun t ↦ (I t, J t))
      (g := fun t ↦ (I' t, J' t))]
  simp only [funext_iff, Function.comp_apply, Prod.ext_iff, forall_and]

/-- A word pair has diagonal counts with diagonal `α` exactly when the two words agree
and their common content is `α`. -/
theorem wordPairCount_eq_mapDomain_diag_iff (I J : Fin n → ι)
    (α : ι →₀ ℕ) :
    wordPairCount I J = α.mapDomain (fun i ↦ (i, i)) ↔ I = J ∧ Sym.content J = α := by
  rw [Finsupp.eq_mapDomain_diag_iff, wordPairCount_def, Sym.content_def]
  simp only [Finsupp.mem_support_iff, Finsupp.sum_single_one_apply_ne_zero_iff,
    Finset.mem_univ, true_and, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  constructor
  · rintro ⟨hd, hc⟩
    have h : I = J := funext fun t ↦ hd (I t, J t) ⟨t, rfl⟩
    exact ⟨h, by subst J; exact hc⟩
  · rintro ⟨rfl, hc⟩
    refine ⟨?_, hc⟩
    rintro _ ⟨t, rfl⟩
    rfl

end WordPairCount

section WordMonomial

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The word monomial `x_{I,J} = ∏ₜ X_{I t, J t}` in the degree-`n` coordinate coalgebra: the
monomial basis vector whose exponent matrix is the letter-pair count of `(I, J)`. -/
noncomputable def homogeneousWordMonomial (I J : Fin n → ι) :
    (homogeneousSubcoalgebra R ι n).toSubmodule :=
  homogeneousSubcoalgebraBasis R ι n ⟨wordPairCount I J, degree_wordPairCount I J⟩

/-- A word monomial is the monomial basis vector at its letter-pair count. -/
theorem homogeneousWordMonomial_eq_basis (I J : Fin n → ι) :
    homogeneousWordMonomial R ι I J =
      homogeneousSubcoalgebraBasis R ι n ⟨wordPairCount I J, degree_wordPairCount I J⟩ :=
  (rfl)

/-- The inclusion of a word monomial is the product of the matrix entries it records. -/
@[simp]
theorem coe_homogeneousWordMonomial (I J : Fin n → ι) :
    (homogeneousWordMonomial R ι I J : coordinateBialgebra R ι) =
      coordinateBialgebraAlgEquiv R ι (∏ t, X (I t, J t)) := by
  simp only [homogeneousWordMonomial, coe_homogeneousSubcoalgebraBasis]
  rw [wordPairCount, monomial_sum_one]
  simp only [← X_pow_eq_monomial, pow_one]

/-- Two word monomials agree when the pairs of words have the same letter-pair counts. -/
theorem homogeneousWordMonomial_eq_of_wordPairCount_eq {I J I' J' : Fin n → ι}
    (h : wordPairCount I J = wordPairCount I' J') :
    homogeneousWordMonomial R ι I J = homogeneousWordMonomial R ι I' J' := by
  simp only [homogeneousWordMonomial, h]

/-- Permuting the places of both words simultaneously does not change the word monomial. -/
@[simp]
theorem homogeneousWordMonomial_comp_perm (I J : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    homogeneousWordMonomial R ι (I ∘ σ) (J ∘ σ) = homogeneousWordMonomial R ι I J :=
  homogeneousWordMonomial_eq_of_wordPairCount_eq R ι
    (wordPairCount_eq_wordPairCount_iff.2 ⟨σ, rfl, rfl⟩).symm

/-- Every monomial basis vector of the degree-`n` coordinate coalgebra is a word monomial. -/
theorem exists_homogeneousWordMonomial_eq (s : {s : (ι × ι) →₀ ℕ // s.degree = n}) :
    ∃ I J : Fin n → ι, homogeneousWordMonomial R ι I J = homogeneousSubcoalgebraBasis R ι n s := by
  obtain ⟨I, J, h⟩ := exists_wordPairCount_eq s.property
  exact ⟨I, J, congrArg _ (Subtype.ext h)⟩

/-- Matrix comultiplication of `∏ₜ X_{I t, J t}` in the ambient coordinate bialgebra. -/
private theorem comul_prod_X (I J : Fin n → ι) :
    Coalgebra.comul (R := R) (A := coordinateBialgebra R ι)
      (coordinateBialgebraAlgEquiv R ι (∏ t, X (I t, J t))) =
      ∑ K : Fin n → ι, coordinateBialgebraAlgEquiv R ι (∏ t, X (I t, K t)) ⊗ₜ[R]
        coordinateBialgebraAlgEquiv R ι (∏ t, X (K t, J t)) := by
  -- write each `X ⊗ X` as a product of the two inclusions, so that the product over places of
  -- the sums expands into a sum over words of products of inclusions
  have h (i j k : ι) : (X (i, k) ⊗ₜ[R] X (k, j) : CoordinateRing R ι ⊗[R] CoordinateRing R ι) =
      Algebra.TensorProduct.includeLeft (S := R) (X (i, k)) *
        Algebra.TensorProduct.includeRight (X (k, j)) := by simp
  rw [coordinateBialgebra_comul_apply, map_prod]
  simp only [comul_X, h]
  rw [Finset.prod_univ_sum, map_sum]
  refine Fintype.sum_congr _ _ fun K ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
  simp [Algebra.TensorProduct.tmul_mul_tmul, -map_prod]

/-- **Comultiplication of a word monomial.** Matrix multiplication gives
`Δ x_{I,J} = ∑_K x_{I,K} ⊗ x_{K,J}`, summed over all words `K`. -/
theorem comul_homogeneousWordMonomial (I J : Fin n → ι) :
    Coalgebra.comul (R := R) (homogeneousWordMonomial R ι I J) =
      ∑ K : Fin n → ι, homogeneousWordMonomial R ι I K ⊗ₜ[R] homogeneousWordMonomial R ι K J := by
  let : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  apply TensorProduct.map_injective_of_flat_flat
    (homogeneousSubcoalgebra R ι n).toSubmodule.subtype
    (homogeneousSubcoalgebra R ι n).toSubmodule.subtype
    Subtype.val_injective Subtype.val_injective
  rw [Subcoalgebra.comul_apply, Subcoalgebra.map_subtype_comulLinearMap,
    coe_homogeneousWordMonomial, comul_prod_X, map_sum]
  simp

/-- **Counit of a word monomial.** The identity matrix gives `ε x_{I,J} = δ_{I,J}`. -/
@[simp↓]
theorem counit_homogeneousWordMonomial (I J : Fin n → ι) :
    Coalgebra.counit (R := R) (homogeneousWordMonomial R ι I J) = if I = J then 1 else 0 := by
  rw [Subcoalgebra.counit_apply, coe_homogeneousWordMonomial, coordinateBialgebra_counit_apply,
    map_prod]
  simp [Finset.prod_boole, funext_iff]

end WordMonomial

end MatrixMonoid

namespace SchurAlgebra

open MatrixMonoid

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **Convolution on word monomials is matrix multiplication over words.** -/
theorem mul_apply_homogeneousWordMonomial (f g : SchurAlgebra R ι n) (I J : Fin n → ι) :
    (f * g) (homogeneousWordMonomial R ι I J) =
      ∑ K : Fin n → ι,
        f (homogeneousWordMonomial R ι I K) * g (homogeneousWordMonomial R ι K J) := by
  rw [LinearMap.convMul_apply, comul_homogeneousWordMonomial]
  simp

/-- The unit of the Schur algebra takes the value `δ_{I,J}` on the word monomial `x_{I,J}`. -/
@[simp↓]
theorem one_apply_homogeneousWordMonomial (I J : Fin n → ι) :
    (1 : SchurAlgebra R ι n) (homogeneousWordMonomial R ι I J) = if I = J then 1 else 0 := by
  rw [LinearMap.convOne_apply, counit_homogeneousWordMonomial, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The Schur basis element dual to the monomial with exponent matrix `s` is the indicator of the
pairs of words whose letter-pair count is `s`. -/
@[simp]
theorem basis_apply_homogeneousWordMonomial (s : {s : (ι × ι) →₀ ℕ // s.degree = n})
    (I J : Fin n → ι) :
    basis R ι n s (homogeneousWordMonomial R ι I J) =
      if wordPairCount I J = s.val then 1 else 0 := by
  simp [homogeneousWordMonomial_eq_basis, Subtype.ext_iff]

/-- Two elements of the Schur algebra agree when they agree on every word monomial. -/
theorem ext_homogeneousWordMonomial {f g : SchurAlgebra R ι n}
    (h : ∀ I J : Fin n → ι,
      f (homogeneousWordMonomial R ι I J) = g (homogeneousWordMonomial R ι I J)) :
    f = g := by
  apply WithConv.ext
  refine (homogeneousSubcoalgebraBasis R ι n).ext fun s ↦ ?_
  obtain ⟨I, J, hs⟩ := exists_homogeneousWordMonomial_eq R ι s
  rw [← hs]
  exact h I J

end SchurAlgebra

end TauCeti
