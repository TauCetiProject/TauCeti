/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Sparse
public import TauCeti.RingTheory.Trace.WeightedHermiteQuery

/-! # Sign determination on finite algebras and zero-dimensional systems

Let `A` be an algebra over `K`, let `R` be a linearly ordered `K`-algebra, and let `q : J → A` be a
tuple of tests. The sign count `algHomSignCount K R q σ` is the number of `K`-algebra maps
`φ : A → R` for which `φ (q j)` has the sign `σ j` for every `j`. For a quotient
`A = K[x₁, …, xₙ] ⧸ I` the maps are the points of `I` with coordinates in `R`, so this is the
number of points at which the test polynomials have the prescribed signs
(`Ideal.algHomSignCount_mk`).

The `K`-algebra maps are a finite sample of evaluations of the multiplicative monoid of `A`, whose
sign moments are the Tarski queries `weightedQuery K R (∏ j, q j ^ e j)` with exponents
`e j ∈ {0, 1, 2}`. The sign counts are therefore recovered from Tarski queries by inverting
sign matrices. If `A` has a finite basis `b` over an ordered ring `K` and `R` is a real closed
field containing `K` as an ordered subring, each query is the Hermite expression
`b.weightedHermiteQuery`, which is computed over `K` from the trace form of `A`. So the sign
counts are determined over `K`, and do not depend on `R`.

The algebra `A` may be nonreduced, and there may be no maps `A → R` at all: each map is counted
once, irrespective of multiplicities, and the case of no maps needs no separate treatment.

## Main definitions

* `TauCeti.algHomSignCount K R q σ`: the number of `K`-algebra maps `φ : A → R` with
  `SignType.sign (φ (q j)) = σ j` for all `j`.

## Main results

* `TauCeti.sum_algHomSignCount_filter`: the counts of the sign vectors satisfying a Boolean test
  sum to the number of maps whose sign vector satisfies it.
* `TauCeti.fullInverse_mulVec_weightedQuery`,
  `TauCeti.inv_fullMatrix_submatrix_mulVec_weightedQuery`: the counts are recovered from the
  Tarski queries on all exponent rows, or on rows adapted to a covering set of sign vectors.
* `TauCeti.signInverse_kronecker_inv_mulVec_weightedQuery`: the recovery step that adjoins one
  test to a tuple whose realized sign vectors are known.
* `Module.Basis.fullInverse_mulVec_weightedHermiteQuery`: the counts are recovered from the Hermite
  queries on all exponent rows.
* `Module.Basis.exists_inv_fullMatrix_submatrix_mulVec_weightedHermiteQuery`: the counts of the
  realized sign vectors are recovered from equally many Hermite queries.
* `Module.Basis.exists_finset_card_le_forall_algHomSignCount_eq`: for `s` tests, at most
  `1 + 2 s dim A` Hermite queries determine the table of sign counts.
* `Module.Basis.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff` gives the same bound
  for uniqueness among all natural-valued tables, with no prior support or total required.
* `TauCeti.algHomSignCount_eq_of_strictMono`: the counts do not depend on the real closed field.
* `Ideal.algHomSignCount_mk`: for a polynomial quotient, the counts are numbers of points.
* `Ideal.fullInverse_mulVec_weightedHermiteQuery_mk`: the numbers of real points of a
  zero-dimensional ideal with given signs of test polynomials, from Hermite queries over the
  coefficient field.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Proposition 10.59, p. 384, and Algorithm 10.11, pp. 390–391, for sign
  determination from Tarski queries; Algorithm 12.8, p. 456, for zero-dimensional systems.
-/

public section

open scoped Matrix Kronecker
open Function (occCount)
open TauCeti.SignDetermination

namespace TauCeti

section Defs

variable {K A R J : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Semiring R] [Algebra K R]
  [LinearOrder R]

variable (K R) in
/-- The number of `K`-algebra maps `φ : A → R` such that `φ (q j)` has the sign `σ j` for every
`j`. When there are infinitely many such maps it is `0`, following the convention of `Nat.card`. -/
noncomputable def algHomSignCount (q : J → A) (σ : J → SignType) : ℕ :=
  occCount (fun (φ : A →ₐ[K] R) j => SignType.sign (φ (q j))) σ

variable (K R) in
/-- The sign counts are the occurrence counts of the family of sign vectors of the
`K`-algebra maps `A → R`. -/
theorem algHomSignCount_eq_occCount (q : J → A) (σ : J → SignType) :
    algHomSignCount K R q σ =
      occCount (fun (φ : A →ₐ[K] R) j => SignType.sign (φ (q j))) σ :=
  (rfl)

variable (K R) in
/-- The sign count is the cardinality of the type of `K`-algebra maps with the given signs. -/
theorem algHomSignCount_eq_card (q : J → A) (σ : J → SignType) :
    algHomSignCount K R q σ =
      Nat.card {φ : A →ₐ[K] R // ∀ j, SignType.sign (φ (q j)) = σ j} := by
  simp only [algHomSignCount_eq_occCount, Function.occCount_def, funext_iff]

/-- For finitely many maps, a sign vector has positive count exactly when some map realizes it. -/
@[simp, grind =]
theorem algHomSignCount_pos [Finite (A →ₐ[K] R)] {q : J → A} {σ : J → SignType} :
    0 < algHomSignCount K R q σ ↔ ∃ φ : A →ₐ[K] R, ∀ j, SignType.sign (φ (q j)) = σ j := by
  simp only [algHomSignCount_eq_occCount, Function.occCount_pos, funext_iff]

/-- Selecting or reindexing tests along `f` can only increase the count: a map with the signs `σ`
on `q` has the signs `σ ∘ f` on `q ∘ f`. In particular a sign vector has count zero if a part of
it does. -/
theorem algHomSignCount_le_comp {I : Type*} [Finite (A →ₐ[K] R)] (f : I → J) (q : J → A)
    (σ : J → SignType) :
    algHomSignCount K R q σ ≤ algHomSignCount K R (q ∘ f) (σ ∘ f) := by
  rw [algHomSignCount_eq_card, algHomSignCount_eq_card]
  exact Nat.card_le_card_of_injective
    (Subtype.map id fun _ h i => h (f i)) (Subtype.map_injective _ Function.injective_id)

/-- Transporting the tests along an isomorphism of `K`-algebras does not change the counts. -/
@[simp]
theorem algHomSignCount_algEquiv {B : Type*} [Semiring B] [Algebra K B] (e : A ≃ₐ[K] B)
    (q : J → A) (σ : J → SignType) :
    algHomSignCount K R (fun j => e (q j)) σ = algHomSignCount K R q σ := by
  rw [algHomSignCount_eq_card, algHomSignCount_eq_card]
  exact Nat.card_congr ((e.arrowCongr AlgEquiv.refl).symm.subtypeEquiv fun φ => by simp)

variable [Finite (A →ₐ[K] R)] [Fintype J] [DecidableEq J]

variable (K R) in
/-- **Boolean tests.** The counts of the sign vectors satisfying `P` sum to the number of
`K`-algebra maps whose sign vector satisfies `P`. -/
theorem sum_algHomSignCount_filter (q : J → A) (P : (J → SignType) → Prop) [DecidablePred P] :
    ∑ σ with P σ, algHomSignCount K R q σ =
      Nat.card {φ : A →ₐ[K] R // P fun j => SignType.sign (φ (q j))} := by
  simp only [algHomSignCount_eq_occCount, Function.sum_occCount, Finset.mem_filter_univ]

variable (K R) in
/-- The sign counts sum to the number of `K`-algebra maps. -/
theorem sum_algHomSignCount (q : J → A) :
    ∑ σ, algHomSignCount K R q σ = Nat.card (A →ₐ[K] R) := by
  simp only [algHomSignCount_eq_occCount]
  exact Function.sum_occCount_eq_card _ fun _ => Finset.mem_univ _

end Defs

/-- At most `dim A` sign vectors are realized. -/
theorem card_algHomSignCount_pos_le_finrank {K A R J : Type*} [CommRing K] [Ring A] [Algebra K A]
    [Module.Free K A] [Module.Finite K A] [CommRing R] [IsDomain R] [Algebra K R] [LinearOrder R]
    (q : J → A) :
    Nat.card {σ // 0 < algHomSignCount K R q σ} ≤ Module.finrank K A := by
  simp only [algHomSignCount_eq_occCount]
  exact (Function.card_occCount_pos_le _).trans (card_algHom_le_finrank K A R)

/-! ### Recovery from Tarski queries -/

section Recovery

variable {K A R J : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [CommRing R]
  [Algebra K R] [LinearOrder R]

/-- A Tarski query as a rational sum of signs over the sample of `K`-algebra maps. -/
private theorem cast_weightedQuery [Fintype (A →ₐ[K] R)] (h : A) :
    (weightedQuery K R h : ℚ) = ∑ φ : A →ₐ[K] R, (SignType.sign ((φ : A →* R) h) : ℚ) := by
  simp [weightedQuery_eq_sum]

variable [IsStrictOrderedRing R] [Finite (A →ₐ[K] R)]

variable (K R) in
/-- The sign counts are recovered from the Tarski queries of all products `∏ j, q j ^ e j` with
exponents in `{0, 1, 2}`, by the inverse of the full sign matrix. -/
theorem fullInverse_mulVec_weightedQuery [Fintype J] [DecidableEq J] (q : J → A) :
    fullInverse J *ᵥ (fun e => (weightedQuery K R (∏ j, q j ^ (e j).val) : ℚ)) =
      fun σ => (algHomSignCount K R q σ : ℚ) := by
  have := Fintype.ofFinite (A →ₐ[K] R)
  simp only [cast_weightedQuery, sum_sign_prod_pow]
  simp only [AlgHom.coe_toMonoidHom, algHomSignCount_eq_occCount]
  exact fullInverse_mulVec J _

variable (K R) in
/-- The ternary moments of the sign counts are the Tarski queries of the corresponding
products of powers. -/
theorem fullMatrix_mulVec_algHomSignCount [Fintype J] [DecidableEq J] (q : J → A) :
    fullMatrix J *ᵥ (fun σ => (algHomSignCount K R q σ : ℚ)) =
      fun e => (weightedQuery K R (∏ j, q j ^ (e j).val) : ℚ) := by
  rw [← fullInverse_mulVec_weightedQuery, Matrix.mulVec_mulVec, fullMatrix_mul_fullInverse,
    Matrix.one_mulVec]

/-- **Recovery from adapted rows.** Let the columns contain the sign vector of every `K`-algebra
map, and let the sign matrix on the chosen rows and columns be invertible. Its inverse recovers
the sign counts of the columns from the Tarski queries of the rows. -/
theorem inv_fullMatrix_submatrix_mulVec_weightedQuery [Fintype J] {C : Type*} [Fintype C]
    [DecidableEq C] (q : J → A) (columns : C → J → SignType) (rows : C → J → Fin 3)
    (cover : ∀ φ : A →ₐ[K] R, ∃ c, columns c = fun j => SignType.sign (φ (q j)))
    (hunit : IsUnit ((fullMatrix J).submatrix rows columns)) :
    ((fullMatrix J).submatrix rows columns)⁻¹ *ᵥ
        (fun c => (weightedQuery K R (∏ j, q j ^ (rows c j).val) : ℚ)) =
      fun c => (algHomSignCount K R q (columns c) : ℚ) := by
  have := Fintype.ofFinite (A →ₐ[K] R)
  simpa only [cast_weightedQuery, AlgHom.coe_toMonoidHom, algHomSignCount_eq_occCount] using
    inv_fullMatrix_submatrix_mulVec_sign (fun φ : A →ₐ[K] R => (φ : A →* R)) q columns rows
      (by simpa only [AlgHom.coe_toMonoidHom] using cover) hunit

/-- **Adjoining a test.** Let `cols` contain the sign vector of the tests `q 1, …, q s` at every
`K`-algebra map, and let `rows` give an invertible sign matrix `M` on these columns. Then
`signInverse ⊗ₖ M⁻¹` recovers the counts of all extensions of the columns by a sign of `q 0` from
the Tarski queries of the extensions of the rows by an exponent of `q 0`. All other sign vectors of
`q` have count zero, by `algHomSignCount_le_comp`. -/
theorem signInverse_kronecker_inv_mulVec_weightedQuery {s : ℕ} {C : Type*} [Fintype C]
    [DecidableEq C] (q : Fin (s + 1) → A) (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hunit : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cover : ∀ φ : A →ₐ[K] R, ∃ c, cols c = fun j => SignType.sign (φ (q j.succ))) :
    (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *ᵥ
        (fun p : Fin 3 × C => (weightedQuery K R
          (∏ j, q j ^ (Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2) j).val) : ℚ)) =
      fun p : SignType × C =>
        (algHomSignCount K R q (Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) : ℚ) := by
  have := Fintype.ofFinite (A →ₐ[K] R)
  simp only [cast_weightedQuery, sum_sign_prod_pow]
  simp only [AlgHom.coe_toMonoidHom, algHomSignCount_eq_occCount]
  exact signInverse_kronecker_inv_mulVec_moments
    (fun (φ : A →ₐ[K] R) j => SignType.sign (φ (q j))) rows cols hunit cover

variable (K R) in
/-- **The query bound.** For `s` tests and `r` algebra maps, there is a set of at most
`1 + 2 s r` exponent vectors whose Tarski queries determine the table of sign counts, among all
algebras with finitely many maps to an ordered ring and all `s`-tuples of tests in them. -/
theorem exists_finset_card_le_forall_algHomSignCount_eq {s : ℕ} (q : Fin s → A) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Nat.card (A →ₐ[K] R) ∧
      ∀ {K' A' R' : Type*} [CommSemiring K'] [CommSemiring A'] [Algebra K' A'] [CommRing R']
        [Algebra K' R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Finite (A' →ₐ[K'] R')]
        (q' : Fin s → A'),
        (∀ e ∈ T, weightedQuery K' R' (∏ j, q' j ^ (e j).val) =
          weightedQuery K R (∏ j, q j ^ (e j).val)) →
        algHomSignCount K' R' q' = algHomSignCount K R q := by
  have := Fintype.ofFinite (A →ₐ[K] R)
  obtain ⟨T, hT, hdet⟩ :=
    exists_finset_card_le_forall_occCount_sign_eq (fun φ : A →ₐ[K] R => (φ : A →* R)) q
  refine ⟨T, by rwa [Nat.card_eq_fintype_card], fun {K' A' R'} _ _ _ _ _ _ _ _ q' h => ?_⟩
  have := Fintype.ofFinite (A' →ₐ[K'] R')
  simp only [weightedQuery_eq_sum] at h
  have hcount := hdet (fun φ : A' →ₐ[K'] R' => (φ : A' →* R')) q'
    (by simpa only [AlgHom.coe_toMonoidHom] using h)
  simp only [AlgHom.coe_toMonoidHom] at hcount
  funext σ
  rw [algHomSignCount_eq_occCount, algHomSignCount_eq_occCount, hcount]

end Recovery

/-! ### Recovery from Hermite queries -/

section Hermite

variable {K A R : Type*} [CommRing K] [LinearOrder K] [CommRing A] [Algebra K A] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]

/-- **Recovery from all Hermite queries.** Let `A` have a finite basis `b` over an ordered ring
`K`, and let `R` be a real closed field with an order embedding `K → R`. The inverse of the full
sign matrix recovers the sign counts from the Hermite queries, computed over `K`, of the products
`∏ j, q j ^ e j` with exponents in `{0, 1, 2}`. -/
theorem _root_.Module.Basis.fullInverse_mulVec_weightedHermiteQuery {ι J : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype J] [DecidableEq J] (hKR : StrictMono (algebraMap K R))
    (b : Module.Basis ι K A) (q : J → A) :
    fullInverse J *ᵥ (fun e => (b.weightedHermiteQuery (∏ j, q j ^ (e j).val) : ℚ)) =
      fun σ => (algHomSignCount K R q σ : ℚ) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  simp only [← weightedQuery_eq_weightedHermiteQuery R hKR b]
  exact fullInverse_mulVec_weightedQuery K R q

/-- **Sign determination by Hermite's method.** Let `A` have a finite basis `b` over an ordered
ring `K`, and let `R` be a real closed field with an order embedding `K → R`. There are as many
exponent vectors as realized sign vectors of `q` whose sign matrix is invertible, and its inverse
recovers the counts of the realized sign vectors from the Hermite queries over `K`. -/
theorem _root_.Module.Basis.exists_inv_fullMatrix_submatrix_mulVec_weightedHermiteQuery
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (hKR : StrictMono (algebraMap K R)) (b : Module.Basis ι K A) (q : J → A) :
    ∃ rows : {σ // 0 < algHomSignCount K R q σ} ↪ (J → Fin 3),
      IsUnit ((fullMatrix J).submatrix rows
        (Subtype.val : {σ // 0 < algHomSignCount K R q σ} → J → SignType)) ∧
      ((fullMatrix J).submatrix rows Subtype.val)⁻¹ *ᵥ
          (fun σ => (b.weightedHermiteQuery (∏ j, q j ^ (rows σ j).val) : ℚ)) =
        fun σ => (algHomSignCount K R q σ.val : ℚ) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  obtain ⟨rows, hunit⟩ := exists_isUnit_fullMatrix_submatrix
    (Subtype.val : {σ // 0 < algHomSignCount K R q σ} → J → SignType) Subtype.val_injective
  refine ⟨rows, hunit, ?_⟩
  simp only [← weightedQuery_eq_weightedHermiteQuery R hKR b]
  exact inv_fullMatrix_submatrix_mulVec_weightedQuery q Subtype.val rows
    (fun φ => ⟨⟨_, algHomSignCount_pos.mpr ⟨φ, fun _ => rfl⟩⟩, rfl⟩) hunit

/-- **The `1 + 2 s dim A` bound.** For `s` tests in an algebra `A` with a finite basis over an
ordered ring `K`, there is a set of at most `1 + 2 s dim A` exponent vectors whose Hermite queries
determine the table of sign counts over a real closed field containing `K` as an ordered subring,
among all such algebras and all `s`-tuples of tests in them. -/
theorem _root_.Module.Basis.exists_finset_card_le_forall_algHomSignCount_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hKR : StrictMono (algebraMap K R))
    (b : Module.Basis ι K A) {s : ℕ} (q : Fin s → A) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Module.finrank K A ∧
      ∀ {K' A' R' ι' : Type*} [CommRing K'] [LinearOrder K'] [CommRing A'] [Algebra K' A']
        [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R'] [Algebra K' R']
        [Fintype ι'] [DecidableEq ι'] (_ : StrictMono (algebraMap K' R'))
        (b' : Module.Basis ι' K' A') (q' : Fin s → A'),
        (∀ e ∈ T, b'.weightedHermiteQuery (∏ j, q' j ^ (e j).val) =
          b.weightedHermiteQuery (∏ j, q j ^ (e j).val)) →
        algHomSignCount K' R' q' = algHomSignCount K R q := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  obtain ⟨T, hT, hdet⟩ := TauCeti.exists_finset_card_le_forall_algHomSignCount_eq K R q
  refine ⟨T, hT.trans ?_, fun {K' A' R' ι'} _ _ _ _ _ _ _ _ _ _ _ hKR' b' q' h => ?_⟩
  · gcongr
    exact card_algHom_le_finrank K A R
  · have := Module.Free.of_basis b'
    have := Module.Finite.of_basis b'
    simp only [← weightedQuery_eq_weightedHermiteQuery R hKR,
      ← weightedQuery_eq_weightedHermiteQuery R' hKR'] at h
    exact hdet q' h

/-- **Sparse sign determination by Hermite signatures.** For `s` tests on a finite free
algebra, at most `1 + 2 * s * finrank K A` signatures characterize the number of algebra maps
realizing each sign word. The same rows work for every candidate count table. -/
theorem _root_.Module.Basis.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} (b : Module.Basis ι K A)
    (hKR : StrictMono (algebraMap K R)) (q : Fin s → A) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Module.finrank K A ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (b.weightedHermiteQuery (∏ j, q j ^ (e j).val) : ℚ)) ↔
        c = algHomSignCount K R q := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  obtain ⟨T, hT, hdet⟩ := exists_finset_card_le_forall_mulVec_eq_iff
    (fun φ : A →ₐ[K] R => fun j => SignType.sign (φ (q j)))
  refine ⟨T, hT.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (card_algHom_le_finrank K A R)) _), ?_⟩
  simpa only [← funext (algHomSignCount_eq_occCount K R q), fullMatrix_mulVec_algHomSignCount,
    weightedQuery_eq_weightedHermiteQuery R hKR b] using hdet

variable (R) in
/-- **Independence of the real closed field.** Any two real closed fields with order embeddings of
`K` give the same sign counts on an algebra with a finite basis over `K`. -/
theorem algHomSignCount_eq_of_strictMono [Module.Free K A] [Module.Finite K A] {J : Type*}
    [Finite J] (hKR : StrictMono (algebraMap K R)) (R' : Type*) [Field R'] [LinearOrder R']
    [IsStrictOrderedRing R'] [IsRealClosed R'] [Algebra K R']
    (hKR' : StrictMono (algebraMap K R')) (q : J → A) :
    algHomSignCount K R q = algHomSignCount K R' q := by
  classical
  have := Fintype.ofFinite J
  have h := fullInverse_mulVec_weightedQuery K R q
  simp only [weightedQuery_eq_of_strictMono R hKR R' hKR',
    fullInverse_mulVec_weightedQuery K R' q] at h
  exact funext fun σ => by exact_mod_cast (congrFun h σ).symm

end Hermite

end TauCeti

/-! ### Points of polynomial ideals -/

namespace Ideal

open TauCeti MvPolynomial

variable {σ J k R : Type*} [Field k] [Field R] [Algebra k R] [LinearOrder R]

/-- **Point-evaluation form.** For an ideal `I` of `MvPolynomial σ k`, the sign count of the
classes of the polynomials `q j` is the number of points of `I` over `R` at which every `q j` has
the sign `τ j`. -/
theorem algHomSignCount_mk (I : Ideal (MvPolynomial σ k)) (q : J → MvPolynomial σ k)
    (τ : J → SignType) :
    algHomSignCount k R (fun j => Ideal.Quotient.mk I (q j)) τ =
      {a ∈ zeroLocus R I | ∀ j, SignType.sign (aeval a (q j)) = τ j}.ncard := by
  rw [algHomSignCount_eq_card]
  exact card_algHom_quotient_eq_ncard_zeroLocus I fun v => ∀ j, SignType.sign (v (q j)) = τ j

/-- For an ideal `I` of a commutative `K`-algebra, the sign counts on the quotient by `I` depend
only on the tests modulo `I`. -/
theorem algHomSignCount_mk_congr {K S R J : Type*} [CommSemiring K] [CommRing S] [Algebra K S]
    [Semiring R] [Algebra K R] [LinearOrder R] {I : Ideal S} {q q' : J → S}
    (h : ∀ j, q j - q' j ∈ I) :
    algHomSignCount K R (fun j => Ideal.Quotient.mk I (q j)) =
      algHomSignCount K R (fun j => Ideal.Quotient.mk I (q' j)) := by
  simp only [Ideal.Quotient.eq.mpr (h _)]

variable (R) in
/-- Counts over a finite set of sign words sum to the number of points realizing one of them,
even for an infinite family of tests. -/
theorem sum_algHomSignCount_mk_mem (I : Ideal (MvPolynomial σ k))
    [Finite (MvPolynomial σ k ⧸ I →ₐ[k] R)] (q : J → MvPolynomial σ k)
    (T : Finset (J → SignType)) :
    ∑ τ ∈ T, algHomSignCount k R (fun j => Ideal.Quotient.mk I (q j)) τ =
      {a ∈ zeroLocus R I | (fun j => SignType.sign (aeval a (q j))) ∈ T}.ncard := by
  simp only [algHomSignCount_eq_occCount, Function.sum_occCount]
  exact card_algHom_quotient_eq_ncard_zeroLocus I fun v => (fun j => SignType.sign (v (q j))) ∈ T

variable [Fintype J] [DecidableEq J]

variable (R) in
/-- **Boolean tests on points.** For an ideal with finitely many points over `R`, such as one with
finite-dimensional quotient, the counts of the sign vectors satisfying `P` sum to the number of
points over `R` at which the sign vector of the test polynomials satisfies `P`. -/
theorem sum_algHomSignCount_mk_filter (I : Ideal (MvPolynomial σ k))
    [Finite (MvPolynomial σ k ⧸ I →ₐ[k] R)] (q : J → MvPolynomial σ k)
    (P : (J → SignType) → Prop) [DecidablePred P] :
    ∑ τ with P τ, algHomSignCount k R (fun j => Ideal.Quotient.mk I (q j)) τ =
      {a ∈ zeroLocus R I | P fun j => SignType.sign (aeval a (q j))}.ncard := by
  rw [sum_algHomSignCount_filter]
  exact card_algHom_quotient_eq_ncard_zeroLocus I fun v => P fun j => SignType.sign (v (q j))

variable (R) in
/-- For an ideal with finitely many points over `R`, such as one with finite-dimensional quotient,
the sign counts sum to the number of points over `R`. -/
theorem sum_algHomSignCount_mk (I : Ideal (MvPolynomial σ k))
    [Finite (MvPolynomial σ k ⧸ I →ₐ[k] R)] (q : J → MvPolynomial σ k) :
    ∑ τ, algHomSignCount k R (fun j => Ideal.Quotient.mk I (q j)) τ =
      (zeroLocus R I).ncard := by
  rw [sum_algHomSignCount, ← Nat.card_coe_set_eq, Nat.card_congr (zeroLocusEquivAlgHom I)]

/-- **Sign determination at the points of a zero-dimensional ideal.** Let `b` be a finite basis of
the quotient by `I` over an ordered field `k`, and let `R` be a real closed field containing `k`
as an ordered subfield. The inverse of the full sign matrix recovers the number of points of `I`
over `R` with any given signs of the polynomials `q j` from the Hermite queries, computed over
`k`, of the products `∏ j, q j ^ e j` with exponents in `{0, 1, 2}`. -/
theorem fullInverse_mulVec_weightedHermiteQuery_mk [LinearOrder k] [IsStrictOrderedRing R]
    [IsRealClosed R] {ι : Type*} [Fintype ι] [DecidableEq ι] (hkR : StrictMono (algebraMap k R))
    (I : Ideal (MvPolynomial σ k)) (b : Module.Basis ι k (MvPolynomial σ k ⧸ I))
    (q : J → MvPolynomial σ k) :
    fullInverse J *ᵥ (fun e =>
        (b.weightedHermiteQuery (Ideal.Quotient.mk I (∏ j, q j ^ (e j).val)) : ℚ)) =
      fun τ => ({a ∈ zeroLocus R I | ∀ j, SignType.sign (aeval a (q j)) = τ j}.ncard : ℚ) := by
  simp only [← algHomSignCount_mk, map_prod, map_pow]
  exact b.fullInverse_mulVec_weightedHermiteQuery hkR _

/-- **Sign determination on the real zero locus.** The counts of simultaneous signs of
`s` polynomial tests are the unique natural solution of at most `1 + 2 * s * dim A` moment
equations. Their right hand sides use only arithmetic and order over the coefficient field,
in any finite basis of the quotient `A`. -/
theorem exists_finset_card_le_mulVec_eq_weightedHermiteQuery_mk_iff [LinearOrder k]
    [IsStrictOrderedRing R] [IsRealClosed R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Ideal (MvPolynomial σ k))
    {s : ℕ} (hKR : StrictMono (algebraMap k R))
    (b : Module.Basis κ k (MvPolynomial σ k ⧸ I)) (q : Fin s → MvPolynomial σ k) :
    ∃ T : Finset (Fin s → Fin 3),
      T.card ≤ 1 + 2 * s * Module.finrank k (MvPolynomial σ k ⧸ I) ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (b.weightedHermiteQuery (Ideal.Quotient.mk I (∏ j, q j ^ (e j).val)) : ℚ)) ↔
        c = fun τ => {a ∈ zeroLocus R I | ∀ j, SignType.sign (aeval a (q j)) = τ j}.ncard := by
  simpa only [← algHomSignCount_mk, map_prod, map_pow] using
    b.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff hKR
      (fun j => Ideal.Quotient.mk I (q j))

end Ideal
