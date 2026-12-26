/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Sparse
public import TauCeti.RingTheory.Trace.WeightedHermiteQuery

/-!
# Sign determination on a finite algebra

For tests `q` in a finite algebra, each algebra map to an ordered real closed field gives
a word of signs. The moments of their occurrence counts are Tarski queries of products of
powers of the tests. By `TauCeti.weightedQuery_eq_weightedHermiteQuery`, these moments can
be read from weighted Hermite matrices over the coefficient ring.

`Module.Basis.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff` characterizes the counts
among all natural-valued tables by at most `1 + 2 * s * finrank K A` such equations for `s` tests.
For a polynomial quotient, `Ideal.zeroLocusEquivAlgHom` identifies the counts with numbers
of distinct points, also for nonradical ideals. The result asserts existence of a set of
rows. Once the rows are fixed, the right hand sides use only the selected signatures.

## References

S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
2nd ed., Algorithms 10.11 and 12.8.
-/

public section

open scoped Matrix
open Function (occCount)
open SignType (sign)
open TauCeti TauCeti.SignDetermination

namespace TauCeti.SignDetermination

/-- The ternary moments of the sign counts on algebra maps are the Tarski queries of the
corresponding products of powers. -/
theorem fullMatrix_mulVec_occCount_algHom {K A R J : Type*} [CommSemiring K]
    [CommSemiring A] [Algebra K A] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Algebra K R] [Finite (A →ₐ[K] R)] [Fintype J] [DecidableEq J] (q : J → A) :
    fullMatrix J *ᵥ (fun σ => (occCount (fun φ : A →ₐ[K] R => fun j => sign (φ (q j))) σ : ℚ)) =
      fun e => (weightedQuery K R (∏ j, q j ^ (e j).val) : ℚ) := by
  let := Fintype.ofFinite (A →ₐ[K] R)
  rw [fullMatrix_mulVec_occCount]
  funext e
  simp only [weightedQuery_eq_sum, Int.cast_sum, SignType.intCast_cast]
  exact (sum_sign_prod_pow (K := ℚ) (fun φ : A →ₐ[K] R => (φ : A →* R))
    q (fun j => (e j).val)).symm

/-- The sign counts of a finite free algebra do not depend on the ordered real closed
extension used to evaluate the tests. -/
theorem occCount_sign_algHom_eq_of_strictMono {K A R R' J : Type*} [CommRing K]
    [LinearOrder K] [CommRing A] [Algebra K A] [Module.Free K A] [Module.Finite K A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R'] [Algebra K R']
    [Finite J] (hKR : StrictMono (algebraMap K R)) (hKR' : StrictMono (algebraMap K R'))
    (q : J → A) :
    occCount (fun φ : A →ₐ[K] R => fun j => sign (φ (q j))) =
      occCount (fun φ : A →ₐ[K] R' => fun j => sign (φ (q j))) := by
  classical
  let := Fintype.ofFinite J
  have hinj : Function.Injective (fullMatrix J).mulVec :=
    Matrix.mulVec_injective_iff.mpr (linearIndependent_fullMatrix_columns id Function.injective_id)
  suffices he : (fun σ => (occCount (fun φ : A →ₐ[K] R => fun j => sign (φ (q j))) σ : ℚ)) =
      (fun σ => (occCount (fun φ : A →ₐ[K] R' => fun j => sign (φ (q j))) σ : ℚ)) by
    exact funext fun σ => Nat.cast_injective (R := ℚ) (congrFun he σ)
  apply hinj
  rw [fullMatrix_mulVec_occCount_algHom, fullMatrix_mulVec_occCount_algHom]
  simp only [weightedQuery_eq_of_strictMono R hKR R' hKR']

end TauCeti.SignDetermination

/-- **Sparse sign determination by Hermite signatures.** For `s` tests on a finite free
algebra, at most `1 + 2 * s * finrank K A` signatures characterize the number of algebra maps
realizing each sign word. The same rows work for every candidate count table. -/
theorem Module.Basis.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff
    {K A R ι : Type*} [CommRing K] [LinearOrder K] [CommRing A] [Algebra K A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    [Fintype ι] [DecidableEq ι] {s : ℕ} (b : Module.Basis ι K A)
    (hKR : StrictMono (algebraMap K R)) (q : Fin s → A) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Module.finrank K A ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (b.weightedHermiteQuery (∏ j, q j ^ (e j).val) : ℚ)) ↔
        c = occCount (fun φ : A →ₐ[K] R => fun j => sign (φ (q j))) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  obtain ⟨T, hT, hdet⟩ := exists_finset_card_le_forall_mulVec_eq_iff
    (fun φ : A →ₐ[K] R => fun j => sign (φ (q j)))
  refine ⟨T, hT.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (card_algHom_le_finrank K A R)) _), ?_⟩
  simpa only [fullMatrix_mulVec_occCount_algHom,
    weightedQuery_eq_weightedHermiteQuery R hKR b] using hdet

namespace Ideal

open MvPolynomial

variable {K R ι J : Type*} [Field K] [Field R] [Algebra K R] [LinearOrder R]
  (I : Ideal (MvPolynomial ι K))

variable (R) in
/-- The number of distinct points of the zero locus over `R` realizing a sign word.
As for `Nat.card`, an infinite fiber has count zero. -/
noncomputable def signCount (q : J → MvPolynomial ι K) (σ : J → SignType) : ℕ :=
  occCount (fun a : zeroLocus R I => fun j => sign (aeval a.val (q j))) σ

/-- Point counts as multiplicities in the family of evaluations on the zero locus. -/
theorem signCount_eq_occCount (q : J → MvPolynomial ι K) (σ : J → SignType) :
    I.signCount R q σ =
      occCount (fun a : zeroLocus R I => fun j => sign (aeval a.val (q j))) σ := (rfl)

/-- Point counts as cardinalities of the simultaneous sign conditions. -/
theorem signCount_eq_natCard (q : J → MvPolynomial ι K) (σ : J → SignType) :
    I.signCount R q σ =
      Nat.card {a : zeroLocus R I // ∀ j, sign (aeval a.val (q j)) = σ j} := by
  simp only [signCount_eq_occCount, Function.occCount_def, funext_iff]

/-- Passing from points to algebra maps on the quotient preserves each sign count. -/
theorem signCount_eq_occCount_algHom (q : J → MvPolynomial ι K) :
    I.signCount R q = occCount (fun φ : MvPolynomial ι K ⧸ I →ₐ[K] R =>
      fun j => sign (φ (Ideal.Quotient.mk I (q j)))) := by
  funext σ
  rw [signCount_eq_occCount, Function.occCount_def, Function.occCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv I.zeroLocusEquivAlgHom fun a => by simp)

/-- Replacing each test by a congruent polynomial modulo the ideal preserves the counts. -/
theorem signCount_congr {q q' : J → MvPolynomial ι K} (h : ∀ j, q j - q' j ∈ I) :
    I.signCount R q = I.signCount R q' := by
  have he : ∀ j, Ideal.Quotient.mk I (q j) = Ideal.Quotient.mk I (q' j) :=
    fun j => Ideal.Quotient.eq.mpr (h j)
  simp only [signCount_eq_occCount_algHom, he]

section Finite

variable [Finite (zeroLocus R I)]

/-- Positive counts characterize exactly the sign words realized on the zero locus. -/
@[simp, grind =]
theorem signCount_pos (q : J → MvPolynomial ι K) (σ : J → SignType) :
    0 < I.signCount R q σ ↔ ∃ a ∈ zeroLocus R I, ∀ j, sign (aeval a (q j)) = σ j := by
  simp only [signCount_eq_occCount, Function.occCount_pos, Subtype.exists, exists_prop, funext_iff]

/-- Summing over any set of accepted sign words counts the points satisfying that test. -/
theorem sum_signCount_eq_natCard (q : J → MvPolynomial ι K) (T : Finset (J → SignType)) :
    ∑ σ ∈ T, I.signCount R q σ =
      Nat.card {a : zeroLocus R I // (fun j => sign (aeval a.val (q j))) ∈ T} := by
  classical
  let := Fintype.ofFinite (zeroLocus R I)
  simp only [signCount_eq_occCount, Function.occCount_eq_card_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ T
    (fun a : zeroLocus R I => fun j => sign (aeval a.val (q j)))

/-- Summing all counts gives the number of distinct points. -/
theorem sum_signCount [Fintype J] [DecidableEq J] (q : J → MvPolynomial ι K) :
    ∑ σ, I.signCount R q σ = Nat.card (zeroLocus R I) := by
  simp only [signCount_eq_occCount]
  exact Function.sum_occCount_eq_card _ fun _ => Finset.mem_univ _

end Finite

variable [LinearOrder K] [IsStrictOrderedRing R] [IsRealClosed R]

/-- For a finite polynomial quotient the sign counts are independent of the choice of
ordered real closed extension. -/
theorem signCount_eq_of_strictMono [Module.Finite K (MvPolynomial ι K ⧸ I)] [Finite J]
    {R' : Type*} [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
    [Algebra K R'] (hKR : StrictMono (algebraMap K R)) (hKR' : StrictMono (algebraMap K R'))
    (q : J → MvPolynomial ι K) :
    I.signCount R q = I.signCount R' q := by
  rw [signCount_eq_occCount_algHom, signCount_eq_occCount_algHom]
  exact occCount_sign_algHom_eq_of_strictMono hKR hKR' _

/-- **Sign determination on the real zero locus.** The counts of simultaneous signs of
`s` polynomial tests are the unique natural solution of at most `1 + 2 * s * dim A` moment
equations. Their right hand sides use only arithmetic and order over the coefficient field,
in any finite basis of the quotient `A`. -/
theorem exists_finset_card_le_signCount_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : ℕ} (hKR : StrictMono (algebraMap K R))
    (b : Module.Basis κ K (MvPolynomial ι K ⧸ I)) (q : Fin s → MvPolynomial ι K) :
    ∃ T : Finset (Fin s → Fin 3),
      T.card ≤ 1 + 2 * s * Module.finrank K (MvPolynomial ι K ⧸ I) ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (b.weightedHermiteQuery (Ideal.Quotient.mk I (∏ j, q j ^ (e j).val)) : ℚ)) ↔
        c = I.signCount R q := by
  simpa only [map_prod, map_pow, signCount_eq_occCount_algHom] using
    b.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_iff hKR
      (fun j => Ideal.Quotient.mk I (q j))

end Ideal
