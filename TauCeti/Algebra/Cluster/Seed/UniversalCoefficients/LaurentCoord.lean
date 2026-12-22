/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.Basic
public import TauCeti.Algebra.Cluster.Seed.Laurent.Common

/-!
# Universal polynomial Laurent coordinates

The universal seed admits all finite mutation words. Its reached coordinates have
unique Laurent representatives, with evaluation and exchange laws in the initial chart.

## References

* L. Chekhov and M. Shapiro, [*Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*](https://arxiv.org/abs/1111.3963), §2, and
  T. Nakanishi, [*Structure of seeds in generalized cluster
  algebras*](https://arxiv.org/abs/1409.5967), §2, for polynomial exchange patterns.
* S. Fomin and A. Zelevinsky, [*Cluster algebras IV:
  Coefficients*](https://arxiv.org/abs/math/0602259), §2, for universal expressions in the
  exchange coefficients.
* `Seed.Reachable.coordinate_mem_chartAlgebra` in `Seed/Laurent/Common.lean` supplies
  the rank-free Laurent theorem used to construct `laurentCoord`.
-/

public section

namespace TauCeti.UniversalCoefficientRing

variable {K I : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}

/-- The unique finite Laurent representative of the `i`-th coordinate of the universal
polynomial seed after mutating along `w`. -/
noncomputable def laurentCoord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (i : I) :
    LaurentRing (UniversalCoefficientRing r) I :=
  let s₀ := seed B r hr hd
  let t := (Seed.isTotal_admissible.mutationWord ⟨s₀, admissible_seed B hr hd⟩ w).val
  let ht : s₀.Reachable t :=
    (Seed.isTotal_admissible.isMutationWord_mutationWord ⟨s₀, admissible_seed B hr hd⟩ w).reachable
  s₀.laurentChartExpansion Set.univ ⟨(t.chart.monomial (Finsupp.single i 1) : _),
    ht.coordinate_mem_chartAlgebra i⟩

/-- The Laurent representative of the reached coordinate of `seedOf d r hdeg`. -/
noncomputable abbrev laurentCoordOf {𝕂 : Type*} [CommMonoidWithZero 𝕂]
    (d : ExchangeData 𝕂 row) (r : K → ℕ) (hdeg : ∀ k, (d.polynomial k).degree = r k)
    (w : List K) (i : I) : LaurentRing (UniversalCoefficientRing r) I :=
  laurentCoord d.exchange r (fun k ↦ hdeg k ▸ (d.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ d.degree_dvd i k) w i

/-- Evaluating `laurentCoord` in the universal seed chart recovers the mutated coordinate. -/
theorem laurentChart_laurentCoord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (i : I) :
    (seed B r hr hd).laurentChart (laurentCoord B r hr hd w i) =
      ((Seed.isTotal_admissible.mutationWord
        ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.chart.monomial (Finsupp.single i 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) :=
  (seed B r hr hd).laurentChart_laurentChartExpansion Set.univ _

/-- Along an explicit admitted mutation word from the universal seed, `laurentCoord` evaluates
to the reached coordinate. -/
theorem laurentChart_laurentCoord_of_isMutationWord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {w : List K}
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (h : (seed B r hr hd).IsMutationWord w t) (i : I) :
    (seed B r hr hd).laurentChart (laurentCoord B r hr hd w i) =
      (t.chart.monomial (Finsupp.single i 1) : _) := by
  rw [laurentChart_laurentCoord]
  have ht : (Seed.isTotal_admissible.mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val = t :=
    (Seed.isTotal_admissible.isMutationWord_iff _ t w).mp h
  rw [ht]

/-- In the initial universal seed's chart, the expansion of a reached coordinate is its
Laurent representative along the admitted word, for any frozen-inverse selection `S` admitting
that coordinate. -/
theorem laurentChartExpansion_coordinate_of_isMutationWord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {w : List K}
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (h : (seed B r hr hd).IsMutationWord w t) (S : Set {i : I // i ∉ Set.range row}) (i : I)
    (hi : (t.chart.monomial (Finsupp.single i 1) :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
        (seed B r hr hd).chartAlgebra S) :
    (seed B r hr hd).laurentChartExpansion S ⟨_, hi⟩ = laurentCoord B r hr hd w i :=
  ((seed B r hr hd).laurentChartExpansion_eq_iff S).2
    (laurentChart_laurentCoord_of_isMutationWord B r hr hd h i)

/-- At the empty word, `laurentCoord` is the initial Laurent variable. -/
@[simp]
theorem laurentCoord_nil (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (i : I) :
    laurentCoord B r hr hd [] i = LaurentRing.X i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord, Seed.IsTotal.mutationWord_nil, Seed.laurentChart_X]

/-- Frozen universal Laurent coordinates remain unchanged along every mutation word. -/
@[simp]
theorem laurentCoord_of_notMem_range (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K)
    {i : I} (hi : i ∉ Set.range row) :
    laurentCoord B r hr hd w i = LaurentRing.X i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord]
  have hrch : (seed B r hr hd).Reachable
      (Seed.isTotal_admissible.mutationWord ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val :=
    (Seed.isTotal_admissible.isMutationWord_mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).reachable
  rw [hrch.frozen_coordinate_eq hi, Seed.laurentChart_X]

/-- Mutating in direction `k` leaves all other universal Laurent coordinates unchanged. -/
@[simp]
theorem laurentCoord_append_singleton_of_ne (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K)
    {k : K} {i : I} (hi : i ≠ row k) :
    laurentCoord B r hr hd (w ++ [k]) i = laurentCoord B r hr hd w i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord, laurentChart_laurentCoord]
  exact congrArg Units.val
    ((Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w k).coordinate_eq_of_ne i hi)

/-- Clearing the old coordinate in the mutated universal Laurent coordinate evaluates the
ordinary exchange numerator in the preceding Laurent coordinates. -/
theorem laurentCoord_append_singleton_mul (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (k : K) :
    laurentCoord B r hr hd (w ++ [k]) (row k) * laurentCoord B r hr hd w (row k) =
      MvPolynomial.aeval (laurentCoord B r hr hd w)
        (((exchangeData B r hr hd).mutationWord
          (CoefficientSystem.trivial _) w).exchangeNumeratorPolynomial
            (CoefficientSystem.trivial _) k) := by
  let s := seed B r hr hd
  let t := (Seed.isTotal_admissible.mutationWord ⟨s, admissible_seed B hr hd⟩ w).val
  have ht := Seed.isTotal_admissible.isMutationWord_mutationWord ⟨s, admissible_seed B hr hd⟩ w
  have hmut := Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨s, admissible_seed B hr hd⟩ w k
  have hstate :
      t.state = (exchangeData B r hr hd).mutationWord (CoefficientSystem.trivial _) w := by
    rw [ht.state_eq, seed_state]
  apply s.laurentChart_injective
  rw [map_mul, laurentChart_laurentCoord, laurentChart_laurentCoord, hmut.coordinate_eq,
    t.exchangeElement_mul_coordinate_eq_laurentChart_toLaurent, hstate]
  exact (t.map_aeval_eq_laurentChart_toLaurent s.laurentChart _
    (laurentChart_laurentCoord_of_isMutationWord B r hr hd ht) _).symm

/-- `laurentCoord_append_singleton_mul` for the universal seed `seedOf d r hdeg` of exchange data
`d`: clearing the old coordinate evaluates the ordinary exchange numerator of the mutated
universal exchange data in the preceding Laurent coordinates. -/
theorem laurentCoordOf_append_singleton_mul {𝕂 : Type*} [CommMonoidWithZero 𝕂]
    (d : ExchangeData 𝕂 row) (r : K → ℕ) (hdeg : ∀ k, (d.polynomial k).degree = r k)
    (w : List K) (k : K) :
    laurentCoordOf d r hdeg (w ++ [k]) (row k) * laurentCoordOf d r hdeg w (row k) =
      MvPolynomial.aeval (laurentCoordOf d r hdeg w)
        (((seedOf d r hdeg).state.mutationWord (CoefficientSystem.trivial _)
          w).exchangeNumeratorPolynomial (CoefficientSystem.trivial _) k) := by
  rw [seedOf, seed_state]
  exact laurentCoord_append_singleton_mul _ _ _ _ w k

end TauCeti.UniversalCoefficientRing
