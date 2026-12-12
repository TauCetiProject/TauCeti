/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Basic
public import TauCeti.Algebra.Cluster.Seed.Denominator
public import TauCeti.Algebra.Cluster.Seed.Normalized

import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.Basic
import TauCeti.Algebra.MvPolynomial.Laurent.RankTwoRecurrence
import TauCeti.GroupTheory.Coxeter.Basic
import TauCeti.Logic.Equiv.Set

/-!
# Finite-type cluster seeds have 2-finite exchange matrices

For a degree-one cluster seed over a commutative ring in a field, if some reachable exchange
matrix has an off-diagonal entry product `|b_{ij} b_{ji}| ≥ 4`, alternating mutations in the
directions `i` and `j` produce a sequence of cluster variables whose denominator vectors, after
regrouping the remaining variables into the coefficient ring, are given exactly by the recurrence
`rankTwoDenom`, and whose reduced numerators have unit constant terms (by
`TauCeti.LaurentRing.denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence`). The
denominator vectors themselves need not increase, but along the odd-indexed terms the second
denominator coordinate is strictly increasing, so these cluster variables are pairwise distinct.
Consequently, every admissible degree-one seed with finitely many cluster variables — in
particular every binary seed over `ℤ` and every normalized binomial seed over `ℤ[P]` — has a
2-finite exchange matrix across its entire mutation class.

## Main results

* `TauCeti.Seed.infinite_clusterVariables_of_four_le_abs_mul`: an entry product of absolute value
  at least four forces infinitely many cluster variables.
* `TauCeti.Seed.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables` and
  `TauCeti.Seed.isTwoFinite_diagram_of_finite_clusterVariables`: finite-type seeds are 2-finite.
* `TauCeti.Seed.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables_of_isBinary`
  and `TauCeti.Seed.isTwoFinite_diagram_of_finite_clusterVariables_of_isBinary`: binary seeds over
  `ℤ` with finitely many cluster variables are 2-finite.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), Theorem 1.4, Theorem 1.8, and §5.
-/

public section

noncomputable section

open AddMonoidAlgebra Function.Embedding

namespace TauCeti.Seed

/-! ### Infinite cluster variables from non-2-finite entry products -/

section InfiniteClusterVariables

variable {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I]
  [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F] [Algebra R F]

private def altDir (i j : K) (m : ℕ) : K := if Even m then i else j

omit [DecidableEq K] in
private theorem altDir_succ_ne (i j : K) (hij : i ≠ j) (m : ℕ) :
    altDir i j (m + 1) ≠ altDir i j m := by
  by_cases hm : Even m <;> simp [altDir, Nat.even_add, hm, hij, hij.symm]

omit [DecidableEq K] in
private theorem altDir_add_two (i j : K) (m : ℕ) : altDir i j (m + 2) = altDir i j m := by
  simp [altDir, Nat.even_add]

omit [DecidableEq K] in
/-- Reversing Mathlib's alternating word gives the alternating mutation sequence `[i, j, i, …]`,
whose next letter is `altDir i j m`. -/
private theorem reverse_alternatingWord_succ (i j : K) (m : ℕ) :
    (CoxeterSystem.alternatingWord j i (m + 1)).reverse =
      (CoxeterSystem.alternatingWord j i m).reverse ++ [altDir i j m] := by
  rw [CoxeterSystem.alternatingWord_succ', List.reverse_cons]
  rfl

omit [DecidableEq K] in
private theorem mem_alternatingWord {i j k : K} {m : ℕ}
    (hk : k ∈ CoxeterSystem.alternatingWord j i m) : k = i ∨ k = j := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord] at hk
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.mem_cons] at hk
    rcases hk with rfl | h
    · by_cases hm : Even m <;> simp [hm]
    · exact ih h

private structure AltSeedData {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
    [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F]
    [Algebra R F] (t : Seed c row 1 F) (i j : K) (m : ℕ) where
  seed : Seed c row 1 F
  isWord : t.IsMutationWord (CoxeterSystem.alternatingWord j i m).reverse seed

private theorem AltSeedData.degree_polynomial {t : Seed c row 1 F} {i j : K} {m : ℕ}
    (d : AltSeedData t i j m) (k : K) :
    (d.seed.state.polynomial k).degree = (t.state.polynomial k).degree := by
  rw [d.isWord.state_eq, ExchangeData.degree_mutationWord]

/-- Along the alternating word, the rank-two submatrix at `i` and `j` changes sign at each step. -/
private theorem AltSeedData.matrix_apply {t : Seed c row 1 F} {i j : K} (hij : i ≠ j) {m : ℕ}
    (d : AltSeedData t i j m) (x y : Fin 2) :
    d.seed.state.exchange.matrix (row (embFinTwo hij x)) (embFinTwo hij y) =
      (-1) ^ m * t.state.exchange.matrix (row (embFinTwo hij x)) (embFinTwo hij y) := by
  let e := embFinTwo hij
  let w := (CoxeterSystem.alternatingWord (1 : Fin 2) 0 m).reverse
  have hw : w.map e = (CoxeterSystem.alternatingWord j i m).reverse := by
    rw [List.map_reverse, map_alternatingWord]
    rfl
  have hsub := matrixMutationWord_submatrix (row' := Function.Embedding.refl (Fin 2))
    (row.injective.comp e.injective) (g := e) (fun _ ↦ rfl) t.state.exchange.matrix w
  have hrank : matrixMutationWord (Function.Embedding.refl (Fin 2))
      (t.state.exchange.matrix.submatrix (row ∘ e) e) w =
        (-1 : ℤ) ^ w.length • t.state.exchange.matrix.submatrix (row ∘ e) e :=
    (t.state.exchange.isSkewSymmetrizer.submatrix e
      ).matrixMutationWord_eq_neg_one_pow_length_smul_of_card_le_two (by simp) w
  rw [hrank, hw] at hsub
  rw [d.isWord.state_eq, ExchangeData.mutationWord_exchange, ExchangeMatrix.mutationWord_matrix]
  simpa [w, CoxeterSystem.length_alternatingWord] using (congrFun (congrFun hsub x) y).symm

private theorem AltSeedData.matrix_ij {t : Seed c row 1 F} {i j : K} (hij : i ≠ j) {cVal : ℕ}
    (hpos : t.state.exchange.matrix (row i) j = cVal) {m : ℕ} (d : AltSeedData t i j m) :
    d.seed.state.exchange.matrix (row i) j = if Even m then (cVal : ℤ) else -(cVal : ℤ) := by
  have h := d.matrix_apply hij 0 1
  rw [embFinTwo_apply_zero, embFinTwo_apply_one, hpos] at h
  rw [h]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm, hm.neg_one_pow]
  · simp [hm.neg_one_pow, Nat.not_even_iff_odd.mpr hm]

private theorem AltSeedData.matrix_ji {t : Seed c row 1 F} {i j : K} (hij : i ≠ j) {b : ℕ}
    (hneg : t.state.exchange.matrix (row j) i = -b) {m : ℕ} (d : AltSeedData t i j m) :
    d.seed.state.exchange.matrix (row j) i = if Even m then -(b : ℤ) else (b : ℤ) := by
  have h := d.matrix_apply hij 1 0
  rw [embFinTwo_apply_zero, embFinTwo_apply_one, hneg] at h
  rw [h]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm, hm.neg_one_pow]
  · simp [hm.neg_one_pow, Nat.not_even_iff_odd.mpr hm]

private theorem altSeedStep_exchange_ne_zero {t : Seed c row 1 F} {i j : K} (hij : i ≠ j)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) (d : AltSeedData t i j m) :
    d.seed.exchangeElement (altDir i j m) ≠ 0 := by
  have hnt : Nontrivial R := (algebraMap R F).domain_nontrivial
  by_cases hm : Even m
  · refine d.seed.exchangeElement_ne_zero_of_matrix_ne_zero (i := row j) ?_
    have hdir : altDir i j m = i := by simp [altDir, hm]
    rw [hdir, d.matrix_ji hij hneg]
    simp only [hm, ↓reduceIte, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    omega
  · refine d.seed.exchangeElement_ne_zero_of_matrix_ne_zero (i := row i) ?_
    have hdir : altDir i j m = j := by simp [altDir, hm]
    rw [hdir, d.matrix_ij hij hpos]
    simp only [hm, ↓reduceIte, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    omega

private def altSeedStep {t : Seed c row 1 F} {i j : K} (hij : i ≠ j) {b cVal : ℕ} (hb : 1 ≤ b)
    (hc : 1 ≤ cVal) (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) (d : AltSeedData t i j m) :
    AltSeedData t i j (m + 1) :=
  let hu : IsUnit (d.seed.exchangeElement (altDir i j m)) :=
    isUnit_iff_ne_zero.mpr (altSeedStep_exchange_ne_zero hij hb hc hpos hneg m d)
  { seed := d.seed.mutation (altDir i j m) hu
    isWord := by
      rw [reverse_alternatingWord_succ]
      exact d.isWord.append
        (isMutationWord_singleton_iff.mpr (d.seed.isMutation_mutation (altDir i j m) hu)) }

private def altSeedSeq (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) :
    (m : ℕ) → AltSeedData t i j m
  | 0 => ⟨t, .nil t⟩
  | m + 1 => altSeedStep hij hb hc hpos hneg m (altSeedSeq t hij hdi hdj hb hc hpos hneg m)

private theorem altSeedSeq_isMutation (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    (altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.IsMutation (altDir i j m)
      (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed :=
  (altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.isMutation_mutation _ _

private def altCoord (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) : ℕ → F
  | 0 => (t.chart.monomial (Finsupp.single (row i) 1) : F)
  | 1 => (t.chart.monomial (Finsupp.single (row j) 1) : F)
  | m + 2 =>
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed.chart.monomial
      (Finsupp.single (row (altDir i j m)) 1) : F)

private theorem altCoord_mem_clusterVariables (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    altCoord t hij hdi hdj hb hc hpos hneg m ∈ t.clusterVariables := by
  rcases m with _ | _ | m
  · exact t.coordinate_mem_clusterVariables i
  · exact t.coordinate_mem_clusterVariables j
  · exact mutable_coordinate_mem_clusterVariables
      (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).isWord.reachable (altDir i j m)

private theorem altCoord_eq_curr (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.chart.monomial
        (Finsupp.single (row (altDir i j m)) 1) : F) =
      altCoord t hij hdi hdj hb hc hpos hneg m := by
  rcases m with _ | _ | m
  · simp [altSeedSeq, altCoord, altDir]
  · have hmut := altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg 0
    have hne : row (altDir i j 1) ≠ row (altDir i j 0) :=
      row.injective.ne (altDir_succ_ne i j hij 0)
    exact congrArg Units.val (hmut.coordinate_eq_of_ne _ hne)
  · have hmut := altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg (m + 1)
    have hne : row (altDir i j (m + 2)) ≠ row (altDir i j (m + 1)) :=
      row.injective.ne (altDir_succ_ne i j hij (m + 1))
    rw [congrArg Units.val (hmut.coordinate_eq_of_ne _ hne), altDir_add_two]
    rfl

private theorem altCoord_eq_next (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.chart.monomial
        (Finsupp.single (row (altDir i j (m + 1))) 1) : F) =
      altCoord t hij hdi hdj hb hc hpos hneg (m + 1) := by
  rcases m with _ | m
  · simp [altSeedSeq, altCoord, altDir]
  · rw [altDir_add_two]
    rfl

private theorem altCoord_exponents_vanish (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    let d := altSeedSeq t hij hdi hdj hb hc hpos hneg m
    let k := altDir i j m
    let k' := altDir i j (m + 1)
    let aM : ℕ := if Even m then b else cVal
    let a₀ : I →₀ ℤ := d.seed.state.exchangeExponent k 0 + Finsupp.single (row k) 1
    let a₁ : I →₀ ℤ := d.seed.state.exchangeExponent k 1 + Finsupp.single (row k) 1
    let e₀ : I →₀ ℤ := a₀ - Finsupp.single (row k') (aM : ℤ)
    (e₀ (row i) = 0 ∧ e₀ (row j) = 0) ∧ (a₁ (row i) = 0 ∧ a₁ (row j) = 0) := by
  intro d k k' aM a₀ a₁ e₀
  have hk_deg : (d.seed.state.polynomial k).degree = 1 := by
    rw [d.degree_polynomial]
    by_cases hm : Even m <;> simp [k, altDir, hm, hdi, hdj]
  have hdiv_kk' : d.seed.state.dividedColumn k (row k') = -(aM : ℤ) := by
    rw [ExchangeData.dividedColumn_def, hk_deg, Nat.cast_one, Int.ediv_one]
    by_cases hm : Even m <;> simp [k, k', aM, altDir, Nat.even_add, hm, d.matrix_ji hij hneg,
      d.matrix_ij hij hpos]
  have hk'ne : row k' ≠ row k := row.injective.ne (altDir_succ_ne i j hij m)
  have ha0_k' : a₀ (row k') = (aM : ℤ) := by
    simp [a₀, ExchangeData.exchangeExponent_apply_of_ne _ k 0 hk'ne, hk_deg,
      Finsupp.single_eq_of_ne hk'ne, hdiv_kk']
  have ha1_k' : a₁ (row k') = 0 := by
    simp [a₁, ExchangeData.exchangeExponent_apply_of_ne _ k 1 hk'ne, hk_deg,
      Finsupp.single_eq_of_ne hk'ne, hdiv_kk']
  have ha0_k : a₀ (row k) = 0 := by simp [a₀]
  have ha1_k : a₁ (row k) = 0 := by simp [a₁]
  by_cases hm : Even m
  · have hki : k = i := by simp [k, altDir, hm]
    have hk'j : k' = j := by simp [k', altDir, Nat.even_add, hm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [e₀, hki ▸ ha0_k, hk'j, Finsupp.single_eq_of_ne (row.injective.ne hij)]
    · simp [e₀, hk'j, hk'j ▸ ha0_k']
    · simp [hki ▸ ha1_k]
    · simp [hk'j ▸ ha1_k']
  · have hkj : k = j := by simp [k, altDir, hm]
    have hk'i : k' = i := by simp [k', altDir, Nat.even_add, hm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [e₀, hk'i, hk'i ▸ ha0_k']
    · simp [e₀, hkj ▸ ha0_k, hk'i, Finsupp.single_eq_of_ne (row.injective.ne hij.symm)]
    · simp [hk'i ▸ ha1_k']
    · simp [hkj ▸ ha1_k]

private theorem altCoord_exchange_eq (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ∃ (e₀ e₁ : I →₀ ℤ) (h₀ h₁ : Rˣ),
      e₀ (row i) = 0 ∧ e₀ (row j) = 0 ∧ e₁ (row i) = 0 ∧ e₁ (row j) = 0 ∧
      altCoord t hij hdi hdj hb hc hpos hneg m *
          altCoord t hij hdi hdj hb hc hpos hneg (m + 2) =
        t.laurentChart (single e₀ (h₀ : R)) *
            altCoord t hij hdi hdj hb hc hpos hneg (m + 1) ^ (if Even m then b else cVal) +
          t.laurentChart (single e₁ (h₁ : R)) := by
  let d := altSeedSeq t hij hdi hdj hb hc hpos hneg m
  let k := altDir i j m
  let k' := altDir i j (m + 1)
  let aM : ℕ := if Even m then b else cVal
  have hk_deg : (d.seed.state.polynomial k).degree = 1 := by
    rw [d.degree_polynomial]
    by_cases hm : Even m <;> simp [k, altDir, hm, hdi, hdj]
  let u₀ : Rˣ := ((d.seed.state.polynomial k).isUnit_coeff_zero.map c.toScalar).unit
  let hu₁ : IsUnit (c.toScalar ((d.seed.state.polynomial k).coeff 1)) := by
    rw [← hk_deg]
    exact (d.seed.state.polynomial k).isUnit_coeff_degree.map c.toScalar
  let u₁ : Rˣ := hu₁.unit
  let a₀ : I →₀ ℤ := d.seed.state.exchangeExponent k 0 + Finsupp.single (row k) 1
  let a₁ : I →₀ ℤ := d.seed.state.exchangeExponent k 1 + Finsupp.single (row k) 1
  let e₀ : I →₀ ℤ := a₀ - Finsupp.single (row k') (aM : ℤ)
  obtain ⟨he0_ij, ha1_ij⟩ := altCoord_exponents_vanish t hij hdi hdj hb hc hpos hneg m
  have hmon (v : I →₀ ℤ) (hvi : v (row i) = 0) (hvj : v (row j) = 0) :
      (d.seed.chart.monomial v : F) = (t.chart.monomial v : F) := by
    refine congrArg Units.val (d.isWord.monomial_eq_of_apply_eq_zero fun x hx ↦ ?_)
    rcases mem_alternatingWord (List.mem_reverse.mp hx) with rfl | rfl <;> assumption
  have hx2 : altCoord t hij hdi hdj hb hc hpos hneg (m + 2) = d.seed.exchangeElement k := by
    simpa [altCoord] using (altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg m).coordinate_eq
  have hu₀_eq : (u₀ : R) = c.toScalar ((d.seed.state.polynomial k).coeff 0) := rfl
  have hu₁_eq : (u₁ : R) = c.toScalar ((d.seed.state.polynomial k).coeff 1) := rfl
  have ha0_split : a₀ = e₀ + (aM : ℤ) • Finsupp.single (row k') 1 := by ext l; simp [e₀]
  refine ⟨e₀, a₁, u₀, u₁, he0_ij.1, he0_ij.2, ha1_ij.1, ha1_ij.2, ?_⟩
  rw [← altCoord_eq_curr t hij hdi hdj hb hc hpos hneg m,
    ← altCoord_eq_next t hij hdi hdj hb hc hpos hneg m, hx2,
    d.seed.exchangeElement_def k, hk_deg, Finset.sum_range_succ, Finset.sum_range_one, mul_add,
    mul_smul_comm, mul_smul_comm, d.seed.chart.val_monomial_mul, d.seed.chart.val_monomial_mul]
  simp only [one_zpow, Units.val_one, one_smul]
  have ha0_eq : Finsupp.single (row k) 1 + d.seed.state.exchangeExponent k 0 = a₀ := add_comm _ _
  have ha1_eq : Finsupp.single (row k) 1 + d.seed.state.exchangeExponent k 1 = a₁ := add_comm _ _
  rw [ha0_eq, ha1_eq, ← hu₀_eq, ← hu₁_eq]
  have hmon_a0 : (d.seed.chart.monomial a₀ : F) = (d.seed.chart.monomial e₀ : F) *
      (d.seed.chart.monomial (Finsupp.single (row k') 1) : F) ^ aM := by
    have hmul := d.seed.chart.val_monomial_mul e₀ ((aM : ℤ) • Finsupp.single (row k') 1)
    simp only [one_zpow, Units.val_one, one_smul] at hmul
    rw [ha0_split, ← hmul, d.seed.chart.val_monomial_pow d.seed.isAlt, natCast_zsmul]
  rw [hmon_a0, hmon e₀ he0_ij.1 he0_ij.2, hmon a₁ ha1_ij.1 ha1_ij.2, ← smul_mul_assoc,
    ← Seed.laurentChart_single, ← Seed.laurentChart_single]

private theorem rankTwo_laurent_rec (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b)
    (X : ℕ → LaurentRing (LaurentRing R ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ) (Fin 2))
    (hXt : ∀ m, t.laurentChart
      (((LaurentRing.renameEquiv R
          (Equiv.ofInjectiveSumCompl _ (embFinTwo (row.injective.ne hij)).injective).symm).trans
        (LaurentRing.sumAlgEquiv R (Fin 2) ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ)).symm
          (X m)) =
      altCoord t hij hdi hdj hb hc hpos hneg m) (m : ℕ) :
    ∃ u v : (LaurentRing R ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ)ˣ,
      X m * X (m + 2) = (u : LaurentRing R ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ) •
        X (m + 1) ^ (if Even m then b else cVal) +
        (v : LaurentRing R ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ) • 1 := by
  have hnt : Nontrivial R := (algebraMap R F).domain_nontrivial
  let J' := ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ
  let e : I ≃ Fin 2 ⊕ J' :=
    (Equiv.ofInjectiveSumCompl _ (embFinTwo (row.injective.ne hij)).injective).symm
  let φ := (LaurentRing.renameEquiv R e).trans (LaurentRing.sumAlgEquiv R (Fin 2) J')
  obtain ⟨e₀, e₁, h₀, h₁, he0i, he0j, he1i, he1j, hm⟩ :=
    altCoord_exchange_eq t hij hdi hdj hb hc hpos hneg m
  -- A monomial free of the two exchanged variables regroups to a unit constant.
  have hconst (w : I →₀ ℤ) (r : Rˣ) (hwi : w (row i) = 0) (hwj : w (row j) = 0) :
      ∃ u : (LaurentRing R J')ˣ, φ (single w (r : R)) = (u : LaurentRing R J') • 1 := by
    have hw : ∀ k : Fin 2, (w.mapDomain e) (Sum.inl k) = 0 := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [← Equiv.ofInjectiveSumCompl_symm_apply (embFinTwo (row.injective.ne hij)).injective 0,
          Finsupp.mapDomain_apply_of_injective e.injective, embFinTwo_apply_zero, hwi]
      · rw [← Equiv.ofInjectiveSumCompl_symm_apply (embFinTwo (row.injective.ne hij)).injective 1,
          Finsupp.mapDomain_apply_of_injective e.injective, embFinTwo_apply_one, hwj]
    dsimp only [φ]
    rw [AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply, LaurentRing.rename_single,
      LaurentRing.sumAlgEquiv_single_of_forall_inl_eq_zero hw, Algebra.algebraMap_eq_smul_one]
    exact ⟨((AddMonoidAlgebra.isUnit_single_iff _ (r : R)).mpr
      ⟨⟨toAddUnits _, rfl⟩, r.isUnit⟩).unit, rfl⟩
  obtain ⟨u, hu⟩ := hconst e₀ h₀ he0i he0j
  obtain ⟨v, hv⟩ := hconst e₁ h₁ he1i he1j
  refine ⟨u, v, ?_⟩
  have hpull : φ.symm (X m) * φ.symm (X (m + 2)) =
      single e₀ (h₀ : R) * φ.symm (X (m + 1)) ^ (if Even m then b else cVal) +
        single e₁ (h₁ : R) := by
    apply t.laurentChart_injective
    rw [map_add, map_mul, map_mul, map_pow]
    dsimp only [φ]
    rw [hXt, hXt, hXt]
    exact hm
  have hpush := congrArg φ hpull
  simp only [map_add, map_mul, map_pow, AlgEquiv.apply_symm_apply] at hpush
  dsimp only [φ] at hpush
  rw [hu, hv, smul_mul_assoc, one_mul] at hpush
  exact hpush

private theorem infinite_clusterVariables_of_pos_neg (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal) (hbc : 4 ≤ b * cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) :
    t.clusterVariables.Infinite := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R F) t.chart.algebraMap_injective
  let J' := ↥(Set.range (embFinTwo (row.injective.ne hij)))ᶜ
  let e : I ≃ Fin 2 ⊕ J' :=
    (Equiv.ofInjectiveSumCompl _ (embFinTwo (row.injective.ne hij)).injective).symm
  let φ : LaurentRing R I ≃ₐ[R] LaurentRing (LaurentRing R J') (Fin 2) :=
    (LaurentRing.renameEquiv R e).trans (LaurentRing.sumAlgEquiv R (Fin 2) J')
  let xSeq := altCoord t hij hdi hdj hb hc hpos hneg
  have hx_reach (m : ℕ) : ∃ s' : Seed c row 1 F, t.Reachable s' ∧
      ∃ k' : K, xSeq m = (s'.chart.monomial (Finsupp.single (row k') 1) : F) := by
    rcases m with _ | _ | m
    · exact ⟨t, .refl t, i, rfl⟩
    · exact ⟨t, .refl t, j, rfl⟩
    · exact ⟨(altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed,
        (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).isWord.reachable, altDir i j m, rfl⟩
  let X : ℕ → LaurentRing (LaurentRing R J') (Fin 2) := fun m ↦
    φ (t.classicalLaurentExpansion (hx_reach m).choose_spec.1
      (row (hx_reach m).choose_spec.2.choose))
  have hXt (m : ℕ) : t.laurentChart (φ.symm (X m)) = xSeq m := by
    rw [AlgEquiv.symm_apply_apply, t.laurentChart_classicalLaurentExpansion]
    exact (hx_reach m).choose_spec.2.choose_spec.symm
  have hX0 : X 0 = LaurentRing.X 0 := by
    have hinj : φ.symm (X 0) = LaurentRing.X (row i) :=
      t.laurentChart_injective (by rw [hXt 0, Seed.laurentChart_X]; rfl)
    have heq := congrArg φ hinj
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply,
      LaurentRing.rename_X, ← embFinTwo_apply_zero (row.injective.ne hij),
      Equiv.ofInjectiveSumCompl_symm_apply,
      LaurentRing.sumAlgEquiv_X_inl] at heq
    exact heq
  have hX1 : X 1 = LaurentRing.X 1 := by
    have hinj : φ.symm (X 1) = LaurentRing.X (row j) :=
      t.laurentChart_injective (by rw [hXt 1, Seed.laurentChart_X]; rfl)
    have heq := congrArg φ hinj
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply,
      LaurentRing.rename_X, ← embFinTwo_apply_one (row.injective.ne hij),
      Equiv.ofInjectiveSumCompl_symm_apply,
      LaurentRing.sumAlgEquiv_X_inl] at heq
    exact heq
  have hrec := rankTwo_laurent_rec t hij hdi hdj hb hc hpos hneg X hXt
  have hinj_x : Function.Injective fun m ↦ xSeq (2 * m + 3) := by
    intro m₁ m₂ hm
    dsimp only at hm
    apply LaurentRing.injective_odd_of_rankTwoRecurrence hbc hX0 hX1 hrec
    apply φ.symm.injective
    apply t.laurentChart_injective
    rw [hXt, hXt, hm]
  exact Set.infinite_of_injective_forall_mem hinj_x fun m ↦
    altCoord_mem_clusterVariables t hij hdi hdj hb hc hpos hneg (2 * m + 3)

/-- If a degree-one seed over a commutative ring in a field has two distinct mutable directions
whose entry product has absolute value at least four, then it has infinitely many cluster
variables. -/
theorem infinite_clusterVariables_of_four_le_abs_mul (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    (h4 : 4 ≤ |t.state.exchange.matrix (row i) j * t.state.exchange.matrix (row j) i|) :
    t.clusterVariables.Infinite := by
  have hbij0 : t.state.exchange.matrix (row i) j ≠ 0 := fun hz ↦ by simp [hz] at h4
  rcases lt_or_gt_of_ne hbij0 with hneg | hpos
  · have hpos' : 0 < t.state.exchange.matrix (row j) i :=
      (t.state.exchange.isSkewSymmetrizer.apply_pos_iff (i := j) (j := i)).mpr hneg
    let b := (-t.state.exchange.matrix (row i) j).toNat
    let cVal := (t.state.exchange.matrix (row j) i).toNat
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ cVal := by omega
    have hb_eq : t.state.exchange.matrix (row i) j = -(b : ℤ) := by omega
    have hc_eq : t.state.exchange.matrix (row j) i = (cVal : ℤ) := by omega
    have hbc : 4 ≤ b * cVal := by
      have hcast : ((b * cVal : ℕ) : ℤ) = |(-(b : ℤ)) * (cVal : ℤ)| := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
      rw [← hb_eq, ← hc_eq] at hcast
      omega
    exact infinite_clusterVariables_of_pos_neg t hij.symm hdj hdi hb hc hbc hc_eq hb_eq
  · have hneg' : t.state.exchange.matrix (row j) i < 0 :=
      (t.state.exchange.isSkewSymmetrizer.apply_pos_iff (i := i) (j := j)).mp hpos
    let b := (-t.state.exchange.matrix (row j) i).toNat
    let cVal := (t.state.exchange.matrix (row i) j).toNat
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ cVal := by omega
    have hb_eq : t.state.exchange.matrix (row j) i = -(b : ℤ) := by omega
    have hc_eq : t.state.exchange.matrix (row i) j = (cVal : ℤ) := by omega
    have hbc : 4 ≤ b * cVal := by
      have hcast : ((cVal * b : ℕ) : ℤ) = |(cVal : ℤ) * (-(b : ℤ))| := by
        rw [mul_neg, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
      rw [← hc_eq, ← hb_eq] at hcast
      rw [mul_comm]
      omega
    exact infinite_clusterVariables_of_pos_neg t hij hdi hdj hb hc hbc hc_eq hb_eq

end InfiniteClusterVariables

/-! ### Finite-type seeds are 2-finite -/

section MainTheorems

variable {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I]
  [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F] [Algebra R F]

/-- Every admissible degree-one seed over a commutative ring in a field with finitely many
cluster variables has a 2-finite principal exchange matrix. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables
    (s : Seed c row 1 F) (hs : s.Admissible)
    (hdeg : ∀ k, (s.state.polynomial k).degree = 1)
    (hfin : s.clusterVariables.Finite)
    (w : List K) (i j : K) (hij : i ≠ j) :
    |matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w i j *
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w j i| ≤
      3 := by
  let S : Set (Seed c row 1 F) := {t | t.Admissible}
  have htot : IsTotal S := isTotal_admissible
  let t := (htot.mutationWord ⟨s, hs⟩ w).val
  have ht : s.Reachable t := (htot.isMutationWord_mutationWord ⟨s, hs⟩ w).reachable
  have ht_state : t.state = s.state.mutationWord c w := htot.mutationWord_state ⟨s, hs⟩ w
  have ht_deg : ∀ k, (t.state.polynomial k).degree = 1 := fun k ↦ by
    rw [ht_state, ExchangeData.degree_mutationWord]
    exact hdeg k
  have ht_mat : t.state.exchange.principal.matrix =
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w := by
    rw [ht_state, ExchangeData.mutationWord_exchange, ExchangeMatrix.principal_mutationWord,
      ExchangeMatrix.mutationWord_matrix]
  have ht_fin : t.clusterVariables.Finite := by rwa [ht.clusterVariables_eq]
  by_contra! hgt
  have h4 :
      4 ≤ |t.state.exchange.matrix (row i) j * t.state.exchange.matrix (row j) i| := by
    have hp := congrArg (fun M : Matrix K K ℤ ↦ |M i j * M j i|) ht_mat
    have hij_eq : t.state.exchange.principal.matrix i j = t.state.exchange.matrix (row i) j := by
      simp [ExchangeMatrix.principal_matrix]
    have hji_eq : t.state.exchange.principal.matrix j i = t.state.exchange.matrix (row j) i := by
      simp [ExchangeMatrix.principal_matrix]
    rw [hij_eq, hji_eq] at hp
    omega
  exact (t.infinite_clusterVariables_of_four_le_abs_mul hij (ht_deg i) (ht_deg j) h4) ht_fin

/-- Diagram form: every admissible degree-one seed over a commutative ring in a field with
finitely many cluster variables has a 2-finite exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables
    (s : Seed c row 1 F) (hs : s.Admissible)
    (hdeg : ∀ k, (s.state.polynomial k).degree = 1)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  (s.state.exchange.isSkewSymmetrizer.isTwoFinite_diagram_iff).mpr fun w i j hij ↦ by
    simpa [ExchangeMatrix.principal_matrix] using
      s.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables hs hdeg hfin w i j hij

/-- Every binary seed over `ℤ` in a field with finitely many cluster variables has a 2-finite
principal exchange matrix. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hfin : s.clusterVariables.Finite) (w : List K) (i j : K) (hij : i ≠ j) :
    |matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w i j *
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w j i| ≤
      3 :=
  s.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables
    (s.admissible_of_isBinary_int hs) (fun k ↦ by rw [hs.apply k, ExchangePolynomial.degree_binary])
    hfin w i j hij

/-- Every binary seed over `ℤ` in a field with finitely many cluster variables has a 2-finite
exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  s.isTwoFinite_diagram_of_finite_clusterVariables
    (s.admissible_of_isBinary_int hs) (fun k ↦ by rw [hs.apply k, ExchangePolynomial.degree_binary])
    hfin

/-- Every normalized binomial seed over `ℤ[P]` in a field with finitely many cluster variables has
a 2-finite exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables_of_state_eq_ofNormalizedBinomials
    {P : Type*} [CoefficientSemifield P] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix row} {y : K → P}
    (s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F)
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  s.isTwoFinite_diagram_of_finite_clusterVariables
    (s.admissible_of_state_eq_ofNormalizedBinomials_intMonoidAlgebra hs)
    (fun k ↦ by simp [hs]) hfin

end MainTheorems

/-! ### Checks -/

section Checks

/-- The skew-symmetrizable matrix `((0, 2), (-2, 0))` has a finite mutation class `{B, -B}`
while every binary seed realizing it in a field has infinitely many cluster variables. -/
example {I F : Type*} [Fintype I] [DecidableEq I] {row : Fin 2 ↪ I} [Field F]
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hB : s.state.exchange.principal.matrix = !![0, 2; -2, 0]) :
    s.clusterVariables.Infinite ∧
      ∀ w : List (Fin 2),
        matrixMutationWord (Function.Embedding.refl (Fin 2)) s.state.exchange.principal.matrix w =
            !![0, 2; -2, 0] ∨
          matrixMutationWord (Function.Embedding.refl (Fin 2)) s.state.exchange.principal.matrix w =
            -!![0, 2; -2, 0] := by
  refine ⟨s.infinite_clusterVariables_of_four_le_abs_mul (i := 0) (j := 1) (by decide)
    (by rw [hs.apply 0, ExchangePolynomial.degree_binary])
    (by rw [hs.apply 1, ExchangePolynomial.degree_binary]) ?_, fun w ↦ ?_⟩
  · have h01 : s.state.exchange.matrix (row 0) 1 = 2 := by
      simpa [ExchangeMatrix.principal_matrix] using congrFun (congrFun hB 0) 1
    have h10 : s.state.exchange.matrix (row 1) 0 = -2 := by
      simpa [ExchangeMatrix.principal_matrix] using congrFun (congrFun hB 1) 0
    rw [h01, h10]
    norm_num
  · rw [← hB]
    exact
      s.state.exchange.principal.isSkewSymmetrizer.matrixMutationWord_eq_or_eq_neg_of_card_le_two
        (by simp) w

end Checks

end TauCeti.Seed
