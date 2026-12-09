/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# The Hardy–Weinberg law

We use `Convexity.StdSimplex` to represent genotype frequencies at a single diploid locus.
The `GenotypeDistribution.randomMating` map averages Mendelian crosses over two independently
sampled parental genotypes. The theorem `GenotypeDistribution.weights_randomMating_apply`
identifies the resulting weights as the Hardy–Weinberg proportions.
Random mating preserves the frequency of A.
Consequently, a second mating generation leaves the resulting distribution unchanged.
-/

namespace TauCeti

/-- Genotype frequencies at one locus with two alleles A and a. The index counts copies of A:
`0` is aa, `1` is Aa, and `2` is AA. -/
public abbrev GenotypeDistribution := Convexity.StdSimplex ℝ (Fin 3)

namespace GenotypeDistribution

/-- The probability of transmitting A from a random parent: every AA parent transmits it,
and a heterozygous parent transmits it with probability one half. -/
public noncomputable def alleleFrequency (g : GenotypeDistribution) : ℝ :=
  g.weights 2 + g.weights 1 / 2

/-- The A allele frequency is the AA frequency plus half the Aa frequency. -/
public theorem alleleFrequency_eq_weights (g : GenotypeDistribution) :
    g.alleleFrequency = g.weights 2 + g.weights 1 / 2 := by rfl
/-- The allele frequency of a genotype distribution is nonnegative. -/
public theorem alleleFrequency_nonneg (g : GenotypeDistribution) : 0 ≤ g.alleleFrequency := by
  rw [alleleFrequency_eq_weights]
  positivity

/-- The allele frequency of a genotype distribution is at most one. -/
public theorem alleleFrequency_le_one (g : GenotypeDistribution) : g.alleleFrequency ≤ 1 := by
  rw [alleleFrequency_eq_weights]
  linarith [g.total_fin_three, g.weights_nonneg 0, g.weights_nonneg 1]

/-- Average the conditional offspring weights over two independently sampled genotypes.
Each parent transmits A with probability equal to its number of copies divided by two. -/
private noncomputable def randomMatingWeights (g : GenotypeDistribution) (k : Fin 3) : ℝ :=
  let cross (i j : Fin 3) : Fin 3 → ℝ :=
    let p : ℝ := (i.val : ℝ) / 2
    let r : ℝ := (j.val : ℝ) / 2
    ![(1 - p) * (1 - r), p * (1 - r) + (1 - p) * r, p * r]
  ∑ i, ∑ j, (g.weights i * g.weights j) * cross i j k

/-- Factoring the parental average gives the Hardy–Weinberg proportions. -/
private theorem randomMatingWeights_eq (g : GenotypeDistribution) (k : Fin 3) :
    randomMatingWeights g k =
      ![(1 - g.alleleFrequency) ^ 2, 2 * g.alleleFrequency * (1 - g.alleleFrequency),
        g.alleleFrequency ^ 2] k := by
  let p : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) / 2
  let q : Fin 3 → ℝ := fun i ↦ 1 - p i
  have hp : ∑ i, g.weights i * p i = g.alleleFrequency := by
    rw [alleleFrequency_eq_weights]
    norm_num [Fin.sum_univ_three, p, div_eq_mul_inv, add_comm]
  have hq : ∑ i, g.weights i * q i = 1 - g.alleleFrequency := by
    simp only [q, mul_sub, mul_one, Finset.sum_sub_distrib, g.total_of_fintype, hp]
  have hprod (f h : Fin 3 → ℝ) :
      ∑ i, ∑ j, (g.weights i * g.weights j) * (f i * h j) =
        (∑ i, g.weights i * f i) * (∑ j, g.weights j * h j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      mul_mul_mul_comm (g.weights i) (g.weights j) (f i) (h j)
  dsimp only [p] at hp
  dsimp only [q, p] at hq
  rw [randomMatingWeights]
  fin_cases k
  · simp [hprod, hq, pow_two]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_add,
      Finset.sum_add_distrib, hprod, hp, hq, Nat.succ_eq_add_one, Nat.reduceAdd]
    ring
  · simp [hprod, hp, pow_two]

/-- The offspring distribution from two independent parents, each transmitting one of their
two alleles uniformly. The heterozygote weight adds the two possible transmission orders. -/
public noncomputable def randomMating (g : GenotypeDistribution) : GenotypeDistribution :=
  { weights := Finsupp.equivFunOnFinite.symm (randomMatingWeights g)
    nonneg i := by
      have hp := g.alleleFrequency_nonneg
      have hq := sub_nonneg.mpr g.alleleFrequency_le_one
      simp only [Finsupp.coe_equivFunOnFinite_symm, randomMatingWeights_eq]
      fin_cases i
      · simpa using sq_nonneg (1 - g.alleleFrequency)
      · simpa using mul_nonneg (mul_nonneg zero_le_two hp) hq
      · simpa using sq_nonneg g.alleleFrequency
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have h (p : ℝ) : (1 - p) ^ 2 + 2 * p * (1 - p) + p ^ 2 = 1 := by ring
      simpa [Fin.sum_univ_three, randomMatingWeights_eq] using h g.alleleFrequency }

/-- The offspring weights are the Hardy–Weinberg proportions, indexed by the number of copies
of A. -/
@[simp] public theorem weights_randomMating_apply (g : GenotypeDistribution) (i : Fin 3) :
    g.randomMating.weights i =
      ![(1 - g.alleleFrequency) ^ 2, 2 * g.alleleFrequency * (1 - g.alleleFrequency),
        g.alleleFrequency ^ 2] i := by
  rw [randomMating, Finsupp.coe_equivFunOnFinite_symm]
  exact randomMatingWeights_eq g i

/-- Random mating preserves the frequency of A. -/
@[simp] public theorem alleleFrequency_randomMating (g : GenotypeDistribution) :
    g.randomMating.alleleFrequency = g.alleleFrequency := by
  rw [alleleFrequency_eq_weights g.randomMating]
  have h (p : ℝ) : p ^ 2 + 2 * p * (1 - p) / 2 = p := by ring
  simpa using h g.alleleFrequency

/-- Once a generation has mated at random, further random mating does not change genotype
frequencies. -/
@[simp] public theorem randomMating_idempotent (g : GenotypeDistribution) :
    g.randomMating.randomMating = g.randomMating := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  simp only [weights_randomMating_apply, alleleFrequency_randomMating]

end GenotypeDistribution
end TauCeti
