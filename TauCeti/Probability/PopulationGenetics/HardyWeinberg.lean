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

/-!
# The Hardy–Weinberg law

We use `Convexity.StdSimplex` to represent genotype frequencies at a single diploid locus.
The `GenotypeDistribution.randomMating` map combines two independent allele transmissions.
Its weights are the Hardy–Weinberg proportions, and it preserves the frequency of allele A.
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
@[simp] public theorem alleleFrequency_def (g : GenotypeDistribution) :
    g.alleleFrequency = g.weights 2 + g.weights 1 / 2 := by rfl
/-- The allele frequency of a genotype distribution is nonnegative. -/
public theorem alleleFrequency_nonneg (g : GenotypeDistribution) : 0 ≤ g.alleleFrequency := by
  rw [alleleFrequency_def]
  positivity

/-- The allele frequency of a genotype distribution is at most one. -/
public theorem alleleFrequency_le_one (g : GenotypeDistribution) : g.alleleFrequency ≤ 1 := by
  rw [alleleFrequency_def]
  have hsum : g.weights 0 + g.weights 1 + g.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using g.total_of_fintype
  linarith [g.weights_nonneg 0, g.weights_nonneg 1]
/-- The offspring distribution from two independent parents, each transmitting one of their
two alleles uniformly. The heterozygote weight adds the two possible transmission orders. -/
public noncomputable def randomMating (g : GenotypeDistribution) : GenotypeDistribution :=
  let p := g.alleleFrequency
  let q := 1 - p
  { weights := Finsupp.equivFunOnFinite.symm ![q * q, p * q + q * p, p * p]
    nonneg i := by
      have hp : 0 ≤ p := g.alleleFrequency_nonneg
      have hq : 0 ≤ q := sub_nonneg.mpr g.alleleFrequency_le_one
      fin_cases i <;>
        simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero',
          Matrix.cons_val_succ'] <;> positivity
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      dsimp only [q]
      ring }

/-- The offspring weights are the Hardy–Weinberg proportions, indexed by the number of copies
of A. -/
@[simp] public theorem randomMating_apply (g : GenotypeDistribution) (i : Fin 3) :
    g.randomMating.weights i =
      ![(1 - g.alleleFrequency) ^ 2, 2 * g.alleleFrequency * (1 - g.alleleFrequency),
        g.alleleFrequency ^ 2] i := by
  rw [randomMating]
  fin_cases i <;>
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero',
      Matrix.cons_val_succ'] <;> ring

/-- Random mating preserves the frequency of A. -/
public theorem alleleFrequency_randomMating (g : GenotypeDistribution) :
    g.randomMating.alleleFrequency = g.alleleFrequency := by
  rw [alleleFrequency_def g.randomMating]
  simp only [randomMating_apply, Matrix.cons_val_two, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Once a generation has mated at random, further random mating does not change genotype
frequencies. -/
@[simp] public theorem randomMating_idempotent (g : GenotypeDistribution) :
    g.randomMating.randomMating = g.randomMating := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  simp only [randomMating_apply, alleleFrequency_randomMating]

end GenotypeDistribution
end TauCeti
