/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Fin
public import TauCeti.Data.Nat.ResidueQuotientEmbedding

/-!
# Finite sets assembled from quotients in each residue class

`Finset.ofResidueQuotients` combines finite sets of quotients indexed by the residues modulo
`p` into one finite set of natural numbers. Its cardinality is the sum of the cardinalities
of the input sets.
-/

public section

namespace Finset

variable {p : ℕ}

/-- Assemble the numbers `i.val + p * x` for residues `i` and quotients `x ∈ quotients i`. -/
def ofResidueQuotients (quotients : Fin p → Finset ℕ) : Finset ℕ :=
  (univ.sigma quotients).map p.residueQuotientEmbedding

/-- Assembly is the image of the finite sigma set under the residue-quotient embedding. -/
theorem ofResidueQuotients_eq_map (quotients : Fin p → Finset ℕ) :
    ofResidueQuotients quotients = (univ.sigma quotients).map p.residueQuotientEmbedding := (rfl)

/-- A number belongs to the assembled set exactly when a listed residue and quotient give it. -/
theorem mem_ofResidueQuotients_iff {quotients : Fin p → Finset ℕ} {n : ℕ} :
    n ∈ ofResidueQuotients quotients ↔ ∃ i : Fin p, ∃ x ∈ quotients i, i.val + p * x = n := by
  rw [ofResidueQuotients_eq_map, mem_map, Sigma.exists]
  simp only [mem_sigma, mem_univ, true_and, Nat.residueQuotientEmbedding_apply]

/-- An assembled set contains a number exactly when its quotient is listed for its residue. -/
@[simp] theorem mem_ofResidueQuotients {quotients : Fin p → Finset ℕ} (i : Fin p) (x : ℕ) :
    i.val + p * x ∈ ofResidueQuotients quotients ↔ x ∈ quotients i := by
  rw [← Nat.residueQuotientEmbedding_apply, ofResidueQuotients_eq_map, mem_map']
  simp only [mem_sigma, mem_univ, true_and]

/-- The assembled set has one element for each quotient in each residue class. -/
@[simp] theorem card_ofResidueQuotients (quotients : Fin p → Finset ℕ) :
    (ofResidueQuotients quotients).card = ∑ i, (quotients i).card := by
  rw [ofResidueQuotients_eq_map, card_map, card_sigma]

end Finset
