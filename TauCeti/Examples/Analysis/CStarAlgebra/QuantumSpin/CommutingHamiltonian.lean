/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.CommutingHamiltonian
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Concrete two-site examples of commuting positive local Hamiltonians

This file gives two concrete two-site diagonal models of
`TauCeti.QuantumSpin.CommutingLocalFamily`:

* `nonIdempotentWitness`: commuting single-site terms `2 P` and `3 Q`, both positive semidefinite
  and satisfying the quadratic gap bound `G_i² ≥ G_i`, with a nonzero common zero-energy vector and
  spectral gap above zero at least `1`, showing that the theory does not collapse to projector
  Hamiltonians.
* `projectorWitness`: commuting single-site star projections `diag(0, 1)`, whose Hamiltonian
  spectrum lies in `{0, 1, 2}`.

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Matrix TauCeti.QuantumSpin
open scoped ComplexOrder MatrixOrder

namespace TauCeti.Examples.QuantumSpin

/-- Single-site coordinate projector `diag(0, 1)` on `{i}`. -/
private def witnessProj (i : Fin 2) :
    Matrix (({i} : Finset (Fin 2)) → Fin 2) (({i} : Finset (Fin 2)) → Fin 2) ℂ :=
  Matrix.diagonal
    (({σ : (({i} : Finset (Fin 2)) → Fin 2) | σ ⟨i, Finset.mem_singleton_self i⟩ ≠ 0} :
      Set _).indicator 1)

private theorem isStarProjection_witnessProj (i : Fin 2) :
    IsStarProjection (witnessProj i) :=
  Matrix.isStarProjection_diagonal_indicator_one _

/-- Single-site diagonal matrix `c • diag(0, 1)` on `{i}`; positive semidefinite for `0 ≤ c`. -/
private def witnessTerm (i : Fin 2) (c : ℝ) :
    Matrix (({i} : Finset (Fin 2)) → Fin 2) (({i} : Finset (Fin 2)) → Fin 2) ℂ :=
  c • witnessProj i

private theorem witnessTerm_eq_diagonal (i : Fin 2) (c : ℝ) :
    witnessTerm i c =
      Matrix.diagonal fun σ =>
        if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0 else (c : ℂ) := by
  rw [witnessTerm, witnessProj, ← Matrix.diagonal_smul]
  congr 1
  ext σ
  rw [Pi.smul_apply, ← Set.indicator_const_smul_apply]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Complex.real_smul,
    mul_one, ite_not]

private theorem witnessTerm_posSemidef (i : Fin 2) {c : ℝ} (hc : 0 ≤ c) :
    (witnessTerm i c).PosSemidef :=
  nonneg_iff_posSemidef.mp (smul_nonneg hc (isStarProjection_witnessProj i).nonneg)

private theorem witnessTerm_gap (i : Fin 2) {c : ℝ} (hc : 1 ≤ c) :
    (witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c).PosSemidef := by
  have heq : witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c =
      witnessTerm i (c * c - c) := by
    simp only [witnessTerm, one_smul, smul_mul_smul_comm,
      (isStarProjection_witnessProj i).isIdempotentElem.eq, sub_smul]
  rw [heq]
  exact witnessTerm_posSemidef i (sub_nonneg.mpr (le_mul_of_one_le_left (zero_le_one.trans hc) hc))

/-- Two-site family of commuting single-site diagonal matrices `c i • diag(0, 1)`. -/
private def twoSiteDiagonalFamily (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) where
  term i := witnessTerm i (c i)
  posSemidef i := witnessTerm_posSemidef i (hc i)
  commute i j := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_inclusion_inclusion _ _ (Finset.disjoint_singleton.2 hij) _ _

/-- Concrete two-site family with non-idempotent commuting positive terms (`2 P` and `3 Q`),
both satisfying `G_i² ≥ G_i` and sharing a nonzero common zero-energy vector. -/
def nonIdempotentWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) :=
  twoSiteDiagonalFamily (fun i => if i = 0 then 2 else 3) (fun _ => by split_ifs <;> norm_num)

/-- Explicit diagonal formula for the `i`-th term of `nonIdempotentWitness`. -/
theorem nonIdempotentWitness_term (i : Fin 2) :
    nonIdempotentWitness.term i =
      Matrix.diagonal fun σ =>
        if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0
        else ((if i = 0 then 2 else 3 : ℝ) : ℂ) :=
  witnessTerm_eq_diagonal i _

/-- Each term of `nonIdempotentWitness` satisfies the quadratic gap bound `G_i² ≥ G_i`. -/
theorem nonIdempotentWitness_term_gap (i : Fin 2) :
    (nonIdempotentWitness.term i * nonIdempotentWitness.term i -
      (1 : ℝ) • nonIdempotentWitness.term i).PosSemidef :=
  witnessTerm_gap i (by dsimp only; split_ifs <;> norm_num)

/-- The first term of `nonIdempotentWitness` is not idempotent, demonstrating that the theory
does not collapse to projector Hamiltonians. -/
theorem nonIdempotentWitness_term_zero_mul_self_ne :
    nonIdempotentWitness.term 0 * nonIdempotentWitness.term 0 ≠ nonIdempotentWitness.term 0 := by
  intro h
  let σ : (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2) := fun _ => 1
  have := congrFun (congrFun h σ) σ
  simp [nonIdempotentWitness_term, σ] at this

/-- `nonIdempotentWitness` is frustration-free and has spectral gap above zero at least `1`. -/
theorem nonIdempotentWitness_commonKernelProj_ne_zero_and_gap :
    nonIdempotentWitness.commonKernelProj ≠ 0 ∧
      spectrum ℝ nonIdempotentWitness.hamiltonian ⊆ {0} ∪ Set.Ici 1 := by
  refine ⟨nonIdempotentWitness.commonKernelProj_ne_zero_iff_exists_ne_zero_mulVec_eq_zero.2 ?_,
    nonIdempotentWitness.spectrum_hamiltonian_subset nonIdempotentWitness_term_gap⟩
  let σ₀ : ↥(Finset.univ : Finset (Fin 2)) → Fin 2 := fun _ => 0
  let v : (↥(Finset.univ : Finset (Fin 2)) → Fin 2) → ℂ := Pi.single σ₀ 1
  refine ⟨v, fun hv => by simpa [v] using congrFun hv σ₀, fun i => ?_⟩
  refine (nonIdempotentWitness.posSemidef_fullTerm i).dotProduct_mulVec_zero_iff.1 ?_
  simp [v, Pi.star_single, single_dotProduct,
    CommutingLocalFamily.fullTerm_def, inclusion_apply, nonIdempotentWitness_term, σ₀]

/-- Concrete two-site commuting projector family (`diag(0, 1)` on each site). -/
def projectorWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) :=
  twoSiteDiagonalFamily (fun _ => 1) (fun _ => zero_le_one)

/-- Explicit diagonal formula for the `i`-th term of `projectorWitness`. -/
theorem projectorWitness_term (i : Fin 2) :
    projectorWitness.term i =
      Matrix.diagonal fun σ => if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0 else (1 : ℂ) := by
  simpa only [projectorWitness, twoSiteDiagonalFamily, Complex.ofReal_one] using
    witnessTerm_eq_diagonal i 1

/-- Every term of `projectorWitness` is a star projection. -/
theorem isStarProjection_projectorWitness_term (i : Fin 2) :
    IsStarProjection (projectorWitness.term i) := by
  simpa only [projectorWitness, twoSiteDiagonalFamily, witnessTerm, one_smul] using
    isStarProjection_witnessProj i

/-- The terms of `projectorWitness` are star projections, so the Hamiltonian has spectrum
contained in `{0, 1, 2}`. -/
theorem projectorWitness_spectrum_subset_natCast :
    ∀ lam ∈ spectrum ℝ projectorWitness.hamiltonian, ∃ k : ℕ, k ≤ 2 ∧ lam = k := by
  simpa only [Fintype.card_fin] using
    projectorWitness.spectrum_hamiltonian_subset_natCast fun i =>
      (isStarProjection_projectorWitness_term i).isIdempotentElem

end TauCeti.Examples.QuantumSpin
