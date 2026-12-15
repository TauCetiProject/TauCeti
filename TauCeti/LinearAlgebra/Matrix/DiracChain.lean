/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel

/-!
# Chiral symmetry of a staggered Dirac chain

Proves the algebraic staggered-mass identity `(H + m • S)² = H² + m² • 1`, chiral conjugation
`S * H * S = -H`, spectral symmetry `λ ↔ -λ`, and chiral pair energy balance for a matrix
`H` anticommuting with an involution `S`.

## Main results

* `Matrix.staggeredHamiltonian`: staggered Hamiltonian `H + m • S`.
* `Matrix.staggeredHamiltonian_sq`: `(H + m • S)² = H² + m² • 1` when `S² = 1` and
  `H * S + S * H = 0`.
* `Matrix.chiral_conj_eq_neg`: `S * H * S = -H`.
* `Matrix.neg_eigenvalue_of_anticommute`:
  `H *ᵥ v = μ • v → H *ᵥ (S *ᵥ v) = (-μ) • (S *ᵥ v)` with `S *ᵥ v ≠ 0`.
* `Matrix.chiral_pair_energy_balance`: nonzero chiral pair `(v, S *ᵥ v)` balances
  `μ + (-μ) = 0` and `M + (-μ) = M - μ`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}

/-! ## Staggered Dirac operator -/

omit [Fintype n] [DecidableEq n] in
/-- Staggered (Dirac-mass) Hamiltonian `H_m = H + m • S` for a bipartite sign involution `S`. -/
def staggeredHamiltonian [Semiring R] (H S : Matrix n n R) (m : R) : Matrix n n R :=
  H + m • S

/-- Squaring `H_m = H + m • S` eliminates the cross term when `S * S = 1` and `H * S + S * H = 0`:
`H_m² = H² + m² • 1`. -/
lemma staggeredHamiltonian_sq [CommSemiring R] (H S : Matrix n n R) (m : R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) :
    staggeredHamiltonian H S m * staggeredHamiltonian H S m =
      H * H + (m ^ 2) • (1 : Matrix n n R) := by
  unfold staggeredHamiltonian
  have h1 : (H + m • S) * (H + m • S) =
      H * H + m • (H * S + S * H) + (m * m) • (S * S) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    abel
  rw [h1, hanti, hS, smul_zero, add_zero, sq]

/-! ## Chiral conjugation and spectral pairing -/

/-- Chiral conjugation: `S * H * S = -H` follows from `S² = 1` and `{H, S} = 0`. -/
lemma chiral_conj_eq_neg [Ring R] (H S : Matrix n n R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) :
    S * H * S = -H := by
  have hHS : H * S = -(S * H) := eq_neg_of_add_eq_zero_left hanti
  calc
    S * H * S = S * (H * S) := by rw [Matrix.mul_assoc]
    _ = S * (-(S * H)) := by rw [hHS]
    _ = -((S * S) * H) := by simp [Matrix.mul_assoc]
    _ = -H := by rw [hS, Matrix.one_mul]

/-- If `v ≠ 0` is an eigenvector of `H` with eigenvalue `μ`, then `S *ᵥ v ≠ 0` is an
eigenvector with eigenvalue `-μ` whenever `S * S = 1` and `H * S + S * H = 0`. -/
lemma neg_eigenvalue_of_anticommute [CommRing R] (H S : Matrix n n R) (v : n → R)
    (μ : R) (hS : S * S = 1) (hanti : H * S + S * H = 0) (hv0 : v ≠ 0)
    (hv : H *ᵥ v = μ • v) :
    H *ᵥ (S *ᵥ v) = (-μ) • (S *ᵥ v) ∧ S *ᵥ v ≠ 0 := by
  have hHS : H * S = -(S * H) := eq_neg_of_add_eq_zero_left hanti
  have hpair : H *ᵥ (S *ᵥ v) = (-μ) • (S *ᵥ v) := by
    calc
      H *ᵥ (S *ᵥ v) = (H * S) *ᵥ v := by rw [mulVec_mulVec]
      _ = (-(S * H)) *ᵥ v := by rw [hHS]
      _ = -(S *ᵥ (H *ᵥ v)) := by rw [neg_mulVec, mulVec_mulVec]
      _ = -(S *ᵥ (μ • v)) := by rw [hv]
      _ = (-μ) • (S *ᵥ v) := by simp [mulVec_smul]
  refine ⟨hpair, ?_⟩
  intro hSv0
  apply hv0
  have hSS : S *ᵥ (S *ᵥ v) = v := by
    rw [mulVec_mulVec, hS, one_mulVec]
  rw [hSv0] at hSS
  simpa using hSS.symm

/-- Chiral pair energy balance on the staggered Dirac chain: if `v ≠ 0` carries eigenvalue
`μ` and `{H, S} = 0` with `S * S = 1`, then `S *ᵥ v ≠ 0` carries `-μ`, the pair has zero net
energy (`μ + (-μ) = 0`), and the negative branch reduces `M` to `M - μ`. -/
lemma chiral_pair_energy_balance [CommRing R] (H S : Matrix n n R) (v : n → R) (μ M : R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) (hv0 : v ≠ 0)
    (hv : H *ᵥ v = μ • v) :
    H *ᵥ v = μ • v ∧ H *ᵥ (S *ᵥ v) = (-μ) • (S *ᵥ v) ∧ S *ᵥ v ≠ 0 ∧
      μ + (-μ) = 0 ∧ M + (-μ) = M - μ := by
  obtain ⟨hpair, hne⟩ := neg_eigenvalue_of_anticommute H S v μ hS hanti hv0 hv
  exact ⟨hv, hpair, hne, add_neg_cancel μ, (sub_eq_add_neg M μ).symm⟩

end Matrix
