/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.AssociationScheme
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The spectral idempotents of a strongly regular graph

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)`, adjacency matrix `A` and
restricted eigenvalues `r = srgEigenvalueR k ℓ μ` and `s = srgEigenvalueS k ℓ μ`, and let `J` be
the all-ones matrix. The matrices

  `E_r = (A - s I - (k - s) J / n) / (r - s)`, `E_s = (r I - A + (k - r) J / n) / (r - s)`

lie in the Bose–Mesner algebra spanned by `I`, `A` and `J`. When `G` is neither complete nor
edgeless, `r ≠ s`, and expanding with `A² = (ℓ - μ) A + (k - μ) I + μ J`, `A J = J A = k J`,
`J² = n J`, `r + s = ℓ - μ`, `r s = μ - k` and `k (k - ℓ - 1) = (n - k - 1) μ` shows that
`J / n`, `E_r` and `E_s` are a complete family of orthogonal idempotents, all nonzero, with
`A = k J / n + r E_r + s E_s`. They are the primitive idempotents of the association scheme of `G`
(`SimpleGraph.IsSRGWith.isAssocScheme_srgClass`).

The relations `A E_r = r E_r` and `A E_s = s E_s` hold for every strongly regular graph, so the
columns of `E_r` and `E_s` lie in the eigenspaces of `r` and `s`. They are also orthogonal to the
all-ones vector when `G` is neither complete nor edgeless, since `J E_r = J E_s = 0`. Hence the
range of `E_r` is smaller than the whole eigenspace of `r` when `r = k`, as happens for a disjoint
union of at least two complete graphs of the same order at least `2`.

## Main definitions

* `SimpleGraph.idempotentR`, `SimpleGraph.idempotentS`: the matrices `E_r` and `E_s`.

## Main results

* `SimpleGraph.idempotentR_mem_bmAlgebra_srgClass`,
  `SimpleGraph.idempotentS_mem_bmAlgebra_srgClass`,
  `SimpleGraph.smul_of_one_mem_bmAlgebra_srgClass`: `E_r`, `E_s` and `J / n` lie in the
  Bose–Mesner algebra of the classes of `G`.
* `SimpleGraph.IsSRGWith.completeOrthogonalIdempotents`: for a strongly regular graph that is
  neither complete nor edgeless, `![J / n, E_r, E_s]` is a complete family of orthogonal
  idempotents.
* `SimpleGraph.IsSRGWith.idempotentR_ne_zero`, `SimpleGraph.IsSRGWith.idempotentS_ne_zero`:
  `E_r` and `E_s` are nonzero.
* `SimpleGraph.IsSRGWith.adjMatrix_mul_idempotentR`,
  `SimpleGraph.IsSRGWith.idempotentR_mul_adjMatrix`,
  `SimpleGraph.IsSRGWith.adjMatrix_mul_idempotentS`,
  `SimpleGraph.IsSRGWith.idempotentS_mul_adjMatrix`: the eigenvalue relations
  `A E_r = E_r A = r E_r` and `A E_s = E_s A = s E_s`.
* `SimpleGraph.IsSRGWith.adjMatrix_eq_smul_add_smul_idempotentR_add_smul_idempotentS`:
  `A = k J / n + r E_r + s E_s` for a strongly regular graph that is not complete.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §11.2,
  p. 167.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The spectral idempotent `E_r = (A - s I - (k - s) J / n) / (r - s)` of a strongly regular
graph with parameters `(n, k, ℓ, μ)`, where `r` and `s` are `srgEigenvalueR k ℓ μ` and
`srgEigenvalueS k ℓ μ`: the idempotent with coefficient `r` in the decomposition
`A = k J / n + r E_r + s E_s` of a graph that is neither complete nor edgeless. -/
noncomputable def idempotentR (k ℓ μ : ℕ) : Matrix V V ℝ :=
  (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ •
    (G.adjMatrix ℝ - srgEigenvalueS k ℓ μ • (1 : Matrix V V ℝ) -
      ((k : ℝ) - srgEigenvalueS k ℓ μ) • ((Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)))

/-- The spectral idempotent `E_s = (r I - A + (k - r) J / n) / (r - s)` of a strongly regular
graph with parameters `(n, k, ℓ, μ)`, where `r` and `s` are `srgEigenvalueR k ℓ μ` and
`srgEigenvalueS k ℓ μ`: the idempotent with coefficient `s` in the decomposition
`A = k J / n + r E_r + s E_s` of a graph that is neither complete nor edgeless. -/
noncomputable def idempotentS (k ℓ μ : ℕ) : Matrix V V ℝ :=
  (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ •
    (srgEigenvalueR k ℓ μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      ((k : ℝ) - srgEigenvalueR k ℓ μ) • ((Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)))

/-- The defining formula of `SimpleGraph.idempotentR`. -/
theorem idempotentR_def (k ℓ μ : ℕ) :
    G.idempotentR k ℓ μ = (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ •
      (G.adjMatrix ℝ - srgEigenvalueS k ℓ μ • (1 : Matrix V V ℝ) -
        ((k : ℝ) - srgEigenvalueS k ℓ μ) •
          ((Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)))  :=
  (rfl)

/-- The defining formula of `SimpleGraph.idempotentS`. -/
theorem idempotentS_def (k ℓ μ : ℕ) :
    G.idempotentS k ℓ μ = (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ •
      (srgEigenvalueR k ℓ μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
        ((k : ℝ) - srgEigenvalueR k ℓ μ) •
          ((Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)))  :=
  (rfl)

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- The scaled all-ones matrix `J / n` lies in the Bose–Mesner algebra of the classes of a
graph. -/
theorem smul_of_one_mem_bmAlgebra_srgClass :
    (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ) ∈ bmAlgebra G.srgClass :=
  Submodule.smul_mem _ _ of_one_mem_bmAlgebra_srgClass

/-- `E_r` lies in the Bose–Mesner algebra of the classes of a graph. -/
theorem idempotentR_mem_bmAlgebra_srgClass (k ℓ μ : ℕ) :
    G.idempotentR k ℓ μ ∈ bmAlgebra G.srgClass :=
  Submodule.smul_mem _ _ (sub_mem (sub_mem adjMatrix_mem_bmAlgebra_srgClass
    (Submodule.smul_mem _ _ one_mem_bmAlgebra_srgClass))
      (Submodule.smul_mem _ _ smul_of_one_mem_bmAlgebra_srgClass))

/-- `E_s` lies in the Bose–Mesner algebra of the classes of a graph. -/
theorem idempotentS_mem_bmAlgebra_srgClass (k ℓ μ : ℕ) :
    G.idempotentS k ℓ μ ∈ bmAlgebra G.srgClass :=
  Submodule.smul_mem _ _ (add_mem (sub_mem (Submodule.smul_mem _ _ one_mem_bmAlgebra_srgClass)
    adjMatrix_mem_bmAlgebra_srgClass)
      (Submodule.smul_mem _ _ smul_of_one_mem_bmAlgebra_srgClass))

/-- The products of the adjacency matrix `A` and the scaled all-ones matrix `J / n` of a strongly
regular graph with at least one vertex. -/
private theorem IsSRGWith.adjMatrix_products (h : G.IsSRGWith n k ℓ μ) (hn : 0 < n) :
    let A := G.adjMatrix ℝ
    let J := (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ)
    J * J = J ∧ A * J = (k : ℝ) • J ∧ J * A = (k : ℝ) • J ∧
      A * A = ((ℓ : ℝ) - μ) • A + ((k : ℝ) - μ) • 1 + ((μ : ℝ) * n) • J := by
  intro A J
  have hcard : (Fintype.card V : ℝ) = n := by rw [h.card]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [J, smul_mul_smul_comm, of_one_mul_of_one, smul_smul, hcard]
    rw [mul_assoc, inv_mul_cancel₀ hn', mul_one]
  · simp only [J, A, mul_smul_comm, h.regular.adjMatrix_mul_of_one, smul_comm (k : ℝ)]
  · simp only [J, A, smul_mul_assoc, h.regular.of_one_mul_adjMatrix, smul_comm (k : ℝ)]
  · rw [← sq, (isSRGWith_iff_adjMatrix_sq_eq (R := ℝ)).1 h |>.2]
    simp only [J, A, smul_smul, hcard, mul_assoc, mul_inv_cancel₀ hn', mul_one]

/-- The products of `J / n` and of the numerators `A - s I - (k - s) J / n` and
`r I - A + (k - r) J / n` of `E_r` and `E_s`, for a strongly regular graph with at least one
vertex. -/
private theorem IsSRGWith.idempotent_products (h : G.IsSRGWith n k ℓ μ) (hn : 0 < n)
    (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    let A := G.adjMatrix ℝ
    let J := (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ)
    let r := srgEigenvalueR k ℓ μ
    let s := srgEigenvalueS k ℓ μ
    J * (A - s • 1 - ((k : ℝ) - s) • J) = 0 ∧
      (A - s • 1 - ((k : ℝ) - s) • J) * J = 0 ∧ J * (r • 1 - A + ((k : ℝ) - r) • J) = 0 ∧
      (r • 1 - A + ((k : ℝ) - r) • J) * J = 0 ∧
      (A - s • 1 - ((k : ℝ) - s) • J) * (r • 1 - A + ((k : ℝ) - r) • J) = 0 ∧
      (r • 1 - A + ((k : ℝ) - r) • J) * (A - s • 1 - ((k : ℝ) - s) • J) = 0 := by
  intro A J r s
  obtain ⟨hJJ, hAJ, hJA, hAA⟩ : J * J = J ∧ A * J = (k : ℝ) • J ∧ J * A = (k : ℝ) • J ∧
      A * A = ((ℓ : ℝ) - μ) • A + ((k : ℝ) - μ) • 1 + ((μ : ℝ) * n) • J :=
    h.adjMatrix_products hn
  have h₁ : r + s = (ℓ : ℝ) - μ := srgEigenvalueR_add_srgEigenvalueS
  have h₂ : r * s = (μ : ℝ) - k := srgEigenvalueR_mul_srgEigenvalueS hΔ
  have hp := h.param_eq_cast (R := ℝ) hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, hJJ, hAJ, hJA, hAA]
  any_goals linear_combination (norm := module)
  all_goals linear_combination (norm := module) h₁ • A - h₂ • (1 : Matrix V V ℝ) +
    (h₂ - (k : ℝ) * h₁ + hp) • J

/-- The products, on both sides, of the adjacency matrix with the numerators
`A - s I - (k - s) J / n` and `r I - A + (k - r) J / n` of `E_r` and `E_s`, for a strongly regular
graph with at least one vertex. -/
private theorem IsSRGWith.adjMatrix_mul_numerators (h : G.IsSRGWith n k ℓ μ) (hn : 0 < n)
    (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    let A := G.adjMatrix ℝ
    let J := (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ)
    let r := srgEigenvalueR k ℓ μ
    let s := srgEigenvalueS k ℓ μ
    A * (A - s • 1 - ((k : ℝ) - s) • J) = r • (A - s • 1 - ((k : ℝ) - s) • J) ∧
      (A - s • 1 - ((k : ℝ) - s) • J) * A = r • (A - s • 1 - ((k : ℝ) - s) • J) ∧
      A * (r • 1 - A + ((k : ℝ) - r) • J) = s • (r • 1 - A + ((k : ℝ) - r) • J) ∧
      (r • 1 - A + ((k : ℝ) - r) • J) * A = s • (r • 1 - A + ((k : ℝ) - r) • J) := by
  intro A J r s
  obtain ⟨-, hAJ, hJA, hAA⟩ : J * J = J ∧ A * J = (k : ℝ) • J ∧ J * A = (k : ℝ) • J ∧
      A * A = ((ℓ : ℝ) - μ) • A + ((k : ℝ) - μ) • 1 + ((μ : ℝ) * n) • J :=
    h.adjMatrix_products hn
  have h₁ : r + s = (ℓ : ℝ) - μ := srgEigenvalueR_add_srgEigenvalueS
  have h₂ : r * s = (μ : ℝ) - k := srgEigenvalueR_mul_srgEigenvalueS hΔ
  have hp := h.param_eq_cast (R := ℝ) hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, hAJ, hJA, hAA]
  any_goals linear_combination (norm := module) h₂ • (1 : Matrix V V ℝ) - h₁ • A +
    ((k : ℝ) * h₁ - h₂ - hp) • J
  all_goals linear_combination (norm := module) h₁ • A - h₂ • (1 : Matrix V V ℝ) -
    ((k : ℝ) * h₁ - h₂ - hp) • J

/-- The products, on both sides, of the adjacency matrix with `E_r` and `E_s`. -/
private theorem IsSRGWith.adjMatrix_mul_idempotents (h : G.IsSRGWith n k ℓ μ) :
    let A := G.adjMatrix ℝ
    let r := srgEigenvalueR k ℓ μ
    let s := srgEigenvalueS k ℓ μ
    A * G.idempotentR k ℓ μ = r • G.idempotentR k ℓ μ ∧
      G.idempotentR k ℓ μ * A = r • G.idempotentR k ℓ μ ∧
      A * G.idempotentS k ℓ μ = s • G.idempotentS k ℓ μ ∧
      G.idempotentS k ℓ μ * A = s • G.idempotentS k ℓ μ := by
  intro A r s
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- with at most one vertex, `A = 0`, `k = 0` and `J / n = I`, so `E_r = E_s = 0`
    have hE : G.idempotentR k ℓ μ = 0 ∧ G.idempotentS k ℓ μ = 0 := by
      constructor <;> ext v w <;> obtain rfl := Subsingleton.elim v w
      all_goals
        have hk : k = 0 := by simp [← h.regular v]
        have : Unique V := _root_.uniqueOfSubsingleton v
        simp [idempotentR_def, idempotentS_def, hk]
    simp [hE]
  · obtain ⟨hR, hR', hS, hS'⟩ :=
      h.adjMatrix_mul_numerators (h.card ▸ Fintype.card_pos) h.srgDiscriminant_nonneg_of_nontrivial
    rw [idempotentR_def, idempotentS_def]
    simp only [A, r, s, mul_smul_comm, smul_mul_assoc, hR, hR', hS, hS',
      smul_comm (srgEigenvalueR k ℓ μ), smul_comm (srgEigenvalueS k ℓ μ), and_self]

/-- `A E_r = r E_r` for every strongly regular graph. -/
theorem IsSRGWith.adjMatrix_mul_idempotentR (h : G.IsSRGWith n k ℓ μ) :
    G.adjMatrix ℝ * G.idempotentR k ℓ μ = srgEigenvalueR k ℓ μ • G.idempotentR k ℓ μ :=
  h.adjMatrix_mul_idempotents.1

/-- `E_r A = r E_r` for every strongly regular graph. -/
theorem IsSRGWith.idempotentR_mul_adjMatrix (h : G.IsSRGWith n k ℓ μ) :
    G.idempotentR k ℓ μ * G.adjMatrix ℝ = srgEigenvalueR k ℓ μ • G.idempotentR k ℓ μ :=
  h.adjMatrix_mul_idempotents.2.1

/-- `A E_s = s E_s` for every strongly regular graph. -/
theorem IsSRGWith.adjMatrix_mul_idempotentS (h : G.IsSRGWith n k ℓ μ) :
    G.adjMatrix ℝ * G.idempotentS k ℓ μ = srgEigenvalueS k ℓ μ • G.idempotentS k ℓ μ :=
  h.adjMatrix_mul_idempotents.2.2.1

/-- `E_s A = s E_s` for every strongly regular graph. -/
theorem IsSRGWith.idempotentS_mul_adjMatrix (h : G.IsSRGWith n k ℓ μ) :
    G.idempotentS k ℓ μ * G.adjMatrix ℝ = srgEigenvalueS k ℓ μ • G.idempotentS k ℓ μ :=
  h.adjMatrix_mul_idempotents.2.2.2

/-- **The spectral idempotents.** For a strongly regular graph that is neither complete nor
edgeless, `J / n`, `E_r` and `E_s` are a complete family of orthogonal idempotents. -/
theorem IsSRGWith.completeOrthogonalIdempotents (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    CompleteOrthogonalIdempotents
      ![(Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)), G.idempotentR k ℓ μ,
        G.idempotentS k ℓ μ] := by
  obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
  have hn : 0 < n := h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨hJR, hRJ, hJS, hSJ, hRS, hSR⟩ :=
    h.idempotent_products hn (srgDiscriminant_nonneg (h.le_of_ne_top htop))
  have hd := h.srgEigenvalueR_sub_srgEigenvalueS_ne_zero htop hbot
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete, idempotentR_def, idempotentS_def]
  set J := (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ)
  set Fr := G.adjMatrix ℝ - srgEigenvalueS k ℓ μ • 1 - ((k : ℝ) - srgEigenvalueS k ℓ μ) • J
  set Fs := srgEigenvalueR k ℓ μ • 1 - G.adjMatrix ℝ + ((k : ℝ) - srgEigenvalueR k ℓ μ) • J
  have hsum : Fr + Fs = (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ) • (1 - J) := by
    linear_combination (norm := module)
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_smul_comm,
          smul_mul_assoc, hJR, hRJ, hJS, hSJ, hRS, hSR, smul_zero]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [add_assoc, ← smul_add, hsum, smul_smul, inv_mul_cancel₀ hd, one_smul, add_sub_cancel]

/-- For a strongly regular graph that is neither complete nor edgeless, `E_r ≠ 0`: otherwise `A`
would be a combination of `I` and `J`. -/
theorem IsSRGWith.idempotentR_ne_zero (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) : G.idempotentR k ℓ μ ≠ 0 := by
  intro hE
  rw [idempotentR_def, smul_eq_zero_iff_right
    (inv_ne_zero (h.srgEigenvalueR_sub_srgEigenvalueS_ne_zero htop hbot))] at hE
  refine adjMatrix_ne_smul_one_add_smul_of_one htop hbot (srgEigenvalueS k ℓ μ)
    (((k : ℝ) - srgEigenvalueS k ℓ μ) * (Fintype.card V : ℝ)⁻¹) ?_
  linear_combination (norm := module) hE

/-- For a strongly regular graph that is neither complete nor edgeless, `E_s ≠ 0`: otherwise `A`
would be a combination of `I` and `J`. -/
theorem IsSRGWith.idempotentS_ne_zero (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) : G.idempotentS k ℓ μ ≠ 0 := by
  intro hE
  rw [idempotentS_def, smul_eq_zero_iff_right
    (inv_ne_zero (h.srgEigenvalueR_sub_srgEigenvalueS_ne_zero htop hbot))] at hE
  refine adjMatrix_ne_smul_one_add_smul_of_one htop hbot (srgEigenvalueR k ℓ μ)
    (((k : ℝ) - srgEigenvalueR k ℓ μ) * (Fintype.card V : ℝ)⁻¹) ?_
  linear_combination (norm := module) -hE

/-- **The spectral decomposition of a strongly regular graph.** For a strongly regular graph that
is not complete, `A = k J / n + r E_r + s E_s`. -/
theorem IsSRGWith.adjMatrix_eq_smul_add_smul_idempotentR_add_smul_idempotentS
    (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) :
    G.adjMatrix ℝ = (k : ℝ) • ((Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) +
      srgEigenvalueR k ℓ μ • G.idempotentR k ℓ μ +
        srgEigenvalueS k ℓ μ • G.idempotentS k ℓ μ := by
  rw [idempotentR_def, idempotentS_def]
  set J := (Fintype.card V : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ)
  set r := srgEigenvalueR k ℓ μ
  set s := srgEigenvalueS k ℓ μ
  have key : r • ((r - s)⁻¹ • (G.adjMatrix ℝ - s • 1 - ((k : ℝ) - s) • J)) +
      s • ((r - s)⁻¹ • (r • 1 - G.adjMatrix ℝ + ((k : ℝ) - r) • J)) =
        ((r - s)⁻¹ * (r - s)) • (G.adjMatrix ℝ - (k : ℝ) • J) := by
    linear_combination (norm := module)
  rw [add_assoc, key]
  -- either `r ≠ s`, or the graph is edgeless and `A = k J / n = 0`
  by_cases hbot : G = ⊥
  · have hA : G.adjMatrix ℝ = (k : ℝ) • J := by
      subst hbot
      ext v w
      have hk : (k : ℝ) = 0 := by exact_mod_cast (h.regular v).symm.trans (by simp)
      simp [hk]
    rw [hA, sub_self, smul_zero, add_zero]
  · rw [inv_mul_cancel₀ (h.srgEigenvalueR_sub_srgEigenvalueS_ne_zero htop hbot), one_smul,
      add_sub_cancel]

end SimpleGraph
