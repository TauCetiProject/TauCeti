/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basis
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LeadingTerm

/-!
# Dual Weyl polynomials with full columns are divisible by the leading minor

Let `ν` be a Young diagram `μ` with `m` columns of the full height `N` prepended, both with at
most `N` rows, and let `Δ` be the minor of the `N × n` matrix of variables on all rows and the
first `N` columns, `N ≤ n`. The standard bideterminants of shape `ν` are `Δ ^ m` times those of
shape `μ` (`TauCeti.DualWeylModule.fullColumnsBasis`), so every member of the dual Weyl module of
`ν` is `Δ ^ m` times a member of the dual Weyl module of `μ`
(`TauCeti.DualWeylModule.exists_eq_pow_mul_of_mem_dualWeylModule_rowLen`).

For a square matrix of variables `Δ` is the determinant, and the statement reads in terms of
column degrees: the dual Weyl module of the column degrees `d + m` is `det ^ m` times the dual
Weyl module of the column degrees `d`
(`TauCeti.DualWeylModule.mem_dualWeylModule_add_iff_exists_eq_det_pow_mul`). This is the twist by
a power of the determinant character.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N n m : ℕ} {μ ν : YoungDiagram}

/-- **Dividing by the leading minor.** Let `ν` be `μ` with `m` columns of the full height `N`
prepended, both with at most `N` rows, and `N ≤ n`. Every member of the dual Weyl module of `ν`
is `Δ ^ m` times a member of the dual Weyl module of `μ`, where `Δ` is the minor of the `N × n`
matrix of variables on all rows and the first `N` columns. -/
theorem exists_eq_pow_mul_of_mem_dualWeylModule_rowLen (hμ : μ.colLen 0 ≤ N)
    (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + m) (hN : N ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N fun s : Fin n ↦ ν.rowLen s) :
    ∃ g ∈ dualWeylModule R N fun s : Fin n ↦ μ.rowLen s,
      f = mvPolynomialMinor R id (Fin.castLE hN) ^ m * g := by
  refine ⟨∑ T, (fullColumnsBasis R hμ hν h hN).repr ⟨f, hf⟩ T •
      bideterminant R μ (hμ.trans hN) (ssytFilling T),
    sum_mem fun T _ ↦ Submodule.smul_mem _ _ (bideterminant_mem_dualWeylModule R μ _ _), ?_⟩
  have hsum := congrArg Subtype.val ((fullColumnsBasis R hμ hν h hN).sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at hsum
  refine hsum.symm.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [Submodule.coe_smul, coe_fullColumnsBasis, mul_smul_comm]

/-- The determinant of the square matrix of variables lies in the dual Weyl module of the
constant column degrees `1`. -/
theorem det_mvPolynomialX_mem_dualWeylModule :
    (mvPolynomialX (Fin n) (Fin n) R).det ∈ dualWeylModule R n fun _ : Fin n ↦ 1 := by
  have h := mvPolynomialMinor_mem_dualWeylModule R (le_refl n) (id : Fin n → Fin n)
  rw [Fin.castLE_rfl, mvPolynomialMinor_eq_det_submatrix, submatrix_id_id] at h
  convert h using 2
  funext s
  simp

/-- **Twisting by the determinant.** For a square matrix of variables, the dual Weyl module of
the column degrees `d + m` consists of the products of `det ^ m` and the members of the dual Weyl
module of the column degrees `d`. -/
theorem mem_dualWeylModule_add_iff_exists_eq_det_pow_mul {d : Fin n → ℕ}
    {f : MvPolynomial (Fin n × Fin n) R} :
    (f ∈ dualWeylModule R n fun i ↦ d i + m) ↔
      ∃ g ∈ dualWeylModule R n d, f = (mvPolynomialX (Fin n) (Fin n) R).det ^ m * g := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · by_cases hf0 : f = 0
    · exact ⟨0, zero_mem _, by rw [hf0, mul_zero]⟩
    -- The column degrees are weakly decreasing, so they are the row lengths of Young diagrams.
    have hdm : Antitone fun i ↦ d i + m := antitone_of_mem_dualWeylModule hf hf0
    have hd : Antitone d := fun i j hij ↦ Nat.le_of_add_le_add_right (hdm hij)
    have hf' : f ∈ dualWeylModule R n fun s : Fin n ↦
        (YoungDiagram.ofRowLensFin _ hdm).rowLen s := by
      simpa only [YoungDiagram.rowLen_ofRowLensFin] using hf
    obtain ⟨g, hg, hfg⟩ := exists_eq_pow_mul_of_mem_dualWeylModule_rowLen
      (μ := YoungDiagram.ofRowLensFin d hd) (YoungDiagram.colLen_zero_ofRowLensFin_le d hd)
      (YoungDiagram.colLen_zero_ofRowLensFin_le _ hdm)
      (fun i hi ↦ by
        rw [YoungDiagram.rowLen_ofRowLensFin _ hdm ⟨i, hi⟩,
          YoungDiagram.rowLen_ofRowLensFin d hd ⟨i, hi⟩])
      (le_refl n) hf'
    refine ⟨g, by simpa only [YoungDiagram.rowLen_ofRowLensFin] using hg, ?_⟩
    rw [hfg, Fin.castLE_rfl, mvPolynomialMinor_eq_det_submatrix, submatrix_id_id]
  · rintro ⟨g, hg, rfl⟩
    have h := SetLike.mul_mem_graded
      (SetLike.pow_mem_graded m (det_mvPolynomialX_mem_dualWeylModule (R := R) (n := n))) hg
    convert h using 2
    funext i
    simp [add_comm]

end TauCeti.DualWeylModule
