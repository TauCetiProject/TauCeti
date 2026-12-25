/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PositivelyStable
public import TauCeti.Analysis.Matrix.SchurStable
public import TauCeti.LinearAlgebra.Matrix.Control.Stabilizability
import TauCeti.LinearAlgebra.Matrix.Control.Pole.Shifting

/-!
# Hautus tests for stabilizability and detectability

For real systems, both stability tests specialize `Matrix.exists_spectrum_add_mul_subset_iff`
from `TauCeti.LinearAlgebra.Matrix.Control.Stabilizability`. Given a set `s ⊆ ℂ` containing a real
point, feedback can put the closed-loop spectrum in `s` exactly when the Hautus matrix
`[μI − A, B]` is surjective for every complex `μ` outside `s`. In the Kalman decomposition
this forces the spectrum of the uncontrollable block into `s`. Pole placement moves every
controllable pole to the chosen real point.

In continuous time, `Matrix.exists_isHurwitz_add_mul_iff` tests for full row
rank throughout the closed right half-plane, including the imaginary axis. The proof places
the controllable poles at `−1`.

In discrete time, `Matrix.IsSchurStabilizable` asks for state feedback that makes `A + B * F`
Schur stable. The test `Matrix.isSchurStabilizable_iff_rank` requires full row rank on and
outside the unit circle. Here the proof places the controllable poles at zero.

The dual property `Matrix.IsSchurDetectable` means that the transposed pair is stabilizable.
Equivalently, some output injection makes `A + L * C` Schur stable
(`Matrix.isSchurDetectable_iff_exists_isSchurStable_add_mul`).
The test `Matrix.isSchurDetectable_iff_rank` requires full column rank after stacking `C`
below `μI − A` at the same scalars. For the transposed pair,
`Matrix.isSchurDetectable_transpose` reduces detectability to stabilizability of the original pair.

For real pairs, `Matrix.IsControllable.isSchurStabilizable` gives stabilizability by
deadbeat feedback. Its dual `Matrix.IsObservable.isSchurDetectable` gives detectability.
A Schur stable state matrix works with arbitrary input and output matrices
(`Matrix.IsSchurStable.isSchurStabilizable` and `Matrix.IsSchurStable.isSchurDetectable`).
With a zero input or output matrix the corresponding condition is equivalent to Schur
stability (`Matrix.isSchurStabilizable_zero` and `Matrix.isSchurDetectable_zero`).

## References

* M. L. J. Hautus, *Controllability and observability conditions of linear autonomous systems*,
  Indag. Math. **31** (1969), 443–448, for the eigenvalue test.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Proposition 5.5.6 (3–4), Exercise 5.5.7 (the rank test for
  stabilizability) and Lemma/Exercise 3.3.10. The proof of the proposition treats continuous
  time.
* Sontag, loc. cit., Exercise 8.4.5, p. 386, for stabilizability of controllable pairs.
* B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Appendix C, §§7–8, for detectability
  via the transposed pair.
-/

public section

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Hautus test for stabilizability.** Some real state feedback makes `A + B * F` Hurwitz
if and only if `[μI − A, B]` has full row rank for every complex `μ` with nonnegative real part. -/
theorem exists_isHurwitz_add_mul_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∃ F : Matrix m n ℝ, IsHurwitz (A + B * F)) ↔
      ∀ μ : ℂ, 0 ≤ μ.re →
        (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  simpa only [isHurwitz_iff, Set.subset_def, Set.mem_ofPred_eq, not_lt,
    mulVec_surjective_iff_rank_eq_card] using
    exists_spectrum_add_mul_subset_iff A B {μ : ℂ | μ.re < 0} ⟨-1, by simp⟩

/-! ### Discrete-time stabilizability and detectability -/

/-- A real pair is Schur stabilizable if some state feedback puts every closed-loop
eigenvalue in the open unit disc. -/
def IsSchurStabilizable (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ F : Matrix m n ℝ, IsSchurStable (A + B * F)

/-- Schur stabilizability in terms of the feedback matrix. -/
theorem isSchurStabilizable_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsSchurStabilizable A B ↔ ∃ F : Matrix m n ℝ, IsSchurStable (A + B * F) :=
  Iff.rfl

/-- Every controllable real pair admits Schur stabilizing feedback. -/
theorem IsControllable.isSchurStabilizable {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsControllable A B) : IsSchurStabilizable A B := by
  obtain ⟨F, hF⟩ := h.exists_add_mul_pow_card_eq_zero
  have hn : IsNilpotent (A + B * F) := ⟨_, hF⟩
  exact (isSchurStabilizable_iff A B).mpr
    ⟨F, isSchurStable_iff_isTopologicallyNilpotent.mpr hn.isTopologicallyNilpotent⟩

/-- A Schur stable system needs no feedback, regardless of its input matrix. -/
theorem IsSchurStable.isSchurStabilizable {A : Matrix n n ℝ} (h : A.IsSchurStable)
    (B : Matrix n m ℝ) : IsSchurStabilizable A B :=
  (isSchurStabilizable_iff A B).mpr ⟨0, by simpa using h⟩

/-- With zero input matrix, Schur stabilizability reduces to Schur stability. -/
@[simp] theorem isSchurStabilizable_zero (A : Matrix n n ℝ) :
    IsSchurStabilizable A (0 : Matrix n m ℝ) ↔ A.IsSchurStable := by
  simp [isSchurStabilizable_iff]

/-- **Discrete-time Hautus test.** A real pair is Schur stabilizable exactly when
`[μI − A, B]` has full row rank for every complex `μ` on or outside the unit circle. -/
theorem isSchurStabilizable_iff_rank (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsSchurStabilizable A B ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ →
        (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  simpa only [isSchurStabilizable_iff, isSchurStable_iff, Set.subset_def, Set.mem_ofPred_eq,
    not_lt, mulVec_surjective_iff_rank_eq_card] using
    exists_spectrum_add_mul_subset_iff A B {μ : ℂ | ‖μ‖ < 1} ⟨0, by simp⟩

variable {p : Type*} [Fintype p]

/-- A real pair `(A, C)` is Schur detectable if `(Aᵀ, Cᵀ)` is Schur stabilizable.
Equivalently, some output injection `L` makes `A + L * C` Schur stable. -/
def IsSchurDetectable (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  IsSchurStabilizable Aᵀ Cᵀ

/-- Schur detectability in terms of feedback on the transposed pair. -/
theorem isSchurDetectable_iff (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsSchurDetectable A C ↔ IsSchurStabilizable Aᵀ Cᵀ :=
  Iff.rfl

/-- Every observable real pair is Schur detectable. -/
theorem IsObservable.isSchurDetectable {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (h : IsObservable A C) : IsSchurDetectable A C :=
  (isSchurDetectable_iff A C).mpr
    ((isObservable_iff_isControllable_transpose A C).mp h).isSchurStabilizable

/-- A Schur stable system needs no output injection, regardless of its output matrix. -/
theorem IsSchurStable.isSchurDetectable {A : Matrix n n ℝ} (h : A.IsSchurStable)
    (C : Matrix p n ℝ) : IsSchurDetectable A C :=
  (isSchurDetectable_iff A C).mpr ((isSchurStable_transpose.mpr h).isSchurStabilizable Cᵀ)

/-- With zero output matrix, Schur detectability reduces to Schur stability. -/
@[simp] theorem isSchurDetectable_zero (A : Matrix n n ℝ) :
    IsSchurDetectable A (0 : Matrix p n ℝ) ↔ A.IsSchurStable := by
  simp [isSchurDetectable_iff]

/-- The transposed pair is Schur detectable exactly when the original pair is Schur
stabilizable. -/
@[simp] theorem isSchurDetectable_transpose (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsSchurDetectable Aᵀ Bᵀ ↔ IsSchurStabilizable A B := by
  simp [isSchurDetectable_iff]

/-- Schur detectability is equivalent to the existence of a stabilizing output injection. -/
theorem isSchurDetectable_iff_exists_isSchurStable_add_mul (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsSchurDetectable A C ↔ ∃ L : Matrix n p ℝ, IsSchurStable (A + L * C) := by
  rw [isSchurDetectable_iff, isSchurStabilizable_iff]
  refine (transposeAddEquiv p n ℝ).exists_congr fun F ↦ ?_
  rw [← isSchurStable_transpose]
  simp

/-- **Discrete-time Hautus test for detectability.** A real pair is Schur detectable exactly
when stacking `C` below `μI − A` gives full column rank for every complex `μ` on or outside
the unit circle. -/
theorem isSchurDetectable_iff_rank (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsSchurDetectable A C ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ →
        (fromRows (μ • 1 - A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  rw [isSchurDetectable_iff, isSchurStabilizable_iff_rank]
  simp only [rank_fromRows_smul_one_sub_eq_rank_fromCols_transpose, transpose_map]

end Matrix
