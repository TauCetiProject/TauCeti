/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import TauCeti.Analysis.Matrix.DesignCol

/-!
# Orthogonal matching pursuit

Orthogonal matching pursuit (OMP) is a greedy method for recovering a sparse vector `x` from the
measurements `y = A x`. It starts from the empty support `S⁰ = ∅` and from `x⁰ = 0`; step `k + 1`
adds to the support an index `j` for which the column `a_j` of `A` is most correlated with the
residual, `|⟪a_j, y - A xᵏ⟫|` maximal, and takes for `xᵏ⁺¹` a least-squares solution of
`A z = y` among the vectors `z` supported on `Sᵏ⁺¹`.

`Matrix.IsOMPRun A y n S x` records that the supports `S k` and iterates `x k` for `k ≤ n` are a
run of `n` steps of this method, for every choice among maximizing indices and among least-squares
solutions.

By the first-order condition of least squares, the residual `y - A xᵏ⁺¹` is orthogonal to the
columns `a_j` with `j ∈ Sᵏ⁺¹`. Hence the next selected column is a new one unless the residual
is orthogonal to every column (for `y = A x`, unless it vanishes). If `x` is supported on a set
`S` such that `A` is injective on vectors supported on `S`
and every nonzero vector `r` in the span of the columns of `S` is more correlated with some column
of `S` than with each column outside `S`, then each step before recovery adds a new index of `S`,
and the run from `y = A x` reaches `x` after at most `|S|` steps.

## Main definitions

* `Matrix.IsOMPRun A y n S x`: `(S, x)` is a run of `n` steps of orthogonal matching pursuit for
  the measurements `y`.

## Main results

* `Matrix.IsOMPRun.inner_designCol_sub_eq_zero`: after each step, the residual is orthogonal to
  the selected columns.
* `Matrix.exists_le_eq_of_isOMPRun`: under the injectivity and correlation conditions on a set
  `S` supporting `x`, every run of `|S|` steps from `y = A x` passes through `x`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, (OMP₁) and (OMP₂), p. 65, Lemma 3.4 and
  Proposition 3.5, p. 67.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- `(S, x)` is a run of `n` steps of orthogonal matching pursuit for the measurements `y`:
`S 0 = ∅`, `x 0 = 0`, and step `k + 1` adds an index `j` maximizing `|⟪a_j, y - A x_k⟫|` (any
maximizer) and takes for `x (k + 1)` any least-squares solution supported on `S (k + 1)`. -/
def IsOMPRun (A : Matrix m ι ℝ) (y : EuclideanSpace ℝ m) (n : ℕ) (S : ℕ → Finset ι)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  S 0 = ∅ ∧ x 0 = 0 ∧ ∀ k < n, ∃ j,
    (∀ l, |⟪A.designCol l, y - toEuclideanLin A (x k)⟫| ≤
      |⟪A.designCol j, y - toEuclideanLin A (x k)⟫|) ∧
    S (k + 1) = insert j (S k) ∧ (∀ l ∉ S (k + 1), x (k + 1) l = 0) ∧
    ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S (k + 1), z l = 0) →
      ‖y - toEuclideanLin A (x (k + 1))‖ ≤ ‖y - toEuclideanLin A z‖

/-- A run of zero steps is characterized by its initial support and iterate. -/
@[simp]
theorem isOMPRun_zero_iff {A : Matrix m ι ℝ} {y : EuclideanSpace ℝ m}
    {S : ℕ → Finset ι} {x : ℕ → EuclideanSpace ℝ ι} :
    IsOMPRun A y 0 S x ↔ S 0 = ∅ ∧ x 0 = 0 := by
  simp [IsOMPRun]

namespace IsOMPRun

variable {A : Matrix m ι ℝ} {y : EuclideanSpace ℝ m} {n : ℕ} {S : ℕ → Finset ι}
  {x : ℕ → EuclideanSpace ℝ ι}

/-- A run starts with empty support. -/
theorem support_zero (hrun : IsOMPRun A y n S x) : S 0 = ∅ :=
  hrun.1

/-- A run starts with the zero iterate. -/
theorem iterate_zero (hrun : IsOMPRun A y n S x) : x 0 = 0 :=
  hrun.2.1

/-- Each step chooses a maximally correlated column and a supported least-squares solution. -/
theorem exists_step (hrun : IsOMPRun A y n S x) {k : ℕ} (hk : k < n) :
    ∃ j, (∀ l, |⟪A.designCol l, y - toEuclideanLin A (x k)⟫| ≤
      |⟪A.designCol j, y - toEuclideanLin A (x k)⟫|) ∧
      S (k + 1) = insert j (S k) ∧ (∀ l ∉ S (k + 1), x (k + 1) l = 0) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S (k + 1), z l = 0) →
        ‖y - toEuclideanLin A (x (k + 1))‖ ≤ ‖y - toEuclideanLin A z‖ :=
  hrun.2.2 k hk

/-- Restrict a run to an initial segment of its steps. -/
theorem mono (hrun : IsOMPRun A y n S x) {n' : ℕ} (h : n' ≤ n) : IsOMPRun A y n' S x :=
  ⟨hrun.support_zero, hrun.iterate_zero, fun _ hk ↦ hrun.exists_step (hk.trans_le h)⟩

/-- Extend a run by a maximally correlated column and a supported least-squares solution. -/
theorem succ (hrun : IsOMPRun A y n S x) (j : ι)
    (hmax : ∀ l, |⟪A.designCol l, y - toEuclideanLin A (x n)⟫| ≤
      |⟪A.designCol j, y - toEuclideanLin A (x n)⟫|)
    (hS : S (n + 1) = insert j (S n)) (hx : ∀ l ∉ S (n + 1), x (n + 1) l = 0)
    (hmin : ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S (n + 1), z l = 0) →
      ‖y - toEuclideanLin A (x (n + 1))‖ ≤ ‖y - toEuclideanLin A z‖) :
    IsOMPRun A y (n + 1) S x := by
  refine ⟨hrun.support_zero, hrun.iterate_zero, fun k hk ↦ ?_⟩
  obtain hk | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
  · exact hrun.exists_step hk
  · exact ⟨j, hmax, hS, hx, hmin⟩

/-- The iterates of a run are supported on the current support. -/
theorem apply_eq_zero (hrun : IsOMPRun A y n S x) {k : ℕ} (hk : k ≤ n) {l : ι}
    (hl : l ∉ S k) : x k l = 0 := by
  cases k with
  | zero => simp [hrun.iterate_zero]
  | succ k =>
    obtain ⟨_, -, -, hsupp, -⟩ := hrun.exists_step hk
    exact hsupp l hl

/-- **The residual is orthogonal to the selected columns** (Foucart–Rauhut, Lemma 3.4): after
`k ≤ n` steps, `⟪a_j, y - A x_k⟫ = 0` for every `j ∈ S k`, by the first-order condition of the
least-squares step. -/
theorem inner_designCol_sub_eq_zero (hrun : IsOMPRun A y n S x) {k : ℕ} (hk : k ≤ n) {j : ι}
    (hj : j ∈ S k) : ⟪A.designCol j, y - toEuclideanLin A (x k)⟫ = 0 := by
  cases k with
  | zero => simp [hrun.support_zero] at hj
  | succ k =>
    obtain ⟨_, -, -, hsupp, hmin⟩ := hrun.exists_step hk
    let K : Submodule ℝ (EuclideanSpace ℝ m) := ℝ ∙ A.designCol j
    let r := y - toEuclideanLin A (x (k + 1))
    have hbd : BddBelow (Set.range fun w : K ↦ ‖r - w‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have hmin' : ‖r - 0‖ = ⨅ w : K, ‖r - w‖ := by
      refine le_antisymm (le_ciInf fun ⟨w, hw⟩ ↦ ?_) ?_
      · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
        -- Compare with the supported competitor `x (k + 1) + t eⱼ`.
        set z : EuclideanSpace ℝ ι := x (k + 1) + t • EuclideanSpace.single j 1 with hz_def
        have hz : ∀ l ∉ S (k + 1), z l = 0 := by
          intro l hl
          have hlj : l ≠ j := fun h ↦ hl (h ▸ hj)
          simp [hz_def, hsupp l hl, hlj]
        have hAz : y - toEuclideanLin A z = r - t • A.designCol j := by
          rw [hz_def, map_add, map_smul, toEuclideanLin_single_one, sub_add_eq_sub_sub]
        simpa only [sub_zero] using hAz ▸ hmin z hz
      · exact ciInf_le hbd (⟨0, K.zero_mem⟩ : K)
    have horth := (K.norm_eq_iInf_iff_real_inner_eq_zero K.zero_mem).1 hmin'
    simpa [real_inner_comm] using horth (A.designCol j) (Submodule.mem_span_singleton_self _)

end IsOMPRun

/-- The inductive step of `Matrix.exists_le_eq_of_isOMPRun`: after `k ≤ |S|` steps, either the
run has already passed through `x`, or its support is a `k`-element subset of `S`. -/
private theorem exists_le_eq_or_of_isOMPRun {A : Matrix m ι ℝ} (S : Finset ι)
    (hinj : ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S, z l = 0) → toEuclideanLin A z = 0 → z = 0)
    (hsep : ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S, z l = 0) → toEuclideanLin A z ≠ 0 →
      ∀ l ∉ S, ∃ j ∈ S,
        |⟪A.designCol l, toEuclideanLin A z⟫| < |⟪A.designCol j, toEuclideanLin A z⟫|)
    (x : EuclideanSpace ℝ ι) (hx : ∀ l ∉ S, x l = 0) {T : ℕ → Finset ι}
    {xs : ℕ → EuclideanSpace ℝ ι} (hrun : IsOMPRun A (toEuclideanLin A x) S.card T xs) :
    ∀ k ≤ S.card, (∃ i ≤ k, xs i = x) ∨ (T k ⊆ S ∧ (T k).card = k) := by
  intro k
  induction k with
  | zero => exact fun _ ↦ .inr (by simp [hrun.support_zero])
  | succ k ih =>
    intro hk
    obtain ⟨i, hik, hi⟩ | ⟨hTS, hTk⟩ := ih (by omega)
    · exact .inl ⟨i, by omega, hi⟩
    -- The residual after `k` steps is `A w` with `w = x - x_k` supported on `S`.
    set w := x - xs k with hw_def
    have hw : ∀ l ∉ S, w l = 0 := fun l hl ↦ by
      simp [hw_def, hx l hl, hrun.apply_eq_zero (by omega) fun h ↦ hl (hTS h)]
    have hres : toEuclideanLin A x - toEuclideanLin A (xs k) = toEuclideanLin A w :=
      (map_sub _ _ _).symm
    by_cases hr : toEuclideanLin A w = 0
    · exact .inl ⟨k, by omega, (sub_eq_zero.1 (hinj w hw hr)).symm⟩
    obtain ⟨j, hjmax, hTj, -, -⟩ := hrun.exists_step (k := k) (by omega)
    rw [hres] at hjmax
    have hjS : j ∈ S := by
      by_contra hj
      obtain ⟨l, -, hlt⟩ := hsep w hw hr j hj
      exact (hjmax l).not_gt hlt
    have hjT : j ∉ T k := fun hj ↦ by
      have h0 := hrun.inner_designCol_sub_eq_zero (by omega) hj
      rw [hres] at h0
      refine hr (toEuclideanLin_eq_zero_of_inner_designCol (S := univ) (by simp) fun l _ ↦ ?_)
      simpa [h0] using hjmax l
    refine .inr ⟨hTj ▸ insert_subset hjS hTS, ?_⟩
    rw [hTj, card_insert_of_notMem hjT, hTk]

/-- **Recovery by orthogonal matching pursuit** (Foucart–Rauhut, Proposition 3.5, the
sufficiency): if `A` is injective on the vectors supported on `S`, and every nonzero `r` in the
span of the columns `a_j`, `j ∈ S`, satisfies `max_{j ∈ S} |⟪a_j, r⟫| > max_{l ∉ S} |⟪a_l, r⟫|`,
then every run of `|S|` steps of orthogonal matching pursuit from `y = A x`, with `x` supported on
`S`, passes through `x`. -/
theorem exists_le_eq_of_isOMPRun {A : Matrix m ι ℝ} (S : Finset ι)
    (hinj : ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S, z l = 0) → toEuclideanLin A z = 0 → z = 0)
    (hsep : ∀ z : EuclideanSpace ℝ ι, (∀ l ∉ S, z l = 0) → toEuclideanLin A z ≠ 0 →
      ∀ l ∉ S, ∃ j ∈ S,
        |⟪A.designCol l, toEuclideanLin A z⟫| < |⟪A.designCol j, toEuclideanLin A z⟫|)
    (x : EuclideanSpace ℝ ι) (hx : ∀ l ∉ S, x l = 0) {T : ℕ → Finset ι}
    {xs : ℕ → EuclideanSpace ℝ ι} (hrun : IsOMPRun A (toEuclideanLin A x) S.card T xs) :
    ∃ k ≤ S.card, xs k = x := by
  obtain h | ⟨hTS, hTk⟩ := exists_le_eq_or_of_isOMPRun S hinj hsep x hx hrun S.card le_rfl
  · exact h
  -- After `|S|` steps the support is `S`, and the residual is orthogonal to its columns.
  have hT : T S.card = S := eq_of_subset_of_card_le hTS hTk.ge
  have hw : ∀ l ∉ S, (x - xs S.card) l = 0 := fun l hl ↦ by
    simp [hx l hl, hrun.apply_eq_zero le_rfl (by rwa [hT])]
  refine ⟨S.card, le_rfl, (sub_eq_zero.1 (hinj _ hw ?_)).symm⟩
  refine toEuclideanLin_eq_zero_of_inner_designCol hw fun j hj ↦ ?_
  rw [map_sub]
  exact hrun.inner_designCol_sub_eq_zero le_rfl (by rwa [hT])

end Matrix
