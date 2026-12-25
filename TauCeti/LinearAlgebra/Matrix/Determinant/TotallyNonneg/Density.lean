/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Order.Field
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Vandermonde

/-!
# Totally positive matrices are dense in the totally nonnegative ones

Whitney's theorem: every totally nonnegative square matrix over a linearly ordered field is a limit
of totally positive matrices. As total nonnegativity is a closed condition, the totally
nonnegative matrices are exactly the closure of the totally positive ones. Statements about
totally nonnegative matrices that are stable under limits can therefore be proved for totally
positive matrices, whose minors do not vanish.

## Main results

* `Matrix.isClosed_setOfPred_isTotallyNonneg`: the totally nonnegative matrices form a closed set.
* `Matrix.IsTotallyNonneg.mem_closure_isTotallyPos`: **Whitney's theorem**, every totally
  nonnegative matrix is a limit of totally positive matrices.
* `Matrix.closure_setOfPred_isTotallyPos`: the closure of the set of totally positive matrices is
  the set of totally nonnegative matrices.

## Implementation notes

Let `G q = (q ^ (i - j)²)`, a totally positive matrix for `0 < q < 1` that tends to the identity as
`q` tends to `0`. If `A` is totally nonnegative and its minors of order at most `r` are positive,
then adding `q > 0` to the last diagonal entry of `A` gives a totally nonnegative matrix `B` with a
positive minor of each order at most `r + 1`: the minor on the last `k + 1` rows and columns grows
by `q` times a minor of order `k` of `A`. By Cauchy–Binet all minors of `G q * B * G q` of order at
most `r + 1` are positive, and this matrix tends to `A`. Induction on `r` finishes the proof.

## References

* A. M. Whitney, *A reduction theorem for totally positive matrices*, J. Analyse Math. **2**
  (1952), 88–92.
* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33, Theorem 11.
* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. **54**
  (2022), Theorem 5.4.
-/

public section

open Filter Set Topology

namespace Matrix

/-- The totally nonnegative matrices form a closed set. -/
theorem isClosed_setOfPred_isTotallyNonneg {ι R : Type*} [PartialOrder ι] [CommRing R]
    [PartialOrder R] [TopologicalSpace R] [IsTopologicalRing R] [ClosedIciTopology R] :
    IsClosed {A : Matrix ι ι R | A.IsTotallyNonneg} := by
  simp only [IsTotallyNonneg, ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (continuous_id.matrix_submatrix _ _).matrix_det

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n r : ℕ}

/-- `A` is totally nonnegative and its minors of order at most `r` are positive. For `r = 0` this
is total nonnegativity, and for `r = n` it is total positivity. -/
private def MinorsPosUpTo (r : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.IsTotallyNonneg ∧ ∀ k ≤ r, ∀ ⦃rows cols : Fin k → Fin n⦄, StrictMono rows → StrictMono cols →
    0 < (A.submatrix rows cols).det

/-- If the minors of order at most `r` of a totally nonnegative matrix are positive, then
increasing its last diagonal entry makes some minor of each order at most `r + 1` positive. -/
private theorem MinorsPosUpTo.exists_det_submatrix_add_single_top_pos
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hA : MinorsPosUpTo r A) {c : K} (hc : 0 < c)
    {k : ℕ} (hkr : k ≤ r + 1) (hkn : k ≤ n + 1) :
    ∃ f : Fin k → Fin (n + 1), StrictMono f ∧
      0 < ((A + single ⊤ ⊤ c).submatrix f f).det := by
  cases k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k =>
    let f : Fin (k + 1) → Fin (n + 1) := fun i ↦ ⟨n - k + i, by omega⟩
    have hf : StrictMono f := fun i j hij ↦ by simpa [f] using hij
    have hlast : f (Fin.last k) = ⊤ := by
      ext
      simp [f, Fin.top_eq_last]
      omega
    refine ⟨f, hf, ?_⟩
    rw [det_submatrix_add_single A c hf.injective hf.injective hlast hlast]
    have hf' := hf.comp Fin.strictMono_castSucc
    exact add_pos_of_nonneg_of_pos (hA.1 hf hf) (mul_pos hc (hA.2 k (by omega) hf' hf'))

/-- If a totally nonnegative matrix `B` has a positive minor of order `k`, then all minors of order
`k` of `G * B * G` are positive for a totally positive `G`. -/
private theorem IsTotallyPos.det_submatrix_mul_mul_pos {G B : Matrix (Fin n) (Fin n) K}
    (hG : G.IsTotallyPos) (hB : B.IsTotallyNonneg) {k : ℕ} {f : Fin k → Fin n}
    (hf : StrictMono f) (hfB : 0 < (B.submatrix f f).det) {rows cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((G * B * G).submatrix rows cols).det := by
  have hGB : 0 < ((G * B).submatrix rows f).det :=
    det_submatrix_mul_pos (fun _ h ↦ (hG.det_submatrix_pos hrows h).le) (fun _ h ↦ hB h hf) hf
      (hG.det_submatrix_pos hrows hf) hfB
  exact det_submatrix_mul_pos (fun _ h ↦ hG.isTotallyNonneg.mul hB hrows h)
    (fun _ h ↦ (hG.det_submatrix_pos h hcols).le) hf hGB (hG.det_submatrix_pos hf hcols)

variable [TopologicalSpace K] [OrderTopology K]

/-- A totally nonnegative matrix whose minors of order at most `r` are positive is a limit of
totally nonnegative matrices whose minors of order at most `r + 1` are positive. -/
private theorem MinorsPosUpTo.mem_closure {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : MinorsPosUpTo r A) :
    A ∈ closure {B : Matrix (Fin (n + 1)) (Fin (n + 1)) K | MinorsPosUpTo (r + 1) B} := by
  let G : K → Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    fun q ↦ of fun i j ↦ q ^ ((i : ℤ) - j).natAbs ^ 2
  have hG0 : G 0 = 1 := by
    ext i j
    simp [G, Matrix.one_apply, zero_pow_eq, sub_eq_zero, Fin.ext_iff]
  have hcont : Continuous fun q ↦ G q * (A + single ⊤ ⊤ q) * G q := by
    have hG : Continuous G := continuous_matrix fun i j ↦ continuous_pow _
    fun_prop
  have hlim : Tendsto (fun q ↦ G q * (A + single ⊤ ⊤ q) * G q) (𝓝[>] 0) (𝓝 A) := by
    simpa [hG0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  have hG : (G q).IsTotallyPos := isTotallyPos_pow_natAbs_sub_sq _ hq.1 hq.2
  have hB := hA.1.add_single_top hq.1.le
  refine ⟨(hG.isTotallyNonneg.mul hB).mul hG.isTotallyNonneg, fun k hk rows cols hrows hcols ↦ ?_⟩
  have hkn : k ≤ n + 1 := by simpa using Fintype.card_le_of_injective rows hrows.injective
  obtain ⟨f, hf, hfB⟩ := hA.exists_det_submatrix_add_single_top_pos hq.1 hk hkn
  exact hG.det_submatrix_mul_mul_pos hB hf hfB hrows hcols

/-- **Whitney's theorem**: every totally nonnegative matrix is a limit of totally positive
matrices. -/
theorem IsTotallyNonneg.mem_closure_isTotallyPos {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) : A ∈ closure {B : Matrix (Fin n) (Fin n) K | B.IsTotallyPos} := by
  -- Approximate by matrices with positive minors of order at most `r`, by induction on `r`.
  have key (r : ℕ) (hr : r ≤ n) :
      A ∈ closure {B : Matrix (Fin n) (Fin n) K | MinorsPosUpTo r B} := by
    induction r with
    | zero =>
      refine subset_closure ⟨hA, fun k hk rows cols _ _ ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp
    | succ r ih =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine closure_minimal ?_ isClosed_closure (ih (by omega))
      exact fun B hB ↦ MinorsPosUpTo.mem_closure hB
  refine closure_mono ?_ (key n le_rfl)
  exact fun B hB ↦ isTotallyPos_iff.2 fun k rows cols hrows hcols ↦
    hB.2 k (by simpa using Fintype.card_le_of_injective rows hrows.injective) hrows hcols

/-- The totally nonnegative matrices are the closure of the totally positive ones. -/
theorem closure_setOfPred_isTotallyPos :
    closure {A : Matrix (Fin n) (Fin n) K | A.IsTotallyPos} =
      {A : Matrix (Fin n) (Fin n) K | A.IsTotallyNonneg} := by
  refine (closure_minimal ?_ isClosed_setOfPred_isTotallyNonneg).antisymm ?_
  · exact fun A hA ↦ IsTotallyPos.isTotallyNonneg hA
  · exact fun A hA ↦ IsTotallyNonneg.mem_closure_isTotallyPos hA

end Matrix
