/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Algebra.Order.BigOperators.Sum.UnitWeights
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The spectral projection of a real symmetric matrix above a threshold

Let `S` be a real symmetric matrix, with eigenvalues `λᵢ` and Mathlib's orthonormal eigenvector
basis `vᵢ`. For a threshold `c`, the principal projection
`hS.principalProjection c = ∑_{c ≤ λᵢ} vᵢ vᵢᵀ` is the orthogonal projection onto the sum of the
eigenspaces of `S` for the eigenvalues at least `c`. It fixes every eigenvector of `S` whose
eigenvalue is at least `c` and annihilates every eigenvector whose eigenvalue is below `c`, so it
does not depend on the choice of eigenbasis.

For positive semidefinite `S`, Ky Fan's trace inequality compares it with every star projection
`Q` of rank at most the number of eigenvalues at least `c`: `tr (Q S) ≤ tr (P S)` for
`P = hS.principalProjection c`, and equality puts the range of `Q` inside that of `P`, `Q P = Q`.
Ky Fan's maximum principle for orthonormal families is
`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`; the projection form here comes
with its equality case. In the eigenvector coordinates `Q` becomes a star projection `W` whose
diagonal entries `wᵢ ∈ [0, 1]` sum to `rank Q`, and `tr (Q S) = ∑ wᵢ λᵢ`, so the inequality
reduces to `Finset.sum_mul_add_sum_compl_le`. Equality forces `wᵢ = 0` whenever `λᵢ < c`, and a
star projection with a zero diagonal entry has a zero column there.

## Main definitions

* `Matrix.IsHermitian.principalProjection hS c`: the orthogonal projection onto the sum of the
  eigenspaces of `S` for the eigenvalues at least `c`.

## Main statements

* `Matrix.IsHermitian.principalProjection_eq_conjStarAlgAut`: the principal projection is the
  diagonal `0`/`1` matrix of the eigenvalues at least `c`, conjugated by the eigenvector unitary.
* `Matrix.IsHermitian.principalProjection_mulVec_of_mulVec_eq_smul`: it fixes the eigenvectors of
  `S` with eigenvalue at least `c` and annihilates the others.
* `Matrix.IsHermitian.isStarProjection_principalProjection`,
  `Matrix.IsHermitian.principalProjection_mul_comm`,
  `Matrix.IsHermitian.rank_principalProjection`,
  `Matrix.IsHermitian.trace_principalProjection_mul`: it is an orthogonal projection commuting
  with `S`, its rank is the number of eigenvalues at least `c`, and `tr (P S)` is their sum.
* `IsStarProjection.trace_mul_le_trace_principalProjection_mul`,
  `IsStarProjection.mul_principalProjection_eq_of_trace_mul_le`: Ky Fan's inequality
  `tr (Q S) ≤ tr (P S)` for positive semidefinite `S` and star projections `Q` of rank at most the
  number of eigenvalues at least `c`, and its equality case `Q P = Q`.
-/

public section

open Finset Unitary

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ}

namespace IsHermitian

/-- The **principal projection** of a real symmetric matrix `S` at the threshold `c`: the sum of
`v vᵀ` over the vectors `v` of Mathlib's orthonormal eigenvector basis of `S` with eigenvalue at
least `c`. It is the orthogonal projection onto the sum of the eigenspaces of `S` for the
eigenvalues at least `c`. -/
noncomputable def principalProjection (hS : S.IsHermitian) (c : ℝ) : Matrix κ κ ℝ :=
  ∑ i with c ≤ hS.eigenvalues i, vecMulVec ⇑(hS.eigenvectorBasis i) ⇑(hS.eigenvectorBasis i)

/-- Unfolds `principalProjection` to its sum over the eigenvector basis. -/
theorem principalProjection_def (hS : S.IsHermitian) (c : ℝ) :
    hS.principalProjection c =
      ∑ i with c ≤ hS.eigenvalues i,
        vecMulVec ⇑(hS.eigenvectorBasis i) ⇑(hS.eigenvectorBasis i) := (rfl)

/-- The principal projection is the diagonal matrix with entry `1` at the eigenvalues at least
`c` and `0` elsewhere, conjugated by the unitary matrix of eigenvectors. -/
theorem principalProjection_eq_conjStarAlgAut (hS : S.IsHermitian) (c : ℝ) :
    hS.principalProjection c =
      conjStarAlgAut ℝ _ hS.eigenvectorUnitary
        (diagonal fun i ↦ if c ≤ hS.eigenvalues i then 1 else 0) := by
  ext a b
  rw [principalProjection_def, conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_filter]
  simp only [mul_diagonal, vecMulVec_apply, star_apply, IsHermitian.eigenvectorUnitary_apply,
    star_trivial, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]

/-- The principal projection is an orthogonal projection. -/
theorem isStarProjection_principalProjection (hS : S.IsHermitian) (c : ℝ) :
    IsStarProjection (hS.principalProjection c) := by
  have h : (fun i ↦ if c ≤ hS.eigenvalues i then (1 : ℝ) else 0) =
      ({i | c ≤ hS.eigenvalues i} : Set κ).indicator 1 := by
    ext i
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [principalProjection_eq_conjStarAlgAut, h]
  exact (isStarProjection_diagonal_indicator_one _).map _

/-- The principal projection is symmetric. Over `ℝ` this is its self-adjointness, in the
simp-normal form `ᵀ` of the conjugate transpose. -/
@[simp]
theorem transpose_principalProjection (hS : S.IsHermitian) (c : ℝ) :
    (hS.principalProjection c)ᵀ = hS.principalProjection c := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (hS.isStarProjection_principalProjection c).isSelfAdjoint

/-- The principal projection is idempotent. -/
@[simp]
theorem principalProjection_mul_self (hS : S.IsHermitian) (c : ℝ) :
    hS.principalProjection c * hS.principalProjection c = hS.principalProjection c :=
  (hS.isStarProjection_principalProjection c).isIdempotentElem.eq

/-- The principal projection commutes with `S`. -/
theorem principalProjection_mul_comm (hS : S.IsHermitian) (c : ℝ) :
    hS.principalProjection c * S = S * hS.principalProjection c := by
  have hX := hS.spectral_theorem
  rw [principalProjection_eq_conjStarAlgAut]
  conv_lhs => arg 2; rw [hX]
  conv_rhs => arg 1; rw [hX]
  rw [← map_mul, ← map_mul, (commute_diagonal _ _).eq]

/-- The principal projection at the threshold `c` fixes every eigenvector of `S` with eigenvalue
at least `c` and annihilates every eigenvector with eigenvalue below `c`. -/
theorem principalProjection_mulVec_of_mulVec_eq_smul (hS : S.IsHermitian) (c : ℝ) {μ : ℝ}
    {v : κ → ℝ} (hv : S *ᵥ v = μ • v) :
    hS.principalProjection c *ᵥ v = if c ≤ μ then v else 0 := by
  have hX := hS.spectral_theorem
  have hUU : star (hS.eigenvectorUnitary : Matrix κ κ ℝ) * hS.eigenvectorUnitary = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.property
  -- In the eigenvector coordinates `w = Uᴴ v`, every nonzero coordinate sits at eigenvalue `μ`.
  have hw (i : κ) : hS.eigenvalues i * (star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ v) i =
      μ * (star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ v) i := by
    have h := congrArg (star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ ·) hv
    conv_lhs at h => arg 2; arg 1; rw [hX]
    simp only [conjStarAlgAut_apply, mulVec_mulVec, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      mulVec_smul] at h
    rw [← mulVec_mulVec] at h
    simpa only [mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      Pi.smul_apply, smul_eq_mul] using congrFun h i
  have hD : diagonal (fun i ↦ if c ≤ hS.eigenvalues i then (1 : ℝ) else 0) *ᵥ
      (star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ v) =
      if c ≤ μ then star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ v else 0 := by
    ext i
    rw [mulVec_diagonal]
    by_cases hi : (star (hS.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ v) i = 0
    · split_ifs <;> simp [hi]
    · rw [mul_left_injective₀ hi (hw i)]
      split_ifs <;> simp
  rw [principalProjection_eq_conjStarAlgAut, conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, hD]
  split_ifs
  · rw [mulVec_mulVec, Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.property, one_mulVec]
  · exact mulVec_zero _

/-- The trace of `P S`, for the principal projection `P` at the threshold `c`, is the sum of the
eigenvalues of `S` that are at least `c`, counted with multiplicity. -/
theorem trace_principalProjection_mul (hS : S.IsHermitian) (c : ℝ) :
    (hS.principalProjection c * S).trace = ∑ i with c ≤ hS.eigenvalues i, hS.eigenvalues i := by
  have hX := hS.spectral_theorem
  rw [principalProjection_eq_conjStarAlgAut]
  conv_lhs => arg 1; arg 2; rw [hX]
  rw [← map_mul, trace_map', diagonal_mul_diagonal, trace_diagonal, Finset.sum_filter]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, ite_mul, one_mul, zero_mul]

/-- The rank of the principal projection at the threshold `c` is the number of eigenvalues of `S`
that are at least `c`, counted with multiplicity. -/
theorem rank_principalProjection (hS : S.IsHermitian) (c : ℝ) :
    (hS.principalProjection c).rank = #{i | c ≤ hS.eigenvalues i} := by
  have h := Matrix.IsIdempotentElem.trace_eq_rank
    (hS.isStarProjection_principalProjection c).isIdempotentElem
  rw [principalProjection_eq_conjStarAlgAut, trace_map', trace_diagonal, Finset.sum_boole,
    ← principalProjection_eq_conjStarAlgAut] at h
  exact_mod_cast h.symm

end IsHermitian

/-- Ky Fan's inequality for the principal projection, with the room to spare: in the eigenvector
coordinates `W` of a star projection `Q` of rank at most the number of eigenvalues at least `c`,
`tr (Q S) + ∑_{λᵢ < c} (c' - λᵢ) Wᵢᵢ ≤ tr (P S)` with `c' = max c 0`. -/
private theorem PosSemidef.exists_trace_mul_add_le (hS : S.PosSemidef) (c : ℝ)
    {Q : Matrix κ κ ℝ} (hQ : IsStarProjection Q)
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i}) :
    ∃ W : Matrix κ κ ℝ, IsStarProjection W ∧
      Q = conjStarAlgAut ℝ _ hS.isHermitian.eigenvectorUnitary W ∧
      (Q * S).trace + ∑ i with ¬c ≤ hS.isHermitian.eigenvalues i,
        (max c 0 - hS.isHermitian.eigenvalues i) * W i i ≤
        (hS.isHermitian.principalProjection c * S).trace := by
  set hS' := hS.isHermitian
  have hX := hS'.spectral_theorem
  obtain ⟨W, rfl⟩ : ∃ W, Q = conjStarAlgAut ℝ _ hS'.eigenvectorUnitary W :=
    ⟨_, ((conjStarAlgAut ℝ _ hS'.eigenvectorUnitary).apply_symm_apply Q).symm⟩
  have hW : IsStarProjection W := by
    simpa only [StarAlgEquiv.symm_apply_apply] using
      hQ.map (conjStarAlgAut ℝ _ hS'.eigenvectorUnitary).symm
  refine ⟨W, hW, rfl, ?_⟩
  have htr : (conjStarAlgAut ℝ _ hS'.eigenvectorUnitary W * S).trace =
      ∑ i, W i i * hS'.eigenvalues i := by
    conv_lhs => arg 1; arg 2; rw [hX]
    rw [← map_mul, trace_map', trace_mul_diagonal]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hsum : ∑ i, W i i ≤ #{i | c ≤ hS'.eigenvalues i} := by
    have h := Matrix.IsIdempotentElem.trace_eq_rank hQ.isIdempotentElem
    rw [trace_map'] at h
    simp only [Matrix.trace, Matrix.diag_apply] at h
    rw [h]
    exact_mod_cast hrank
  rw [htr, hS'.trace_principalProjection_mul, ← Finset.compl_filter]
  refine Finset.sum_mul_add_sum_compl_le (le_max_right c 0)
    (fun i hi ↦ max_le (Finset.mem_filter.1 hi).2 (hS.eigenvalues_nonneg i))
    (fun i ↦ ?_) hsum
  have h := hW.one_sub.diag_nonneg i
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

/-- **Ky Fan's inequality** for the principal projection `P` of a positive semidefinite `S` at the
threshold `c`: a star projection `Q` of rank at most the number of eigenvalues of `S` that are at
least `c` has `tr (Q S) ≤ tr (P S)`. -/
theorem _root_.IsStarProjection.trace_mul_le_trace_principalProjection_mul {Q : Matrix κ κ ℝ}
    (hQ : IsStarProjection Q) (hS : S.PosSemidef) {c : ℝ}
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i}) :
    (Q * S).trace ≤ (hS.isHermitian.principalProjection c * S).trace := by
  obtain ⟨W, hW, -, h⟩ := hS.exists_trace_mul_add_le c hQ hrank
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)) h
  have hi := Finset.mem_filter.1 hi
  exact mul_nonneg (sub_nonneg.2 ((not_le.1 hi.2).le.trans (le_max_left c 0))) (hW.diag_nonneg i)

/-- **The equality case of Ky Fan's inequality** for the principal projection `P` of a positive
semidefinite `S` at the threshold `c`: a star projection `Q` of rank at most the number of
eigenvalues of `S` that are at least `c`, with `tr (P S) ≤ tr (Q S)`, has its range inside that
of `P`: `Q P = Q`. -/
theorem _root_.IsStarProjection.mul_principalProjection_eq_of_trace_mul_le {Q : Matrix κ κ ℝ}
    (hQ : IsStarProjection Q) (hS : S.PosSemidef) {c : ℝ}
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i})
    (htr : (hS.isHermitian.principalProjection c * S).trace ≤ (Q * S).trace) :
    Q * hS.isHermitian.principalProjection c = Q := by
  set hS' := hS.isHermitian
  obtain ⟨W, hW, hQW, h⟩ := hS.exists_trace_mul_add_le c hQ hrank
  subst hQW
  have hterm (i : κ) (hi : i ∈ ({i | ¬c ≤ hS'.eigenvalues i} : Finset κ)) :
      0 ≤ (max c 0 - hS'.eigenvalues i) * W i i :=
    mul_nonneg (sub_nonneg.2 ((not_le.1 (Finset.mem_filter.1 hi).2).le.trans (le_max_left c 0)))
      (hW.diag_nonneg i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hterm))
  -- A star projection is positive semidefinite, so a zero diagonal entry has a zero column.
  have hWpsd : W.PosSemidef := by
    have hWW : Wᴴ * W = W := isStarProjection_iff_star_mul_self_eq_self.1 hW
    simpa only [hWW] using posSemidef_conjTranspose_mul_self W
  have hcol (i j : κ) (hi : ¬c ≤ hS'.eigenvalues i) : W j i = 0 := by
    refine hWpsd.eq_zero_of_apply_self_eq_zero_right ?_
    rcases mul_eq_zero.1 (hzero i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) with h | h
    · linarith [not_le.1 hi, le_max_left c 0]
    · exact h
  have hWD : W * diagonal (fun i ↦ if c ≤ hS'.eigenvalues i then 1 else 0) = W := by
    ext j i
    rw [mul_diagonal]
    split_ifs with hi
    · exact mul_one _
    · rw [hcol i j hi, zero_mul]
  rw [hS'.principalProjection_eq_conjStarAlgAut, ← map_mul, hWD]

end Matrix
