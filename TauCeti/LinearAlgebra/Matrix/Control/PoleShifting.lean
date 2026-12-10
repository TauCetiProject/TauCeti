/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.KalmanDecomposition
public import TauCeti.LinearAlgebra.Matrix.Control.PolePlacement
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The pole-shifting theorem

Let `A : Matrix n n K` and `B : Matrix n m K` over a field `K`, and write `N = Fintype.card n`.
The pole-shifting theorem says that the pair `(A, B)` is controllable if and only if every monic
polynomial of degree `N` is the characteristic polynomial of the closed loop `A + B * F` for some
state feedback `F : Matrix m n K`.

If the pair is not controllable, the Kalman decomposition puts every closed loop `A + B * F`, in
one fixed set of coordinates, in block upper triangular form whose lower diagonal block does not
depend on `F`. So the characteristic polynomial of that block, monic of positive degree, divides
every characteristic polynomial `charpoly (A + B * F)`; it cannot divide both `X ^ N` and
`X ^ N + 1`.

If the pair is controllable, Heymann's lemma reduces the problem to one input: for every input
`v` with `B *ᵥ v ≠ 0` there is a feedback `F₁` such that the single-input pair
`(A + B * F₁, B *ᵥ v)` is controllable. Single-input pole placement then gives a row `f` with
`charpoly (A + B * F₁ + vecMulVec (B *ᵥ v) f) = χ`, and `F = F₁ + vecMulVec v f`. Heymann's lemma
is proved by lengthening a linearly independent chain `w, T w, …, T ^ (j - 1) w`, with
`T = A + B * F` and `w = B *ᵥ v`, one vector at a time: when `T ^ j w` lies in the span `W` of
the chain, `W` is `T`-invariant, so by controllability some column `B *ᵥ u` lies outside `W`, and
a rank-one change of `F` that adds `u` to the input at the last vector of the chain extends it.

## Main results

* `Matrix.IsControllable.exists_isControllable_add_mul_replicateCol`: Heymann's lemma.
* `Matrix.exists_monic_dvd_charpoly_add_mul`: a monic polynomial of degree
  `N - finrank K (reachableSubspace A B)`, the characteristic polynomial of the uncontrollable
  part, divides the characteristic polynomial of every closed loop.
* `Matrix.isControllable_iff_forall_exists_charpoly`: the pole-shifting theorem.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Theorem 13 and its proof (pp. 186-187).
* M. Heymann, *Comments on "On pole assignment in multi-input controllable linear systems"*,
  IEEE Trans. Automat. Control **13** (1968), 748–749.
* W. M. Wonham, *On pole assignment in multi-input controllable linear systems*,
  IEEE Trans. Automat. Control **12** (1967), 660–665.
-/

public section

open Polynomial Module

namespace Matrix

variable {K : Type*} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Field K]
  {A : Matrix n n K} {B : Matrix n m K}

/-- If `T ^ j w` lies in the span of `w, T w, …, T ^ (j - 1) w`, then that span is
`T`-invariant. -/
private theorem span_pow_mulVec_le_comap {T : Matrix n n K} {w : n → K} {j : ℕ}
    (h : T ^ j *ᵥ w ∈ Submodule.span K (Set.range fun i : Fin j => T ^ (i : ℕ) *ᵥ w)) :
    Submodule.span K (Set.range fun i : Fin j => T ^ (i : ℕ) *ᵥ w) ≤
      (Submodule.span K (Set.range fun i : Fin j => T ^ (i : ℕ) *ᵥ w)).comap T.mulVecLin := by
  refine Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← pow_succ']
  by_cases hi : (i : ℕ) + 1 < j
  · exact Submodule.subset_span ⟨⟨i + 1, hi⟩, rfl⟩
  · rwa [show (i : ℕ) + 1 = j by omega]

/-- If `(A, B)` is controllable, then a proper subspace invariant under a closed loop
`A + B * F` misses some column of `B`. -/
private theorem IsControllable.exists_mulVec_notMem (hc : IsControllable A B) (F : Matrix m n K)
    {W : Submodule K (n → K)} (hW : W ≠ ⊤) (hFW : ∀ x ∈ W, (A + B * F) *ᵥ x ∈ W) :
    ∃ u, B *ᵥ u ∉ W := by
  by_contra! hBW
  refine hW (eq_top_iff.2 ?_)
  rw [← (isControllable_iff A B).1 hc, ← reachableSubspace_add_mul A B F]
  exact reachableSubspace_le hBW hFW

/-- One step of Heymann's lemma: a feedback for which `w, T w, …, T ^ (j - 1) w` are linearly
independent, with `T = A + B * F`, `w = B *ᵥ v` and `j < N`, can be changed so that the chain
stays linearly independent with one more vector. -/
private theorem IsControllable.exists_linearIndependent_succ (hc : IsControllable A B)
    {v : m → K} (hv : B *ᵥ v ≠ 0) {j : ℕ} (hj : j < Fintype.card n) {F : Matrix m n K}
    (hF : LinearIndependent K fun i : Fin j => (A + B * F) ^ (i : ℕ) *ᵥ (B *ᵥ v)) :
    ∃ F' : Matrix m n K,
      LinearIndependent K fun i : Fin (j + 1) => (A + B * F') ^ (i : ℕ) *ᵥ (B *ᵥ v) := by
  set T := A + B * F with hT
  set w := B *ᵥ v
  set W := Submodule.span K (Set.range fun i : Fin j => T ^ (i : ℕ) *ᵥ w) with hW
  by_cases hTj : T ^ j *ᵥ w ∉ W
  · exact ⟨F, linearIndependent_finSucc'.2 ⟨hF, hTj⟩⟩
  rw [not_not] at hTj
  -- `W` is `T`-invariant and has dimension `j < N`, so it misses a column of `B`.
  obtain ⟨u, hu⟩ := hc.exists_mulVec_notMem F (W := W) (fun htop => by
    have := (Submodule.finrank_mono htop.ge).trans (finrank_range_le_card _)
    rw [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega) fun x hx => span_pow_mulVec_le_comap hTj hx
  -- The chain is nonempty, since `w ≠ 0`.
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hj0 => hv ?_
    subst hj0
    simpa [hW] using hTj
  -- A row `q` vanishing on `w, …, T ^ (k - 1) w` with `q ⬝ᵥ T ^ k w = 1`.
  obtain ⟨g, hg0, hg1⟩ := LinearMap.exists_extend_of_notMem 0
    (linearIndependent_finSucc'.1 hF).2 (1 : K)
  set q := (dotProductEquiv K n).symm g
  have hq (y : n → K) : q ⬝ᵥ y = g y := by
    rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
  have hq0 : ∀ i < k, q ⬝ᵥ (T ^ i *ᵥ w) = 0 := fun i hi => by
    rw [hq]
    exact LinearMap.congr_fun hg0 ⟨_, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
  refine ⟨F + vecMulVec u q, ?_⟩
  have hT' : A + B * (F + vecMulVec u q) = T + vecMulVec (B *ᵥ u) q := by
    rw [hT, Matrix.mul_add, mul_vecMulVec, add_assoc]
  rw [hT', linearIndependent_finSucc']
  -- The first `k + 1` vectors of the new chain are those of the old one.
  have hinit : (Fin.init fun i : Fin (k + 1 + 1) => (T + vecMulVec (B *ᵥ u) q) ^ (i : ℕ) *ᵥ w) =
      fun i : Fin (k + 1) => T ^ (i : ℕ) *ᵥ w := by
    funext i
    have := i.isLt
    simp only [Fin.init, Fin.val_castSucc]
    exact add_vecMulVec_pow_mulVec fun l hl => hq0 l (by omega)
  rw [hinit, ← hW]
  refine ⟨hF, fun hmem => hu ?_⟩
  -- The new last vector is `T ^ (k + 1) w + B *ᵥ u`, and `T ^ (k + 1) w ∈ W`.
  have hlast : (T + vecMulVec (B *ᵥ u) q) ^ (k + 1) *ᵥ w = T ^ (k + 1) *ᵥ w + B *ᵥ u := by
    rw [add_vecMulVec_pow_succ_mulVec hq0, hq, ← Fin.val_last k, hg1, one_smul]
  rw [Fin.val_last, hlast] at hmem
  simpa using W.sub_mem hmem hTj

/-- **Heymann's lemma.** If `(A, B)` is controllable and `B *ᵥ v ≠ 0`, then some state feedback
`F` makes the single-input pair `(A + B * F, B *ᵥ v)` controllable. -/
theorem IsControllable.exists_isControllable_add_mul_replicateCol (hc : IsControllable A B)
    {v : m → K} (hv : B *ᵥ v ≠ 0) :
    ∃ F : Matrix m n K, IsControllable (A + B * F) (replicateCol Unit (B *ᵥ v)) := by
  have hchain : ∀ j ≤ Fintype.card n, ∃ F : Matrix m n K,
      LinearIndependent K fun i : Fin j => (A + B * F) ^ (i : ℕ) *ᵥ (B *ᵥ v) := by
    intro j hj
    induction j with
    | zero => exact ⟨0, linearIndependent_empty_type⟩
    | succ j ih =>
      obtain ⟨F, hF⟩ := ih (by omega)
      exact hc.exists_linearIndependent_succ hv (by omega) hF
  obtain ⟨F, hF⟩ := hchain _ le_rfl
  refine ⟨F, ?_⟩
  rw [isControllable_iff, reachableSubspace_replicateCol]
  exact hF.span_eq_top_of_card_eq_finrank' (by simp)

/-- **The uncontrollable modes are fixed by feedback.** There is a monic polynomial `p`, of degree
`Fintype.card n` minus the dimension of the reachable subspace, that divides the characteristic
polynomial of `A + B * F` for every state feedback `F`: the characteristic polynomial of the
lower diagonal block of the Kalman decomposition. -/
theorem exists_monic_dvd_charpoly_add_mul (A : Matrix n n K) (B : Matrix n m K) :
    ∃ p : K[X], p.Monic ∧ p.natDegree + finrank K (reachableSubspace A B) = Fintype.card n ∧
      ∀ F : Matrix m n K, p ∣ (A + B * F).charpoly := by
  obtain ⟨r, s, e, P, A₁₁, A₁₂, A₂₂, B₁, hr, hA, hB, -, -⟩ := exists_kalmanDecomposition A B
  refine ⟨A₂₂.charpoly, charpoly_monic _, ?_, fun F => ?_⟩
  · rw [charpoly_natDegree_eq_dim, ← hr, ← Fintype.card_congr e, Fintype.card_sum]
    simp [add_comm]
  -- In the coordinates of the decomposition, `A + B * F` is block upper triangular with lower
  -- diagonal block `A₂₂`.
  obtain ⟨G, hG⟩ : ∃ G, reindex (Equiv.refl m) e.symm (F * (P : Matrix n n K)) = G := ⟨_, rfl⟩
  have hsplit : (↑P⁻¹ : Matrix n n K) * (A + B * F) * (P : Matrix n n K) =
      (↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K) +
        ((↑P⁻¹ : Matrix n n K) * B) * (F * (P : Matrix n n K)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hblocks : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n K) * (A + B * F) * (P : Matrix n n K)) =
      fromBlocks (A₁₁ + B₁ * G.toCols₁) (A₁₂ + B₁ * G.toCols₂) 0 A₂₂ := by
    rw [hsplit, ← coe_reindexLinearEquiv K K, map_add, ← reindexLinearEquiv_mul K K e.symm
      (Equiv.refl m), coe_reindexLinearEquiv, coe_reindexLinearEquiv, coe_reindexLinearEquiv, hA,
      hB, hG, ← fromCols_toCols G, fromRows_mul_fromCols, fromBlocks_add]
    simp
  have h := charpoly_fromBlocks_zero₂₁ (A₁₁ + B₁ * G.toCols₁) (A₁₂ + B₁ * G.toCols₂) A₂₂
  rw [← hblocks, charpoly_reindex, coe_units_inv, charpoly_units_conj'] at h
  exact Dvd.intro_left _ h.symm

/-- **The pole-shifting theorem.** Over a field, the pair `(A, B)` is controllable if and only if
every monic polynomial of degree `Fintype.card n` is the characteristic polynomial of
`A + B * F` for some state feedback `F`. -/
theorem isControllable_iff_forall_exists_charpoly (A : Matrix n n K) (B : Matrix n m K) :
    IsControllable A B ↔ ∀ χ : K[X], χ.Monic → χ.natDegree = Fintype.card n →
      ∃ F : Matrix m n K, (A + B * F).charpoly = χ := by
  refine ⟨fun hc χ hχ hdeg => ?_, fun h => ?_⟩
  · cases isEmpty_or_nonempty n with
    | inl _ =>
      exact ⟨0, by rw [charpoly_isEmpty, eq_one_of_monic_natDegree_zero hχ (by simpa using hdeg)]⟩
    | inr _ =>
      -- A controllable pair with states has a nonzero column.
      obtain ⟨v, hv⟩ : ∃ v, B *ᵥ v ≠ 0 := by
        by_contra! hB
        have hbot : reachableSubspace A B ≤ ⊥ :=
          reachableSubspace_le (by simpa using hB) fun x hx => by
            simp [(Submodule.mem_bot K).1 hx]
        rw [(isControllable_iff A B).1 hc] at hbot
        exact top_ne_bot (le_bot_iff.1 hbot)
      obtain ⟨F₁, hF₁⟩ := hc.exists_isControllable_add_mul_replicateCol hv
      obtain ⟨f, hf, -⟩ := existsUnique_charpoly_add_vecMulVec _ _ hF₁ χ hχ hdeg
      exact ⟨F₁ + vecMulVec v f, by rwa [Matrix.mul_add, mul_vecMulVec, ← add_assoc]⟩
  · by_contra hc
    obtain ⟨p, -, hpdeg, hdvd⟩ := exists_monic_dvd_charpoly_add_mul A B
    have hr : finrank K (reachableSubspace A B) < Fintype.card n := by
      simpa using Submodule.finrank_lt ((isControllable_iff A B).not.1 hc)
    -- `p` would divide both `X ^ N` and `X ^ N + 1`, hence `1`.
    obtain ⟨F₀, hF₀⟩ := h (X ^ Fintype.card n) (monic_X_pow _) (natDegree_X_pow _)
    obtain ⟨F₁, hF₁⟩ := h (X ^ Fintype.card n + C 1) (monic_X_pow_add_C 1 (by omega))
      natDegree_X_pow_add_C
    have hp : p ∣ 1 := by simpa [hF₀, hF₁] using dvd_sub (hdvd F₁) (hdvd F₀)
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hp)
    omega

end Matrix
