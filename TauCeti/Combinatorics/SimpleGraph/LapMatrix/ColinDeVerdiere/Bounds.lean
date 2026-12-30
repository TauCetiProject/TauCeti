/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.ColinDeVerdiere
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

/-!
# Corank bounds for the Colin de Verdière invariant

* `SimpleGraph.HasStrongArnold.of_card_le_rank_add_one`: a matrix of corank at most one satisfies
  the strong Arnold hypothesis.
* `SimpleGraph.HasStrongArnold.card_le_rank_add_one`: conversely, a positive semidefinite
  generalized Laplacian with the strong Arnold hypothesis has corank at most one.
* `SimpleGraph.one_le_colinDeVerdiere`: `1 ≤ μ(G)` on at least two vertices.
* `SimpleGraph.colinDeVerdiere_le_card_sub_two`: `μ(G) ≤ n - 2` for `n ≥ 3`, unless `G` is
  complete.
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- A matrix of corank at most one satisfies the strong Arnold hypothesis. -/
theorem HasStrongArnold.of_card_le_rank_add_one (h : Fintype.card V ≤ M.rank + 1) :
    G.HasStrongArnold M := by
  refine hasStrongArnold_iff.2 fun X hX hd _ h0 ↦ ?_
  have hr := Matrix.rank_mul_ge M X
  rw [h0, rank_zero] at hr
  have hXr : X.rank ≤ 1 := by omega
  ext x y
  have hdet := rank_le_iff_forall_det_submatrix_eq_zero'.mp hXr ![x, y] ![x, y]
  rw [det_fin_two] at hdet
  simpa [hd, hX.apply y x] using hdet

/-- Two kernel vectors with disjoint supports and no edges between their supports
cannot both be nonzero under the strong Arnold hypothesis. -/
theorem HasStrongArnold.eq_zero_or_eq_zero (h : G.HasStrongArnold M) {f g : V → ℝ}
    (hf : M *ᵥ f = 0) (hg : M *ᵥ g = 0) (hd : ∀ x, f x * g x = 0)
    (he : ∀ x y, G.Adj x y → f x * g y = 0) : f = 0 ∨ g = 0 := by
  have hX := hasStrongArnold_iff.1 h (vecMulVec f g + vecMulVec g f)
    (by simp [IsSymm, transpose_vecMulVec, add_comm])
    (fun x ↦ by simp [vecMulVec_apply, hd, mul_comm (g x)])
    (fun x y hxy ↦ by simp [vecMulVec_apply, he x y hxy, mul_comm (g x), he y x hxy.symm])
    (by simp [Matrix.mul_add, mul_vecMulVec, hf, hg])
  apply vecMulVec_eq_zero.mp
  ext x y
  rcases mul_eq_zero.mp (hd x) with hx | hx
  · simp [vecMulVec_apply, hx]
  · simpa [vecMulVec_apply, hx] using congrFun (congrFun hX x) y

/-- A positive semidefinite generalized Laplacian which satisfies the strong Arnold hypothesis has
corank at most one. -/
theorem HasStrongArnold.card_le_rank_add_one (h : G.HasStrongArnold M)
    (hM : G.IsGeneralizedLaplacian M) (hpos : M.PosSemidef) : Fintype.card V ≤ M.rank + 1 := by
  -- a kernel vector whose entries sum to `0` vanishes, because it does not change sign
  let s : LinearMap.ker M.mulVecLin →ₗ[ℝ] ℝ :=
    (∑ x, LinearMap.proj x : (V → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.ker M.mulVecLin).subtype
  have hs : Function.Injective s := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_)
    rintro ⟨f, hf⟩ hsf
    replace hf : M *ᵥ f = 0 := by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hf
    replace hsf : ∑ x, f x = 0 := by simpa [s] using hsf
    obtain ⟨hp, hedge⟩ := hM.mulVec_posPart_eq_zero hpos hf
    have hn : M *ᵥ f⁻ = 0 := by
      rw [← posPart_sub_negPart f, mulVec_sub, hp, zero_sub, neg_eq_zero] at hf
      exact hf
    have hd (x : V) : f⁺ x * f⁻ x = 0 := by
      rcases le_total (f x) 0 with hx | hx <;> simp [hx]
    ext x
    rcases h.eq_zero_or_eq_zero hp hn hd hedge with hp | hn
    · exact (sum_eq_zero_iff_of_nonpos fun y _ ↦ posPart_eq_zero.mp hp y).mp hsf x (mem_univ x)
    · exact (sum_eq_zero_iff_of_nonneg fun y _ ↦ negPart_eq_zero.mp hn y).mp hsf x (mem_univ x)
  have := LinearMap.finrank_le_finrank_of_injective hs
  rw [finrank_ker_mulVecLin, finrank_self] at this
  omega

variable [DecidableEq V]

/-- On at least two vertices there is a Colin de Verdière matrix of corank at least one, so
`1 ≤ μ(G)`. -/
theorem one_le_colinDeVerdiere [Nontrivial V] (G : SimpleGraph V) : 1 ≤ G.colinDeVerdiere := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨N, hN, hNa, hNpos⟩ := G.exists_isGeneralizedLaplacian_diag_neg_one a
  obtain ⟨t, f, hf0, hf⟩ := hN.isSymm.exists_add_diagonal_mulVec_eq_zero b
    (hNa ▸ neg_one_lt_zero) hNpos
  have hM := hN.add_diagonal (Pi.single b t)
  set M := N + diagonal (Pi.single b t) with hMdef
  have hneg := hM.isHermitian.one_le_card_neg_eigenvalues_of_diag_neg (v := a)
    (by simp [hMdef, hNa, hab])
  -- the form is positive definite on the vectors which vanish at `a` and `b`
  let p : (V → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj a).prod (LinearMap.proj b)
  have hpos := hM.isHermitian.finrank_le_card_pos_eigenvalues (W := LinearMap.ker p)
    fun x hx hx0 ↦ by
      obtain ⟨hxa, hxb⟩ : x a = 0 ∧ x b = 0 := by simpa [p] using hx
      have hd : diagonal (Pi.single b t) *ᵥ x = 0 := by
        ext y
        rcases eq_or_ne y b with rfl | hy
        · simp [mulVec_diagonal, hxb]
        · simp [mulVec_diagonal, hy]
      simpa [hMdef, add_mulVec, hd] using hNpos x hxa hx0
  have hp := p.finrank_range_add_finrank_ker
  have hp2 := (LinearMap.range p).finrank_le
  rw [finrank_fintype_fun_eq_card] at hp
  rw [finrank_prod, finrank_self] at hp2
  have hrank : M.rank = #{i | hM.isHermitian.eigenvalues i < 0} +
      #{i | 0 < hM.isHermitian.eigenvalues i} := by
    rw [hM.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← card_union_of_disjoint
      (disjoint_filter.2 fun _ _ h ↦ h.not_gt), ← filter_or]
    simp only [ne_iff_lt_or_gt]
  have hker := M.rank_lt_card_iff_exists_mulVec_eq_zero.2 ⟨f, hf0, hf⟩
  have := card_sub_rank_le_colinDeVerdiere <| (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
    ⟨hM, by omega, .of_card_le_rank_add_one (by omega)⟩
  omega

/-- A graph on at least three vertices which is not complete has `μ(G) ≤ n - 2`. -/
theorem colinDeVerdiere_le_card_sub_two (hn : 3 ≤ Fintype.card V) (hG : G ≠ ⊤) :
    G.colinDeVerdiere ≤ Fintype.card V - 2 := by
  refine colinDeVerdiere_le_iff.2 fun M hMmem ↦ Nat.sub_le_sub_left ?_ _
  have hM := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hMmem
  obtain ⟨-, -, hs⟩ := (mem_colinDeVerdiereMatrices_iff hM.isHermitian).1 hMmem
  by_contra! hrank
  -- all minors of size two vanish
  have hminor (i j k l : V) : M i j * M k l = M i l * M k j := by
    have hdet := rank_le_iff_forall_det_submatrix_eq_zero'.mp
      (show M.rank ≤ 1 by omega) ![i, k] ![j, l]
    rw [det_fin_two] at hdet
    simpa [sub_eq_zero] using hdet
  -- so the diagonal entry at one of two nonadjacent vertices vanishes, and with it the row
  obtain ⟨x, hx⟩ : ∃ x, M x x = 0 := by
    obtain ⟨x, y, hxy, h⟩ := ne_top_iff_exists_not_adj.1 hG
    have := hminor x x y y
    rw [hM.eq_zero_of_not_adj hxy h, zero_mul, mul_eq_zero] at this
    exact this.elim (⟨x, ·⟩) (⟨y, ·⟩)
  have hrow (z : V) : M x z = 0 := by
    have := hminor x x z z
    rw [hx, zero_mul, ← hM.isSymm.apply z x] at this
    exact mul_self_eq_zero.1 this.symm
  have hcol : M *ᵥ Pi.single x 1 = 0 := by
    ext z
    simpa using (hM.isSymm.apply z x).symm.trans (hrow z)
  -- a kernel vector `g ≠ 0` with `g x = 0` contradicts the strong Arnold hypothesis
  let p : LinearMap.ker M.mulVecLin →ₗ[ℝ] ℝ := LinearMap.proj x ∘ₗ Submodule.subtype _
  obtain ⟨⟨g, hg⟩, hgp, hg0⟩ := p.ker.ne_bot_iff.1 <| LinearMap.ker_ne_bot_of_finrank_lt <| by
    rw [finrank_self, finrank_ker_mulVecLin]
    omega
  replace hg : M *ᵥ g = 0 := by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hg
  have hgx : g x = 0 := by simpa [p, LinearMap.mem_ker] using hgp
  have hd (z : V) : (Pi.single x 1 : V → ℝ) z * g z = 0 := by
    rcases eq_or_ne z x with rfl | hz <;> simp [*]
  have he (y z : V) (hyz : G.Adj y z) : (Pi.single x 1 : V → ℝ) y * g z = 0 := by
    have hy : y ≠ x := by rintro rfl; exact (hM.neg_of_adj hyz).ne (hrow z)
    simp [hy]
  exact hg0 (Subtype.ext ((hs.eq_zero_or_eq_zero hcol hg hd he).resolve_left (by simp)))

end SimpleGraph
