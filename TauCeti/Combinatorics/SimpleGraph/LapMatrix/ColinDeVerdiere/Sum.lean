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
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# The Colin de Verdière invariant of a disjoint union and of the star `K_{1,3}`

If `G` or `H` has at least two vertices, in particular if one of them has an edge, then
`μ(G + H) = max (μ(G)) (μ(H))`. For two one-vertex graphs this fails: `μ(2 K₁) = 1` and
`μ(K₁) = 0`.

A generalized Laplacian of `G + H` is block diagonal, with blocks `A` and `B`. If `f` and `g` are
kernel vectors of `A` and of `B`, the symmetric matrix with off-diagonal blocks `f gᵀ` and `g fᵀ`
shows that under the strong Arnold hypothesis one block is nonsingular. The negative eigenvalue
belongs to one block. If the other block is singular, then it is positive semidefinite with a
kernel of dimension one, because the positive and the negative part of a kernel vector are again
kernel vectors. So its corank is at most `μ` of every graph on at least two vertices.

The star `K_{1,3}` has `μ = 2`: a graph on `n ≥ 3` vertices which is not complete has
`μ ≤ n - 2`, and minus the adjacency matrix of the star has corank two.

## Main results

* `SimpleGraph.hasStrongArnold_sum_fromBlocks_iff`: the strong Arnold hypothesis for a block
  diagonal matrix relative to a disjoint union.
* `SimpleGraph.HasStrongArnold.of_card_le_rank_add_one`: a matrix of corank at most one satisfies
  the strong Arnold hypothesis.
* `SimpleGraph.HasStrongArnold.card_le_rank_add_one`: conversely, a positive semidefinite
  generalized Laplacian with the strong Arnold hypothesis has corank at most one.
* `SimpleGraph.one_le_colinDeVerdiere`: `1 ≤ μ(G)` on at least two vertices.
* `SimpleGraph.colinDeVerdiere_sum`: the invariant of a disjoint union.
* `SimpleGraph.colinDeVerdiere_le_card_sub_two`: `μ(G) ≤ n - 2` for `n ≥ 3`, unless `G` is
  complete.
* `SimpleGraph.colinDeVerdiere_completeBipartiteGraph_one_three`: `μ(K_{1,3}) = 2`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* The statement for disjoint unions also appears, without proof, in B. Braams, `lean-ASGT`,
  `ASGT/LaplacianSpectra/ColinDeVerdiere.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {M A : Matrix V V ℝ} {B : Matrix W W ℝ}

/-! ### Block diagonal generalized Laplacians -/

/-- A block diagonal matrix is a generalized Laplacian of the disjoint union exactly when its
blocks are generalized Laplacians of the two graphs. -/
theorem isGeneralizedLaplacian_sum_fromBlocks_iff :
    (G ⊕g H).IsGeneralizedLaplacian (fromBlocks A 0 0 B) ↔
      G.IsGeneralizedLaplacian A ∧ H.IsGeneralizedLaplacian B := by
  refine ⟨fun h ↦ ⟨h.submatrix Embedding.sumInl, h.submatrix Embedding.sumInr⟩, fun ⟨hA, hB⟩ ↦
    ⟨.fromBlocks hA.isHermitian (by simp) hB.isHermitian, ?_, ?_⟩⟩
  · rintro (x | x) (y | y) h
    · exact hA.neg_of_adj h
    · simp at h
    · simp at h
    · exact hB.neg_of_adj h
  · rintro (x | x) (y | y) hxy h
    · exact hA.eq_zero_of_not_adj (by simpa using hxy) h
    · rfl
    · rfl
    · exact hB.eq_zero_of_not_adj (by simpa using hxy) h

/-- A generalized Laplacian of a disjoint union is block diagonal. -/
theorem IsGeneralizedLaplacian.fromBlocks_toBlocks_eq {M : Matrix (V ⊕ W) (V ⊕ W) ℝ}
    (hM : (G ⊕g H).IsGeneralizedLaplacian M) :
    fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
  ext (x | x) (y | y)
  · rfl
  · exact (hM.eq_zero_of_not_adj (by simp) (by simp)).symm
  · exact (hM.eq_zero_of_not_adj (by simp) (by simp)).symm
  · rfl

variable [Fintype V] [Fintype W]

/-- The strong Arnold hypothesis for a block diagonal matrix relative to the disjoint union: both
blocks satisfy it, and one of the blocks has trivial kernel. -/
theorem hasStrongArnold_sum_fromBlocks_iff :
    (G ⊕g H).HasStrongArnold (fromBlocks A 0 0 B) ↔ G.HasStrongArnold A ∧ H.HasStrongArnold B ∧
      ((∀ f, A *ᵥ f = 0 → f = 0) ∨ ∀ g, B *ᵥ g = 0 → g = 0) := by
  simp only [hasStrongArnold_iff]
  refine ⟨fun h ↦ ⟨fun X hX hd he h0 ↦ ?_, fun X hX hd he h0 ↦ ?_, ?_⟩, ?_⟩
  · have := h (fromBlocks X 0 0 0) (hX.fromBlocks (by simp) (by simp [IsSymm]))
      (by rintro (_ | _) <;> simp [hd]) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, h0])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    exact this.1
  · have := h (fromBlocks 0 0 0 X) (.fromBlocks (by simp [IsSymm]) (by simp) hX)
      (by rintro (_ | _) <;> simp [hd]) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, h0])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    exact this.2.2.2
  · by_contra! hfg
    obtain ⟨⟨f, hf, hf0⟩, g, hg, hg0⟩ := hfg
    have := h (fromBlocks 0 (vecMulVec f g) (vecMulVec g f) 0)
      (.fromBlocks (by simp [IsSymm]) (transpose_vecMulVec f g) (by simp [IsSymm]))
      (by rintro (_ | _) <;> simp) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, mul_vecMulVec, hf, hg])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hg0
    exact mul_ne_zero hx hy (congrFun (congrFun this.2.1 x) y)
  · rintro ⟨hA, hB, hker⟩ X hX hd he h0
    obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, X = fromBlocks P Q R S :=
      ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
    obtain ⟨hP, hQR, -, hS⟩ := isSymm_fromBlocks_iff.1 hX
    simp only [fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add, ← fromBlocks_zero,
      fromBlocks_inj] at h0
    obtain ⟨hAP, hAQ, hBR, hBS⟩ := h0
    obtain rfl := hA P hP (fun x ↦ hd (.inl x)) (fun x y h ↦ he (.inl x) (.inl y) h) hAP
    obtain rfl := hB S hS (fun x ↦ hd (.inr x)) (fun x y h ↦ he (.inr x) (.inr y) h) hBS
    have hQ : Q = 0 := by
      rcases hker with hker | hker
      · ext x y
        exact congrFun (hker (Q.col y) (by ext z; exact congrFun (congrFun hAQ z) y)) x
      · have hR : R = 0 := by
          ext x y
          exact congrFun (hker (R.col y) (by ext z; exact congrFun (congrFun hBR z) y)) x
        rw [← transpose_transpose Q, hQR, hR, transpose_zero]
    rw [← hQR, hQ, transpose_zero, fromBlocks_zero]

/-! ### Matrices of corank at most one -/

/-- A matrix of corank at most one satisfies the strong Arnold hypothesis. -/
theorem HasStrongArnold.of_card_le_rank_add_one (h : Fintype.card V ≤ M.rank + 1) :
    G.HasStrongArnold M := by
  refine hasStrongArnold_iff.2 fun X hX hd _ h0 ↦ ?_
  have hker : finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 1 := by
    rw [finrank_ker_mulVecLin]
    omega
  obtain ⟨f, hf⟩ := finrank_le_one_iff.1 hker
  have hcol (y : V) : ∃ c : ℝ, ∀ x, X x y = c * f.val x := by
    obtain ⟨c, hc⟩ := hf ⟨X.col y, by ext z; exact congrFun (congrFun h0 z) y⟩
    exact ⟨c, fun x ↦ (congrFun (congrArg Subtype.val hc) x).symm⟩
  choose c hc using hcol
  ext x y
  have hsq : X x y * X x y = 0 := by
    nth_rw 2 [← hX.apply]
    have hx := hd x
    rw [hc] at hx
    rw [hc, hc]
    linear_combination c y * f.val y * hx
  exact mul_self_eq_zero.1 hsq

/-- For a positive semidefinite generalized Laplacian, the positive part of a kernel vector is a
kernel vector, and the products of the entries of the two parts vanish on the edges. -/
private theorem IsGeneralizedLaplacian.mulVec_posPart_eq_zero (hM : G.IsGeneralizedLaplacian M)
    (hpos : M.PosSemidef) {f : V → ℝ} (hf : M *ᵥ f = 0) :
    M *ᵥ f⁺ = 0 ∧ ∀ x y, G.Adj x y → f⁺ x * f⁻ y = 0 := by
  have hle (x y : V) : f⁺ x * (M x y * f⁻ y) ≤ 0 := by
    have hx : 0 ≤ f⁺ x := posPart_nonneg f x
    have hy : 0 ≤ f⁻ y := negPart_nonneg f y
    by_cases hxy : G.Adj x y
    · have := mul_nonneg hx hy
      nlinarith [hM.neg_of_adj hxy]
    · rcases eq_or_ne x y with rfl | hne
      · have h0 : f⁺ x * f⁻ x = 0 := by
          rcases le_total (f x) 0 with h | h <;> simp [h]
        exact (by linear_combination M x x * h0 : f⁺ x * (M x x * f⁻ x) = 0).le
      · simp [hM.eq_zero_of_not_adj hne hxy]
  have hsum : f⁺ ⬝ᵥ M *ᵥ f⁻ = ∑ x, ∑ y, f⁺ x * (M x y * f⁻ y) := by
    simp [dotProduct, mulVec, mul_sum]
  have hle' : ∑ x, ∑ y, f⁺ x * (M x y * f⁻ y) ≤ 0 :=
    sum_nonpos fun x _ ↦ sum_nonpos fun y _ ↦ hle x y
  have hfeq : f⁺ ⬝ᵥ M *ᵥ f⁺ = f⁺ ⬝ᵥ M *ᵥ f⁻ := by
    rw [← sub_eq_zero, ← dotProduct_sub, ← mulVec_sub, posPart_sub_negPart, hf, dotProduct_zero]
  have hnonneg : 0 ≤ f⁺ ⬝ᵥ M *ᵥ f⁺ := by simpa using hpos.dotProduct_mulVec_nonneg f⁺
  have h0 : ∑ x, ∑ y, f⁺ x * (M x y * f⁻ y) = 0 := by linarith
  refine ⟨hpos.dotProduct_mulVec_zero_iff.1 (by simpa using hfeq.trans (hsum.trans h0)),
    fun x y hxy ↦ ?_⟩
  have h1 := (sum_eq_zero_iff_of_nonpos fun x _ ↦ sum_nonpos fun y _ ↦ hle x y).1 h0 x (mem_univ x)
  have h2 := (sum_eq_zero_iff_of_nonpos fun y _ ↦ hle x y).1 h1 y (mem_univ y)
  exact (mul_eq_zero.1 (by linear_combination h2 : M x y * (f⁺ x * f⁻ y) = 0)).resolve_left
    (hM.neg_of_adj hxy).ne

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
    replace hf : M *ᵥ f = 0 := hf
    replace hsf : ∑ x, f x = 0 := by simpa [s] using hsf
    obtain ⟨hp, hedge⟩ := hM.mulVec_posPart_eq_zero hpos hf
    have hn : M *ᵥ f⁻ = 0 := by
      rw [← posPart_sub_negPart f, mulVec_sub, hp, zero_sub, neg_eq_zero] at hf
      exact hf
    have hX := hasStrongArnold_iff.1 h (vecMulVec f⁺ f⁻ + vecMulVec f⁻ f⁺)
      (by simp [IsSymm, transpose_vecMulVec, add_comm])
      (fun x ↦ by rcases le_total (f x) 0 with h | h <;> simp [vecMulVec_apply, h])
      (fun x y hxy ↦ by
        simp [vecMulVec_apply, hedge x y hxy, mul_comm (f⁻ x), hedge y x hxy.symm,
          -Pi.posPart_apply, -Pi.negPart_apply])
      (by simp [Matrix.mul_add, mul_vecMulVec, hp, hn])
    have hprod (x y : V) : f⁺ x * f⁻ y = 0 := by
      have h1 : f⁺ x * f⁻ y + f⁻ x * f⁺ y = 0 := congrFun (congrFun hX x) y
      have h2 := mul_nonneg (posPart_nonneg f x) (negPart_nonneg f y)
      have h3 := mul_nonneg (negPart_nonneg f x) (posPart_nonneg f y)
      linarith
    have hpart : (∑ x, f⁺ x) * ∑ y, f⁻ y = 0 := by
      rw [sum_mul_sum]
      exact sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ hprod x y
    have hdiff : ∑ x, f⁺ x = ∑ x, f⁻ x := by
      rw [← sub_eq_zero, ← sum_sub_distrib, ← hsf]
      exact sum_congr rfl fun x _ ↦ congrFun (posPart_sub_negPart f) x
    have h0 : ∑ x, f⁻ x = 0 := mul_self_eq_zero.1 (hdiff ▸ hpart)
    have hneg := (sum_eq_zero_iff_of_nonneg fun x _ ↦ negPart_nonneg f x).1 h0
    have hposp := (sum_eq_zero_iff_of_nonneg fun x _ ↦ posPart_nonneg f x).1 (hdiff.trans h0)
    ext x
    have := congrFun (posPart_sub_negPart f) x
    rw [Pi.sub_apply, hneg x (mem_univ x), hposp x (mem_univ x), sub_zero] at this
    exact this.symm
  have := LinearMap.finrank_le_finrank_of_injective hs
  rw [finrank_ker_mulVecLin, finrank_self] at this
  omega

/-- A matrix with trivial kernel has full column rank. -/
private theorem card_le_rank_of_ker_eq_zero (h : ∀ f, M *ᵥ f = 0 → f = 0) :
    Fintype.card V ≤ M.rank := by
  have hker := finrank_ker_mulVecLin M
  rw [LinearMap.ker_eq_bot'.2 h, finrank_bot] at hker
  omega

variable [DecidableEq V] [DecidableEq W]

/-- Let the quadratic form of a symmetric matrix `N` be negative at the basis vector of `a` and
positive definite on the vectors which vanish at `a`. Then for every `b` the diagonal entry at `b`
can be changed so that the matrix becomes singular. -/
private theorem exists_add_diagonal_mulVec_eq_zero {N : Matrix V V ℝ} (hN : N.IsSymm)
    {a : V} (b : V) (hNa : N a a < 0)
    (hpos : ∀ x : V → ℝ, x a = 0 → x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x) :
    ∃ t : ℝ, ∃ f ≠ 0, (N + diagonal (Pi.single b t)) *ᵥ f = 0 := by
  -- a vector `f` for which all entries of `N f` except the one at `b` vanish
  obtain ⟨f, hf0, hf⟩ := exists_mulVec_eq_zero_iff.2
    (det_eq_zero_of_row_eq_zero (A := N.updateRow b 0) b (by simp))
  replace hf (x : V) (hx : x ≠ b) : (N *ᵥ f) x = 0 := by
    simpa [mulVec, updateRow_ne hx] using congrFun hf x
  suffices hfb : f b ≠ 0 by
    refine ⟨-(N *ᵥ f) b / f b, f, hf0, ?_⟩
    ext x
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    rcases eq_or_ne x b with rfl | hx
    · simp [hfb]
    · simp [hf x hx, hx]
  intro hfb
  have hff : f ⬝ᵥ N *ᵥ f = 0 := sum_eq_zero fun x _ ↦ by
    rcases eq_or_ne x b with rfl | hx
    · rw [hfb, zero_mul]
    · rw [hf x hx, mul_zero]
  rcases eq_or_ne a b with rfl | hab
  · exact (hpos f hfb hf0).ne' hff
  -- the form at `f - f a • e_a`, which vanishes at `a`, is `(f a)² N a a`
  have hy : (f - Pi.single a (f a)) ⬝ᵥ N *ᵥ (f - Pi.single a (f a)) = f a ^ 2 * N a a := by
    have h1 : f ⬝ᵥ N *ᵥ Pi.single a (f a) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq, dotProduct_single, hf a hab, zero_mul]
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hff, h1, single_dotProduct,
      hf a hab, single_dotProduct, mulVec_single]
    simp
    ring
  by_cases h0 : f - Pi.single a (f a) = 0
  · rw [h0, zero_dotProduct, eq_comm, mul_eq_zero, or_iff_left hNa.ne, sq_eq_zero_iff] at hy
    rw [hy, Pi.single_zero, sub_zero] at h0
    exact hf0 h0
  · have := hpos _ (by simp) h0
    rw [hy] at this
    exact this.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hNa.le)

/-- On at least two vertices there is a Colin de Verdière matrix of corank at least one, so
`1 ≤ μ(G)`. -/
theorem one_le_colinDeVerdiere [Nontrivial V] (G : SimpleGraph V) : 1 ≤ G.colinDeVerdiere := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  -- the diagonal entry at `a` is `-1`, and the form is positive definite on the vectors which
  -- vanish at `a`
  let N := G.lapMatrix ℝ + diagonal fun x ↦ if x = a then -(G.degree a + 1 : ℝ) else 1
  have hN : G.IsGeneralizedLaplacian N := G.isGeneralizedLaplacian_lapMatrix.add_diagonal _
  have hNa : N a a = -1 := by simp [N, lapMatrix_apply_self]
  have hNpos (x : V → ℝ) (hxa : x a = 0) (hx : x ≠ 0) : 0 < x ⬝ᵥ N *ᵥ x := by
    have hd : diagonal (fun x ↦ if x = a then -(G.degree a + 1 : ℝ) else 1) *ᵥ x = x := by
      ext y
      rcases eq_or_ne y a with rfl | hy
      · simp [mulVec_diagonal, hxa]
      · simp [mulVec_diagonal, hy]
    rw [add_mulVec, hd, dotProduct_add]
    exact add_pos_of_nonneg_of_pos
      (by simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x)
      (by simpa using dotProduct_star_self_pos_iff.2 hx)
  obtain ⟨t, f, hf0, hf⟩ := exists_add_diagonal_mulVec_eq_zero hN.isSymm b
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
  have hker : 0 < finrank ℝ (LinearMap.ker M.mulVecLin) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, hf⟩, fun h ↦ hf0 (congrArg Subtype.val h)⟩
  rw [finrank_ker_mulVecLin] at hker
  have := card_sub_rank_le_colinDeVerdiere <| (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
    ⟨hM, by omega, .of_card_le_rank_add_one (by omega)⟩
  omega

/-! ### Disjoint unions -/

/-- The number of negative eigenvalues of a block diagonal matrix. -/
private theorem card_neg_eigenvalues_fromBlocks (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hM : (fromBlocks A 0 0 B).IsHermitian) : #{i | hM.eigenvalues i < 0} =
      #{i | hA.eigenvalues i < 0} + #{i | hB.eigenvalues i < 0} := by
  have h := congrArg Polynomial.roots (charpoly_fromBlocks_zero₁₂ (M₁₁ := A) (M₂₁ := 0) (M₂₂ := B))
  rw [Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),
    hM.roots_charpoly_eq_eigenvalues, hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues] at h
  simpa [Multiset.countP_map, ← filter_val] using congrArg (Multiset.countP (· < 0)) h

/-- The invariant of a disjoint union is at least the invariant of the first summand. -/
theorem colinDeVerdiere_le_sum_left (G : SimpleGraph V) (H : SimpleGraph W) :
    G.colinDeVerdiere ≤ (G ⊕g H).colinDeVerdiere := by
  classical
  refine colinDeVerdiere_le_iff.2 fun A hAmem ↦ ?_
  have hA := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hAmem
  obtain ⟨-, hA1, hAs⟩ := (mem_colinDeVerdiereMatrices_iff hA.isHermitian).1 hAmem
  -- extend a Colin de Verdière matrix of `G` by a positive definite generalized Laplacian of `H`
  have hB : H.IsGeneralizedLaplacian (H.lapMatrix ℝ + 1) := by
    simpa using H.isGeneralizedLaplacian_lapMatrix.add_diagonal 1
  have hBpos : (H.lapMatrix ℝ + 1).PosDef := .posSemidef_add (H.posSemidef_lapMatrix ℝ) .one
  have hrank := rank_of_isUnit _ hBpos.isUnit
  have hM := isGeneralizedLaplacian_sum_fromBlocks_iff.2 ⟨hA, hB⟩
  have h0 : #{i | hB.isHermitian.eigenvalues i < 0} = 0 := by
    simpa using fun i ↦ (hBpos.eigenvalues_pos i).le
  have hs := (hasStrongArnold_sum_fromBlocks_iff (H := H)).2 ⟨hAs, .of_isUnit hBpos.isUnit,
    .inr fun g hg ↦ mulVec_injective_of_isUnit hBpos.isUnit (hg.trans (mulVec_zero _).symm)⟩
  have := card_sub_rank_le_colinDeVerdiere <| (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
    ⟨hM, by rw [card_neg_eigenvalues_fromBlocks hA.isHermitian hB.isHermitian, hA1, h0], hs⟩
  rw [rank_fromBlocks_zero₁₂_zero₂₁, hrank, Fintype.card_sum] at this
  omega

/-- The invariant of a disjoint union is at least the invariant of the second summand. -/
theorem colinDeVerdiere_le_sum_right (G : SimpleGraph V) (H : SimpleGraph W) :
    H.colinDeVerdiere ≤ (G ⊕g H).colinDeVerdiere :=
  (colinDeVerdiere_le_sum_left H G).trans_eq Iso.sumComm.colinDeVerdiere_eq

/-- The corank of a block diagonal matrix with the strong Arnold hypothesis, when the first block
carries the negative eigenvalue. -/
private theorem card_add_card_sub_rank_add_rank_le (hA : A ∈ G.colinDeVerdiereMatrices)
    (hB : H.IsGeneralizedLaplacian B) (hB0 : #{i | hB.isHermitian.eigenvalues i < 0} = 0)
    (hBs : H.HasStrongArnold B)
    (hker : (∀ f, A *ᵥ f = 0 → f = 0) ∨ ∀ g, B *ᵥ g = 0 → g = 0) :
    Fintype.card V + Fintype.card W - (A.rank + B.rank) ≤ max G.colinDeVerdiere 1 := by
  have hμ := card_sub_rank_le_colinDeVerdiere hA
  have hB1 := hBs.card_le_rank_add_one hB <| hB.isHermitian.posSemidef_iff_eigenvalues_nonneg.2
    fun i ↦ by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 hB0) (mem_univ i)
  rcases hker with h | h
  · have := card_le_rank_of_ker_eq_zero h
    omega
  · have := card_le_rank_of_ker_eq_zero h
    omega

/-- **Disjoint unions**: `μ(G + H) = max (μ(G)) (μ(H))` when one of the graphs has at least two
vertices. -/
theorem colinDeVerdiere_sum_of_nontrivial (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Nontrivial V ∨ Nontrivial W) :
    (G ⊕g H).colinDeVerdiere = max G.colinDeVerdiere H.colinDeVerdiere := by
  have h1 : 1 ≤ max G.colinDeVerdiere H.colinDeVerdiere := by
    rcases h with h | h
    · exact le_max_of_le_left G.one_le_colinDeVerdiere
    · exact le_max_of_le_right H.one_le_colinDeVerdiere
  refine le_antisymm (colinDeVerdiere_le_iff.2 fun M hMmem ↦ ?_)
    (max_le (colinDeVerdiere_le_sum_left G H) (colinDeVerdiere_le_sum_right G H))
  have hM := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hMmem
  obtain ⟨-, hM1, hMs⟩ := (mem_colinDeVerdiereMatrices_iff hM.isHermitian).1 hMmem
  obtain ⟨A, B, rfl⟩ : ∃ A B, M = fromBlocks A 0 0 B := ⟨_, _, hM.fromBlocks_toBlocks_eq.symm⟩
  obtain ⟨hA, hB⟩ := isGeneralizedLaplacian_sum_fromBlocks_iff.1 hM
  obtain ⟨hAs, hBs, hker⟩ := hasStrongArnold_sum_fromBlocks_iff.1 hMs
  rw [card_neg_eigenvalues_fromBlocks hA.isHermitian hB.isHermitian] at hM1
  rw [rank_fromBlocks_zero₁₂_zero₂₁, Fintype.card_sum]
  rcases Nat.add_eq_one_iff.1 hM1 with ⟨hA0, hB1⟩ | ⟨hA1, hB0⟩
  · have := card_add_card_sub_rank_add_rank_le
      ((mem_colinDeVerdiereMatrices_iff hB.isHermitian).2 ⟨hB, hB1, hBs⟩) hA hA0 hAs hker.symm
    omega
  · have := card_add_card_sub_rank_add_rank_le
      ((mem_colinDeVerdiereMatrices_iff hA.isHermitian).2 ⟨hA, hA1, hAs⟩) hB hB0 hBs hker
    omega

/-- **Disjoint unions**: if one of the graphs has an edge, then `μ(G + H) = max (μ(G)) (μ(H))`. -/
theorem colinDeVerdiere_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (hE : G.edgeSet.Nonempty ∨ H.edgeSet.Nonempty) :
    (G ⊕g H).colinDeVerdiere = max G.colinDeVerdiere H.colinDeVerdiere := by
  refine colinDeVerdiere_sum_of_nontrivial G H (hE.imp ?_ ?_) <;>
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨x, y, Adj.ne h⟩

/-! ### Noncomplete graphs and the star `K_{1,3}` -/

/-- A graph on at least three vertices which is not complete has `μ(G) ≤ n - 2`. -/
theorem colinDeVerdiere_le_card_sub_two (hn : 3 ≤ Fintype.card V) (hG : G ≠ ⊤) :
    G.colinDeVerdiere ≤ Fintype.card V - 2 := by
  refine colinDeVerdiere_le_iff.2 fun M hMmem ↦ Nat.sub_le_sub_left ?_ _
  have hM := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hMmem
  obtain ⟨-, -, hs⟩ := (mem_colinDeVerdiereMatrices_iff hM.isHermitian).1 hMmem
  by_contra! hrank
  -- all minors of size two vanish
  have hminor (i j k l : V) : M i j * M k l = M i l * M k j := by
    by_contra h
    have hdet : (M.submatrix ![i, k] ![j, l]).det ≠ 0 := by
      rw [det_fin_two]
      simpa using sub_ne_zero.2 h
    have := rank_submatrix_le_of_finite_width M ![i, k] ![j, l]
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hdet.isUnit), Fintype.card_fin] at this
    omega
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
  replace hg : M *ᵥ g = 0 := hg
  have hgx : g x = 0 := hgp
  have hX := hasStrongArnold_iff.1 hs (vecMulVec (Pi.single x 1) g + vecMulVec g (Pi.single x 1))
    (by simp [IsSymm, transpose_vecMulVec, add_comm])
    (fun z ↦ by rcases eq_or_ne z x with rfl | hz <;> simp [vecMulVec_apply, *])
    (fun y z hyz ↦ by
      have h1 : y ≠ x := by rintro rfl; exact (hM.neg_of_adj hyz).ne (hrow z)
      have h2 : z ≠ x := by rintro rfl; exact (hM.neg_of_adj hyz.symm).ne (hrow y)
      simp [vecMulVec_apply, h1, h2])
    (by simp [Matrix.mul_add, mul_vecMulVec, hcol, hg])
  refine hg0 (Subtype.ext (funext fun z ↦ ?_))
  simpa [vecMulVec_apply, hgx] using congrFun (congrFun hX x) z

/-- A matrix of the star `K_{1,3}` which is `0` between the leaves and at the centre, and `-1`
between the centre and the leaves, satisfies the strong Arnold hypothesis. -/
private theorem hasStrongArnold_star : (completeBipartiteGraph (Fin 1) (Fin 3)).HasStrongArnold
    (fromBlocks 0 (of fun _ _ ↦ -1) (of fun _ _ ↦ -1) 0) := by
  refine hasStrongArnold_iff.2 fun X hX hd he h0 ↦ ?_
  have hz (i : Fin 3) : X (.inl 0) (.inr i) = 0 := he _ _ (by simp)
  have hsum (i : Fin 3) :
      X (.inr 0) (.inr i) + X (.inr 1) (.inr i) + X (.inr 2) (.inr i) = 0 := by
    have := congrFun (congrFun h0 (.inl 0)) (.inr i)
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linarith
  have hsymm (i j : Fin 3) : X (.inr i) (.inr j) = X (.inr j) (.inr i) := hX.apply _ _
  have h00 (i : Fin 3) : X (.inr i) (.inr i) = 0 := hd _
  have h1 := hsum 0
  have h2 := hsum 1
  have h3 := hsum 2
  rw [h00, hsymm 1 0, hsymm 2 0] at h1
  rw [h00, hsymm 2 1] at h2
  rw [h00] at h3
  have h01 : X (.inr 0) (.inr 1) = 0 := by linarith
  have h02 : X (.inr 0) (.inr 2) = 0 := by linarith
  have h12 : X (.inr 1) (.inr 2) = 0 := by linarith
  ext (x | x) (y | y)
  · rw [Subsingleton.elim x y]
    exact hd _
  · rw [Subsingleton.elim x 0]
    exact hz y
  · rw [Subsingleton.elim y 0, ← hX.apply]
    exact hz x
  · fin_cases x <;> fin_cases y <;> simp [h00, h01, h02, h12, hsymm 1 0, hsymm 2 0, hsymm 2 1]

/-- **The star**: `μ(K_{1,3}) = 2`. -/
theorem colinDeVerdiere_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).colinDeVerdiere = 2 := by
  classical
  set G := completeBipartiteGraph (Fin 1) (Fin 3) with hG
  have hGtop : G ≠ ⊤ := ne_top_iff_exists_not_adj.2 ⟨.inr 0, .inr 1, by simp, by simp [hG]⟩
  refine le_antisymm (colinDeVerdiere_le_card_sub_two (by simp) hGtop) ?_
  -- minus the adjacency matrix
  let M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ := fromBlocks 0 (of fun _ _ ↦ -1)
    (of fun _ _ ↦ -1) 0
  have hM : G.IsGeneralizedLaplacian M := by
    refine ⟨.fromBlocks (by simp) (by ext; simp) (by simp), ?_, ?_⟩
    · rintro (x | x) (y | y) h <;> simp_all [M]
    · rintro (x | x) (y | y) _ h <;> simp_all [M]
  have hrank : M.rank ≤ 2 := by
    rw [rank_fromBlocks_zero₁₁_zero₂₂]
    exact add_le_add (rank_le_height _) (rank_le_width _)
  have hneg := hM.isHermitian.one_le_card_neg_eigenvalues_of_re_dotProduct_neg (x := 1) <| by
    simp [M, dotProduct, mulVec, Fin.sum_univ_three]
    norm_num
  -- the form vanishes on the vectors supported on the leaves
  let p : (Fin 1 ⊕ Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (.inl 0)
  have hpos := hM.isHermitian.card_neg_eigenvalues_add_finrank_le (W := LinearMap.ker p)
    fun x hx ↦ by
      have hx : x (.inl 0) = 0 := hx
      simp [M, dotProduct, mulVec, Fin.sum_univ_three, hx]
  have hp := p.finrank_range_add_finrank_ker
  have hp1 := (LinearMap.range p).finrank_le
  rw [finrank_fintype_fun_eq_card] at hp
  rw [finrank_self] at hp1
  rw [Fintype.card_subtype] at hpos
  have := card_sub_rank_le_colinDeVerdiere <| (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
    ⟨hM, by omega, hasStrongArnold_star⟩
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

end SimpleGraph
