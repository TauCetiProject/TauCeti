/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SpectralSparsification.Network
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.Analysis.Matrix.IsotropicSparsification
import TauCeti.Analysis.Real.Sqrt

/-!
# Twice-Ramanujan sparsifiers of networks

Every network `N` on `n` vertices has, for every `d > 1`, a reweighting supported on at most
`⌈d (n - 1)⌉` unordered pairs of vertices whose Laplacian lies between `L_N` and `κ_d L_N` in the
Loewner order, where `κ_d = (d + 1 + 2 √d) / (d + 1 - 2 √d)`. This is the theorem of Batson,
Spielman and Srivastava that every weighted graph has a spectral sparsifier with linearly many
edges. The reweighted network `N.reweight s` has conductance `s e * c e` on the pair `e`, so its
edges are edges of `N` at which `s` is nonzero. For comparison, a Ramanujan graph of degree `2 d`
has `d n` edges.

The Laplacian of `N` is the sum of `bₑ bₑᵀ` over the unordered pairs `e = s(x, y)`, where
`bₑ = √c(x, y) (δ_x - δ_y)`, and the Laplacian of `N.reweight s` is the sum of `sₑ bₑ bₑᵀ`. So the
theorem is the linear-size reweighting `Matrix.exists_sparse_weights` of the vectors `bₑ`. The count
it gives is `⌈d r⌉`, where `r` is the rank of `L_N`, and for `n ≥ 1` we have `r ≤ n - 1` because
`L_N` annihilates the constant potentials.

## Main results

* `TauCeti.SpectralSparsification.exists_sparse_reweight_rank`: the sparsifier with at most
  `⌈d r⌉` nonzero weights, where `r` is the rank of the Laplacian.
* `TauCeti.SpectralSparsification.exists_sparse_reweight`: the sparsifier with at most
  `⌈d (n - 1)⌉` nonzero weights.
* `TauCeti.SpectralSparsification.exists_sparse_isApprox_reweight`: after rescaling, a
  `2 √d / (d + 1)`-spectral approximation of `N` with at most `⌈d (n - 1)⌉` nonzero weights.

## References

* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, Theorem 1.1; in the preprint arXiv:0808.0163v3, Theorem 1.1 (p. 2) and its
  proof (pp. 5–6). The source assumes the graph connected, without loss of generality, and applies
  its Theorem 3.1 to the vectors `(L_N⁺)^(1/2) bₑ`, where `L_N⁺` is the pseudoinverse of `L_N`. Here
  an orthonormal basis of the column space of the matrix with rows `bₑ` replaces the square root. No
  connectivity is assumed, and the count `⌈d r⌉` can be smaller than `⌈d (n - 1)⌉` when `N` is
  disconnected.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, incomplete draft dated April 2, 2025,
  §33.2 (pp. 264–265).
-/

public section

open scoped MatrixOrder NNReal
open Finset Matrix

namespace TauCeti.SpectralSparsification

variable {V : Type*} [Fintype V] (N : ElectricalNetwork V) {d : ℝ}

/-- **Twice-Ramanujan sparsifiers, rank form.** For every network `N` and every `d > 1` there are
weights `s` on the unordered pairs of vertices, at most `⌈d r⌉` of them nonzero, where `r` is the
rank of the Laplacian of `N`, such that in the Loewner order the Laplacian of `N.reweight s` is at
least the Laplacian of `N` and at most `(d + 1 + 2 √d) / (d + 1 - 2 √d)` times it. -/
theorem exists_sparse_reweight_rank [DecidableEq V] (hd : 1 < d) :
    ∃ s : Sym2 V → ℝ≥0, #{e | s e ≠ 0} ≤ ⌈d * N.laplacian.rank⌉₊ ∧
      N.laplacian ≤ (N.reweight s).laplacian ∧
      (N.reweight s).laplacian ≤ ((d + 1 + 2 * √d) / (d + 1 - 2 * √d)) • N.laplacian := by
  -- The edge vector `√c(x, y) (δ_x - δ_y)` of `s(x, y)`. Its sign depends on the chosen order of
  -- the ends, and its outer product does not.
  let b (e : Sym2 V) : V → ℝ := √(N.edgeCond e) • (Pi.single e.out.1 1 - Pi.single e.out.2 1)
  have hb (e : Sym2 V) : vecMulVec (b e) (b e) = N.edgeCond e • e.edgeLapMatrix ℝ := by
    rw [smul_vecMulVec, vecMulVec_smul, smul_smul, Real.mul_self_sqrt (N.edgeCond_nonneg e),
      ← Sym2.edgeLapMatrix_mk, Sym2.mk_fst_out_snd_out]
  obtain ⟨s, hs, h⟩ := exists_sparse_weights b hd
  lift s to Sym2 V → ℝ≥0 using hs
  refine ⟨s, ?_⟩
  simpa only [N.laplacian_eq_sum_edgeCond_smul_edgeLapMatrix,
    (N.reweight s).laplacian_eq_sum_edgeCond_smul_edgeLapMatrix,
    ElectricalNetwork.edgeCond_reweight, hb, smul_smul, NNReal.coe_ne_zero] using h

/-- **Twice-Ramanujan sparsifiers** (Batson–Spielman–Srivastava). For every network `N` on `n`
vertices and every `d > 1` there are weights `s` on the unordered pairs of vertices, at most
`⌈d (n - 1)⌉` of them nonzero, such that in the Loewner order the Laplacian of `N.reweight s` is at
least the Laplacian of `N` and at most `(d + 1 + 2 √d) / (d + 1 - 2 √d)` times it. -/
theorem exists_sparse_reweight [DecidableEq V] (hd : 1 < d) :
    ∃ s : Sym2 V → ℝ≥0, #{e | s e ≠ 0} ≤ ⌈d * ((Fintype.card V : ℝ) - 1)⌉₊ ∧
      N.laplacian ≤ (N.reweight s).laplacian ∧
      (N.reweight s).laplacian ≤ ((d + 1 + 2 * √d) / (d + 1 - 2 * √d)) • N.laplacian := by
  obtain ⟨s, hcard, h⟩ := exists_sparse_reweight_rank N hd
  refine ⟨s, hcard.trans ?_, h⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim N.laplacian 0]
  · have : (N.laplacian.rank : ℝ) ≤ Fintype.card V - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast N.rank_laplacian_lt_card
    gcongr

/-- **Twice-Ramanujan sparsifiers as spectral approximations.** For every network `N` on `n`
vertices and every `d > 1` there are weights `s` on the unordered pairs of vertices, at most
`⌈d (n - 1)⌉` of them nonzero, such that `N.reweight s` is an `ε`-spectral approximation of `N` with
`ε = 2 √d / (d + 1)`. This `ε` is less than `1` and tends to `0` as `d` grows. -/
theorem exists_sparse_isApprox_reweight (hd : 1 < d) :
    ∃ s : Sym2 V → ℝ≥0, #{e | s e ≠ 0} ≤ ⌈d * ((Fintype.card V : ℝ) - 1)⌉₊ ∧
      IsApprox (2 * √d / (d + 1)) N (N.reweight s) := by
  classical
  obtain ⟨s, hcard, hl, hu⟩ := exists_sparse_reweight N hd
  have hsqrt : 1 < √d := by
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hlt : 0 < d + 1 - 2 * √d :=
    Real.add_one_sub_two_mul_sqrt_pos (zero_le_one.trans hd.le) hd.ne'
  have hd1 : 0 < d + 1 := by linarith
  -- Multiply the weights by `c = 1 - ε = (d + 1 - 2 √d) / (d + 1)`; then `c κ_d = 1 + ε`.
  have hε : 1 - 2 * √d / (d + 1) = (d + 1 - 2 * √d) / (d + 1) := by field_simp
  have hpos : 0 < (d + 1 - 2 * √d) / (d + 1) := div_pos hlt hd1
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (d + 1 - 2 * √d) / (d + 1) := CanLift.prf _ hpos.le
  have hc0 : 0 < (c : ℝ) := by rwa [hc]
  refine ⟨fun e => c * s e, ?_, ?_⟩
  · simpa [(NNReal.coe_pos.1 hc0).ne'] using hcard
  · rw [isApprox_iff, ElectricalNetwork.laplacian_reweight_const_mul, hε, ← hc]
    refine ⟨smul_le_smul_of_nonneg_left hl hc0.le,
      (smul_le_smul_of_nonneg_left hu hc0.le).trans_eq ?_⟩
    have hκ : (c : ℝ) * ((d + 1 + 2 * √d) / (d + 1 - 2 * √d)) = 1 + 2 * √d / (d + 1) := by
      rw [hc]
      field_simp
    rw [smul_smul, hκ]

/-! ### Examples -/

/-- The approximating network has at most `⌈d (n - 1)⌉` edges, since `s` is nonzero on them. -/
example (hd : 1 < d) : ∃ s : Sym2 V → ℝ≥0,
    (N.reweight s).graph.edgeSet.ncard ≤ ⌈d * ((Fintype.card V : ℝ) - 1)⌉₊ ∧
      IsApprox (2 * √d / (d + 1)) N (N.reweight s) := by
  obtain ⟨s, hcard, h⟩ := exists_sparse_isApprox_reweight N hd
  have hsub : (N.reweight s).graph.edgeSet ⊆ ({e | s e ≠ 0} : Finset (Sym2 V)) := fun e he => by
    have hpos := (N.reweight s).edgeCond_pos_of_mem_edgeSet he
    rw [ElectricalNetwork.edgeCond_reweight] at hpos
    simpa using left_ne_zero_of_mul hpos.ne'
  refine ⟨s, (Set.ncard_le_ncard hsub).trans ?_, h⟩
  rwa [Set.ncard_coe_finset]

/-- For `d = 4`: a `4 / 5`-spectral approximation with at most `4 (n - 1)` nonzero weights. -/
example : ∃ s : Sym2 V → ℝ≥0, #{e | s e ≠ 0} ≤ 4 * (Fintype.card V - 1) ∧
    IsApprox (4 / 5) N (N.reweight s) := by
  obtain ⟨s, hs, h⟩ := exists_sparse_isApprox_reweight N (d := 4) (by norm_num)
  have hcard : (Fintype.card V : ℝ) ≤ (Fintype.card V - 1 : ℕ) + 1 := by
    exact_mod_cast le_tsub_add
  have hε : 2 * √4 / (4 + 1) = (4 / 5 : ℝ) := by norm_num
  rw [hε] at h
  refine ⟨s, hs.trans (Nat.ceil_le.2 ?_), h⟩
  push_cast
  linarith

/-- For `d = 9` the tolerance is `3 / 5`. -/
example : 2 * √9 / (9 + 1) = (3 / 5 : ℝ) := by norm_num

/-- The hypothesis `1 < d` cannot be dropped. For the triangle and `d = 1 / 2` the count allows one
nonzero weight, and one pair of vertices misses the third vertex, so the Laplacian of the triangle
is not below that of the reweighted network. -/
example (s : Sym2 (Fin 3) → ℝ≥0)
    (hcard : #{e | s e ≠ 0} ≤ ⌈(1 / 2 : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)⌉₊) :
    ¬(⊤ : SimpleGraph (Fin 3)).unitNetwork.laplacian ≤
      ((⊤ : SimpleGraph (Fin 3)).unitNetwork.reweight s).laplacian := by
  intro hl
  have h1 : ⌈(1 / 2 : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)⌉₊ = 1 := by norm_num
  rw [h1, card_le_one] at hcard
  -- Comparing diagonal entries, every vertex lies on a pair of nonzero weight.
  have hdiag (x : Fin 3) : ∃ y, s s(x, y) ≠ 0 := by
    by_contra! h0
    have h := (le_iff.1 hl).diag_nonneg (i := x)
    norm_num [ElectricalNetwork.laplacian_apply_self, ElectricalNetwork.weight_eq_sum, h0,
      Matrix.ofNat_apply] at h
  -- There is only one such pair, and it would contain all three vertices.
  obtain ⟨y, hy⟩ := hdiag 0
  have hmem (x : Fin 3) : x ∈ s(0, y) := by
    obtain ⟨z, hz⟩ := hdiag x
    rw [← hcard s(x, z) (by simpa using hz) s(0, y) (by simpa using hy)]
    exact Sym2.mem_mk_left x z
  have h1y : 1 = y := (Sym2.mem_iff.1 (hmem 1)).resolve_left (by decide)
  have h2y : 2 = y := (Sym2.mem_iff.1 (hmem 2)).resolve_left (by decide)
  exact absurd (h1y.trans h2y.symm) (by decide)

end TauCeti.SpectralSparsification
