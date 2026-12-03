/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Topology.Instances.Matrix.LocallyConvex

/-!
# The three forms of the Lovász theta function

Let `G` be a finite simple graph. The Lovász theta function `ϑ(G)` has three descriptions:

* the *semidefinite form*: the largest value of `∑ i, ∑ j, B i j` over positive semidefinite real
  matrices `B` of trace `1` with `B i j = 0` whenever `i` and `j` are adjacent;
* the *orthonormal representation form*: the least `t` such that there are unit vectors `u i`,
  with `⟪u i, u j⟫ = 0` for distinct nonadjacent `i` and `j`, and a unit vector `c` (a handle) with
  `1 ≤ t * ⟪c, u i⟫ ^ 2` for every `i`;
* the *eigenvalue form*: the least largest eigenvalue of a real symmetric matrix `A` with
  `A i j = 1` whenever `i` and `j` are not adjacent (in particular on the diagonal).

This file proves the comparisons between these forms from which their equality follows, each
stated for a bound `t` rather than for `ϑ` itself. Call `B` *admissible* if it is positive
semidefinite and vanishes on the edges of `G`.

* An orthonormal representation of `G` with handle `c` and `1 ≤ t * ⟪c, u i⟫ ^ 2` for all `i`
  bounds every admissible `B` by `∑ i, ∑ j, B i j ≤ t * trace B` (Knuth, Lemmas 10 and 11).
* A real matrix `A` that is `1` at every nonadjacent pair, with `t • 1 - A` positive
  semidefinite (for symmetric `A`, with every eigenvalue at most `t`), bounds every admissible
  `B` in the same way, and gives an orthonormal representation of `G` with
  `t * ⟪c, u i⟫ ^ 2 = 1` for all `i` (Knuth, Lemma 6).
* Conversely, if every admissible `B` satisfies `∑ i, ∑ j, B i j ≤ s * trace B`, then some such
  `A` has `s • 1 - A` positive semidefinite (Knuth, Lemma 7).

Writing `S`, `O` and `E` for the semidefinite maximum, the orthonormal representation minimum and
the eigenvalue minimum, the first two items give `S ≤ O ≤ E` and the last gives a matrix `A`
whose largest eigenvalue is at most `S`, so all three are equal and the two minima are attained.

## Main results

* `SimpleGraph.sum_sum_le_mul_trace_of_orthonormalRepresentation`: an orthonormal representation
  with `1 ≤ t * ⟪c, u i⟫ ^ 2` gives `∑ i, ∑ j, B i j ≤ t * B.trace` for admissible `B`.
* `SimpleGraph.sum_sum_le_mul_trace_of_posSemidef_smul_one_sub` and
  `SimpleGraph.sum_sum_le_eigenvalues₀_mul_trace`: the same bound for any `t` with `t • 1 - A`
  positive semidefinite, and in particular for the largest eigenvalue of a symmetric `A`.
* `SimpleGraph.exists_orthonormalRepresentation_of_posSemidef_smul_one_sub`: such an `A` yields
  an orthonormal representation of `G` in `EuclideanSpace ℝ (Fin N)` with
  `t * ⟪c, u i⟫ ^ 2 = 1` for every vertex `i`.
* `SimpleGraph.exists_posSemidef_smul_one_sub_of_sum_sum_le`: a bound `s` on the semidefinite
  form gives an `A` that is `1` at every nonadjacent pair with `s • 1 - A` positive
  semidefinite.

## Implementation notes

The positivity behind the first two bounds is the Schur product theorem, in the form
`Matrix.PosSemidef.sum_sum_mul_nonneg`: for positive semidefinite `P` and `B`,
`0 ≤ ∑ i, ∑ j, P i j * B i j`. For the orthonormal representation, `P` is the Gram matrix of the
vectors `⟪c, u i⟫⁻¹ • u i - c`; Knuth phrases the same computation through tensor products of
the vectors `u i` with the Gram vectors of `B`. The handle and the vectors `u i` are only required
to have norm at most `1`, which is what the bound uses.

The converse separates `s • 1 - J`, for the all-ones matrix `J`, from the cone of sums `X + Y`
of a positive semidefinite `X` and a matrix `Y` vanishing at the nonadjacent pairs, by Mathlib's
`geometric_hahn_banach_point_closed`. That cone is closed: along a convergent sequence
`X k + Y k`, the diagonals of the `X k` converge, which bounds the positive semidefinite `X k`. A
separating functional is the entrywise pairing with a matrix `B`, and `B + Bᵀ` is then
admissible; this replaces Knuth's appeal to the dual of a sum of cones, whose closedness is the
point of the argument.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §§5–7 and §§9–11.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/
public section

open Matrix Filter Set Topology
open scoped InnerProductSpace

namespace SimpleGraph

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **An orthonormal representation bounds the semidefinite form.** Let `u i` be vectors of norm
at most `1` with `⟪u i, u j⟫ = 0` for distinct nonadjacent `i` and `j` (for unit vectors, an
orthonormal representation of `G`), and let `c` be a vector of norm at most `1` with
`1 ≤ t * ⟪c, u i⟫ ^ 2` for every `i`. Then every positive semidefinite real matrix `B` that
vanishes on the edges of `G` satisfies `∑ i, ∑ j, B i j ≤ t * trace B`. -/
theorem sum_sum_le_mul_trace_of_orthonormalRepresentation (G : SimpleGraph V) {u : V → E}
    {c : E} {t : ℝ} (hu : ∀ i, ‖u i‖ ≤ 1) (huG : ∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0)
    (hc : ‖c‖ ≤ 1) (ht : ∀ i, 1 ≤ t * ⟪c, u i⟫_ℝ ^ 2) {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ t * B.trace := by
  classical
  set γ : V → ℝ := fun i => ⟪c, u i⟫_ℝ
  have hγ0 : ∀ i, γ i ≠ 0 := fun i h => by
    have := ht i
    norm_num [γ, h] at this
  -- The Gram matrix of the vectors `γ i⁻¹ • u i - c` pairs nonnegatively with `B`.
  set w : V → E := fun i => (γ i)⁻¹ • u i - c
  have hw : ∀ i j, ⟪w i, w j⟫_ℝ = (γ i)⁻¹ * (γ j)⁻¹ * ⟪u i, u j⟫_ℝ - (2 - ‖c‖ ^ 2) := by
    intro i j
    have hi : (γ i)⁻¹ * ⟪u i, c⟫_ℝ = 1 := by rw [real_inner_comm]; exact inv_mul_cancel₀ (hγ0 i)
    have hj : (γ j)⁻¹ * γ j = 1 := inv_mul_cancel₀ (hγ0 j)
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    linear_combination -hi - hj
  -- Off the diagonal, `B i j * ⟪u i, u j⟫` vanishes: on edges by `B`, on non-edges by `u`.
  have hBu : ∀ i j, B i j * ⟪u i, u j⟫_ℝ = if i = j then B i i * ‖u i‖ ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq]
    · by_cases hadj : G.Adj i j
      · rw [hBG i j hadj, zero_mul]
      · rw [huG i j hij hadj, mul_zero]
  have hkey := hB.sum_sum_mul_nonneg (posSemidef_gram ℝ w)
  have hterm : ∀ i j, B i j * gram ℝ w i j =
      (γ i)⁻¹ * (γ j)⁻¹ * (B i j * ⟪u i, u j⟫_ℝ) - (2 - ‖c‖ ^ 2) * B i j := by
    intro i j
    rw [gram_apply, hw]
    ring
  simp_rw [hterm, hBu, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum] at hkey
  -- The diagonal terms are bounded by `t * B i i`, and the entry sum of `B` is nonnegative.
  have hdiag : ∀ i, (γ i)⁻¹ * (γ i)⁻¹ * (B i i * ‖u i‖ ^ 2) ≤ t * B i i := fun i => by
    have hinv : (γ i)⁻¹ * (γ i)⁻¹ ≤ t := by
      rw [← mul_inv, ← sq, inv_le_iff_one_le_mul₀ (even_two.pow_pos (hγ0 i))]
      exact ht i
    have hBi : 0 ≤ B i i := hB.diag_nonneg
    simpa using mul_le_mul hinv (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) (hu i)) hBi) (by positivity) ((mul_self_nonneg _).trans hinv)
  have hsum : 0 ≤ ∑ i, ∑ j, B i j := by
    simpa using hB.sum_sum_mul_nonneg (TauCeti.posSemidef_const_one (R := ℝ) (α := V))
  have hc2 : 1 ≤ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  calc ∑ i, ∑ j, B i j ≤ (2 - ‖c‖ ^ 2) * ∑ i, ∑ j, B i j := le_mul_of_one_le_left hsum hc2
    _ ≤ ∑ i, (γ i)⁻¹ * (γ i)⁻¹ * (B i i * ‖u i‖ ^ 2) := by linarith
    _ ≤ ∑ i, t * B i i := Finset.sum_le_sum fun i _ => hdiag i
    _ = t * B.trace := by rw [← Finset.mul_sum]; simp [trace]

/-- **A matrix that is `1` at the nonadjacent pairs bounds the semidefinite form.** If `A` is a
real matrix with `A i j = 1` whenever `i` and `j` are not adjacent and `t • 1 - A` is positive
semidefinite, then every positive semidefinite real matrix `B` that vanishes on the edges of `G`
satisfies `∑ i, ∑ j, B i j ≤ t * trace B`. -/
theorem sum_sum_le_mul_trace_of_posSemidef_smul_one_sub [DecidableEq V] (G : SimpleGraph V)
    {A : Matrix V V ℝ} {t : ℝ} (hAG : ∀ i j, ¬G.Adj i j → A i j = 1)
    (hA : (t • 1 - A).PosSemidef) {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ t * B.trace := by
  have hterm : ∀ i j, (t • 1 - A) i j * B i j = (if i = j then t * B i i else 0) - B i j := by
    intro i j
    by_cases hadj : G.Adj i j
    · simp [hBG i j hadj, hadj.ne]
    · rw [Matrix.sub_apply, hAG i j hadj, Matrix.smul_apply, Matrix.one_apply]
      split_ifs with hij
      · simp [hij]
        ring
      · simp
  have hkey := hA.sum_sum_mul_nonneg hB
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hkey
  rw [← Finset.mul_sum] at hkey
  rw [trace]
  simpa using hkey

/-- **The largest eigenvalue bounds the semidefinite form.** If `A` is a real symmetric matrix with
`A i j = 1` whenever `i` and `j` are not adjacent, then every positive semidefinite real matrix
`B` that vanishes on the edges of `G` satisfies `∑ i, ∑ j, B i j ≤ λ_max(A) * trace B`. -/
theorem sum_sum_le_eigenvalues₀_mul_trace [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hAG : ∀ i j, ¬G.Adj i j → A i j = 1)
    {B : Matrix V V ℝ} (hB : B.PosSemidef) (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * B.trace :=
  G.sum_sum_le_mul_trace_of_posSemidef_smul_one_sub hAG
    ((hA.posSemidef_smul_one_sub_iff _).2 fun i => hA.eigenvalues₀_antitone (Fin.zero_le i))
    hB hBG

omit [Fintype V] in
/-- **From the eigenvalue form to an orthonormal representation.** If `A` is a real matrix with
`A i j = 1` whenever `i` and `j` are not adjacent and `t • 1 - A` is positive semidefinite (for a
symmetric `A`: `t` is at least its largest eigenvalue), then `G` has an orthonormal
representation in some `ℝ^N`: unit vectors `u i` with `⟪u i, u j⟫ = 0` for distinct nonadjacent
`i` and `j`, and a unit vector `c` with `t * ⟪c, u i⟫ ^ 2 = 1` for every `i`. -/
theorem exists_orthonormalRepresentation_of_posSemidef_smul_one_sub [DecidableEq V]
    [Finite V] (G : SimpleGraph V) {A : Matrix V V ℝ} {t : ℝ} (hAG : ∀ i j, ¬G.Adj i j → A i j = 1)
    (hA : (t • 1 - A).PosSemidef) :
    ∃ (N : ℕ) (u : V → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) ∧
      ∀ i, t * ⟪c, u i⟫_ℝ ^ 2 = 1 := by
  have := Fintype.ofFinite V
  -- Write `t • 1 - A` as the Gram matrix `Rᵀ * R` of the columns of `R`.
  obtain ⟨R, hR⟩ := hA.exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin (Fintype.card V)) (by simpa using rank_le_card_width (t • 1 - A))
  have hRA : ∀ i j, ∑ k, R k i * R k j = (if i = j then t else 0) - A i j := by
    intro i j
    have := congrFun (congrFun hR i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Matrix.mul_apply, conjTranspose_apply, star_trivial] at this
    exact this.symm
  -- The vectors `a i = (1, column i of R)` have `⟪a i, a j⟫ = t * [i = j] + 1 - A i j`.
  let a : V → EuclideanSpace ℝ (Fin (Fintype.card V + 1)) :=
    fun i => WithLp.toLp 2 (Fin.cons 1 fun k => R k i)
  have ha : ∀ i j, ⟪a i, a j⟫_ℝ = (if i = j then t else 0) + 1 - A i j := by
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, star_trivial, mul_one]
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, hRA]
    ring
  let c : EuclideanSpace ℝ (Fin (Fintype.card V + 1)) := EuclideanSpace.single 0 1
  have hca : ∀ i, ⟪c, a i⟫_ℝ = 1 := fun _ => by
    rw [EuclideanSpace.inner_single_left]
    simp [a]
  -- The diagonal of `t • 1 - A` is `t - 1 ≥ 0`, so `t ≥ 1` as soon as there is a vertex.
  have hAi : ∀ i, A i i = 1 := fun i => hAG i i (G.loopless.irrefl i)
  have ht (i : V) : 0 < t := by
    have := hA.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, hAi] at this
    linarith
  refine ⟨Fintype.card V + 1, fun i => (√t)⁻¹ • a i, c, by simp [c], fun i => ?_, ?_, fun i => ?_⟩
  · have hnorm : ‖a i‖ = √t := by rw [norm_eq_sqrt_real_inner, ha, hAi]; simp
    rw [norm_smul, hnorm, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_cancel₀ (Real.sqrt_pos.2 (ht i)).ne']
  · intro i j hij hadj
    rw [inner_smul_left, inner_smul_right, ha, hAG i j hadj]
    simp [hij]
  · rw [inner_smul_right, hca, mul_one, inv_pow, Real.sq_sqrt (ht i).le,
      mul_inv_cancel₀ (ht i).ne']

/-! ### From the semidefinite form to the eigenvalue form -/

omit [Fintype V] in
/-- The cone of matrices `X + Y` with `X` positive semidefinite and `Y` vanishing at every
nonadjacent pair of vertices (in particular on the diagonal). -/
private def psdAddEdge (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {M | ∃ X Y : Matrix V V ℝ, X.PosSemidef ∧ (∀ i j, ¬G.Adj i j → Y i j = 0) ∧ X + Y = M}

omit [Fintype V] in
private theorem smul_mem_psdAddEdge {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ psdAddEdge G) {r : ℝ} (hr : 0 ≤ r) : r • M ∈ psdAddEdge G := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := hM
  exact ⟨r • X, r • Y, hX.smul hr, fun i j hij => by simp [hY i j hij], (smul_add r X Y).symm⟩

omit [Fintype V] in
private theorem add_mem_psdAddEdge {G : SimpleGraph V} {M M' : Matrix V V ℝ}
    (hM : M ∈ psdAddEdge G) (hM' : M' ∈ psdAddEdge G) : M + M' ∈ psdAddEdge G := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := hM
  obtain ⟨X', Y', hX', hY', rfl⟩ := hM'
  exact ⟨X + X', Y + Y', hX.add hX', fun i j hij => by simp [hY i j hij, hY' i j hij],
    add_add_add_comm X X' Y Y'⟩

omit [Fintype V] in
/-- The cone `psdAddEdge G` is closed. If `X k + Y k → M₀`, the diagonals of the `X k` converge,
since those of the `Y k` vanish; this bounds every entry of the positive semidefinite `X k`, so a
subsequence of the `X k` converges, and so does the same subsequence of the `Y k`. -/
private theorem isClosed_psdAddEdge [Finite V] (G : SimpleGraph V) :
    IsClosed (psdAddEdge G) := by
  have := Fintype.ofFinite V
  -- `Matrix V V ℝ` carries the product topology, which is first countable.
  have : FirstCountableTopology (Matrix V V ℝ) :=
    inferInstanceAs (FirstCountableTopology (V → V → ℝ))
  refine isSeqClosed_iff_isClosed.mp fun M M₀ hM hlim => ?_
  choose X Y hX hY hXY using hM
  have hdiag : ∀ k i, X k i i = M k i i := fun k i => by
    rw [← hXY k, Matrix.add_apply, hY k i i (G.loopless.irrefl i), add_zero]
  have hconv : Tendsto (fun k => (M k).diag) atTop (𝓝 M₀.diag) :=
    (continuous_id.matrix_diag.tendsto M₀).comp hlim
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hconv)
  have hbound : ∀ k i j, ‖X k i j‖ ≤ C := fun k =>
    (hX k).norm_le_of_norm_apply_self_le fun i => by
      rw [hdiag]
      exact (norm_le_pi_norm (M k).diag i).trans (hC _ ⟨k, rfl⟩)
  -- As `Matrix V V ℝ` carries the product topology of `V → V → ℝ`, a box of matrices with
  -- entries in `[-C, C]` is compact; its points are the matrices, as functions `V → V → ℝ`.
  have hK : IsCompact (X := Matrix V V ℝ) (Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Icc (-C) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨X₀, -, φ, hφ, hX₀⟩ :=
    hK.tendsto_subseq (x := X) fun k i _ j _ => abs_le.1 (hbound k i j)
  refine ⟨X₀, M₀ - X₀, isClosed_setOfPred_posSemidef.mem_of_tendsto hX₀
    (Eventually.of_forall fun k => hX (φ k)), fun i j hij => ?_, add_sub_cancel _ _⟩
  have hYlim : Tendsto (fun k => Y (φ k)) atTop (𝓝 (M₀ - X₀)) := by
    simp_rw [fun k => eq_sub_of_add_eq' (hXY k)]
    exact (hlim.comp hφ.tendsto_atTop).sub hX₀
  have h0 : ∀ k, Y (φ k) i j = 0 := fun k => hY _ i j hij
  exact tendsto_nhds_unique ((((continuous_apply j).comp (continuous_apply i)).tendsto _).comp
    hYlim) (tendsto_const_nhds.congr fun k => (h0 k).symm)

/-- A matrix outside the cone `psdAddEdge G` is separated from it by the entrywise pairing with
some matrix `B`. -/
private theorem exists_sum_sum_mul_neg_of_notMem_psdAddEdge {G : SimpleGraph V}
    {M₀ : Matrix V V ℝ} (hM₀ : M₀ ∉ psdAddEdge G) :
    ∃ B : Matrix V V ℝ, (∀ M ∈ psdAddEdge G, 0 ≤ ∑ i, ∑ j, M i j * B i j) ∧
      ∑ i, ∑ j, M₀ i j * B i j < 0 := by
  classical
  have hconvex : Convex ℝ (psdAddEdge G) := fun M hM M' hM' a b ha hb _ =>
    add_mem_psdAddEdge (smul_mem_psdAddEdge hM ha) (smul_mem_psdAddEdge hM' hb)
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hconvex (isClosed_psdAddEdge G) hM₀
  -- Since `psdAddEdge G` is a cone containing `0`, the functional `f` is nonnegative on it.
  have hu : u < 0 := by
    simpa using hfK 0 ⟨0, 0, PosSemidef.zero, fun _ _ _ => rfl, add_zero 0⟩
  have hfK0 : ∀ M ∈ psdAddEdge G, 0 ≤ f M := fun M hM => by
    by_contra! hneg
    have := hfK _ (smul_mem_psdAddEdge hM (div_nonneg_of_nonpos hu.le hneg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  -- `f` is the entrywise pairing with the matrix `B i j = f (single i j 1)`.
  have hf : ∀ M : Matrix V V ℝ, f M = ∑ i, ∑ j, M i j * f (single i j 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  refine ⟨of fun i j => f (single i j 1), fun M hM => ?_, ?_⟩
  · simpa only [of_apply, ← hf] using hfK0 M hM
  · simpa only [of_apply, ← hf] using hfu.trans hu

/-- A matrix `B` pairing nonnegatively with the cone `psdAddEdge G` has `B + Bᵀ` positive
semidefinite: the cone contains every positive semidefinite matrix `v vᵀ`. -/
private theorem posSemidef_add_transpose_of_forall_mem_psdAddEdge
    {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : ∀ M ∈ psdAddEdge G, 0 ≤ ∑ i, ∑ j, M i j * B i j) : (B + Bᵀ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp [add_comm]
  · have := hB _ ⟨vecMulVec v v, 0, posSemidef_vecMulVec_self v, fun _ _ _ => rfl, add_zero _⟩
    have hq : v ⬝ᵥ B *ᵥ v = ∑ i, ∑ j, vecMulVec v v i j * B i j := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [star_trivial, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, hq]
    linarith

/-- A matrix `B` pairing nonnegatively with the cone `psdAddEdge G` vanishes on the edges of `G`:
the cone contains both `single i j 1` and `single i j (-1)` for an edge `i ~ j`. -/
private theorem apply_eq_zero_of_forall_mem_psdAddEdge {G : SimpleGraph V}
    {B : Matrix V V ℝ} (hB : ∀ M ∈ psdAddEdge G, 0 ≤ ∑ i, ∑ j, M i j * B i j) {i j : V}
    (hij : G.Adj i j) : B i j = 0 := by
  classical
  have hsingle : ∀ c : ℝ, single i j c ∈ psdAddEdge G := fun c =>
    ⟨0, single i j c, PosSemidef.zero, fun i' j' h' => by
      rw [single_apply, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd hij h', zero_add _⟩
  have hpair : ∀ c : ℝ, ∑ i', ∑ j', single i j c i' j' * B i' j' = c * B i j := fun c => by
    simp [single_apply, ite_and, ite_mul]
  have h₁ := hB _ (hsingle 1)
  have h₂ := hB _ (hsingle (-1))
  rw [hpair] at h₁ h₂
  linarith

/-- **From the semidefinite form to the eigenvalue form.** If every positive semidefinite real
matrix `B` that vanishes on the edges of `G` satisfies `∑ i, ∑ j, B i j ≤ s * trace B`, then some
real matrix `A` with `A i j = 1` whenever `i` and `j` are not adjacent has `s • 1 - A` positive
semidefinite; for a nonempty vertex type, every eigenvalue of `A` is then at most `s`. -/
theorem exists_posSemidef_smul_one_sub_of_sum_sum_le [DecidableEq V] (G : SimpleGraph V)
    {s : ℝ} (hs : ∀ B : Matrix V V ℝ, B.PosSemidef → (∀ i j, G.Adj i j → B i j = 0) →
      ∑ i, ∑ j, B i j ≤ s * B.trace) :
    ∃ A : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → A i j = 1) ∧ (s • 1 - A).PosSemidef := by
  set J : Matrix V V ℝ := of fun _ _ => 1
  -- It suffices to write `s • 1 - J = X + Y`, with `X` positive semidefinite and `Y`
  -- supported on the edges.
  suffices h : s • 1 - J ∈ psdAddEdge G by
    obtain ⟨X, Y, hX, hY, hXY⟩ := h
    refine ⟨J + Y, fun i j hij => by simp [J, hY i j hij], ?_⟩
    rwa [show s • 1 - (J + Y) = X by rw [← sub_sub, ← hXY, add_sub_cancel_right]]
  -- Otherwise a separating `B` gives an admissible `B + Bᵀ` violating the bound.
  by_contra hJ
  obtain ⟨B, hBK, hBJ⟩ := exists_sum_sum_mul_neg_of_notMem_psdAddEdge hJ
  have key := hs _ (posSemidef_add_transpose_of_forall_mem_psdAddEdge hBK) fun i j hij => by
    simp [apply_eq_zero_of_forall_mem_psdAddEdge hBK hij,
      apply_eq_zero_of_forall_mem_psdAddEdge hBK hij.symm]
  have hval : ∑ i, ∑ j, (s • 1 - J) i j * B i j = s * B.trace - ∑ i, ∑ j, B i j := by
    simp [J, Matrix.one_apply, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum, trace]
  have hsum : ∑ i, ∑ j, (B + Bᵀ) i j = 2 * ∑ i, ∑ j, B i j := by
    simp only [Matrix.add_apply, transpose_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => B j i)]
    ring
  rw [hsum, trace_add, trace_transpose] at key
  linarith

end SimpleGraph
