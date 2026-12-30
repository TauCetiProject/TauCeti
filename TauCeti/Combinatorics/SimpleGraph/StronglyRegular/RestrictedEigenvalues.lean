/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

/-!
# Restricted eigenvalues and strongly regular graphs

A restricted eigenvalue of a graph is an eigenvalue of its adjacency matrix `A` with an
eigenvector whose entries sum to zero. For a regular graph of degree `k` these are the eigenvalues
of `A` on the orthogonal complement of the all-ones vector, and the spectrum of `A` consists of
`k` and the restricted eigenvalues.

For a regular graph, all restricted eigenvalues lie in `{r, s}` exactly when `(A - r I)(A - s I)`
is a multiple of the all-ones matrix `J`, which is the strongly regular equation. If moreover the
graph is neither complete nor edgeless, then both `r` and `s` are restricted eigenvalues: some
vertex `z` is adjacent to a vertex `x` and not to a vertex `y ≠ z`, so `(A - s I)(e_x - e_y)` has
the entry `1` at `z`, and it is an eigenvector for `r` whose entries sum to zero.

## Main results

* `SimpleGraph.IsRegularOfDegree.restrictedEigenvalues_subset_pair_iff`: the restricted
  eigenvalues lie in `{r, s}` exactly when `(A - r I)(A - s I)` is a multiple of `J`.
* `SimpleGraph.restrictedEigenvalues_eq_pair_of_mul_eq_smul`: in that case, if the graph is
  neither complete nor edgeless, the restricted eigenvalues are exactly `r` and `s`.
* `SimpleGraph.IsSRGWith.restrictedEigenvalues_eq`: the restricted eigenvalues of a strongly
  regular graph that is neither complete nor edgeless are the two roots of
  `x² - (ℓ - μ) x - (k - μ)`.
* `SimpleGraph.IsSRGWith.spectrum_adjMatrix`: a strongly regular graph that is neither complete
  nor edgeless has spectrum exactly `{k, r, s}`.
* `SimpleGraph.exists_isSRGWith_iff_ncard_restrictedEigenvalues`: a regular graph that is neither
  complete nor edgeless is strongly regular exactly when it has two restricted eigenvalues.
* `SimpleGraph.exists_isSRGWith_of_card_toFinset_adjSpectrum`: a connected regular graph with
  exactly three distinct eigenvalues is strongly regular.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Theorem 9.1.2 and § 9.1.3, p. 117.
* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics (2018),
  Theorem 8.11, pp. 76–77.

The proof that restricted eigenvalues in `{r, s}` give the strongly regular equation, and the
proof for three eigenvalues, are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>),
`ASGT/StronglyRegularGraphsAndDesigns/ProjectionSpectrum.lean` and `Basic.lean`.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} {r s : ℝ}

variable [DecidableEq V]

/-! ### Two restricted eigenvalues -/

/-- If the restricted eigenvalues of a regular graph lie in `{r, s}`, then `(A - r I)(A - s I)`
vanishes on the vectors `n u - J u`. -/
private theorem IsRegularOfDegree.sub_mul_sub_mul_eq_zero (hk : G.IsRegularOfDegree k)
    (h : G.restrictedEigenvalues ⊆ {r, s}) :
    ((G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1)) *
      ((Fintype.card V : ℝ) • 1 - Matrix.of fun _ _ ↦ (1 : ℝ)) = 0 := by
  set Q : Matrix V V ℝ := (Fintype.card V : ℝ) • 1 - Matrix.of fun _ _ ↦ (1 : ℝ) with hQ
  have hH := G.isHermitian_adjMatrix ℝ
  have hAQ : G.adjMatrix ℝ * Q = Q * G.adjMatrix ℝ := by
    simp [hQ, mul_sub, sub_mul, hk.adjMatrix_mul_of_one, hk.of_one_mul_adjMatrix]
  -- It suffices to check an orthonormal basis of eigenvectors `u` of `A`.
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  suffices hU : ((G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) * Q) * U = 0 by
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa only [Matrix.mul_assoc, hUU, Matrix.mul_one, Matrix.zero_mul] using
      congrArg (· * star U) hU
  ext x y
  let u : V → ℝ := hH.eigenvectorBasis y
  -- `Q u` is zero or an eigenvector whose entries sum to zero.
  have hA : G.adjMatrix ℝ *ᵥ (Q *ᵥ u) = hH.eigenvalues y • (Q *ᵥ u) := by
    rw [mulVec_mulVec, hAQ, ← mulVec_mulVec, hH.mulVec_eigenvectorBasis y, mulVec_smul]
  have hsum : ∑ x, (Q *ᵥ u) x = 0 := by
    simp [hQ, sub_mulVec, smul_mulVec, of_const_mulVec, ← mul_sum]
  have hzero : ((G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) * Q) *ᵥ u = 0 := by
    rw [← mulVec_mulVec, sub_mul_sub_mulVec hA]
    by_cases hu : Q *ᵥ u = 0
    · rw [hu, smul_zero]
    · rcases h (mem_restrictedEigenvalues_iff.2 ⟨_, hu, hsum, hA⟩) with h | h
      · rw [h, sub_self, zero_mul, zero_smul]
      · rw [Set.mem_singleton_iff.1 h, sub_self, mul_zero, zero_smul]
  exact congrFun hzero x

/-- **The restricted eigenvalues of a regular graph lie in `{r, s}` exactly when
`(A - r I)(A - s I)` is a multiple of the all-ones matrix.** -/
theorem IsRegularOfDegree.restrictedEigenvalues_subset_pair_iff (hk : G.IsRegularOfDegree k) :
    G.restrictedEigenvalues ⊆ {r, s} ↔ ∃ c : ℝ,
      (G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) =
        c • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, Subsingleton.elim _ _⟩
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine ⟨(Fintype.card V : ℝ)⁻¹ * ((k - s) * (k - r)), ?_⟩
    have hM := hk.sub_mul_sub_mul_eq_zero h
    rw [mul_sub, sub_eq_zero, mul_smul_comm, Matrix.mul_one] at hM
    rw [mul_smul, eq_inv_smul_iff₀ hn, hM]
    simp only [Matrix.mul_assoc, sub_mul, hk.adjMatrix_mul_of_one, smul_mul_assoc, Matrix.one_mul,
      ← sub_smul, mul_smul_comm, smul_smul]
    module
  · rintro ⟨c, hc⟩ θ hθ
    obtain ⟨u, hu, hsum, hA⟩ := mem_restrictedEigenvalues_iff.1 hθ
    have h := sub_mul_sub_mulVec (r := r) (s := s) hA
    rw [hc, smul_mulVec, of_const_mulVec, one_mul, hsum] at h
    have h0 : ((θ - r) * (θ - s)) • u = 0 := by
      rw [← h]
      ext
      simp
    simpa [hu, sub_eq_zero] using h0

/-- If `(A - r I)(A - s I)` is a multiple of `J`, then `A²` is a linear combination of `A`, `I` and
`J`, so the graph is strongly regular. -/
private theorem exists_isSRGWith_of_mul_eq_smul {c : ℝ}
    (h : (G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) = c • Matrix.of (fun _ _ ↦ (1 : ℝ))) :
    ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  refine exists_isSRGWith_iff_exists_adjMatrix_sq_eq.2 ⟨r + s, -(r * s), c, ?_⟩
  rw [← h, sq, sub_smul_one_mul_sub_smul_one]
  module

/-- If `(A - r I)(A - s I)` is a multiple of `J` for a graph that is neither complete nor edgeless,
then `r` is a restricted eigenvalue. -/
private theorem mem_restrictedEigenvalues_of_mul_eq_smul (htop : G ≠ ⊤) (hbot : G ≠ ⊥) {c : ℝ}
    (h : (G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) = c • Matrix.of (fun _ _ ↦ (1 : ℝ))) :
    r ∈ G.restrictedEigenvalues := by
  -- The graph is regular, since it is strongly regular.
  obtain ⟨k, _, _, hG⟩ := exists_isSRGWith_of_mul_eq_smul h
  have hk := hG.regular
  -- Some vertex `z` has a neighbour `x` and a nonneighbour `y ≠ z`.
  obtain ⟨z, y, hzy, hnzy⟩ := ne_top_iff_exists_not_adj.1 htop
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hbot
  obtain ⟨x, hzx⟩ : ∃ x, G.Adj z x := by
    rw [← G.degree_pos_iff_exists_adj z, hk z, ← hk a, G.degree_pos_iff_exists_adj a]
    exact ⟨b, hab⟩
  let w : V → ℝ := Pi.single x 1 - Pi.single y 1
  have hw : ∑ v, w v = 0 := by simp [w]
  apply mem_restrictedEigenvalues_iff.2
  refine ⟨(G.adjMatrix ℝ - s • 1) *ᵥ w, fun h0 ↦ ?_, ?_, ?_⟩
  · have hz := congrFun h0 z
    simp [w, mulVec_sub, hzx, hnzy, hzx.ne, hzy] at hz
  · simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sum_sub_distrib, hk.sum_adjMatrix_mulVec, ← mul_sum, hw, mul_zero, sub_self]
  · have h1 := congrArg (· *ᵥ w) h
    simp only [← mulVec_mulVec, smul_mulVec, of_const_mulVec, one_mul, hw] at h1
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at h1
    rw [h1]
    ext
    simp

/-- If `(A - r I)(A - s I)` is a multiple of the all-ones matrix for a graph that is neither
complete nor edgeless, then its restricted eigenvalues are exactly `r` and `s`. Such a graph is
regular. -/
theorem restrictedEigenvalues_eq_pair_of_mul_eq_smul (htop : G ≠ ⊤) (hbot : G ≠ ⊥) {c : ℝ}
    (h : (G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) = c • Matrix.of (fun _ _ ↦ (1 : ℝ))) :
    G.restrictedEigenvalues = {r, s} := by
  obtain ⟨k, _, _, hG⟩ := exists_isSRGWith_of_mul_eq_smul h
  have hk := hG.regular
  refine (hk.restrictedEigenvalues_subset_pair_iff.2 ⟨c, h⟩).antisymm
    (Set.pair_subset (mem_restrictedEigenvalues_of_mul_eq_smul htop hbot h)
      (mem_restrictedEigenvalues_of_mul_eq_smul (s := r) (c := c) htop hbot ?_))
  rw [← h, sub_smul_one_mul_sub_smul_one, sub_smul_one_mul_sub_smul_one, add_comm s r, mul_comm s r]

/-! ### Strongly regular graphs -/

omit [DecidableEq V] in
/-- **The restricted eigenvalues of a strongly regular graph** that is neither complete nor
edgeless are the two roots `r > s` of `x² - (ℓ - μ) x - (k - μ)`
(`SimpleGraph.IsSRGWith.srgEigenvalueS_lt_srgEigenvalueR`). -/
theorem IsSRGWith.restrictedEigenvalues_eq (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    G.restrictedEigenvalues = {srgEigenvalueR k ℓ μ, srgEigenvalueS k ℓ μ} := by
  classical
  exact restrictedEigenvalues_eq_pair_of_mul_eq_smul htop hbot <|
    h.adjMatrix_sub_srgEigenvalueR_mul_sub_srgEigenvalueS
      (srgDiscriminant_nonneg (h.le_of_ne_top htop))

/-- **The spectrum of a strongly regular graph.** A strongly regular graph with parameters
`(n, k, ℓ, μ)` that is neither complete nor edgeless has exactly the eigenvalues `k`,
`r = srgEigenvalueR k ℓ μ` and `s = srgEigenvalueS k ℓ μ`. When moreover `0 < μ`, these three
eigenvalues are distinct: `s < r < k` (`IsSRGWith.srgEigenvalueS_lt_srgEigenvalueR`,
`IsSRGWith.srgEigenvalueR_lt`). -/
theorem IsSRGWith.spectrum_adjMatrix (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    spectrum ℝ (G.adjMatrix ℝ) = {(k : ℝ), srgEigenvalueR k ℓ μ, srgEigenvalueS k ℓ μ} := by
  obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
  have : Nonempty V := ⟨v⟩
  rw [h.regular.spectrum_adjMatrix_eq_insert, h.restrictedEigenvalues_eq htop hbot]

/-- The smaller restricted root is the least adjacency eigenvalue of a noncomplete
strongly regular graph. -/
theorem IsSRGWith.smallestEigenvalue_eq [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    (htop : G ≠ ⊤) : G.smallestEigenvalue = srgEigenvalueS k ℓ μ := by
  by_cases hbot : G = ⊥
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun hk ↦ h.ne_bot_of_pos v hk hbot
    obtain rfl : μ = 0 := Nat.eq_zero_of_le_zero (h.le_of_ne_top htop)
    subst G
    simp only [srgEigenvalueS_def, srgDiscriminant_def, Nat.cast_zero, sub_zero, mul_zero,
      add_zero, Real.sqrt_sq (Nat.cast_nonneg ℓ), sub_self, zero_div]
    exact smallestEigenvalue_bot
  have hmem (x : ℝ) : x ∈ G.adjSpectrum ↔
      x = k ∨ x = srgEigenvalueR k ℓ μ ∨ x = srgEigenvalueS k ℓ μ := by
    rw [mem_adjSpectrum_iff, h.spectrum_adjMatrix htop hbot]
    simp
  refine G.smallestEigenvalue_eq_of_isLeast ⟨(hmem _).2 (.inr (.inr rfl)), fun x hx ↦ ?_⟩
  rcases (hmem x).1 hx with rfl | rfl | rfl
  · exact (srgEigenvalueS_lt (h.lt_of_ne_bot hbot)).le
  · exact (h.srgEigenvalueS_lt_srgEigenvalueR htop hbot).le
  · exact le_rfl

omit [DecidableEq V] in
/-- A regular graph with at most two restricted eigenvalues is strongly regular. -/
theorem IsRegularOfDegree.exists_isSRGWith_of_restrictedEigenvalues_subset
    (hk : G.IsRegularOfDegree k) (h : G.restrictedEigenvalues ⊆ {r, s}) :
    ∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
  · exact ⟨0, 0, rfl, hk, fun v ↦ hV.elim v, fun v ↦ hV.elim v⟩
  obtain ⟨c, hc⟩ := hk.restrictedEigenvalues_subset_pair_iff.1 h
  obtain ⟨d, ℓ, μ, hG⟩ := exists_isSRGWith_of_mul_eq_smul hc
  obtain rfl : d = k := (hG.regular x).symm.trans (hk x)
  exact ⟨ℓ, μ, hG⟩

omit [DecidableEq V] in
/-- **The spectral characterization of strongly regular graphs.** A regular graph that is neither
complete nor edgeless is strongly regular exactly when it has two restricted eigenvalues. -/
theorem exists_isSRGWith_iff_ncard_restrictedEigenvalues (hk : G.IsRegularOfDegree k)
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    (∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ) ↔ G.restrictedEigenvalues.ncard = 2 := by
  refine ⟨fun ⟨ℓ, μ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [h.restrictedEigenvalues_eq htop hbot,
      Set.ncard_pair (h.srgEigenvalueS_lt_srgEigenvalueR htop hbot).ne']
  · obtain ⟨r, s, -, hrs⟩ := Set.ncard_eq_two.1 h
    exact hk.exists_isSRGWith_of_restrictedEigenvalues_subset hrs.subset

/-- **Three eigenvalues.** A connected regular graph with exactly three distinct adjacency
eigenvalues is strongly regular. -/
theorem exists_isSRGWith_of_card_toFinset_adjSpectrum (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) (h3 : G.adjSpectrum.toFinset.card = 3) :
    ∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  have := hc.nonempty
  have hspec : (G.adjSpectrum.toFinset : Set ℝ) = insert (k : ℝ) G.restrictedEigenvalues := by
    ext θ
    rw [← hk.spectrum_adjMatrix_eq_insert, mem_coe, Multiset.mem_toFinset, mem_adjSpectrum_iff]
  have hfin : G.restrictedEigenvalues.Finite :=
    (G.adjSpectrum.toFinset.finite_toSet).subset (hspec ▸ Set.subset_insert _ _)
  have hcard : G.restrictedEigenvalues.ncard = 2 := by
    have h := Set.ncard_insert_of_notMem (hc.natCast_notMem_restrictedEigenvalues hk) hfin
    rw [← hspec, Set.ncard_coe_finset, h3] at h
    omega
  obtain ⟨r, s, -, hrs⟩ := Set.ncard_eq_two.1 hcard
  exact hk.exists_isSRGWith_of_restrictedEigenvalues_subset hrs.subset

end SimpleGraph
