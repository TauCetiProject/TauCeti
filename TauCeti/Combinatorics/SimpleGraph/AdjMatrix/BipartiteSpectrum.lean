/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.TriangleEquality
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.Analysis.Matrix.MulVecNorm

/-!
# Bipartite graphs and symmetric spectra

Negating a bipartite graph's adjacency matrix preserves its characteristic polynomial over
any commutative ring, and so does negating any matrix supported on the edges
(`SimpleGraph.IsBipartite.charpoly_neg_of_forall_not_adj`), such as a signed adjacency matrix.
So the roots of the characteristic polynomial of such a matrix, and its spectrum, are symmetric
about `0` (`SimpleGraph.IsBipartite.isRoot_charpoly_neg_iff_of_forall_not_adj`,
`SimpleGraph.IsBipartite.neg_mem_spectrum_of_forall_not_adj`).
In characteristic zero the equality for the adjacency matrix also detects bipartiteness, since
traces of odd powers count closed walks of odd length. Over the reals this is equivalent to
equality of the root multiplicities at opposite eigenvalues.

For a connected graph, bipartiteness is also detected by the Perron root: if `r` is the Perron
root of the adjacency matrix, with a strictly positive eigenvector, then the graph is bipartite
if and only if `-r` is an eigenvalue (`SimpleGraph.isBipartite_iff_neg_mem_spectrum`).
Equivalently, a connected graph is bipartite exactly when its smallest adjacency eigenvalue
`θₙ` is `-θ₁`
(`SimpleGraph.Connected.isBipartite_iff_smallestEigenvalue_eq_neg_largestEigenvalue`); for a
connected `k`-regular graph, exactly when `θₙ = -k`
(`SimpleGraph.Connected.isBipartite_iff_smallestEigenvalue_eq`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Proposition 3.4.1.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, Theorem 3.2.4,
  p. 56.
* Axiom Math, [`CFSG-applications`, `nonempty_coloring`](https://github.com/AxiomMath/CFSG-applications/blob/3e9c51c6670343c4a740818fa1027f5fe3252b7b/conditional/CFSGOutside/VanDamHaemers/Facts.lean#L85-L111).
  The converse uses the odd closed-walk argument from this special case, with traces deduced
  from equality of characteristic polynomials.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- The sign diagonal of a bipartition squares to the identity and conjugates every matrix
supported on the edges to its negative. -/
private lemma IsBipartite.exists_mul_mul_eq_neg (h : G.IsBipartite) {R : Type*} [CommRing R]
    {M : Matrix V V R} (hM : ∀ v w, ¬G.Adj v w → M v w = 0) :
    ∃ D : Matrix V V R, D * D = 1 ∧ D * M * D = -M := by
  obtain ⟨ε, hε, -⟩ := h.exists_sign (R := ℤˣ)
  let D : Matrix V V R := diagonal fun v ↦ (ε v : R)
  have hD : D * D = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hanti : D * M = -(M * D) := diagonal_mul_eq_neg_mul_diagonal_of_forall_not_adj
    (fun v w hvw ↦ by simp [hε hvw]) hM fun _ _ ↦ Commute.all _ _
  exact ⟨D, hD, by rw [hanti, Matrix.neg_mul, mul_assoc, hD, mul_one]⟩

omit [DecidableRel G.Adj] in
/-- For a bipartite graph, a square matrix supported on the edges, for instance a weighted or
signed adjacency matrix, and its negative have the same characteristic polynomial over any
commutative ring. -/
theorem IsBipartite.charpoly_neg_of_forall_not_adj (h : G.IsBipartite) {R : Type*} [CommRing R]
    {M : Matrix V V R} (hM : ∀ v w, ¬G.Adj v w → M v w = 0) : (-M).charpoly = M.charpoly := by
  obtain ⟨D, hD, hconj⟩ := h.exists_mul_mul_eq_neg hM
  rw [← hconj, charpoly_mul_comm, ← mul_assoc, hD, one_mul]

omit [DecidableRel G.Adj] in
/-- For a bipartite graph, the roots of the characteristic polynomial of a square matrix supported
on the edges, over any commutative ring, are symmetric about `0`. -/
theorem IsBipartite.isRoot_charpoly_neg_iff_of_forall_not_adj (h : G.IsBipartite) {R : Type*}
    [CommRing R] {M : Matrix V V R} (hM : ∀ v w, ¬G.Adj v w → M v w = 0) {x : R} :
    M.charpoly.IsRoot (-x) ↔ M.charpoly.IsRoot x := by
  rw [IsRoot.def, IsRoot.def]
  nth_rw 2 [← h.charpoly_neg_of_forall_not_adj hM]
  rw [charpoly_neg, eval_mul, eval_comp]
  simp [((isUnit_neg_one (α := R)).pow _).mul_right_eq_zero]

omit [DecidableRel G.Adj] in
/-- For a bipartite graph, the spectrum of a square matrix supported on the edges, over any
commutative ring, is symmetric: if `μ` is in the spectrum then so is `-μ`. Conjugation by the sign
diagonal of a bipartition sends the matrix to its negative, and conjugation preserves the
spectrum. -/
theorem IsBipartite.neg_mem_spectrum_of_forall_not_adj (h : G.IsBipartite) {R : Type*} [CommRing R]
    {M : Matrix V V R} (hM : ∀ v w, ¬G.Adj v w → M v w = 0) {μ : R} (hμ : μ ∈ spectrum R M) :
    -μ ∈ spectrum R M := by
  obtain ⟨D, hD, hconj⟩ := h.exists_mul_mul_eq_neg hM
  let u : (Matrix V V R)ˣ := ⟨D, D, hD, hD⟩
  have hu : u * M * (u⁻¹ : (Matrix V V R)ˣ) = -M := by
    rw [Units.inv_mk, Units.val_mk]
    exact hconj
  rw [← spectrum.units_conjugate (u := u), hu, ← spectrum.neg_eq]
  exact Set.neg_mem_neg.2 hμ

/-- For a bipartite graph the adjacency matrix and its negative have the same characteristic
polynomial over any commutative ring. -/
theorem IsBipartite.charpoly_neg_adjMatrix (h : G.IsBipartite) (R : Type*) [CommRing R] :
    (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly :=
  h.charpoly_neg_of_forall_not_adj fun v w hvw ↦ by simp [adjMatrix_apply, hvw]

/-- Over a characteristic-zero commutative ring, the adjacency matrix has the same
characteristic polynomial as its negative exactly for bipartite graphs. -/
theorem isBipartite_iff_charpoly_neg_adjMatrix (R : Type*) [CommRing R] [CharZero R] :
    G.IsBipartite ↔ (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly := by
  refine ⟨(·.charpoly_neg_adjMatrix R), fun h ↦ ?_⟩
  rw [isBipartite_iff_forall_walk_even_length]
  intro v w
  by_contra heven
  have hodd := Nat.not_even_iff_odd.mp heven
  have htrace := trace_pow_eq_of_charpoly_eq h w.length
  rw [hodd.neg_pow, trace_neg, trace] at htrace
  simp only [Matrix.diag, adjMatrix_pow_apply_eq_card_walk, ← Nat.cast_sum] at htrace
  let total := ∑ u : V, Fintype.card {p : G.Walk u u // p.length = w.length}
  have hadd : ((total + total : ℕ) : R) = 0 := by
    rw [Nat.cast_add]
    exact neg_eq_iff_add_eq_zero.mp htrace
  have hzero := Nat.cast_eq_zero.mp hadd
  have hpos : 0 < Fintype.card {p : G.Walk v v // p.length = w.length} :=
    Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
  have hle : Fintype.card {p : G.Walk v v // p.length = w.length} ≤ total :=
    single_le_sum (f := fun u ↦ Fintype.card {p : G.Walk u u // p.length = w.length})
      (fun u _ ↦ Nat.zero_le _) (mem_univ v)
  omega

/-- A finite simple graph is bipartite if and only if opposite roots of its real adjacency
characteristic polynomial have equal multiplicity. -/
theorem isBipartite_iff_rootMultiplicity_neg :
    G.IsBipartite ↔ ∀ μ : ℝ,
      Polynomial.rootMultiplicity (-μ) (G.adjMatrix ℝ).charpoly =
        Polynomial.rootMultiplicity μ (G.adjMatrix ℝ).charpoly := by
  rw [isBipartite_iff_charpoly_neg_adjMatrix ℝ]
  exact charpoly_neg_eq_iff_rootMultiplicity_neg _
    (isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).splits_charpoly

/-- For a bipartite graph the adjacency spectrum over any commutative ring is symmetric: if
`μ` is an eigenvalue then so is `-μ`. -/
theorem IsBipartite.neg_mem_spectrum_adjMatrix (h : G.IsBipartite) {K : Type*} [CommRing K] {μ : K}
    (hμ : μ ∈ spectrum K (G.adjMatrix K)) : -μ ∈ spectrum K (G.adjMatrix K) :=
  h.neg_mem_spectrum_of_forall_not_adj (fun v w hvw ↦ by simp [adjMatrix_apply, hvw]) hμ

omit [DecidableEq V] in
/-- Row form of an eigenvector equation: `A *ᵥ z = μ • z` says each row sum over the
neighbours equals `μ * z v`. -/
private lemma sum_neighborFinset_eq_of_mulVec_eq_smul {μ : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = μ • z) (v : V) :
    ∑ w ∈ G.neighborFinset v, z w = μ * z v := by
  classical
  have h := congrFun hz v
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h

omit [DecidableEq V] in
/-- The row sum of `|z|` is nonnegative, so `r * |z v| ≥ 0` wherever
`A *ᵥ |z| = r • |z|`. -/
private lemma nonneg_mul_abs_of_adjMatrix_mulVec_abs_eq {r : ℝ} {z : V → ℝ}
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|)) (v : V) :
    0 ≤ r * |z v| :=
  (sum_neighborFinset_eq_of_mulVec_eq_smul hAy v) ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq V] in
/-- Equality in the triangle inequality on a row forces one sign: all values of
`z` on the neighbours of `v` are nonnegative, or all are nonpositive. -/
private lemma sign_same_of_adjMatrix_mulVec_abs_eq {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z)
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|)) (v : V) :
    (∀ u ∈ G.neighborFinset v, 0 ≤ z u) ∨ (∀ u ∈ G.neighborFinset v, z u ≤ 0) := by
  classical
  have habs : ∑ u ∈ G.neighborFinset v, |z u|
      = |∑ u ∈ G.neighborFinset v, z u| := by
    have h1 : ∑ u ∈ G.neighborFinset v, |z u| = r * |z v| :=
      sum_neighborFinset_eq_of_mulVec_eq_smul hAy v
    have hnn : 0 ≤ r * |z v| := nonneg_mul_abs_of_adjMatrix_mulVec_abs_eq hAy v
    have hr' : r * |z v| = |r| * |z v| := by rw [← abs_of_nonneg hnn, abs_mul, abs_abs]
    rw [h1, sum_neighborFinset_eq_of_mulVec_eq_smul hz v, hr']
    simp only [abs_neg, abs_mul]
  obtain ⟨c, hc⟩ := (norm_sum_eq_iff_exists_smul (s := G.neighborFinset v) (v := z)).1
    (by simp only [Real.norm_eq_abs]; exact habs.symm)
  rcases le_total 0 c with hc0 | hc0
  · left
    intro u hu
    rw [hc u hu, smul_eq_mul]
    exact mul_nonneg (norm_nonneg _) hc0
  · right
    intro u hu
    rw [hc u hu, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hc0

omit [DecidableEq V] in
/-- Adjacent vertices carry opposite signs: the common sign on the row of `v`
cannot agree with `z v` itself, since the row sum equals `-r * z v`. -/
private lemma sign_opposite_of_adj {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z)
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|))
    {v w : V} (hvw : G.Adj v w) :
    (0 < z v ↔ z w < 0) := by
  classical
  by_cases hw0 : z w = 0
  · have hv0 : z v = 0 := by
      have hsum0 : ∑ u ∈ G.neighborFinset w, |z u| = 0 := by
        rw [sum_neighborFinset_eq_of_mulVec_eq_smul hAy w, hw0, abs_zero, mul_zero]
      have hv_mem : v ∈ G.neighborFinset w := by rw [mem_neighborFinset]; exact hvw.symm
      exact abs_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 hsum0 v hv_mem)
    simp [hw0, hv0]
  have hw_mem : w ∈ G.neighborFinset v := by rw [mem_neighborFinset]; exact hvw
  have hzrow : ∑ u ∈ G.neighborFinset v, z u = -r * z v :=
    sum_neighborFinset_eq_of_mulVec_eq_smul hz v
  have hnn : 0 ≤ r * |z v| := nonneg_mul_abs_of_adjMatrix_mulVec_abs_eq hAy v
  rcases sign_same_of_adjMatrix_mulVec_abs_eq hz hAy v with h | h
  · constructor
    · intro hvpos
      exfalso
      have hzw' : 0 < z w := lt_of_le_of_ne (h w hw_mem) (Ne.symm hw0)
      have hsum_pos : 0 < ∑ u ∈ G.neighborFinset v, z u :=
        Finset.sum_pos' (fun u hu ↦ h u hu) ⟨w, hw_mem, hzw'⟩
      rw [hzrow] at hsum_pos
      rw [abs_of_pos hvpos] at hnn
      linarith
    · intro hwneg
      exact absurd (h w hw_mem) (not_le.2 hwneg)
  · constructor
    · intro _
      exact lt_of_le_of_ne (h w hw_mem) hw0
    · intro hwneg
      have hsum_neg : ∑ u ∈ G.neighborFinset v, z u < 0 :=
        Finset.sum_neg' h ⟨w, hw_mem, hwneg⟩
      rw [hzrow] at hsum_neg
      by_contra hv
      push Not at hv
      rw [abs_of_nonpos hv] at hnn
      linarith

/-- **Bipartite iff `-r` is an eigenvalue**: a connected graph whose adjacency matrix has
Perron root `r`, with a strictly positive eigenvector `x`, is bipartite if and only if `-r`
is an adjacency eigenvalue. -/
theorem isBipartite_iff_neg_mem_spectrum (hG : G.Connected) {r : ℝ} {x : V → ℝ}
    (hx : ∀ v, 0 < x v) (hAx : G.adjMatrix ℝ *ᵥ x = r • x) :
    G.IsBipartite ↔ -r ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro hb
    have hx0 : x ≠ 0 := fun h ↦ (hx (Classical.arbitrary V)).ne' (congrFun h _)
    exact hb.neg_mem_spectrum_adjMatrix (K := ℝ)
      (mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨x, hx0, hAx⟩)
  · intro hspec
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨Coloring.mk (fun _ ↦ 0) fun {v w} hvw ↦ absurd (Subsingleton.elim v w) hvw.ne⟩
    · obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hspec
      have hA := (isIrreducible_adjMatrix_iff (R := ℝ)).2 hG
      have hle : r • (fun v ↦ |z v|) ≤ G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) := by
        have h := Matrix.norm_smul_le_mulVec_norm_of_norm_le (A := G.adjMatrix ℝ)
          (B := G.adjMatrix ℝ) (μ := -r) (z := z) (fun i j ↦ by
            rw [Real.norm_eq_abs]
            by_cases hij : G.Adj i j <;> simp [adjMatrix_apply, hij]) hz
        intro v
        have hv := h v
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_neg] at hv ⊢
        exact (mul_le_mul_of_nonneg_right (le_abs_self r) (abs_nonneg _)).trans hv
      have hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|) :=
        hA.mulVec_eq_smul_of_smul_le_mulVec hx hAx hle
      have hy0 : (fun v ↦ |z v|) ≠ 0 := by
        intro h
        apply hz0
        funext v
        have hv := congrFun h v
        simp only [Pi.zero_apply] at hv ⊢
        exact abs_eq_zero.1 hv
      have hpos : ∀ v, 0 < |z v| :=
        (hG.eigenvalue_eq_of_nonneg (fun v ↦ abs_nonneg _) hy0 hAy).2
      have hz0' : ∀ v, z v ≠ 0 := fun v ↦ abs_pos.1 (hpos v)
      refine ⟨Coloring.mk (fun v ↦ if 0 < z v then (0 : Fin 2) else 1) ?_⟩
      intro v w hvw
      rcases lt_trichotomy (z v) 0 with hv | hv | hv
      · have hw : 0 < z w := (sign_opposite_of_adj hz hAy hvw.symm).2 hv
        rw [ite_eq_right (not_lt.2 hv.le), ite_eq_left hw]
        decide
      · exact absurd hv (hz0' v)
      · have hw : z w < 0 := (sign_opposite_of_adj hz hAy hvw).1 hv
        rw [ite_eq_left hv, ite_eq_right (not_lt.2 hw.le)]
        decide

/-- **Connected bipartite graphs and the smallest eigenvalue.** A connected graph is bipartite
exactly when its smallest adjacency eigenvalue `θₙ` is the negative of its largest one `θ₁`. -/
theorem Connected.isBipartite_iff_smallestEigenvalue_eq_neg_largestEigenvalue [Nonempty V]
    (hG : G.Connected) :
    G.IsBipartite ↔ G.smallestEigenvalue = -G.largestEigenvalue := by
  obtain ⟨-, v, hv, hAv⟩ := hG.perronFrobenius
  rw [isBipartite_iff_neg_mem_spectrum hG hv hAv, ← mem_adjSpectrum_iff, adjSpectrum_def,
    Multiset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ le_antisymm (hi ▸ G.smallestEigenvalue_le_adjEigenvalues i)
      G.neg_largestEigenvalue_le_smallestEigenvalue,
    fun h ↦ ⟨_, mem_univ_val _, G.smallestEigenvalue_def.symm.trans h⟩⟩

/-- **Connected regular bipartite graphs.** A connected `k`-regular graph is bipartite exactly
when its smallest adjacency eigenvalue `θₙ` is `-k`. -/
theorem Connected.isBipartite_iff_smallestEigenvalue_eq [Nonempty V] (hG : G.Connected) {k : ℕ}
    (hk : G.IsRegularOfDegree k) : G.IsBipartite ↔ G.smallestEigenvalue = -k := by
  rw [hG.isBipartite_iff_smallestEigenvalue_eq_neg_largestEigenvalue, hk.largestEigenvalue_eq]

end SimpleGraph
