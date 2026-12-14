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
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Irreducible
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Bipartite graphs and symmetric spectra

Negating a bipartite graph's adjacency matrix preserves its characteristic polynomial over
any commutative ring. In characteristic zero the polynomial equality also detects
bipartiteness, since traces of odd powers count closed walks of odd length. Over the reals
this is equivalent to equality of the root multiplicities at opposite eigenvalues.

For a connected graph, bipartiteness is also detected by the Perron root: if `r` is the Perron
root of the adjacency matrix, with a strictly positive eigenvector, then the graph is bipartite
if and only if `-r` is an eigenvalue (`SimpleGraph.isBipartite_iff_neg_mem_spectrum`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Proposition 3.4.1.
* Axiom Math, [`CFSG-applications`, `nonempty_coloring`](https://github.com/AxiomMath/CFSG-applications/blob/3e9c51c6670343c4a740818fa1027f5fe3252b7b/conditional/CFSGOutside/VanDamHaemers/Facts.lean#L85-L111).
  The converse uses the odd closed-walk argument from this special case, with traces deduced
  from equality of characteristic polynomials.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For a bipartite graph the adjacency matrix and its negative have the same characteristic
polynomial over any commutative ring. -/
theorem IsBipartite.charpoly_neg_adjMatrix (h : G.IsBipartite) (R : Type*) [CommRing R] :
    (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly := by
  obtain ⟨ε, hε, -⟩ := h.exists_sign (R := ℤˣ)
  let D : Matrix V V R := diagonal fun v ↦ (ε v : R)
  have hD : D * D = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hconj : D * G.adjMatrix R * D = -G.adjMatrix R := by
    rw [G.diagonal_mul_adjMatrix_eq_neg_adjMatrix_mul_diagonal fun v w hvw ↦ by
        rw [hε hvw, Units.val_neg, Int.cast_neg],
      Matrix.neg_mul, mul_assoc, hD, mul_one]
  rw [← hconj, charpoly_mul_comm, ← mul_assoc, hD, one_mul]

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
`μ` is an eigenvalue then so is `-μ`. Conjugation by the sign diagonal of a bipartition sends
the adjacency matrix to its negative, and conjugation preserves the spectrum. -/
theorem IsBipartite.neg_mem_spectrum (h : G.IsBipartite) {K : Type*} [CommRing K] {μ : K}
    (hμ : μ ∈ spectrum K (G.adjMatrix K)) : -μ ∈ spectrum K (G.adjMatrix K) := by
  obtain ⟨ε, hε, -⟩ := h.exists_sign (R := ℤˣ)
  let D : Matrix V V K := diagonal fun v ↦ (ε v : K)
  have hD : D * D = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hconj : D * G.adjMatrix K * D = -G.adjMatrix K := by
    rw [G.diagonal_mul_adjMatrix_eq_neg_adjMatrix_mul_diagonal fun v w hvw ↦ by
        rw [hε hvw, Units.val_neg, Int.cast_neg],
      Matrix.neg_mul, mul_assoc, hD, mul_one]
  have h1 : spectrum K (-(G.adjMatrix K)) = spectrum K (G.adjMatrix K) := by
    have hu : (⟨D, D, hD, hD⟩ : (Matrix V V K)ˣ) * G.adjMatrix K *
        (⟨D, D, hD, hD⟩ : (Matrix V V K)ˣ)⁻¹ = -G.adjMatrix K := hconj
    rw [← hu, spectrum.units_conjugate]
  have h2 : -μ ∈ spectrum K (-(G.adjMatrix K)) := by
    rw [spectrum.mem_iff] at hμ ⊢
    have heq : algebraMap K (Matrix V V K) (-μ) - -(G.adjMatrix K)
        = -(algebraMap K (Matrix V V K) μ - G.adjMatrix K) := by
      rw [map_neg]
      abel
    rw [heq, IsUnit.neg_iff]
    exact hμ
  rwa [h1] at h2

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
/-- Row-wise triangle inequality: an eigenvector `z` for `-r` satisfies
`r * |z v| ≤ (A |z|) v` on every row. -/
private lemma mul_abs_le_adjMatrix_mulVec_abs {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z) (v : V) :
    r * |z v| ≤ (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v := by
  have hmap : (G.adjMatrix ℝ).map abs = G.adjMatrix ℝ := by
    ext i j
    by_cases hij : G.Adj i j <;> simp [adjMatrix_apply, hij]
  have h := abs_mulVec_le (G.adjMatrix ℝ) z v
  simp only [Pi.abs_apply, hmap] at h
  have hzv : (G.adjMatrix ℝ *ᵥ z) v = -r * z v := by
    have h2 := congrFun hz v
    rwa [Pi.smul_apply, smul_eq_mul] at h2
  rw [hzv] at h
  rw [abs_mul, abs_neg] at h
  exact (mul_le_mul_of_nonneg_right (le_abs_self r) (abs_nonneg _)).trans h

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
    have hr' : r * |z v| = |r| * |z v| := by
      rcases eq_or_ne (z v) 0 with hv | hv
      · simp [hv]
      · have hge : 0 ≤ r * |z v| := by
          rw [← h1]
          exact Finset.sum_nonneg fun u _ ↦ abs_nonneg _
        rw [abs_of_nonneg (nonneg_of_mul_nonneg_left hge (abs_pos.2 hv))]
    rw [h1, sum_neighborFinset_eq_of_mulVec_eq_smul hz v, hr']
    simp only [abs_neg, abs_mul]
  by_cases hs : 0 ≤ ∑ u ∈ G.neighborFinset v, z u
  · left
    have h0 : ∑ u ∈ G.neighborFinset v, (|z u| - z u) = 0 := by
      rw [Finset.sum_sub_distrib, habs, abs_of_nonneg hs, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ sub_nonneg.2 (le_abs_self _))).1 h0
    intro u hu
    have hu0 : z u = |z u| := (sub_eq_zero.1 (hterm u hu)).symm
    rw [hu0]
    exact abs_nonneg _
  · right
    have hslt : ∑ u ∈ G.neighborFinset v, z u < 0 := not_le.1 hs
    have h0 : ∑ u ∈ G.neighborFinset v, (|z u| + z u) = 0 := by
      rw [Finset.sum_add_distrib, habs, abs_of_neg hslt, neg_add_cancel]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ by have := neg_abs_le (z u); linarith)).1 h0
    intro u hu
    have hu0 := hterm u hu
    linarith [abs_nonneg (z u)]

omit [DecidableEq V] in
/-- On an edge, `z` vanishes at one end exactly when it vanishes at the other: the
`|z|`-row of a vanishing end has sum `r * 0 = 0`, so every neighbour vanishes too. -/
private lemma eq_zero_iff_eq_zero_of_adj {r : ℝ} {z : V → ℝ}
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|))
    {v w : V} (hvw : G.Adj v w) :
    z v = 0 ↔ z w = 0 := by
  classical
  have key : ∀ {v w : V}, w ∈ G.neighborFinset v → z v = 0 → z w = 0 := by
    intro v w hw_mem hv
    have h1 : ∑ u ∈ G.neighborFinset v, |z u| = 0 := by
      rw [sum_neighborFinset_eq_of_mulVec_eq_smul hAy v, hv]
      simp
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ abs_nonneg _)).1 h1 w hw_mem)
  exact ⟨key (by rw [mem_neighborFinset]; exact hvw),
    key (by rw [mem_neighborFinset]; exact hvw.symm)⟩

omit [DecidableEq V] in
/-- Adjacent vertices carry opposite signs: the common sign on the row of `v`
cannot agree with `z v` itself, since the row sum equals `-r * z v`. -/
private lemma sign_opposite_of_adj {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z)
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|))
    {v w : V} (hvw : G.Adj v w) :
    (0 < z v ↔ z w < 0) := by
  classical
  have hw_mem : w ∈ G.neighborFinset v := by rw [mem_neighborFinset]; exact hvw
  have hzvw : z v = 0 ↔ z w = 0 := eq_zero_iff_eq_zero_of_adj hAy hvw
  by_cases hv0 : z v = 0
  · rw [hv0, hzvw.1 hv0]
    simp
  · have hw0 : z w ≠ 0 := fun hw ↦ hv0 (hzvw.2 hw)
    have hr : 0 ≤ r := by
      have h1 : ∑ u ∈ G.neighborFinset v, |z u| = r * |z v| :=
        sum_neighborFinset_eq_of_mulVec_eq_smul hAy v
      have hge : 0 ≤ r * |z v| := by
        rw [← h1]
        exact Finset.sum_nonneg fun u _ ↦ abs_nonneg _
      exact nonneg_of_mul_nonneg_left hge (abs_pos.2 hv0)
    have hzrow : ∑ u ∈ G.neighborFinset v, z u = -r * z v :=
      sum_neighborFinset_eq_of_mulVec_eq_smul hz v
    rcases sign_same_of_adjMatrix_mulVec_abs_eq hz hAy v with h | h
    · constructor
      · intro hvpos
        exfalso
        have hzw' : 0 < z w := lt_of_le_of_ne (h w hw_mem) (Ne.symm hw0)
        have hsum_pos : 0 < ∑ u ∈ G.neighborFinset v, z u :=
          Finset.sum_pos' (fun u hu ↦ h u hu) ⟨w, hw_mem, hzw'⟩
        rw [hzrow] at hsum_pos
        have hle0 : -r * z v ≤ 0 := by
          have hmul := mul_nonneg hr hvpos.le
          linarith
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
        have hmul := mul_nonpos_of_nonneg_of_nonpos hr hv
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
    exact hb.neg_mem_spectrum (K := ℝ) (mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨x, hx0, hAx⟩)
  · intro hspec
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨Coloring.mk (fun _ ↦ 0) fun {v w} hvw ↦ absurd (Subsingleton.elim v w) hvw.ne⟩
    · obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hspec
      have hA := (isIrreducible_adjMatrix_iff (R := ℝ)).2 hG
      have hr : 0 ≤ r := (hA.eigenvalue_pos_of_mulVec_eq_smul hx hAx).le
      have hle : r • (fun v ↦ |z v|) ≤ G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) :=
        fun v ↦ by
          rw [Pi.smul_apply, smul_eq_mul]
          exact mul_abs_le_adjMatrix_mulVec_abs hz v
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
end SimpleGraph

