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

/-- Forward direction of 3.2: a bipartition sign `ε` turns the Perron eigenvector `x`
into the eigenvector `ε • x` for `-r`. -/
private lemma mem_spectrum_neg_of_isBipartite (hV : Nonempty V) (hb : G.IsBipartite) {r : ℝ}
    {x : V → ℝ} (hx : ∀ v, 0 < x v) (hAx : G.adjMatrix ℝ *ᵥ x = r • x) :
    -r ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  obtain ⟨ε, hε, hε1⟩ := hb.exists_sign (R := ℝ)
  obtain ⟨v0⟩ := hV
  refine mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨fun v ↦ ε v * x v, ?_, ?_⟩
  · intro h
    have hv := congrFun h v0
    simp only [Pi.zero_apply] at hv
    rcases hε1 v0 with h1 | h1
    · rw [h1, one_mul] at hv
      exact (hx v0).ne' hv
    · rw [h1] at hv
      simp only [neg_mul, one_mul, neg_eq_zero] at hv
      exact (hx v0).ne' hv
  · ext v
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ w ∈ G.neighborFinset v, ε w * x w = -r * (ε v * x v)
    calc ∑ w ∈ G.neighborFinset v, ε w * x w
        = ∑ w ∈ G.neighborFinset v, (-ε v) * x w := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [mem_neighborFinset] at hw
          rw [hε hw, neg_neg]
      _ = (-ε v) * ∑ w ∈ G.neighborFinset v, x w := by rw [Finset.mul_sum]
      _ = -r * (ε v * x v) := by
          rw [sum_neighborFinset_eq_of_mulVec_eq_smul hAx v]; ring

omit [DecidableEq V] in
/-- The Perron root is nonnegative: summing the eigenvector equation over all rows
gives `r * ∑ x = ∑ A x ≥ 0` with `∑ x > 0`. -/
private lemma nonneg_of_pos_eigenvector (hV : Nonempty V) {r : ℝ} {x : V → ℝ}
    (hx : ∀ v, 0 < x v) (hAx : G.adjMatrix ℝ *ᵥ x = r • x) : 0 ≤ r := by
  classical
  have : Nonempty V := hV
  have hsum : ∑ v, (G.adjMatrix ℝ *ᵥ x) v = r * ∑ v, x v := by
    rw [hAx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Pi.smul_apply, smul_eq_mul]
  have hnn : 0 ≤ ∑ v, (G.adjMatrix ℝ *ᵥ x) v :=
    Finset.sum_nonneg fun v _ ↦ by
      rw [adjMatrix_mulVec_apply]
      exact Finset.sum_nonneg fun w _ ↦ (hx w).le
  have hpos : 0 < ∑ v, x v := Finset.sum_pos (fun v _ ↦ hx v) Finset.univ_nonempty
  by_contra hlt
  push Not at hlt
  have hmul := mul_neg_of_neg_of_pos hlt hpos
  rw [← hsum] at hmul
  linarith

omit [DecidableEq V] in
/-- Row-wise triangle inequality: an eigenvector `z` for `-r` satisfies
`r * |z v| ≤ (A |z|) v` on every row. -/
private lemma mul_abs_le_adjMatrix_mulVec_abs {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z) (hr : 0 ≤ r) (v : V) :
    r * |z v| ≤ (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v := by
  classical
  calc r * |z v| = |∑ w ∈ G.neighborFinset v, z w| := by
        rw [sum_neighborFinset_eq_of_mulVec_eq_smul hz v]
        simp only [abs_neg, abs_mul, abs_of_nonneg hr]
    _ ≤ ∑ w ∈ G.neighborFinset v, |z w| := Finset.abs_sum_le_sum_abs _ _
    _ = (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v := by
        rw [adjMatrix_mulVec_apply]

omit [DecidableEq V] in
/-- Weighted row-sum identity: pairing `A y` against the Perron eigenvector `x`
equals `r` times the pairing of `y` against `x`, by exchanging the double sum
over edges. -/
private lemma sum_mul_adjMatrix_mulVec {r : ℝ} {x : V → ℝ}
    (hAx : G.adjMatrix ℝ *ᵥ x = r • x) (y : V → ℝ) :
    ∑ v, x v * (G.adjMatrix ℝ *ᵥ y) v = r * ∑ v, x v * y v := by
  classical
  have hswap : ∑ v, x v * ∑ w ∈ G.neighborFinset v, y w
      = ∑ w, y w * ∑ v ∈ G.neighborFinset w, x v := by
    simp only [neighborFinset_eq_filter, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj v w
    · rw [ite_eq_left h, ite_eq_left h.symm]
      exact mul_comm _ _
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]
      simp only [mul_zero]
  calc ∑ v, x v * (G.adjMatrix ℝ *ᵥ y) v
      = ∑ v, x v * ∑ w ∈ G.neighborFinset v, y w := by
        apply Finset.sum_congr rfl
        intro v _
        rw [adjMatrix_mulVec_apply]
    _ = ∑ w, y w * ∑ v ∈ G.neighborFinset w, x v := hswap
    _ = ∑ w, y w * (r * x w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [sum_neighborFinset_eq_of_mulVec_eq_smul hAx w]
    _ = r * ∑ v, x v * y v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring

omit [DecidableEq V] in
/-- Equality is forced: the weighted sum of the row-wise gaps `A |z| - r |z|`
against the strictly positive Perron vector vanishes, so every gap is zero and
`|z|` is an eigenvector for `r`. -/
private lemma adjMatrix_mulVec_abs_eq {r : ℝ} {x z : V → ℝ}
    (hx : ∀ v, 0 < x v) (hAx : G.adjMatrix ℝ *ᵥ x = r • x)
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z) (hr : 0 ≤ r) :
    G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|) := by
  classical
  have hle : ∀ v, r * |z v| ≤ (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v :=
    fun v ↦ mul_abs_le_adjMatrix_mulVec_abs hz hr v
  have hsum0 : ∑ v, x v * ((G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v - r * |z v|) = 0 := by
    have h1 : ∑ v, x v * ((G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v - r * |z v|)
        = (∑ v, x v * (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v) - r * ∑ v, x v * |z v| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [h1, sum_mul_adjMatrix_mulVec hAx, sub_self]
  have hterm : ∀ v, x v * ((G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) v - r * |z v|) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun v _ ↦ mul_nonneg (hx v).le (sub_nonneg.2 (hle v)))).1 hsum0
    intro v
    exact h v (Finset.mem_univ v)
  funext v
  have hv := hterm v
  rw [mul_eq_zero] at hv
  rcases hv with h | h
  · exact absurd h (hx v).ne'
  · rw [Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.1 h

omit [DecidableEq V] in
/-- Equality in the triangle inequality on a row forces one sign: all values of
`z` on the neighbours of `v` are nonnegative, or all are nonpositive. -/
private lemma sign_same_of_adjMatrix_mulVec_abs_eq {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z) (hr : 0 ≤ r)
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|)) (v : V) :
    (∀ u ∈ G.neighborFinset v, 0 ≤ z u) ∨ (∀ u ∈ G.neighborFinset v, z u ≤ 0) := by
  classical
  have habs : ∑ u ∈ G.neighborFinset v, |z u|
      = |∑ u ∈ G.neighborFinset v, z u| := by
    have h1 : ∑ u ∈ G.neighborFinset v, |z u| = r * |z v| := by
      have h := congrFun hAy v
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h
    rw [h1, sum_neighborFinset_eq_of_mulVec_eq_smul hz v]
    simp only [abs_neg, abs_mul, abs_of_nonneg hr]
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
/-- Adjacent vertices carry opposite signs: the common sign on the row of `v`
cannot agree with `z v` itself, since the row sum equals `-r * z v`. -/
private lemma sign_opposite_of_adj {r : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = (-r) • z) (hr : 0 ≤ r)
    (hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|))
    (hz0' : ∀ v, z v ≠ 0) {v w : V} (hvw : G.Adj v w) :
    (0 < z v ↔ z w < 0) := by
  classical
  have hw_mem : w ∈ G.neighborFinset v := by rw [mem_neighborFinset]; exact hvw
  have hzrow : ∑ u ∈ G.neighborFinset v, z u = -r * z v :=
    sum_neighborFinset_eq_of_mulVec_eq_smul hz v
  rcases sign_same_of_adjMatrix_mulVec_abs_eq hz hr hAy v with h | h
  · constructor
    · intro hvpos
      exfalso
      have hzw' : 0 < z w := lt_of_le_of_ne (h w hw_mem) (Ne.symm (hz0' w))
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
      exact lt_of_le_of_ne (h w hw_mem) (hz0' w)
    · intro hwneg
      have hsum_le : ∑ u ∈ G.neighborFinset v, z u ≤ z w := by
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {w})
          (t := G.neighborFinset v) (f := fun u ↦ -z u)
          (Finset.singleton_subset_iff.2 hw_mem)
          (fun u hu _ ↦ neg_nonneg.2 (h u hu))
        simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at hle2
        linarith
      have hsum_neg : ∑ u ∈ G.neighborFinset v, z u < 0 :=
        lt_of_le_of_lt hsum_le hwneg
      rw [hzrow] at hsum_neg
      by_contra hv
      push Not at hv
      have hmul := mul_nonpos_of_nonneg_of_nonpos hr hv
      linarith

/-- **Bipartite iff `-r` is an eigenvalue** (PeriodicNonnegativeMatrices 3.2): a connected
graph whose adjacency matrix has Perron root `r`, with a strictly positive eigenvector `x`,
is bipartite if and only if `-r` is an adjacency eigenvalue. For a bipartition sign `ε`, the
vector `ε • x` is an eigenvector for `-r`; conversely, if `A z = -r z` then `|z|` is a
nonnegative eigenvector for `r`, hence strictly positive, and equality in the triangle
inequality on each row forces `sign z` to be a proper two-colouring. -/
theorem isBipartite_iff_neg_mem_spectrum (hG : G.Connected) {r : ℝ} {x : V → ℝ}
    (hx : ∀ v, 0 < x v) (hAx : G.adjMatrix ℝ *ᵥ x = r • x) :
    G.IsBipartite ↔ -r ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro hb
    exact mem_spectrum_neg_of_isBipartite hG.nonempty hb hx hAx
  · intro hspec
    obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hspec
    have hr : 0 ≤ r := nonneg_of_pos_eigenvector hG.nonempty hx hAx
    have hAy : G.adjMatrix ℝ *ᵥ (fun v ↦ |z v|) = r • (fun v ↦ |z v|) :=
      adjMatrix_mulVec_abs_eq hx hAx hz hr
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
    refine ⟨⟨fun v ↦ if 0 < z v then (0 : Fin 2) else 1, ?_⟩⟩
    intro v w hvw
    change (if 0 < z v then (0 : Fin 2) else 1) ≠ (if 0 < z w then 0 else 1)
    rcases lt_trichotomy (z v) 0 with hv | hv | hv
    · have hw : 0 < z w := (sign_opposite_of_adj hz hr hAy hz0' hvw.symm).2 hv
      rw [ite_eq_right (not_lt.2 hv.le), ite_eq_left hw]
      decide
    · exact absurd hv (hz0' v)
    · have hw : z w < 0 := (sign_opposite_of_adj hz hr hAy hz0' hvw).1 hv
      rw [ite_eq_left hv, ite_eq_right (not_lt.2 hw.le)]
      decide

end SimpleGraph
