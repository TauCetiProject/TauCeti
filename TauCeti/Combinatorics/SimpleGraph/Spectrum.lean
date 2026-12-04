/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# The adjacency, Laplacian and signless Laplacian spectra of a graph

For a finite simple graph `G` on `n` vertices, `SimpleGraph.adjEigenvalues`,
`SimpleGraph.lapEigenvalues` and `SimpleGraph.signlessLapEigenvalues` list the eigenvalues of the
adjacency matrix `A`, the Laplacian `L` and the signless Laplacian `Q = D + A` with multiplicity,
in nonincreasing order. The adjacency spectrum `adjSpectrum` is the multiset of the adjacency
eigenvalues; the Laplacian and signless Laplacian spectra `lapSpectrum` and `signlessLapSpectrum`,
defined in `TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues` and
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless`, are likewise the multisets of their
eigenvalues (`SimpleGraph.lapSpectrum_eq_map_lapEigenvalues`,
`SimpleGraph.signlessLapSpectrum_eq_map_signlessLapEigenvalues`).

Membership in the adjacency spectrum is membership in the real spectrum of `A`, and it is the
multiset of roots of the real characteristic polynomial. The characteristic polynomial of `A`
is the product of `X - θ` over the adjacency spectrum, and the adjacency spectrum is the root
multiset of the integer characteristic polynomial mapped to `ℝ`. The multiplicity of `θ` in the
adjacency spectrum is the dimension of the eigenspace of `A` at `θ`. For a `k`-regular graph,
`L = k I - A` reverses the order of the eigenvalues and `Q = k I + A` keeps it:
`ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`.

## Main definitions

* `SimpleGraph.adjSpectrum`: the adjacency spectrum, as a multiset of reals.

## Main results

* `SimpleGraph.mem_adjSpectrum_iff`: membership is membership in the real spectrum.
* `SimpleGraph.charpoly_adjMatrix_eq_prod`: `χ_A = ∏_{θ ∈ adjSpectrum} (X - θ)`.
* `SimpleGraph.adjSpectrum_eq_roots`: the adjacency spectrum is the root multiset of the integer
  characteristic polynomial.
* `SimpleGraph.count_adjSpectrum`: the multiplicity of `θ` is the dimension of its eigenspace.
* `SimpleGraph.IsRegularOfDegree.lapEigenvalues_eq`: for a `k`-regular graph,
  `ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`.
* `SimpleGraph.sum_map_sq_adjSpectrum`, `SimpleGraph.sum_map_sq_lapSpectrum`,
  `SimpleGraph.sum_map_sq_signlessLapSpectrum`: `∑ θᵢ² = 2m` and `∑ νᵢ² = ∑ qᵢ² = ∑ᵥ dᵥ² + 2m`.
* `SimpleGraph.IsRegularOfDegree.largestEigenvalue_eq`: a `k`-regular graph on a nonempty vertex
  type has `θ₁ = k`; `SimpleGraph.largestEigenvalue_eq_of_adjSpectrum_eq`: `θ₁` is determined
  by the adjacency spectrum.
* `SimpleGraph.Iso.reindex_degMatrix`, `SimpleGraph.Iso.reindex_lapMatrix`,
  `SimpleGraph.Iso.reindex_signlessLapMatrix`: an isomorphism carries `D`, `L` and `Q` to `D`, `L`
  and `Q`; `SimpleGraph.Iso.adjSpectrum_eq`, `SimpleGraph.Iso.lapSpectrum_eq`,
  `SimpleGraph.Iso.signlessLapSpectrum_eq`: isomorphic graphs have the same spectra.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3,
  p. 4, and §1.3.1, p. 4.

The definitions and proofs are adapted from `ASGT/GraphSpectra/Basic.lean` and
`ASGT/GraphSpectra/SpectralTheory.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), where the Laplacian eigenvalues are listed in increasing
order.
-/

public section

open Finset Matrix Module Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The spectra -/

/-- The adjacency spectrum: the multiset of the eigenvalues of the real adjacency matrix. -/
noncomputable def adjSpectrum : Multiset ℝ := Multiset.map G.adjEigenvalues univ.val

/-- The defining formula of `SimpleGraph.adjSpectrum`. -/
theorem adjSpectrum_def : G.adjSpectrum = Multiset.map G.adjEigenvalues univ.val := (rfl)

/-- The adjacency spectrum has one element for each vertex. -/
@[simp]
theorem card_adjSpectrum : Multiset.card G.adjSpectrum = Fintype.card V := by
  simp [adjSpectrum_def]

/-! ### Spectra as roots of characteristic polynomials -/

/-- The adjacency spectrum is the multiset of roots of the real characteristic polynomial of
`A`. -/
theorem adjSpectrum_eq_roots_charpoly : G.adjSpectrum = (G.adjMatrix ℝ).charpoly.roots := by
  simp [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, adjSpectrum_def,
    adjEigenvalues_def]

/-- Membership in the adjacency spectrum is membership in the real spectrum of `A`. -/
theorem mem_adjSpectrum_iff {θ : ℝ} : θ ∈ G.adjSpectrum ↔ θ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  rw [adjSpectrum_eq_roots_charpoly, mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- **The characteristic polynomial factors over the spectrum**: `χ_A = ∏_{θ} (X - θ)`, over
the adjacency spectrum with multiplicity. -/
theorem charpoly_adjMatrix_eq_prod :
    (G.adjMatrix ℝ).charpoly = (G.adjSpectrum.map fun θ ↦ X - C θ).prod := by
  rw [adjSpectrum_eq_roots_charpoly]
  refine (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _) ?_).symm
  rw [← adjSpectrum_eq_roots_charpoly, card_adjSpectrum, charpoly_natDegree_eq_dim]

/-- The adjacency spectrum is the multiset of roots of the integer characteristic polynomial of
`A`, mapped to `ℝ`. -/
theorem adjSpectrum_eq_roots :
    G.adjSpectrum = ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ)).roots := by
  rw [← charpoly_map, adjMatrix_map, adjSpectrum_eq_roots_charpoly]

/-- The multiplicity of `θ` in the adjacency spectrum is the dimension of the eigenspace of `A`
at `θ`. -/
theorem count_adjSpectrum (θ : ℝ) :
    G.adjSpectrum.count θ = finrank ℝ (End.eigenspace (toLin' (G.adjMatrix ℝ)) θ) := by
  have h := (G.isHermitian_adjMatrix ℝ).card_filter_eigenvalues₀_eq θ
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [adjSpectrum_def, adjEigenvalues_def, Multiset.count_map, ← filter_val, card_val,
    toLin'_apply', ← h]
  simp_rw [eq_comm (a := θ)]

/-! ### Regular graphs -/

/-- For a `k`-regular graph, `ν_{i+1} = k - θ_{n-i}`, at the reversed index, and
`q_{i+1} = k + θ_{i+1}`, at the same index. -/
theorem IsRegularOfDegree.lapEigenvalues_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (i : Fin (Fintype.card V)) :
    G.lapEigenvalues i = k - G.adjEigenvalues i.rev ∧
      G.signlessLapEigenvalues i = k + G.adjEigenvalues i := by
  have hD : G.degMatrix ℝ = (k : ℝ) • (1 : Matrix V V ℝ) := by
    ext a b
    by_cases hab : a = b <;> simp [degMatrix, hG.degree_eq, hab]
  have hA := G.isHermitian_adjMatrix ℝ
  have hL : G.lapMatrix ℝ = -G.adjMatrix ℝ + (k : ℝ) • 1 := by
    rw [lapMatrix, hD, neg_add_eq_sub]
  have hQ : G.signlessLapMatrix ℝ = G.adjMatrix ℝ + (k : ℝ) • 1 := by
    rw [signlessLapMatrix_def, hD, add_comm]
  have hL' : (-G.adjMatrix ℝ + (k : ℝ) • 1).IsHermitian := hL ▸ G.isHermitian_lapMatrix ℝ
  have hQ' : (G.adjMatrix ℝ + (k : ℝ) • 1).IsHermitian := hQ ▸ G.isHermitian_signlessLapMatrix ℝ
  constructor
  · rw [lapEigenvalues_def, IsHermitian.eigenvalues₀_congr hL _ hL',
      hA.eigenvalues₀_neg_add_smul_one _ hL', adjEigenvalues_def]
  · rw [signlessLapEigenvalues_def, IsHermitian.eigenvalues₀_congr hQ _ hQ',
      hA.eigenvalues₀_add_smul_one _ hQ', Pi.add_apply, add_comm, adjEigenvalues_def]

/-! ### Second spectral moments -/

/-- The sum of the squares of the adjacency eigenvalues, over the adjacency spectrum, is twice
the number of edges. -/
theorem sum_map_sq_adjSpectrum : (G.adjSpectrum.map (· ^ 2)).sum = 2 * (#G.edgeFinset : ℝ) := by
  rw [adjSpectrum_def, Multiset.map_map]
  exact G.sum_adjEigenvalues_sq

/-- The trace of `(D + bA)²`, for the degree matrix `D` and the adjacency matrix `A`, is
`∑ᵥ dᵥ² + 2b²m`, where `m` is the number of edges. -/
theorem trace_sq_degMatrix_add_smul_adjMatrix (b : ℝ) :
    ((G.degMatrix ℝ + b • G.adjMatrix ℝ) ^ 2).trace =
      ∑ v, (G.degree v : ℝ) ^ 2 + b ^ 2 * (2 * #G.edgeFinset) := by
  have hd : (G.degMatrix ℝ * G.degMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) ^ 2 := by
    simp [degMatrix, diagonal_mul_diagonal, trace_diagonal, sq]
  have hda : (G.degMatrix ℝ * G.adjMatrix ℝ).trace = 0 := by
    simp only [degMatrix, Matrix.trace, diag_apply, diagonal_mul]
    simp
  have had : (G.adjMatrix ℝ * G.degMatrix ℝ).trace = 0 := (trace_mul_comm _ _).trans hda
  have ha : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = 2 * #G.edgeFinset := by
    simp only [Matrix.trace, diag_apply, adjMatrix_mul_self_apply_self]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [sq, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, trace_add,
    trace_smul, hd, hda, had, ha, smul_eq_mul]
  ring

/-- The sum of the squares of the Laplacian eigenvalues is `∑ᵥ dᵥ² + 2m`, where `m` is the
number of edges. -/
theorem sum_map_sq_lapSpectrum :
    (G.lapSpectrum.map (· ^ 2)).sum = ∑ v, (G.degree v : ℝ) ^ 2 + 2 * #G.edgeFinset := by
  have h := G.trace_sq_degMatrix_add_smul_adjMatrix (-1)
  rw [neg_one_smul, ← sub_eq_add_neg, ← lapMatrix, neg_one_sq, one_mul] at h
  rw [lapSpectrum_eq_map_lapEigenvalues, Multiset.map_map, lapEigenvalues_def, ← h]
  exact ((G.isHermitian_lapMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow 2).trans
    RCLike.re_to_real

/-- The sum of the squares of the signless Laplacian eigenvalues is `∑ᵥ dᵥ² + 2m`, where `m` is
the number of edges. -/
theorem sum_map_sq_signlessLapSpectrum :
    (G.signlessLapSpectrum.map (· ^ 2)).sum = ∑ v, (G.degree v : ℝ) ^ 2 + 2 * #G.edgeFinset := by
  have h := G.trace_sq_degMatrix_add_smul_adjMatrix 1
  rw [one_smul, ← signlessLapMatrix_def, one_pow, one_mul] at h
  rw [signlessLapSpectrum_eq_map_signlessLapEigenvalues, Multiset.map_map,
    signlessLapEigenvalues_def, ← h]
  exact ((G.isHermitian_signlessLapMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow 2).trans
    RCLike.re_to_real

/-! ### The largest eigenvalue -/

/-- The largest adjacency eigenvalue lies in the adjacency spectrum. -/
theorem largestEigenvalue_mem_adjSpectrum [Nonempty V] : G.largestEigenvalue ∈ G.adjSpectrum := by
  rw [largestEigenvalue_def, adjSpectrum_def]
  exact Multiset.mem_map_of_mem _ (mem_univ_val _)

/-- Every element of the adjacency spectrum is at most the largest adjacency eigenvalue. -/
theorem le_largestEigenvalue_of_mem_adjSpectrum [Nonempty V] {θ : ℝ} (h : θ ∈ G.adjSpectrum) :
    θ ≤ G.largestEigenvalue := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact G.adjEigenvalues_le_largestEigenvalue i

variable {G} in
/-- A `k`-regular graph on a nonempty vertex type has largest adjacency eigenvalue `k`. -/
theorem IsRegularOfDegree.largestEigenvalue_eq [Nonempty V] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.largestEigenvalue = k := by
  have hsum : (Fintype.card V : ℝ) * k = 2 * #G.edgeFinset := by
    exact_mod_cast hG.two_mul_card_edgeFinset.symm
  refine le_antisymm (G.largestEigenvalue_le_maxDegree.trans_eq (by rw [hG.maxDegree_eq])) ?_
  have h := G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue
  rw [← hsum] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.2 Fintype.card_pos)

/-! ### Two graphs with the same spectrum -/

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Graphs with the same adjacency spectrum have the same largest adjacency eigenvalue. -/
theorem largestEigenvalue_eq_of_adjSpectrum_eq [Nonempty V] [Nonempty W]
    (h : G.adjSpectrum = H.adjSpectrum) : G.largestEigenvalue = H.largestEigenvalue :=
  le_antisymm (H.le_largestEigenvalue_of_mem_adjSpectrum (h ▸ G.largestEigenvalue_mem_adjSpectrum))
    (G.le_largestEigenvalue_of_mem_adjSpectrum (h ▸ H.largestEigenvalue_mem_adjSpectrum))

/-- Isomorphic graphs have the same adjacency spectrum. -/
theorem Iso.adjSpectrum_eq (e : G ≃g H) : G.adjSpectrum = H.adjSpectrum := by
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly, ← e.reindex_adjMatrix ℝ,
    charpoly_reindex]

/-- An isomorphism carries the degree matrix to the degree matrix. -/
theorem Iso.reindex_degMatrix {R : Type*} [AddMonoidWithOne R] (e : G ≃g H) :
    (G.degMatrix R).reindex e e = H.degMatrix R := by
  have hdeg (i : W) : G.degree ((e : V ≃ W).symm i) = H.degree i := by
    have h := e.degree_eq ((e : V ≃ W).symm i)
    rw [show e ((e : V ≃ W).symm i) = i from (e : V ≃ W).apply_symm_apply i] at h
    exact h.symm
  ext i j
  simp [degMatrix, diagonal_apply, hdeg]

/-- An isomorphism carries the Laplacian to the Laplacian. -/
theorem Iso.reindex_lapMatrix {R : Type*} [AddGroupWithOne R] (e : G ≃g H) :
    (G.lapMatrix R).reindex e e = H.lapMatrix R := by
  rw [lapMatrix, lapMatrix, ← e.reindex_degMatrix, ← e.reindex_adjMatrix R]
  ext i j
  simp

/-- An isomorphism carries the signless Laplacian to the signless Laplacian. -/
theorem Iso.reindex_signlessLapMatrix {R : Type*} [AddMonoidWithOne R] (e : G ≃g H) :
    (G.signlessLapMatrix R).reindex e e = H.signlessLapMatrix R := by
  rw [signlessLapMatrix_def, signlessLapMatrix_def, ← e.reindex_degMatrix,
    ← e.reindex_adjMatrix R]
  ext i j
  simp

/-- Isomorphic graphs have the same Laplacian spectrum. -/
theorem Iso.lapSpectrum_eq (e : G ≃g H) : G.lapSpectrum = H.lapSpectrum := by
  rw [lapSpectrum_eq_roots_charpoly, lapSpectrum_eq_roots_charpoly, ← e.reindex_lapMatrix,
    charpoly_reindex]

/-- Isomorphic graphs have the same signless Laplacian spectrum. -/
theorem Iso.signlessLapSpectrum_eq (e : G ≃g H) :
    G.signlessLapSpectrum = H.signlessLapSpectrum := by
  rw [signlessLapSpectrum_eq_roots_charpoly, signlessLapSpectrum_eq_roots_charpoly,
    ← e.reindex_signlessLapMatrix, charpoly_reindex]

end SimpleGraph
