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

/-!
# The adjacency, Laplacian and signless Laplacian spectra of a graph

For a finite simple graph `G` on `n` vertices, `SimpleGraph.signlessLapEigenvalues G : Fin n → ℝ`
lists the eigenvalues `q₁ ≥ ⋯ ≥ qₙ` of the signless Laplacian `Q = D + A` with multiplicity, in
nonincreasing order, like `SimpleGraph.adjEigenvalues` and `SimpleGraph.lapEigenvalues` for `A`
and `L`. The three spectra `adjSpectrum`, `lapSpectrum` and `signlessLapSpectrum` are the
multisets of these eigenvalues.

Membership in a spectrum is membership in the real spectrum of the matrix, and each spectrum is
the multiset of roots of the real characteristic polynomial. The characteristic polynomial of `A`
is the product of `X - θ` over the adjacency spectrum, and the adjacency spectrum is the root
multiset of the integer characteristic polynomial mapped to `ℝ`. The multiplicity of `θ` in the
adjacency spectrum is the dimension of the eigenspace of `A` at `θ`. For a `k`-regular graph,
`L = k I - A` reverses the order of the eigenvalues and `Q = k I + A` keeps it:
`ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`.

## Main definitions

* `SimpleGraph.signlessLapEigenvalues`: the sorted signless Laplacian eigenvalues.
* `SimpleGraph.adjSpectrum`, `SimpleGraph.lapSpectrum`, `SimpleGraph.signlessLapSpectrum`: the
  three spectra, as multisets of reals.

## Main results

* `SimpleGraph.mem_adjSpectrum_iff`, `SimpleGraph.mem_lapSpectrum_iff`,
  `SimpleGraph.mem_signlessLapSpectrum_iff`: membership is membership in the real spectrum.
* `SimpleGraph.charpoly_adjMatrix_eq_prod`: `χ_A = ∏_{θ ∈ adjSpectrum} (X - θ)`.
* `SimpleGraph.adjSpectrum_eq_roots`: the adjacency spectrum is the root multiset of the integer
  characteristic polynomial.
* `SimpleGraph.count_adjSpectrum`: the multiplicity of `θ` is the dimension of its eigenspace.
* `SimpleGraph.IsRegularOfDegree.lapEigenvalues_eq`: for a `k`-regular graph,
  `ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`.
* `SimpleGraph.signlessLapEigenvalues_nonneg`: the signless Laplacian eigenvalues are nonnegative.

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

/-! ### The definitions -/

/-- The eigenvalues of the real signless Laplacian, listed in nonincreasing order with
multiplicity: index `0` carries the largest one. -/
noncomputable def signlessLapEigenvalues : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀

/-- The defining formula of `SimpleGraph.signlessLapEigenvalues`. -/
theorem signlessLapEigenvalues_def :
    G.signlessLapEigenvalues = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ := (rfl)

/-- The signless Laplacian eigenvalues are listed in nonincreasing order. -/
theorem signlessLapEigenvalues_antitone : Antitone G.signlessLapEigenvalues :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone

/-- The signless Laplacian eigenvalues are nonnegative, since `Q` is positive semidefinite. -/
theorem signlessLapEigenvalues_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.signlessLapEigenvalues i :=
  (G.posSemidef_signlessLapMatrix ℝ).eigenvalues₀_nonneg i

/-- The adjacency spectrum: the multiset of the eigenvalues of the real adjacency matrix. -/
noncomputable def adjSpectrum : Multiset ℝ := Multiset.map G.adjEigenvalues univ.val

/-- The Laplacian spectrum: the multiset of the eigenvalues of the real Laplacian. -/
noncomputable def lapSpectrum : Multiset ℝ := Multiset.map G.lapEigenvalues univ.val

/-- The signless Laplacian spectrum: the multiset of the eigenvalues of the real signless
Laplacian. -/
noncomputable def signlessLapSpectrum : Multiset ℝ :=
  Multiset.map G.signlessLapEigenvalues univ.val

/-- The defining formula of `SimpleGraph.adjSpectrum`. -/
theorem adjSpectrum_def : G.adjSpectrum = Multiset.map G.adjEigenvalues univ.val := (rfl)

/-- The defining formula of `SimpleGraph.lapSpectrum`. -/
theorem lapSpectrum_def : G.lapSpectrum = Multiset.map G.lapEigenvalues univ.val := (rfl)

/-- The defining formula of `SimpleGraph.signlessLapSpectrum`. -/
theorem signlessLapSpectrum_def :
    G.signlessLapSpectrum = Multiset.map G.signlessLapEigenvalues univ.val := (rfl)

/-- The adjacency spectrum has one element for each vertex. -/
@[simp]
theorem card_adjSpectrum : Multiset.card G.adjSpectrum = Fintype.card V := by
  simp [adjSpectrum_def]

/-- The Laplacian spectrum has one element for each vertex. -/
@[simp]
theorem card_lapSpectrum : Multiset.card G.lapSpectrum = Fintype.card V := by
  simp [lapSpectrum_def]

/-- The signless Laplacian spectrum has one element for each vertex. -/
@[simp]
theorem card_signlessLapSpectrum : Multiset.card G.signlessLapSpectrum = Fintype.card V := by
  simp [signlessLapSpectrum_def]

/-! ### Spectra as roots of characteristic polynomials -/

/-- The adjacency spectrum is the multiset of roots of the real characteristic polynomial of
`A`. -/
theorem adjSpectrum_eq_roots_charpoly : G.adjSpectrum = (G.adjMatrix ℝ).charpoly.roots := by
  simp [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, adjSpectrum_def,
    adjEigenvalues_def]

/-- The Laplacian spectrum is the multiset of roots of the real characteristic polynomial of
`L`. -/
theorem lapSpectrum_eq_roots_charpoly : G.lapSpectrum = (G.lapMatrix ℝ).charpoly.roots := by
  simp [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues₀, lapSpectrum_def,
    lapEigenvalues_def]

/-- The signless Laplacian spectrum is the multiset of roots of the real characteristic
polynomial of `Q`. -/
theorem signlessLapSpectrum_eq_roots_charpoly :
    G.signlessLapSpectrum = (G.signlessLapMatrix ℝ).charpoly.roots := by
  simp [(G.isHermitian_signlessLapMatrix ℝ).roots_charpoly_eq_eigenvalues₀,
    signlessLapSpectrum_def, signlessLapEigenvalues_def]

/-- Membership in the adjacency spectrum is membership in the real spectrum of `A`. -/
theorem mem_adjSpectrum_iff {θ : ℝ} : θ ∈ G.adjSpectrum ↔ θ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  rw [adjSpectrum_eq_roots_charpoly, mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- Membership in the Laplacian spectrum is membership in the real spectrum of `L`. -/
theorem mem_lapSpectrum_iff {ν : ℝ} : ν ∈ G.lapSpectrum ↔ ν ∈ spectrum ℝ (G.lapMatrix ℝ) := by
  rw [lapSpectrum_eq_roots_charpoly, mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- Membership in the signless Laplacian spectrum is membership in the real spectrum of `Q`. -/
theorem mem_signlessLapSpectrum_iff {q : ℝ} :
    q ∈ G.signlessLapSpectrum ↔ q ∈ spectrum ℝ (G.signlessLapMatrix ℝ) := by
  rw [signlessLapSpectrum_eq_roots_charpoly, mem_roots (charpoly_monic _).ne_zero,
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

end SimpleGraph
