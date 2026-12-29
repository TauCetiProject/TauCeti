/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Idempotents
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The adjacency, Laplacian and signless Laplacian spectra of a graph

For a finite simple graph `G` on `n` vertices, `SimpleGraph.adjEigenvalues`,
`SimpleGraph.lapEigenvalues` and `SimpleGraph.signlessLapEigenvalues` list the eigenvalues of the
adjacency matrix `A`, the Laplacian `L` and the signless Laplacian `Q = D + A` with multiplicity,
in nonincreasing order. The adjacency spectrum `adjSpectrum` is the multiset of the adjacency
eigenvalues; the Laplacian and signless Laplacian spectra `lapSpectrum` and `signlessLapSpectrum`,
defined in `TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues` and
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic`, are likewise the multisets of their
eigenvalues (`SimpleGraph.lapSpectrum_eq_map_lapEigenvalues`,
`SimpleGraph.signlessLapSpectrum_eq_map_signlessLapEigenvalues`).

Membership in the adjacency spectrum is membership in the real spectrum of `A`, and it is the
multiset of roots of the real characteristic polynomial. The characteristic polynomial of `A`
is the product of `X - θ` over the adjacency spectrum, and the adjacency spectrum is the root
multiset of the integer characteristic polynomial mapped to `ℝ`. The multiplicity of `θ` in the
adjacency spectrum is the dimension of the eigenspace of `A` at `θ`. Consequently the
characteristic polynomial vanishes at the largest eigenvalue `θ₁` and is nonnegative, indeed
positive, beyond it; by interlacing, `θ₁` bounds the adjacency spectrum of every induced subgraph,
including one on an empty vertex type. The smallest eigenvalue `θₙ` is the least element of the
adjacency spectrum. For a `k`-regular graph,
`L = k I - A` reverses the order of the eigenvalues and `Q = k I + A` keeps it:
`ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`.

If `A = ∑ i, θ i • E i` over `ℝ` or `ℂ` for a complete orthogonal family of idempotent matrices
`E` and reals `θ i`, the adjacency spectrum is `∑ i, replicate (rank (E i)) (θ i)`; for distinct
`θ i` the multiplicity of `θ i` is `rank (E i)`. This turns a spectral decomposition built from
explicit eigenvectors, possibly complex ones such as the characters of a cyclic group, into the
adjacency spectrum with multiplicities.

## Main definitions

* `SimpleGraph.adjSpectrum`: the adjacency spectrum, as a multiset of reals.

* `SimpleGraph.restrictedEigenvalues G`: the eigenvalues of the adjacency matrix with an
  eigenvector whose entries sum to zero.

## Main results

* `SimpleGraph.restrictedEigenvalues_subset_spectrum`: every restricted eigenvalue is an
  eigenvalue of the adjacency matrix.
* `SimpleGraph.IsRegularOfDegree.spectrum_adjMatrix_eq_insert`: the adjacency spectrum of a
  regular graph consists of the degree and the restricted eigenvalues.
* `SimpleGraph.Connected.natCast_notMem_restrictedEigenvalues`: the degree of a connected regular
  graph is not a restricted eigenvalue.
* `SimpleGraph.mem_adjSpectrum_iff`: membership is membership in the real spectrum.
* `SimpleGraph.adjSpectrum_bot`, `SimpleGraph.lapSpectrum_bot`,
  `SimpleGraph.signlessLapSpectrum_bot`: the empty graph has all three spectra `0ⁿ`.
* `SimpleGraph.charpoly_adjMatrix_eq_prod`: `χ_A = ∏_{θ ∈ adjSpectrum} (X - θ)`.
* `SimpleGraph.adjSpectrum_eq_roots`: the adjacency spectrum is the root multiset of the integer
  characteristic polynomial.
* `SimpleGraph.smallestEigenvalue_eq_of_isLeast`: the least element of the adjacency spectrum is
  the smallest eigenvalue.
* `SimpleGraph.count_adjSpectrum`: the multiplicity of `θ` is the dimension of its eigenspace.
* `SimpleGraph.count_adjSpectrum_eq_card_sub_rank`: the multiplicity of `θ` is the nullity of
  `θ I - A`.
* `SimpleGraph.IsRegularOfDegree.lapEigenvalues_eq`: for a `k`-regular graph,
  `ν_{i+1} = k - θ_{n-i}` and `q_{i+1} = k + θ_{i+1}`; as multisets
  (`SimpleGraph.IsRegularOfDegree.lapSpectrum_eq_map_adjSpectrum`,
  `SimpleGraph.IsRegularOfDegree.signlessLapSpectrum_eq_map_adjSpectrum`), the Laplacian and
  signless Laplacian spectra are the values `k - θ` and `k + θ` over the adjacency spectrum.
* `SimpleGraph.sum_map_sq_adjSpectrum`: `∑ θᵢ² = 2m`.
* `SimpleGraph.eval_charpoly_adjMatrix_largestEigenvalue`: `χ_A(θ₁) = 0`.
* `SimpleGraph.eval_charpoly_adjMatrix_nonneg`, `SimpleGraph.eval_charpoly_adjMatrix_pos`:
  `χ_A(x) ≥ 0` for `x ≥ θ₁`, and `χ_A(x) > 0` for `x > θ₁`.
* `SimpleGraph.abs_le_maxDegree_of_mem_adjSpectrum`: `|θ| ≤ Δ(G)` for every adjacency eigenvalue
  `θ` (with `SimpleGraph.IsRegularOfDegree.abs_le_of_mem_adjSpectrum` for `k`-regular graphs).
* `SimpleGraph.secondAdjEigenvalue_mem_erase_adjSpectrum`,
  `SimpleGraph.le_secondAdjEigenvalue_of_mem_erase_adjSpectrum`: `θ₂` is the greatest element of
  the adjacency spectrum with one copy of `θ₁` removed.
* `SimpleGraph.Embedding.le_largestEigenvalue_of_mem_adjSpectrum`: every adjacency eigenvalue of
  an induced subgraph is at most `θ₁` of the ambient graph.
* `SimpleGraph.sum_map_pow_three_adjSpectrum`: `∑ θᵢ³ = 6t`, where `t` is the number of
  triangles.
* `SimpleGraph.adjSpectrum_eq_sum_replicate_rank`: if `A = ∑ i, θ i • E i` for complete
  orthogonal idempotents `E`, the adjacency spectrum is `∑ i, replicate (rank (E i)) (θ i)`.
* `SimpleGraph.count_adjSpectrum_eq_rank`: for distinct `θ i`, the multiplicity of `θ i` is
  `rank (E i)`.
* `SimpleGraph.IsRegularOfDegree.algebraicConnectivity_eq`: for a `k`-regular graph on a
  nonempty vertex type, the algebraic connectivity is `k - θ₂`.
* `SimpleGraph.largestEigenvalue_eq_of_adjSpectrum_eq`: `θ₁` is determined by the adjacency
  spectrum.
* `SimpleGraph.Iso.adjSpectrum_eq`: isomorphic graphs have the same adjacency spectrum.
* `SimpleGraph.isRamanujan_iff_adjSpectrum`, `SimpleGraph.Iso.isRamanujan_iff`: the Ramanujan
  property read on the adjacency spectrum, and its invariance under isomorphism.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3,
  p. 4, and §1.3.1, p. 4.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2j, p. 13.

The definitions and proofs are adapted from `ASGT/GraphSpectra/Basic.lean` and
`ASGT/GraphSpectra/SpectralTheory.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), where the Laplacian eigenvalues are listed in increasing
order. The multiset forms of the regular-graph Laplacian and signless Laplacian spectra,
`SimpleGraph.IsRegularOfDegree.lapSpectrum_eq_map_adjSpectrum` and
`SimpleGraph.IsRegularOfDegree.signlessLapSpectrum_eq_map_adjSpectrum`, are adapted from
`IsRegularOfDegree.lapSpectrum` and `IsRegularOfDegree.signlessLapSpectrum` in
`ASGT/LineSystemsAndSwitching/SpectralDetermination.lean` of the same project.
-/

public section

open Finset Matrix Module Polynomial

namespace SimpleGraph

section RestrictedEigenvalues

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {θ : ℝ}

/-! ### Restricted eigenvalues -/

variable (G) in
/-- The **restricted eigenvalues** of a graph: the eigenvalues of the adjacency matrix with an
eigenvector whose entries sum to zero. For a regular graph they are the eigenvalues of the
adjacency matrix on the orthogonal complement of the all-ones vector. -/
def restrictedEigenvalues : Set ℝ :=
  {θ | ∃ u : V → ℝ, u ≠ 0 ∧ ∑ x, u x = 0 ∧ G.adjMatrix ℝ *ᵥ u = θ • u}

/-- A real number is a restricted eigenvalue exactly when it has an eigenvector whose entries sum
to zero. -/
theorem mem_restrictedEigenvalues_iff :
    θ ∈ G.restrictedEigenvalues ↔
      ∃ u : V → ℝ, u ≠ 0 ∧ ∑ x, u x = 0 ∧ G.adjMatrix ℝ *ᵥ u = θ • u :=
  Iff.rfl

/-- **The degree of a connected regular graph is not a restricted eigenvalue.** -/
theorem Connected.natCast_notMem_restrictedEigenvalues (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) : (k : ℝ) ∉ G.restrictedEigenvalues := by
  rintro ⟨u, hu, hsum, hA⟩
  have := hc.nonempty
  -- The eigenspace for `k` is spanned by the all-ones vector.
  have hmem : u ∈ Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin (k : ℝ) :=
    Module.End.mem_eigenspace_iff.2 hA
  rw [hc.eigenspace_adjMatrix_eq_span hk, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, rfl⟩ := hmem
  have ha : a = 0 := by simpa [Fintype.card_ne_zero] using hsum
  exact hu (by rw [ha, zero_smul])

variable [DecidableEq V]

/-- Every restricted eigenvalue is an eigenvalue of the adjacency matrix. -/
theorem restrictedEigenvalues_subset_spectrum :
    G.restrictedEigenvalues ⊆ spectrum ℝ (G.adjMatrix ℝ) := fun _ ⟨u, hu, _, hA⟩ ↦
  mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨u, hu, hA⟩

/-- The adjacency spectrum of a regular graph consists of the degree and the restricted
eigenvalues. -/
theorem IsRegularOfDegree.spectrum_adjMatrix_eq_insert [Nonempty V]
    (hk : G.IsRegularOfDegree k) :
    spectrum ℝ (G.adjMatrix ℝ) = insert (k : ℝ) G.restrictedEigenvalues := by
  ext θ
  rw [Set.mem_insert_iff]
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hθ ↦ ?_, ?_⟩
  · obtain ⟨u, hu, hA⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 h
    have hsum := hk.sum_adjMatrix_mulVec u
    simp only [hA, Pi.smul_apply, smul_eq_mul, ← mul_sum] at hsum
    exact ⟨u, hu, (mul_eq_mul_right_iff.1 hsum).resolve_left hθ, hA⟩
  · rintro (rfl | hθ)
    · exact hk.mem_spectrum_adjMatrix (R := ℝ)
    · exact restrictedEigenvalues_subset_spectrum hθ

end RestrictedEigenvalues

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

/-- Adding `t` times the identity to the adjacency matrix shifts its spectrum by `t`. -/
theorem roots_charpoly_adjMatrix_add_smul_one (t : ℝ) :
    (G.adjMatrix ℝ + t • 1).charpoly.roots = G.adjSpectrum.map (· + t) := by
  have hA := G.isHermitian_adjMatrix ℝ
  have hAt : (G.adjMatrix ℝ + t • 1).IsHermitian :=
    hA.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  rw [hAt.roots_charpoly_eq_eigenvalues₀, hA.eigenvalues₀_add_smul_one t hAt, adjSpectrum_def,
    adjEigenvalues_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp [Pi.add_apply]

/-- Membership in the adjacency spectrum is membership in the real spectrum of `A`. -/
theorem mem_adjSpectrum_iff {θ : ℝ} : θ ∈ G.adjSpectrum ↔ θ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  rw [adjSpectrum_eq_roots_charpoly, mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- The distinct adjacency eigenvalues are the image of the eigenvalue enumeration. -/
theorem adjSpectrum_toFinset_eq_image_eigenvalues :
    G.adjSpectrum.toFinset = univ.image (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  ext θ
  simp [mem_adjSpectrum_iff, (G.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues,
    Set.mem_range]

/-- The empty graph on `n` vertices has adjacency spectrum `0` with multiplicity `n`. -/
@[simp]
theorem adjSpectrum_bot :
    (⊥ : SimpleGraph V).adjSpectrum = Multiset.replicate (Fintype.card V) 0 := by
  rw [adjSpectrum_eq_roots_charpoly, adjMatrix_bot, charpoly_zero, roots_X_pow,
    Multiset.nsmul_singleton]

/-- The empty graph on `n` vertices has Laplacian spectrum `0` with multiplicity `n`. -/
@[simp]
theorem lapSpectrum_bot :
    (⊥ : SimpleGraph V).lapSpectrum = Multiset.replicate (Fintype.card V) 0 := by
  rw [lapSpectrum_eq_roots_charpoly, lapMatrix_bot, charpoly_zero, roots_X_pow,
    Multiset.nsmul_singleton]

/-- The empty graph on `n` vertices has signless Laplacian spectrum `0` with multiplicity `n`. -/
@[simp]
theorem signlessLapSpectrum_bot :
    (⊥ : SimpleGraph V).signlessLapSpectrum = Multiset.replicate (Fintype.card V) 0 := by
  rw [signlessLapSpectrum_eq_roots_charpoly, signlessLapMatrix_bot, charpoly_zero, roots_X_pow,
    Multiset.nsmul_singleton]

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

/-- The multiplicity of `θ` in the adjacency spectrum is the nullity of `θ I - A`. -/
theorem count_adjSpectrum_eq_card_sub_rank (θ : ℝ) :
    G.adjSpectrum.count θ = Fintype.card V - (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  have h : End.eigenspace (toLin' (G.adjMatrix ℝ)) θ =
      LinearMap.ker (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin := by
    ext v
    simp [sub_eq_zero, eq_comm]
  rw [count_adjSpectrum, h, finrank_ker_mulVecLin]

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

variable {G} in
/-- For a `k`-regular graph the Laplacian spectrum consists of the values `k - θ` for `θ` in the
adjacency spectrum. -/
theorem IsRegularOfDegree.lapSpectrum_eq_map_adjSpectrum {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.lapSpectrum = G.adjSpectrum.map fun θ ↦ (k : ℝ) - θ := by
  have h : G.lapEigenvalues = (fun θ ↦ (k : ℝ) - θ) ∘ G.adjEigenvalues ∘ Fin.revPerm :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply, (hG.lapEigenvalues_eq G i).1]
  rw [lapSpectrum_eq_map_lapEigenvalues, h, ← Multiset.map_map, ← Multiset.map_map,
    Multiset.map_univ_val_equiv, adjSpectrum_def]

variable {G} in
/-- For a `k`-regular graph the signless Laplacian spectrum consists of the values `k + θ` for `θ`
in the adjacency spectrum. -/
theorem IsRegularOfDegree.signlessLapSpectrum_eq_map_adjSpectrum {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    G.signlessLapSpectrum = G.adjSpectrum.map fun θ ↦ (k : ℝ) + θ := by
  rw [signlessLapSpectrum_eq_map_signlessLapEigenvalues, adjSpectrum_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ (hG.lapEigenvalues_eq G i).2

/-! ### Second and third spectral moments -/

/-- The sum of the squares of the adjacency eigenvalues, over the adjacency spectrum, is twice
the number of edges. -/
@[simp]
theorem sum_map_sq_adjSpectrum : (G.adjSpectrum.map (· ^ 2)).sum = 2 * (#G.edgeFinset : ℝ) := by
  rw [adjSpectrum_def, Multiset.map_map]
  exact G.sum_adjEigenvalues_sq

/-- The sum of the cubes of the adjacency eigenvalues, over the adjacency spectrum, is six times
the number of triangles. -/
@[simp]
theorem sum_map_pow_three_adjSpectrum :
    (G.adjSpectrum.map (· ^ 3)).sum = 6 * (#(G.cliqueFinset 3) : ℝ) := by
  rw [adjSpectrum_def, Multiset.map_map]
  exact G.sum_adjEigenvalues_pow_three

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

/-! ### The smallest eigenvalue -/

/-- The smallest adjacency eigenvalue lies in the adjacency spectrum. -/
theorem smallestEigenvalue_mem_adjSpectrum [Nonempty V] :
    G.smallestEigenvalue ∈ G.adjSpectrum := by
  rw [smallestEigenvalue_def, adjSpectrum_def]
  exact Multiset.mem_map_of_mem _ (mem_univ_val _)

/-- Every element of the adjacency spectrum is at least the smallest adjacency eigenvalue. -/
theorem smallestEigenvalue_le_of_mem_adjSpectrum [Nonempty V] {θ : ℝ} (h : θ ∈ G.adjSpectrum) :
    G.smallestEigenvalue ≤ θ := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact G.smallestEigenvalue_le_adjEigenvalues i

/-- The smallest adjacency eigenvalue is the least element of the adjacency spectrum: a value
that lies in the spectrum and bounds it from below is the smallest eigenvalue. -/
theorem smallestEigenvalue_eq_of_isLeast [Nonempty V] {θ : ℝ}
    (h : IsLeast {x | x ∈ G.adjSpectrum} θ) : G.smallestEigenvalue = θ :=
  le_antisymm (G.smallestEigenvalue_le_of_mem_adjSpectrum h.1)
    (h.2 G.smallestEigenvalue_mem_adjSpectrum)

/-! ### The second eigenvalue -/

/-- Removing one copy of `θ₁` from the adjacency spectrum leaves the multiset of the sorted
adjacency eigenvalues at the indices other than `0`. -/
private theorem adjSpectrum_erase_largestEigenvalue [Nonempty V] :
    G.adjSpectrum.erase G.largestEigenvalue =
      ((univ : Finset (Fin (Fintype.card V))).erase ⟨0, Fintype.card_pos⟩).val.map
        G.adjEigenvalues := by
  rw [adjSpectrum_def, ← Multiset.cons_erase (mem_univ_val ⟨0, Fintype.card_pos⟩),
    Multiset.map_cons, largestEigenvalue_def, Multiset.erase_cons_head, Finset.erase_val]

/-- On at least two vertices, `θ₂` lies in the adjacency spectrum with one copy of `θ₁` removed.
Together with `SimpleGraph.le_secondAdjEigenvalue_of_mem_erase_adjSpectrum`, `θ₂` is the greatest
element of that multiset; this computes `θ₂` from the spectrum as a multiset. -/
theorem secondAdjEigenvalue_mem_erase_adjSpectrum [Nonempty V] (h : 2 ≤ Fintype.card V) :
    G.secondAdjEigenvalue ∈ G.adjSpectrum.erase G.largestEigenvalue := by
  rw [adjSpectrum_erase_largestEigenvalue, G.secondAdjEigenvalue_eq h]
  exact Multiset.mem_map_of_mem _ (Finset.mem_def.1 (Finset.mem_erase.2 ⟨by simp, mem_univ _⟩))

/-- Every element of the adjacency spectrum with one copy of `θ₁` removed is at most `θ₂`. -/
theorem le_secondAdjEigenvalue_of_mem_erase_adjSpectrum [Nonempty V] {θ : ℝ}
    (h : θ ∈ G.adjSpectrum.erase G.largestEigenvalue) : θ ≤ G.secondAdjEigenvalue := by
  rw [adjSpectrum_erase_largestEigenvalue] at h
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 h
  have hi0 := (Finset.mem_erase.1 (Finset.mem_def.2 hi)).1
  exact G.adjEigenvalues_le_secondAdjEigenvalue fun h0 ↦ hi0 (Fin.ext h0)

/-- The Ramanujan property read on the adjacency spectrum: every eigenvalue `θ` with
`|θ| ≠ q + 1` satisfies `|θ| ≤ 2 √q`. -/
theorem isRamanujan_iff_adjSpectrum (q : ℕ) :
    G.IsRamanujan q ↔ ∀ θ ∈ G.adjSpectrum, |θ| ≠ q + 1 → |θ| ≤ 2 * √q := by
  simp [isRamanujan_iff_adjEigenvalues, adjSpectrum_def]

/-- Every element of the adjacency spectrum has absolute value at most the maximum vertex
degree. -/
theorem abs_le_maxDegree_of_mem_adjSpectrum {θ : ℝ} (h : θ ∈ G.adjSpectrum) :
    |θ| ≤ G.maxDegree := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact G.abs_adjEigenvalues_le_maxDegree i

variable {G} in
/-- In a `k`-regular graph every adjacency eigenvalue has absolute value at most `k`. -/
theorem IsRegularOfDegree.abs_le_of_mem_adjSpectrum {k : ℕ} (hk : G.IsRegularOfDegree k) {θ : ℝ}
    (hθ : θ ∈ G.adjSpectrum) : |θ| ≤ k := by
  rw [adjSpectrum_def] at hθ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hθ
  exact abs_adjEigenvalues_le_of_isRegularOfDegree hk i

/-- The characteristic polynomial of the adjacency matrix vanishes at the largest adjacency
eigenvalue. -/
@[simp]
theorem eval_charpoly_adjMatrix_largestEigenvalue [Nonempty V] :
    (G.adjMatrix ℝ).charpoly.eval G.largestEigenvalue = 0 := by
  have h := G.largestEigenvalue_mem_adjSpectrum
  rw [adjSpectrum_eq_roots_charpoly] at h
  exact isRoot_of_mem_roots h

/-- The characteristic polynomial of the adjacency matrix is nonnegative on `[θ₁(G), ∞)`. -/
theorem eval_charpoly_adjMatrix_nonneg [Nonempty V] {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    0 ≤ (G.adjMatrix ℝ).charpoly.eval x := by
  rw [charpoly_adjMatrix_eq_prod, eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_nonneg fun y hy ↦ ?_
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa using (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans hx

/-- The characteristic polynomial of the adjacency matrix is positive on `(θ₁(G), ∞)`. -/
theorem eval_charpoly_adjMatrix_pos [Nonempty V] {x : ℝ} (hx : G.largestEigenvalue < x) :
    0 < (G.adjMatrix ℝ).charpoly.eval x := by
  rw [charpoly_adjMatrix_eq_prod, eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_pos fun y hy ↦ ?_
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa using (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans_lt hx

/-! ### The algebraic connectivity of a regular graph -/

variable {G} in
/-- For a `k`-regular graph on a nonempty vertex type, the algebraic connectivity is `k - θ₂`.
(On one vertex, `k = 0` and both sides are `0`.) -/
theorem IsRegularOfDegree.algebraicConnectivity_eq [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) : G.algebraicConnectivity = k - G.secondAdjEigenvalue := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hk : k = 0 := by
      have := hG.degree_eq v ▸ G.degree_lt_card_verts v
      omega
    rw [G.algebraicConnectivity_of_lt_two hV, G.secondAdjEigenvalue_of_card_lt_two hV, hk,
      Nat.cast_zero, sub_zero]
  · -- The index `n - 2` of `ν_{n-1}` is reversed to the index `1` of `θ₂`.
    have hrev : (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V)).rev = ⟨1, hV⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [G.algebraicConnectivity_of_two_le hV, (hG.lapEigenvalues_eq G _).1, hrev,
      G.secondAdjEigenvalue_eq hV]

/-! ### Spectra from idempotent decompositions -/

section Idempotents

variable {G} {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {E : ι → Matrix V V 𝕜} {θ : ι → ℝ}

/-- **The adjacency spectrum of an idempotent decomposition.** If the adjacency matrix over `𝕜`
is `∑ i, θ i • E i` for a complete orthogonal family of idempotent matrices `E` and reals `θ i`,
the adjacency spectrum is `∑ i, replicate (rank (E i)) (θ i)`. -/
theorem adjSpectrum_eq_sum_replicate_rank (hE : CompleteOrthogonalIdempotents E)
    (hA : G.adjMatrix 𝕜 = ∑ i, (θ i : 𝕜) • E i) :
    G.adjSpectrum = ∑ i, Multiset.replicate (E i).rank (θ i) := by
  have hmap := G.adjMatrix_map (algebraMap ℝ 𝕜)
  have hS : ((G.adjMatrix ℝ).map (algebraMap ℝ 𝕜)).IsHermitian :=
    hmap ▸ G.isHermitian_adjMatrix 𝕜
  rw [← (G.isHermitian_adjMatrix 𝕜).map_eigenvalues₀_eq_sum_replicate_rank hE hA,
    IsHermitian.eigenvalues₀_congr hmap.symm _ hS,
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀_map_algebraMap hS, adjSpectrum_def,
    adjEigenvalues_def]

/-- If the adjacency matrix over `𝕜` is `∑ i, θ i • E i` for a complete orthogonal family of
idempotent matrices `E` and distinct reals `θ i`, the multiplicity of `θ i` in the adjacency
spectrum is `rank (E i)`. -/
theorem count_adjSpectrum_eq_rank (hE : CompleteOrthogonalIdempotents E)
    (hA : G.adjMatrix 𝕜 = ∑ i, (θ i : 𝕜) • E i) (hθ : Function.Injective θ) (i : ι) :
    G.adjSpectrum.count (θ i) = (E i).rank := by
  classical
  rw [adjSpectrum_eq_sum_replicate_rank hE hA, Multiset.count_sum']
  simp [Multiset.count_replicate, hθ.eq_iff]

end Idempotents

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-! ### Induced subgraphs -/

/-- Every adjacency eigenvalue of an induced subgraph is at most the largest adjacency eigenvalue
of the ambient graph. Unlike `SimpleGraph.Embedding.largestEigenvalue_le`, the induced subgraph
may have an empty vertex type. -/
theorem Embedding.le_largestEigenvalue_of_mem_adjSpectrum [Nonempty V] (f : H ↪g G) {θ : ℝ}
    (hθ : θ ∈ H.adjSpectrum) : θ ≤ G.largestEigenvalue := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hθ
  exact (f.adjEigenvalues_le i).trans (G.adjEigenvalues_le_largestEigenvalue _)

/-! ### Two graphs with the same spectrum -/

/-- Graphs with the same adjacency spectrum have the same largest adjacency eigenvalue. -/
theorem largestEigenvalue_eq_of_adjSpectrum_eq [Nonempty V] [Nonempty W]
    (h : G.adjSpectrum = H.adjSpectrum) : G.largestEigenvalue = H.largestEigenvalue :=
  le_antisymm (H.le_largestEigenvalue_of_mem_adjSpectrum (h ▸ G.largestEigenvalue_mem_adjSpectrum))
    (G.le_largestEigenvalue_of_mem_adjSpectrum (h ▸ H.largestEigenvalue_mem_adjSpectrum))

/-- Isomorphic graphs have the same adjacency spectrum. -/
theorem Iso.adjSpectrum_eq (e : G ≃g H) : G.adjSpectrum = H.adjSpectrum := by
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly, ← e.reindex_adjMatrix ℝ,
    charpoly_reindex]

/-- The Ramanujan property is invariant under graph isomorphism. -/
theorem Iso.isRamanujan_iff (e : G ≃g H) {q : ℕ} : G.IsRamanujan q ↔ H.IsRamanujan q := by
  rw [isRamanujan_iff_adjSpectrum, isRamanujan_iff_adjSpectrum, e.adjSpectrum_eq]

end SimpleGraph
