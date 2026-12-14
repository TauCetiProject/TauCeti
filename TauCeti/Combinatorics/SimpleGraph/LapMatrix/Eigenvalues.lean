/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Data.Fintype.Fin

/-!
# The sorted Laplacian eigenvalues of a finite simple graph

For a finite simple graph `G` on `n` vertices, `SimpleGraph.lapEigenvalues G : Fin n → ℝ` lists
the eigenvalues of the Laplacian `G.lapMatrix ℝ`, with multiplicity, in nonincreasing order:
index `0` carries the largest eigenvalue `ν₁` and index `n - 1` the smallest `νₙ`. They are
Mathlib's `Matrix.IsHermitian.eigenvalues₀` of the Laplacian. Their sum is twice the number of
edges (`SimpleGraph.sum_lapEigenvalues`), by `SimpleGraph.trace_lapMatrix_eq_twice_card_edges` and
`Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace` and
`SimpleGraph.sum_degrees_eq_twice_card_edges`.

The Laplacian is positive semidefinite, so all its eigenvalues are nonnegative. Its kernel has
one dimension for every connected component, so its rank is `n` minus the number `c` of
components (`SimpleGraph.rank_lapMatrix_add_card_connectedComponent`), and at most the number of
edges (`SimpleGraph.rank_lapMatrix_le_card_edgeFinset`). The positive eigenvalues
of a positive-semidefinite matrix are the first `rank` entries of the sorted list, so the
eigenvalue at index `i` vanishes exactly when `n ≤ i + c`
(`SimpleGraph.lapEigenvalues_eq_zero_iff`), and the eigenvalue `0` occurs exactly `c` times
(`SimpleGraph.card_lapEigenvalues_eq_zero`). In particular the smallest eigenvalue is `0`.

The largest eigenvalue `SimpleGraph.largestLapEigenvalue` is the entry at index `0` on a nonempty
vertex type; it bounds the quadratic form, `xᵀLx ≤ ν₁ · xᵀx`
(`SimpleGraph.dotProduct_mulVec_lapMatrix_le`). The algebraic connectivity
`SimpleGraph.algebraicConnectivity` is the second smallest eigenvalue `νₙ₋₁`, at index `n - 2`,
and `0` by convention when `n ≤ 1`; for `n ≥ 2` it is positive exactly when the graph is
connected (`SimpleGraph.algebraicConnectivity_pos_iff_connected`).

By `SimpleGraph.abs_lapMatrix_apply`, the absolute row sums of the Laplacian are the
row sums of the signless Laplacian. This gives
`SimpleGraph.lapEigenvalues_le_two_mul_maxDegree` via `spectrum.norm_le_norm_of_mem`.

## Laplacian spectrum

`SimpleGraph.lapSpectrum` is the multiset of roots of the real Laplacian characteristic polynomial.
`SimpleGraph.card_lapSpectrum` counts its entries, `SimpleGraph.mem_lapSpectrum_iff` identifies its
support with the real matrix spectrum, and `SimpleGraph.sum_lapSpectrum` gives its sum.
`SimpleGraph.lapSpectrum_eq_map_lapEigenvalues` relates the multiset to the sorted list, and
`SimpleGraph.lapEigenvalues_eq_of_lapSpectrum_eq` reads the sorted list off the multiset when the
multiset is given as the values of a nonincreasing function.

The second-moment identity `SimpleGraph.sum_map_sq_lapSpectrum` is adapted from
`ASGT/LineSystemsAndSwitching/SpectralDetermination.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 1.3.7 (the multiplicity of the Laplacian eigenvalue `0` is the number of
  connected components).
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973).
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Operator

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The rank of the Laplacian plus the number of connected components is the number of
vertices: the kernel of the Laplacian has one dimension for every connected component. -/
theorem rank_lapMatrix_add_card_connectedComponent :
    (G.lapMatrix ℝ).rank + Fintype.card G.ConnectedComponent = Fintype.card V := by
  rw [card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix, ← finrank_range_mulVecLin,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- The rank of the Laplacian is at most the number of edges. -/
theorem rank_lapMatrix_le_card_edgeFinset : (G.lapMatrix ℝ).rank ≤ #G.edgeFinset := by
  -- A graph on `n` vertices with `c` components has at least `n - c` edges.
  have h := G.card_le_ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← coe_edgeFinset,
    Set.ncard_coe_finset] at h
  have := G.rank_lapMatrix_add_card_connectedComponent
  omega

/-! ### The Laplacian spectrum -/

/-- The eigenvalues of the real Laplacian of `G`, counted with multiplicity. -/
noncomputable def lapSpectrum : Multiset ℝ :=
  (G.lapMatrix ℝ).charpoly.roots

/-- The Laplacian spectrum consists of the roots of the Laplacian characteristic polynomial. -/
@[simp ←] theorem lapSpectrum_eq_roots_charpoly :
    G.lapSpectrum = (G.lapMatrix ℝ).charpoly.roots := (rfl)

/-- The Laplacian spectrum has one entry for each vertex, counting multiplicity. -/
@[simp] theorem card_lapSpectrum : G.lapSpectrum.card = Fintype.card V := by
  rw [G.lapSpectrum_eq_roots_charpoly,
    ← (G.isHermitian_lapMatrix ℝ).splits_charpoly.natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim]

/-- Membership in the Laplacian eigenvalue multiset is membership in the real matrix spectrum. -/
@[simp] theorem mem_lapSpectrum_iff {μ : ℝ} :
    μ ∈ G.lapSpectrum ↔ μ ∈ spectrum ℝ (G.lapMatrix ℝ) := by
  rw [G.lapSpectrum_eq_roots_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- The Laplacian eigenvalues sum to twice the number of edges of `G`.
See Brouwer and Haemers, *Spectra of Graphs*, §1.3. -/
@[simp] theorem sum_lapSpectrum : G.lapSpectrum.sum = 2 * (G.edgeFinset.card : ℝ) := by
  rw [G.lapSpectrum_eq_roots_charpoly,
    ← trace_eq_sum_roots_charpoly_of_splits (G.isHermitian_lapMatrix ℝ).splits_charpoly,
    G.trace_lapMatrix_eq_twice_card_edges (R := ℝ)]

/-! ### The sorted eigenvalues -/

/-- The Laplacian eigenvalues of `G`, with multiplicity, in nonincreasing order: index `0`
carries the largest one and index `n - 1` the smallest. -/
noncomputable def lapEigenvalues : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

theorem lapEigenvalues_def :
    G.lapEigenvalues = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := (rfl)

/-- Each eigenvalue of `G.lapMatrix ℝ` is at most twice the maximum vertex degree.
See Brouwer–Haemers, *Spectra of Graphs*, Proposition 3.9.1. -/
theorem lapEigenvalues_le_two_mul_maxDegree (i : Fin (Fintype.card V)) :
    G.lapEigenvalues i ≤ 2 * (G.maxDegree : ℝ) := by
  have hspec : G.lapEigenvalues i ∈ spectrum ℝ (G.lapMatrix ℝ) :=
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀_mem_spectrum_real i
  have hrow (v w : V) : ‖G.lapMatrix ℝ v w‖ ≤ G.signlessLapMatrix ℝ v w := by
    rw [Real.norm_eq_abs, G.abs_lapMatrix_apply]
  exact (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hspec).trans
    (G.linfty_opNorm_le_two_mul_maxDegree_of_forall_norm_apply_le_signlessLapMatrix hrow))

/-- The Laplacian spectrum is the multiset of entries in the sorted eigenvalue list. -/
theorem lapSpectrum_eq_map_lapEigenvalues :
    G.lapSpectrum = Finset.univ.val.map G.lapEigenvalues := by
  rw [G.lapSpectrum_eq_roots_charpoly, G.lapEigenvalues_def]
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
    (G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- The sum of the squares of the Laplacian eigenvalues is `∑ᵥ dᵥ² + 2m`, where `m` is the
number of edges. -/
@[simp]
theorem sum_map_sq_lapSpectrum :
    (G.lapSpectrum.map (· ^ 2)).sum = ∑ v, (G.degree v : ℝ) ^ 2 + 2 * #G.edgeFinset := by
  have h := G.trace_sq_degMatrix_add_smul_adjMatrix ℝ (-1)
  rw [neg_one_smul, ← sub_eq_add_neg, ← lapMatrix, neg_one_sq, one_mul] at h
  rw [lapSpectrum_eq_map_lapEigenvalues, Multiset.map_map, lapEigenvalues_def, ← h]
  exact ((G.isHermitian_lapMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow 2).trans
    RCLike.re_to_real

/-- The sum of `G.lapEigenvalues`, counted with multiplicity, is twice the number of edges of `G`.
See Brouwer and Haemers, *Spectra of Graphs*, §1.3. -/
theorem sum_lapEigenvalues : ∑ i, G.lapEigenvalues i = 2 * (G.edgeFinset.card : ℝ) := by
  rw [G.lapEigenvalues_def, (G.isHermitian_lapMatrix ℝ).sum_eigenvalues₀_eq_re_trace]
  rw [RCLike.re_to_real, G.trace_lapMatrix_eq_twice_card_edges (R := ℝ)]

/-- The Laplacian eigenvalues are listed in nonincreasing order. -/
theorem lapEigenvalues_antitone : Antitone G.lapEigenvalues :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone

/-- The Laplacian eigenvalues are nonnegative. -/
theorem lapEigenvalues_nonneg (i : Fin (Fintype.card V)) : 0 ≤ G.lapEigenvalues i :=
  (posSemidef_lapMatrix ℝ G).eigenvalues₀_nonneg i

/-- The Laplacian eigenvalue at index `i` is positive exactly when `i + c < n`, where `c` is the
number of connected components. -/
theorem lapEigenvalues_pos_iff (i : Fin (Fintype.card V)) :
    0 < G.lapEigenvalues i ↔ (i : ℕ) + Fintype.card G.ConnectedComponent < Fintype.card V := by
  have hrank := G.rank_lapMatrix_add_card_connectedComponent
  exact ((posSemidef_lapMatrix ℝ G).eigenvalues₀_pos_iff i).trans (by omega)

/-- The Laplacian eigenvalue at index `i` vanishes exactly when `n ≤ i + c`, where `c` is the
number of connected components: the zero eigenvalues are the last `c` entries. -/
theorem lapEigenvalues_eq_zero_iff (i : Fin (Fintype.card V)) :
    G.lapEigenvalues i = 0 ↔ Fintype.card V ≤ i + Fintype.card G.ConnectedComponent := by
  have hrank := G.rank_lapMatrix_add_card_connectedComponent
  exact ((posSemidef_lapMatrix ℝ G).eigenvalues₀_eq_zero_iff i).trans (by omega)

/-- The eigenvalue `0` of the Laplacian occurs exactly as often as there are connected
components (Brouwer–Haemers, Proposition 1.3.7). -/
theorem card_lapEigenvalues_eq_zero :
    #{i | G.lapEigenvalues i = 0} = Fintype.card G.ConnectedComponent := by
  have h := (G.isHermitian_lapMatrix ℝ).card_eigenvalues₀_eq_zero_add_rank
  rw [← lapEigenvalues_def] at h
  have := G.rank_lapMatrix_add_card_connectedComponent
  omega

/-- The smallest Laplacian eigenvalue, at index `n - 1`, is `0`. -/
theorem lapEigenvalues_eq_zero_of_add_one_eq {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) + 1 = Fintype.card V) : G.lapEigenvalues i = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Fin.pos i)
  have := Fintype.card_pos (α := G.ConnectedComponent)
  exact (G.lapEigenvalues_eq_zero_iff i).mpr (by omega)

/-- The sorted Laplacian eigenvalues are determined by the Laplacian spectrum: if the spectrum is
the multiset of values `f 0, …, f (n - 1)` of a nonincreasing `f : ℕ → ℝ`, then the eigenvalue at
index `j` is `f j`. -/
theorem lapEigenvalues_eq_of_lapSpectrum_eq {f : ℕ → ℝ} (hf : Antitone f)
    (h : G.lapSpectrum = (Multiset.range (Fintype.card V)).map f) (j : Fin (Fintype.card V)) :
    G.lapEigenvalues j = f j := by
  have hl : List.ofFn G.lapEigenvalues = List.ofFn fun j : Fin (Fintype.card V) ↦ f j := by
    refine List.Perm.eq_of_sortedGE ?_ ?_ ?_
    · exact List.sortedGE_ofFn_iff.2 G.lapEigenvalues_antitone
    · exact List.sortedGE_ofFn_iff.2 (hf.comp_monotone Fin.val_strictMono.monotone)
    · rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map,
        ← lapSpectrum_eq_map_lapEigenvalues, h, Fin.univ_val_map_eq_map_range]
  exact congrFun (List.ofFn_injective hl) j

/-! ### The largest eigenvalue -/

/-- The largest Laplacian eigenvalue `ν₁` of a graph on a nonempty vertex type, at index `0`. -/
noncomputable def largestLapEigenvalue [Nonempty V] : ℝ :=
  G.lapEigenvalues ⟨0, Fintype.card_pos⟩

theorem largestLapEigenvalue_def [Nonempty V] :
    G.largestLapEigenvalue = G.lapEigenvalues ⟨0, Fintype.card_pos⟩ := (rfl)

/-- Every Laplacian eigenvalue is at most the largest one. -/
theorem lapEigenvalues_le_largestLapEigenvalue [Nonempty V] (i : Fin (Fintype.card V)) :
    G.lapEigenvalues i ≤ G.largestLapEigenvalue :=
  G.lapEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i))

theorem largestLapEigenvalue_nonneg [Nonempty V] : 0 ≤ G.largestLapEigenvalue :=
  G.lapEigenvalues_nonneg _

/-- **The variational upper bound for the largest Laplacian eigenvalue.** For every real vector
`x`, the quadratic form `xᵀLx` is at most `ν₁ · xᵀx`. -/
theorem dotProduct_mulVec_lapMatrix_le [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ G.largestLapEigenvalue * (x ⬝ᵥ x) := by
  simpa [largestLapEigenvalue_def, lapEigenvalues_def] using
    ((G.isHermitian_lapMatrix ℝ).re_star_dotProduct_mulVec_mem_Icc x).2

/-! ### The algebraic connectivity -/

/-- The algebraic connectivity `a(G)`: the second smallest Laplacian eigenvalue `νₙ₋₁`, at
index `n - 2`, when `G` has at least two vertices, and `0` otherwise. -/
noncomputable def algebraicConnectivity : ℝ :=
  if h : 2 ≤ Fintype.card V then G.lapEigenvalues ⟨Fintype.card V - 2, by omega⟩ else 0

theorem algebraicConnectivity_of_two_le (h : 2 ≤ Fintype.card V) :
    G.algebraicConnectivity = G.lapEigenvalues ⟨Fintype.card V - 2, by omega⟩ :=
  dite_eq_left h

theorem algebraicConnectivity_of_lt_two (h : Fintype.card V < 2) :
    G.algebraicConnectivity = 0 :=
  dite_eq_right (by omega)

theorem algebraicConnectivity_nonneg : 0 ≤ G.algebraicConnectivity := by
  unfold algebraicConnectivity
  split_ifs
  exacts [G.lapEigenvalues_nonneg _, le_rfl]

/-- On at least two vertices, the algebraic connectivity is positive exactly when the graph is
connected (Fiedler). -/
theorem algebraicConnectivity_pos_iff_connected (h : 2 ≤ Fintype.card V) :
    0 < G.algebraicConnectivity ↔ G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have := Fintype.card_pos (α := G.ConnectedComponent)
  rw [G.algebraicConnectivity_of_two_le h, lapEigenvalues_pos_iff, Fin.val_mk,
    ← card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card]
  omega

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Isomorphic graphs have the same Laplacian spectrum. -/
theorem Iso.lapSpectrum_eq (e : G ≃g H) : G.lapSpectrum = H.lapSpectrum := by
  rw [lapSpectrum_eq_roots_charpoly, lapSpectrum_eq_roots_charpoly, ← e.reindex_lapMatrix,
    charpoly_reindex]

end SimpleGraph
