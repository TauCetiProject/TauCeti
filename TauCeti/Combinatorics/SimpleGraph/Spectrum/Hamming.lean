/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamming
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.Prod
import TauCeti.Combinatorics.SimpleGraph.Spectrum.BoxProd

/-!
# The adjacency spectra of the Hamming graphs and the hypercubes

For a nonempty alphabet `Q` with `q` letters, the adjacency spectrum of the Hamming graph
`H(d, q)` is the multiset containing `d (q - 1) - q i` with multiplicity `C(d, i) (q - 1)^i`,
for `i = 0, …, d` (the eigenvalues being the terms with positive multiplicity). At `Q = Bool`
this is
the spectrum of the hypercube `Q_d`: the eigenvalue `d - 2 i` with multiplicity `C(d, i)`.

The proof is by induction on `d`. The graph `H(0, q)` has a single vertex. Splitting off the first
coordinate gives `H(d + 1, q) ≅ H(d, q) □ K_q` (`SimpleGraph.hammingGraphSuccIso`), and the
spectrum of a box product with `K_q`, whose spectrum is `q - 1, (-1)^(q - 1)`, is the spectrum of
the first factor shifted by `q - 1`, together with `q - 1` copies of it shifted by `-1`
(`SimpleGraph.adjSpectrum_boxProd_top`). Each term `d (q - 1) - q i` in the spectrum of
`H(d, q)` thus
contributes `(d + 1)(q - 1) - q i` and `(d + 1)(q - 1) - q (i + 1)`, and Pascal's rule
`C(d + 1, i + 1) = C(d, i) + C(d, i + 1)` collects the multiplicities.

The closed form also holds for `d = 0` (one vertex, eigenvalue `0`) and for `q = 1` (one vertex,
since only the term `i = 0` has a nonzero multiplicity). The alphabet must be nonempty: over the
empty alphabet `H(1, 0)` has no vertex, while the formula for `d = 1` has one element, the term
`i = 0` with multiplicity `C(1, 0) (0 - 1)^0 = 1` in natural-number arithmetic.

## Main results

* `SimpleGraph.adjSpectrum_hammingGraph`: the adjacency spectrum of `H(d, q)`.
* `SimpleGraph.adjSpectrum_hypercube`: the adjacency spectrum of `Q_d`.
* `SimpleGraph.secondAdjEigenvalue_hammingGraph`, `SimpleGraph.secondAdjEigenvalue_hypercube`:
  for `d ≥ 1` and `q ≥ 2`, `θ₂(H(d, q)) = d (q - 1) - q`, in particular `θ₂(Q_d) = d - 2`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.6,
  p. 10, and §12.4.1, p. 178.

The hypercube spectrum was formalized before in the formal-papers project
(`HypercubeSpectrum.lean` for arXiv:2608.27887 and `Hypercubes.lean` for arXiv:2202.02633), and
Hamming graphs in PaperLib (`Combinatorics/SimpleGraph/HammingGraph.lean`); this file derives the
spectrum of `H(d, q)` from the box product decomposition instead.
-/

public section

open Finset Multiset

namespace SimpleGraph

/-- The inductive step of the Hamming spectrum, with `q = k + 1`: shifting the spectrum of
`H(d, q)` by `k` and adding `k` copies of it shifted by `-1` gives the spectrum of
`H(d + 1, q)`. -/
private theorem hamming_step (d k : ℕ) :
    (∑ i ∈ range (d + 1), replicate (d.choose i * k ^ i) ((d : ℝ) * k - (k + 1) * i)).map
        (· + (k : ℝ)) +
      k • (∑ i ∈ range (d + 1), replicate (d.choose i * k ^ i)
        ((d : ℝ) * k - (k + 1) * i)).map (· - 1) =
      ∑ i ∈ range (d + 2), replicate ((d + 1).choose i * k ^ i)
        (((d : ℝ) + 1) * k - (k + 1) * i) := by
  set θ : ℕ → ℝ := fun i ↦ ((d : ℝ) + 1) * k - (k + 1) * i with hθ
  set f : ℕ → Multiset ℝ := fun i ↦ replicate (d.choose i * k ^ i) (θ i) with hf
  -- Pascal's rule `C(d + 1, i + 1) = C(d, i) + C(d, i + 1)` splits the right-hand side.
  have hR : ∑ i ∈ range (d + 2), replicate ((d + 1).choose i * k ^ i) (θ i) =
      ∑ i ∈ range (d + 1), f i +
        ∑ i ∈ range (d + 1), replicate (d.choose i * k ^ (i + 1)) (θ (i + 1)) := by
    simpa only [Multiset.nsmul_replicate, hf] using
      (Finset.sum_choose_succ_nsmul (fun i _ ↦ replicate (k ^ i) (θ i)) d)
  rw [hR, ← coe_mapAddMonoidHom, ← coe_mapAddMonoidHom, map_sum, map_sum, Finset.smul_sum]
  simp only [coe_mapAddMonoidHom, Multiset.map_replicate, nsmul_replicate, hf]
  -- The term `i` contributes `θ i` with multiplicity `C(d, i) k^i` and `θ (i + 1)` with
  -- multiplicity `C(d, i) k^(i + 1)`.
  congr 1 <;> refine sum_congr rfl fun i _ ↦ ?_
  · congr 1
    rw [hθ]
    ring
  · congr 1
    · ring
    · rw [hθ]
      push_cast
      ring

/-- **The adjacency spectrum of the Hamming graph.** For a nonempty alphabet `Q` with `q`
letters, the adjacency spectrum of `H(d, q)` is the multiset containing `d (q - 1) - q i` with
multiplicity `C(d, i) (q - 1)^i`, for `i = 0, …, d` (positive multiplicity when `q > 1` or
`i = 0`). -/
theorem adjSpectrum_hammingGraph (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    (hammingGraph d Q).adjSpectrum =
      ∑ i ∈ Finset.range (d + 1), Multiset.replicate (d.choose i * (Fintype.card Q - 1) ^ i)
        ((d : ℝ) * (Fintype.card Q - 1) - Fintype.card Q * i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := Q))
  induction d with
  | zero =>
    -- `H(0, q)` has a single vertex, so it is the empty graph; `convert` closes the graph
    -- equation with `h` and leaves the comparison of the two multisets.
    have h : hammingGraph 0 Q = ⊥ := Subsingleton.elim _ _
    convert adjSpectrum_bot (V := Fin 0 → Q)
    simp
  | succ d ih =>
    rw [(hammingGraphSuccIso d Q).adjSpectrum_eq, adjSpectrum_boxProd_top, ih, hk]
    push_cast
    simp only [add_sub_cancel_right]
    exact hamming_step d k

/-- **The adjacency spectrum of the hypercube.** `Q_d` has the eigenvalue `d - 2 i` with
multiplicity `C(d, i)`, for `i = 0, …, d`. -/
theorem adjSpectrum_hypercube (d : ℕ) :
    (hypercube d).adjSpectrum =
      ∑ i ∈ Finset.range (d + 1), Multiset.replicate (d.choose i) ((d : ℝ) - 2 * i) := by
  rw [adjSpectrum_hammingGraph]
  norm_num

/-- **The second adjacency eigenvalue of the Hamming graph.** For `d ≥ 1` and an alphabet with
`q ≥ 2` letters, `θ₂(H(d, q)) = d (q - 1) - q`, the term `i = 1` of the spectrum. -/
@[simp]
theorem secondAdjEigenvalue_hammingGraph {d : ℕ} (hd : d ≠ 0) (Q : Type*) [Fintype Q]
    [DecidableEq Q] [Nontrivial Q] :
    (hammingGraph d Q).secondAdjEigenvalue = (d : ℝ) * (Fintype.card Q - 1) - Fintype.card Q := by
  have hq : 1 < Fintype.card Q := Fintype.one_lt_card
  have hq' : (1 : ℝ) < Fintype.card Q := by exact_mod_cast hq
  have hθ₁ : (hammingGraph d Q).largestEigenvalue = (d : ℝ) * (Fintype.card Q - 1) := by
    rw [(hammingGraph_isRegularOfDegree d Q).largestEigenvalue_eq, Nat.cast_mul,
      Nat.cast_sub hq.le, Nat.cast_one]
  have hmem {θ : ℝ} : θ ∈ (hammingGraph d Q).adjSpectrum ↔ ∃ i < d + 1,
      d.choose i * (Fintype.card Q - 1) ^ i ≠ 0 ∧
        θ = (d : ℝ) * (Fintype.card Q - 1) - Fintype.card Q * i := by
    simp [adjSpectrum_hammingGraph, Multiset.mem_sum, Multiset.mem_replicate]
  refine le_antisymm ?_ ?_
  · -- `θ₂ < θ₁ = d (q - 1)` excludes the term `i = 0`.
    have hcard : 2 ≤ Fintype.card (Fin d → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc 2 ≤ Fintype.card Q := hq
        _ ≤ Fintype.card Q ^ d := Nat.le_self_pow hd _
    have hlt := (hammingGraph_connected d Q).secondAdjEigenvalue_lt_largestEigenvalue hcard
    obtain ⟨i, -, -, hi⟩ := hmem.1 (Multiset.mem_of_mem_erase
      ((hammingGraph d Q).secondAdjEigenvalue_mem_erase_adjSpectrum hcard))
    rw [hθ₁, hi] at hlt
    rw [hi]
    have hi1 : (1 : ℝ) ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hlt
      · exact_mod_cast h
    nlinarith
  · -- The term `i = 1` has multiplicity `d (q - 1) ≠ 0` and is not `θ₁`.
    refine le_secondAdjEigenvalue_of_mem_erase_adjSpectrum _ (Multiset.mem_erase_of_ne ?_ |>.2
      (hmem.2 ⟨1, by omega, ?_, by simp⟩))
    · rw [hθ₁]
      linarith
    · rw [Nat.choose_one_right, pow_one]
      exact Nat.mul_ne_zero hd (by omega)

/-- **The second adjacency eigenvalue of the hypercube.** For `d ≥ 1`, `θ₂(Q_d) = d - 2`. -/
theorem secondAdjEigenvalue_hypercube {d : ℕ} (hd : d ≠ 0) :
    (hypercube d).secondAdjEigenvalue = d - 2 := by
  rw [secondAdjEigenvalue_hammingGraph hd]
  norm_num

end SimpleGraph
