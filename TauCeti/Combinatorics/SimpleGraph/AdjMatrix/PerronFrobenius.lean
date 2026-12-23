/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Irreducible
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Perron–Frobenius for graphs

For a finite simple graph `G` on a nonempty vertex type, the largest adjacency eigenvalue
`θ₁ = SimpleGraph.largestEigenvalue G` has a nonzero eigenvector with nonnegative entries. If `G`
is connected, `θ₁` is a simple eigenvalue with an eigenvector whose entries are all strictly
positive, and every nonzero nonnegative eigenvector belongs to `θ₁` and is positive.

For a connected graph, `θ₁` equals the maximum degree `k_max` exactly when the graph is regular.
With the average-degree bounds `SimpleGraph.card_mul_minDegree_lt_two_mul_card_edgeFinset` and
`SimpleGraph.two_mul_card_edgeFinset_lt_card_mul_largestEigenvalue`, a connected graph on `n`
vertices with `m` edges that is not regular has `k_min < 2m/n < θ₁ < k_max`.

## Main statements

* `SimpleGraph.exists_nonneg_mulVec_eq_largestEigenvalue_smul`: `θ₁` has a nonzero nonnegative
  eigenvector.
* `SimpleGraph.Connected.eigenvalue_eq_of_nonneg`: for a connected graph, a nonzero nonnegative
  eigenvector belongs to `θ₁` and is positive.
* `SimpleGraph.Connected.largestEigenvalue_eq_of_pos`: for a connected graph, an eigenvector with
  positive entries belongs to `θ₁`.
* `SimpleGraph.Connected.degree_eq_largestEigenvalue_of_le_card_filter_adj`: if a nonempty vertex
  set of a connected graph has inner degrees at least `θ₁`, the graph is `θ₁`-regular.
* `SimpleGraph.Connected.perronFrobenius`: for a connected graph, `θ₁` has multiplicity `1` in
  the adjacency spectrum and a positive eigenvector.
* `SimpleGraph.Connected.secondAdjEigenvalue_lt_largestEigenvalue`: for a connected graph on at
  least two vertices, `θ₂ < θ₁`.
* `SimpleGraph.IsRamanujan.secondAdjEigenvalue_le_two_mul_sqrt`: a connected Ramanujan graph for
  the parameter `q` has `θ₂ ≤ 2 √q`.
* `SimpleGraph.IsRegularOfDegree.count_adjSpectrum_eq_one`: in a connected `k`-regular graph,
  `k` has multiplicity `1` in the adjacency spectrum.
* `SimpleGraph.Connected.largestEigenvalue_eq_maxDegree_iff`: for a connected graph, `θ₁` equals
  the maximum degree exactly when the graph is regular.
* `SimpleGraph.Connected.largestEigenvalue_lt_maxDegree`: for a connected graph that is not
  regular, `θ₁` is strictly below the maximum degree.

The index of a `k`-regular graph is `SimpleGraph.IsRegularOfDegree.largestEigenvalue_eq`.

## Implementation notes

The nonnegative eigenvector comes from the Perron–Frobenius theorem for nonnegative matrices
(`Matrix.exists_mulVec_eq_smul_of_nonneg`): its eigenvalue `r` is the spectral radius, so
`θ₁ ≤ |θ₁| ≤ r`, and the Rayleigh bound gives `r ≤ θ₁`. On at least two vertices the adjacency
matrix of a connected graph is irreducible (`SimpleGraph.isIrreducible_adjMatrix_iff`), and the
Perron–Frobenius theorem for irreducible matrices
(`Matrix.IsIrreducible.exists_mulVec_eq_smul`,
`Matrix.IsIrreducible.eq_of_mulVec_eq_smul_of_nonneg`, `Matrix.IsIrreducible.pos_of_mulVec_eq_smul`,
`Matrix.IsIrreducible.rootMultiplicity_charpoly_eq_one`) gives the rest. The graph on one vertex
is checked directly.

For a connected graph with `θ₁ = k_max`, the sum over all vertices of `A v = θ₁ v` at the
positive eigenvector `v` gives `∑ w, (k_max - deg w) v w = 0`. Each term is nonnegative, so each
vertex has degree `k_max`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Theorem 2.2.1, p. 22, and Propositions 3.1.1 and 3.1.2, p. 33.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 1.3.6, p. 15, and
  Theorem 3.2.1, p. 55.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- On a nonempty vertex type, the largest adjacency eigenvalue `θ₁` has a nonzero eigenvector
with nonnegative entries. -/
theorem exists_nonneg_mulVec_eq_largestEigenvalue_smul [Nonempty V] :
    ∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ G.adjMatrix ℝ *ᵥ v = G.largestEigenvalue • v := by
  have hA : ∀ v w, 0 ≤ G.adjMatrix ℝ v w := G.adjMatrix_apply_nonneg
  obtain ⟨r, hr, hρ, v, hv, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  refine ⟨v, hv, hv0, ?_⟩
  suffices G.largestEigenvalue = r by rw [this, hAv]
  refine le_antisymm ?_ ?_
  · -- `θ₁` lies in the spectrum, so `|θ₁|` is at most the spectral radius `r`.
    have hmem : G.largestEigenvalue ∈ spectrum ℝ (G.adjMatrix ℝ) := by
      rw [largestEigenvalue_def]; exact G.adjEigenvalues_mem_spectrum _
    have h : ‖G.largestEigenvalue‖ₑ ≤ spectralRadius ℝ (G.adjMatrix ℝ) :=
      not_lt.1 fun hlt ↦ spectrum.mem_iff.1 hmem
        (spectrum.mem_resolventSet_iff.1 (spectrum.mem_resolventSet_of_spectralRadius_lt hlt))
    rw [spectralRadius_real_eq_of_nonneg hA, hρ, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_le_ofReal_iff hr] at h
    exact (le_abs_self _).trans h
  · -- `r` has a nonzero eigenvector, so the Rayleigh bound gives `r ≤ θ₁`.
    have h := G.dotProduct_mulVec_adjMatrix_le v
    rw [hAv, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h
      (by simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).2 hv0)

/-- **Nonnegative eigenvectors of a connected graph.** If `G` is connected, every nonzero
nonnegative eigenvector of the adjacency matrix belongs to the largest eigenvalue `θ₁` and has
strictly positive entries. -/
theorem Connected.eigenvalue_eq_of_nonneg [Nonempty V] (hG : G.Connected) {v : V → ℝ}
    {θ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0) (h : G.adjMatrix ℝ *ᵥ v = θ • v) :
    θ = G.largestEigenvalue ∧ ∀ x, 0 < v x := by
  obtain ⟨w, hw, hw0, hAw⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- On one vertex the adjacency matrix is zero, so every eigenvalue is `0`.
    have hA : G.adjMatrix ℝ = 0 := by
      ext a b
      simp [adjMatrix_apply, Subsingleton.elim a b]
    have key (t : ℝ) (u : V → ℝ) (hu : u ≠ 0) (hAu : G.adjMatrix ℝ *ᵥ u = t • u) : t = 0 := by
      rw [hA, zero_mulVec, eq_comm, smul_eq_zero] at hAu
      exact hAu.resolve_right hu
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    exact ⟨(key θ v hv0 h).trans (key _ w hw0 hAw).symm,
      fun y ↦ Subsingleton.elim x y ▸ (hv x).lt_of_ne' hx⟩
  · have hA := (isIrreducible_adjMatrix_iff (R := ℝ)).2 hG
    obtain ⟨r, -, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
    exact ⟨(hA.eq_of_mulVec_eq_smul_of_nonneg hu hAu hv hv0 h).trans
      (hA.eq_of_mulVec_eq_smul_of_nonneg hu hAu hw hw0 hAw).symm,
      hA.pos_of_mulVec_eq_smul hv hv0 h⟩

/-- **Positive eigenvectors of a connected graph.** If `G` is connected, an eigenvector of the
adjacency matrix with strictly positive entries belongs to the largest eigenvalue `θ₁`. -/
theorem Connected.largestEigenvalue_eq_of_pos [Nonempty V] (hG : G.Connected) {v : V → ℝ}
    (hv : ∀ x, 0 < v x) {θ : ℝ} (h : G.adjMatrix ℝ *ᵥ v = θ • v) : G.largestEigenvalue = θ :=
  (hG.eigenvalue_eq_of_nonneg (fun x ↦ (hv x).le)
    (fun h0 ↦ (hv (Classical.arbitrary V)).ne' (congrFun h0 _)) h).1.symm

/-- **Perron–Frobenius for connected graphs.** If `G` is connected, the largest adjacency
eigenvalue `θ₁` is a simple eigenvalue, of multiplicity `1` in the adjacency spectrum, with an
eigenvector whose entries are all strictly positive. -/
theorem Connected.perronFrobenius [Nonempty V] (hG : G.Connected) :
    G.adjSpectrum.count G.largestEigenvalue = 1 ∧
      ∃ v : V → ℝ, (∀ x, 0 < v x) ∧ G.adjMatrix ℝ *ᵥ v = G.largestEigenvalue • v := by
  obtain ⟨w, hw, hw0, hAw⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  have hpos := (hG.eigenvalue_eq_of_nonneg hw hw0 hAw).2
  refine ⟨?_, w, hpos, hAw⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine le_antisymm ?_ (Multiset.one_le_count_iff_mem.2 G.largestEigenvalue_mem_adjSpectrum)
    exact (Multiset.count_le_card _ _).trans
      (G.card_adjSpectrum.trans_le (Fintype.card_le_one_iff_subsingleton.2 hV))
  · rw [adjSpectrum_eq_roots_charpoly, count_roots]
    exact ((isIrreducible_adjMatrix_iff (R := ℝ)).2 hG).rootMultiplicity_charpoly_eq_one hpos hAw

open Finset in
/-- **A vertex set of inner degree at least `θ₁`.** If `G` is connected and some nonempty set `s`
of vertices has every vertex of `s` adjacent to at least `θ₁` vertices of `s`, then `G` is regular
of degree `θ₁`. -/
theorem Connected.degree_eq_largestEigenvalue_of_le_card_filter_adj [Nonempty V]
    (hG : G.Connected) {s : Finset V} (hs : s.Nonempty)
    (h : ∀ v ∈ s, G.largestEigenvalue ≤ #{w ∈ s | G.Adj v w}) (v : V) :
    (G.degree v : ℝ) = G.largestEigenvalue := by
  -- The indicator vector `g` of `s` satisfies `θ₁ g ≤ A g` entrywise.
  set g : V → ℝ := fun x ↦ if x ∈ s then 1 else 0
  have hg0 : 0 ≤ g := fun x ↦ by by_cases hx : x ∈ s <;> simp [g, hx]
  have hle (x : V) : G.largestEigenvalue * g x ≤ (G.adjMatrix ℝ *ᵥ g) x := by
    have hAg : (G.adjMatrix ℝ *ᵥ g) x = #{w ∈ s | G.Adj x w} := by
      rw [adjMatrix_mulVec_apply, Finset.sum_boole, G.filter_neighborFinset_eq_filter_adj,
        Finset.filter_univ_mem]
    rw [hAg]
    by_cases hx : x ∈ s
    · simpa [g, hx] using h x hx
    · simp [g, hx]
  -- No inequality is strict, so `g` is a nonnegative eigenvector, hence positive.
  have heig : G.adjMatrix ℝ *ᵥ g = G.largestEigenvalue • g := by
    ext x
    by_contra hne
    exact (G.lt_largestEigenvalue_of_smul_le_mulVec hg0 hle
      ⟨x, (hle x).lt_of_ne (by simpa [eq_comm] using hne)⟩).false
  have hgne : g ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := hs
    simpa [g, hx] using congrFun h0 x
  have hmem (x : V) : x ∈ s := by
    by_contra hx
    simpa [g, hx] using (hG.eigenvalue_eq_of_nonneg hg0 hgne heig).2 x
  -- So `g` is the all-ones vector, and `A 𝟙 = θ₁ 𝟙` reads off every degree.
  have hv := congrFun heig v
  simpa [g, hmem] using hv

/-- For a connected graph on at least two vertices, `θ₂ < θ₁`: the largest adjacency eigenvalue
is simple, so it does not occur again at index `1` of the sorted spectrum. -/
theorem Connected.secondAdjEigenvalue_lt_largestEigenvalue [Nonempty V] (hG : G.Connected)
    (h : 2 ≤ Fintype.card V) : G.secondAdjEigenvalue < G.largestEigenvalue := by
  refine G.secondAdjEigenvalue_le_largestEigenvalue.lt_of_ne fun heq ↦ ?_
  have hcount := hG.perronFrobenius.1
  rw [adjSpectrum_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val] at hcount
  -- the indices `0` and `1` both carry the value `θ₁`
  refine (Finset.one_lt_card.2 ⟨⟨0, Fintype.card_pos⟩, ?_, ⟨1, h⟩, ?_, by simp⟩).ne' hcount
  · simp [largestEigenvalue_def]
  · simp [← heq, G.secondAdjEigenvalue_eq h]

/-- A connected Ramanujan graph for the parameter `q` has `θ₂ ≤ 2 √q`. The Ramanujan property
exempts `|θ₂| = q + 1`, but `θ₂ = q + 1` would force `θ₁ > q + 1 ≥ 2 √q`, against the property
for `θ₁`, and `θ₂ = -(q + 1)` is negative. -/
theorem IsRamanujan.secondAdjEigenvalue_le_two_mul_sqrt {q : ℕ} (hR : G.IsRamanujan q)
    (hG : G.Connected) : G.secondAdjEigenvalue ≤ 2 * √q := by
  have := hG.nonempty
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · rw [G.secondAdjEigenvalue_of_card_lt_two hV]
    positivity
  have hle (i) (hi : |G.adjEigenvalues i| ≠ q + 1) : G.adjEigenvalues i ≤ 2 * √q :=
    (le_abs_self _).trans ((G.isRamanujan_iff_adjEigenvalues q).1 hR i hi)
  have hlt := hG.secondAdjEigenvalue_lt_largestEigenvalue hV
  rw [G.secondAdjEigenvalue_eq hV, largestEigenvalue_def] at hlt
  rw [G.secondAdjEigenvalue_eq hV]
  by_cases habs : |G.adjEigenvalues ⟨1, hV⟩| = q + 1
  · rcases (abs_eq (by positivity)).1 habs with h | h
    · -- `θ₁ > q + 1`, so the Ramanujan bound applies to `θ₁`, and `2 √q ≤ q + 1`
      rw [h] at hlt
      have h1 := hle ⟨0, Fintype.card_pos⟩
        (by rw [abs_of_pos (by linarith [q.cast_nonneg (α := ℝ)])]; exact hlt.ne')
      nlinarith [sq_nonneg (√(q : ℝ) - 1), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
    · linarith [Real.sqrt_nonneg (q : ℝ)]
  · exact hle _ habs

/-- In a connected `k`-regular graph, `k` is a simple adjacency eigenvalue: it has multiplicity
`1` in the adjacency spectrum. -/
theorem IsRegularOfDegree.count_adjSpectrum_eq_one {k : ℕ} (hk : G.IsRegularOfDegree k)
    (hG : G.Connected) : G.adjSpectrum.count (k : ℝ) = 1 := by
  have : Nonempty V := hG.nonempty
  rw [← hk.largestEigenvalue_eq]
  exact hG.perronFrobenius.1

/-- In a connected `k`-regular graph, a function `g` that vanishes at every adjacency eigenvalue
other than `k` sums to `g k` over the adjacency spectrum, as `k` is a simple eigenvalue. -/
theorem IsRegularOfDegree.sum_map_adjSpectrum_eq_of_eq_zero {k : ℕ}
    (hk : G.IsRegularOfDegree k) (hG : G.Connected) {g : ℝ → ℝ}
    (hg : ∀ θ ∈ G.adjSpectrum, θ ≠ k → g θ = 0) : (G.adjSpectrum.map g).sum = g k := by
  rw [Multiset.sum_map_eq_nsmul_single (k : ℝ) fun θ hθk hθ ↦ hg θ hθ hθk,
    hk.count_adjSpectrum_eq_one hG, one_smul]

/-! ### Degree bounds for connected graphs -/

/-- **The index of a connected graph and its maximum degree.** If `G` is connected, its largest
adjacency eigenvalue `θ₁` equals the maximum degree exactly when `G` is regular. -/
theorem Connected.largestEigenvalue_eq_maxDegree_iff [Nonempty V] (hG : G.Connected) :
    G.largestEigenvalue = G.maxDegree ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  refine ⟨fun h ↦ ⟨G.maxDegree, fun w ↦ ?_⟩, fun ⟨d, hd⟩ ↦ by
    rw [hd.largestEigenvalue_eq, hd.maxDegree_eq]⟩
  obtain ⟨-, v, hv, hAv⟩ := hG.perronFrobenius
  -- Summing `A v = θ₁ v` over the vertices gives `∑ w, (θ₁ - deg w) * v w = 0`.
  have hsum : ∑ w, (G.largestEigenvalue - G.degree w) * v w = 0 := by
    have h1 := G.one_dotProduct_mulVec_adjMatrix v
    rw [hAv, dotProduct_smul, one_dotProduct, smul_eq_mul] at h1
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, sub_self]
  -- Each term is nonnegative, since `deg w ≤ k_max = θ₁` and `v w > 0`, so each term vanishes.
  have hnonneg (w : V) : 0 ≤ (G.largestEigenvalue - G.degree w) * v w :=
    mul_nonneg (sub_nonneg.2 (h ▸ by exact_mod_cast G.degree_le_maxDegree w)) (hv w).le
  have hw := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnonneg w).1 hsum w (Finset.mem_univ w)
  rw [mul_eq_zero, sub_eq_zero, h] at hw
  exact_mod_cast (hw.resolve_right (hv w).ne').symm

/-- **The index of a connected graph that is not regular.** If `G` is connected and not regular,
its largest adjacency eigenvalue `θ₁` is strictly below the maximum degree. -/
theorem Connected.largestEigenvalue_lt_maxDegree [Nonempty V] (hG : G.Connected)
    (h : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) : G.largestEigenvalue < G.maxDegree :=
  G.largestEigenvalue_le_maxDegree.lt_of_ne (mt hG.largestEigenvalue_eq_maxDegree_iff.1 h)

end SimpleGraph
