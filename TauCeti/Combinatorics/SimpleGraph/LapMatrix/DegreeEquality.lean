/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.EdgeDegreeSum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.LargestEigenvalue
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Equality in the degree bounds for the largest Laplacian eigenvalue

For a connected graph with at least two vertices and maximum degree Δ, the largest Laplacian
eigenvalue equals Δ + 1 exactly when some vertex is universal. At the other extreme, it
equals the maximum edge degree sum exactly for semiregular bipartite graphs, and equals
2Δ exactly for regular bipartite graphs.

The lower bound keeps track of the cut around a closed neighbourhood. For the upper bound,
let M be the largest ratio of the absolute value of an eigenvector entry to the vertex degree.
At a vertex attaining M, equality forces each neighbour to attain M with opposite sign,
and every incident edge to attain the maximum degree sum. Connectivity propagates both
conditions throughout the graph. Conversely, alternating the signs of the degrees gives an
eigenvector for a semiregular bipartite graph with an edge.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs* (2012), Corollary 3.9.2 and
  Proposition 3.9.3.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equality in the Grone–Merris bound on a connected graph characterizes the presence
of a universal vertex. -/
theorem Connected.largestLapEigenvalue_eq_maxDegree_add_one_iff [Nontrivial V]
    (hG : G.Connected) :
    G.largestLapEigenvalue = G.maxDegree + 1 ↔ G.maxDegree = Fintype.card V - 1 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  constructor
  · intro heq
    let S := insert v (G.neighborFinset v)
    have hcut := G.card_interedges_insert_neighborFinset_le v
    rw [heq, sub_self, zero_mul, zero_mul] at hcut
    rw [G.degree_eq_card_sub_one]
    intro w hvw
    by_contra hw
    obtain ⟨a, ha, b, hb, hab⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
      (s := (S : Set V)) (a := v) (b := w) (by simp [S]) (by simp [S, hvw.symm, hw])
    have hp : 0 < #(G.interedges S Sᶜ) :=
      card_pos.mpr ⟨(a, b), (G.mk_mem_interedges_iff).mpr ⟨ha, mem_compl.mpr hb, hab⟩⟩
    exact (Nat.cast_pos.mpr hp).not_ge hcut
  · intro hd
    refine le_antisymm ?_ (G.degree_add_one_le_largestLapEigenvalue
      (hG.preconnected.degree_pos_of_nontrivial v))
    apply G.largestLapEigenvalue_le_card.trans
    exact_mod_cast (show Fintype.card V ≤ G.degree v + 1 by omega)

variable [Nonempty V]

/-- The Anderson–Morley bound, with both sides zero on edgeless graphs. -/
theorem largestLapEigenvalue_le_maxEdgeDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.largestLapEigenvalue ≤ G.maxEdgeDegreeSum := by
  by_cases h : G = ⊥
  · have hle := G.lapEigenvalues_le_two_mul_maxDegree ⟨0, Fintype.card_pos⟩
    rw [(G.maxDegree_eq_zero_iff).mpr h, Nat.cast_zero, mul_zero] at hle
    rw [largestLapEigenvalue_def]
    exact hle.trans (Nat.cast_nonneg _)
  obtain ⟨x, y, hxy, hle⟩ := G.exists_adj_largestLapEigenvalue_le h
  exact hle.trans (by exact_mod_cast hxy.degree_add_degree_le_maxEdgeDegreeSum)

/-- A semiregular bipartite graph attains the Anderson–Morley bound, even if disconnected. -/
theorem IsBipartiteSemiregular.largestLapEigenvalue_eq_maxEdgeDegreeSum
    (h : G.IsBipartiteSemiregular) : G.largestLapEigenvalue = G.maxEdgeDegreeSum := by
  refine G.largestLapEigenvalue_le_maxEdgeDegreeSum.antisymm ?_
  rcases (Nat.zero_le G.maxEdgeDegreeSum).eq_or_lt with hD | hD
  · simpa [← hD] using G.largestLapEigenvalue_nonneg
  obtain ⟨ε, hε, hunit⟩ := h.isBipartite.exists_sign (R := ℝ)
  let f : V → ℝ := fun v ↦ ε v * G.degree v
  have hf : f ≠ 0 := by
    obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp (maxEdgeDegreeSum_pos_iff.mp hD)
    refine Function.ne_iff.mpr ⟨v, ?_⟩
    rcases hunit v with he | he <;> simp [f, he, hvw.degree_pos_left.ne']
  have heig : G.lapMatrix ℝ *ᵥ f = (G.maxEdgeDegreeSum : ℝ) • f := by
    ext v
    have hdiff (w : V) (hw : w ∈ G.neighborFinset v) :
        f v - f w = ε v * G.maxEdgeDegreeSum := by
      have hvw := (mem_neighborFinset G v w).mp hw
      rw [← h.degree_add_degree_eq_maxEdgeDegreeSum hvw, Nat.cast_add]
      simp [f, hε hvw.symm, mul_add]
    rw [lapMatrix_mulVec_apply', sum_congr rfl hdiff, sum_const, card_neighborFinset_eq_degree]
    simp [nsmul_eq_mul, f, mul_assoc, mul_comm, mul_left_comm]
  have hmem : (G.maxEdgeDegreeSum : ℝ) ∈ G.lapSpectrum :=
    G.mem_lapSpectrum_iff.mpr (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨f, hf, heig⟩)
  rw [lapSpectrum_eq_map_lapEigenvalues, Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  exact hi ▸ G.lapEigenvalues_le_largestLapEigenvalue i

omit [Nonempty V] in
/-- When a positive entry attains the degree-scaled maximum, every summand in its
Laplacian row must attain its bound. -/
private theorem apply_eq_neg_mul_degree_of_max_ratio {f : V → ℝ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v, |f v| ≤ M * G.degree v)
    (heig : G.lapMatrix ℝ *ᵥ f = (G.maxEdgeDegreeSum : ℝ) • f)
    {x y : V} (hx : f x = M * G.degree x) (hxy : G.Adj x y) :
    f y = -(M * G.degree y) ∧ G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  have hle (w : V) (hw : G.Adj x w) :
      M * G.degree x + M * G.degree w ≤ M * G.maxEdgeDegreeSum := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw.degree_add_degree_le_maxEdgeDegreeSum)
      hM.le
  have hrow (w : V) (hw : w ∈ G.neighborFinset x) :
      f x - f w ≤ M * G.maxEdgeDegreeSum := by
    rw [hx, sub_eq_add_neg]
    exact (add_le_add_right ((neg_le_abs _).trans (hbound w)) _).trans
      (hle w ((mem_neighborFinset G x w).mp hw))
  have hsum : ∑ w ∈ G.neighborFinset x, (f x - f w) =
      ∑ _w ∈ G.neighborFinset x, M * G.maxEdgeDegreeSum := by
    rw [← lapMatrix_mulVec_apply', heig, Pi.smul_apply, hx, sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, smul_eq_mul]
    ring
  have heq := (sum_eq_sum_iff_of_le hrow).mp hsum y ((mem_neighborFinset G x y).mpr hxy)
  have hy := (abs_le.mp (hbound y)).1
  have hs := hle y hxy
  refine ⟨by linarith, ?_⟩
  have : (G.degree x : ℝ) + G.degree y = G.maxEdgeDegreeSum :=
    mul_left_cancel₀ hM.ne' (by rw [mul_add]; linarith)
  exact_mod_cast this

omit [Nonempty V] in
/-- Along an edge from a vertex attaining the largest absolute ratio, the sign flips,
the absolute ratio is preserved, and the edge degree sum is maximal. -/
private theorem abs_eq_and_degree_add_degree_eq_of_max_ratio {f : V → ℝ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ v, |f v| ≤ M * G.degree v)
    (heig : G.lapMatrix ℝ *ᵥ f = (G.maxEdgeDegreeSum : ℝ) • f)
    {x y : V} (hx : |f x| = M * G.degree x) (hxy : G.Adj x y) :
    |f y| = M * G.degree y ∧ (0 < f x ↔ ¬0 < f y) ∧
      G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  have hp : ∀ v, 0 < G.degree v → 0 < M * G.degree v :=
    fun _ hd ↦ mul_pos hM (Nat.cast_pos.mpr hd)
  have hpx := hp x hxy.degree_pos_left
  have hpy := hp y hxy.degree_pos_right
  rcases (abs_eq hpx.le).mp hx with hx | hx
  · obtain ⟨hy, hs⟩ := apply_eq_neg_mul_degree_of_max_ratio hM hbound heig hx hxy
    exact ⟨by rw [hy, abs_neg, abs_of_pos hpy], by simp [hx, hy, hpx, hpy.le], hs⟩
  · have heig' : G.lapMatrix ℝ *ᵥ (-f) = (G.maxEdgeDegreeSum : ℝ) • (-f) := by
      rw [mulVec_neg, heig, smul_neg]
    obtain ⟨hy, hs⟩ := apply_eq_neg_mul_degree_of_max_ratio hM (by simpa using hbound) heig'
      (by simp [hx] : (-f) x = M * G.degree x) hxy
    simp only [Pi.neg_apply, neg_inj] at hy
    exact ⟨by rw [hy, abs_of_pos hpy], by simp [hx, hy, hpx.le, hpy], hs⟩

/-- The equality case of Anderson–Morley. On a connected graph the largest Laplacian
eigenvalue is the maximum edge degree sum exactly for bipartite semiregular graphs. -/
theorem Connected.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff (hG : G.Connected) :
    G.largestLapEigenvalue = G.maxEdgeDegreeSum ↔ G.IsBipartiteSemiregular := by
  refine ⟨fun h ↦ ?_, IsBipartiteSemiregular.largestLapEigenvalue_eq_maxEdgeDegreeSum⟩
  cases subsingleton_or_nontrivial V
  · rw [isBipartiteSemiregular_iff]
    exact ⟨Coloring.mk (fun _ ↦ true) fun {x y} hxy ↦ (hxy.ne (Subsingleton.elim x y)).elim,
      fun x y _ ↦ by simp⟩
  have hspec : (G.maxEdgeDegreeSum : ℝ) ∈ spectrum ℝ (G.lapMatrix ℝ) := by
    rw [← h, largestLapEigenvalue_def, lapEigenvalues_def]
    exact (G.isHermitian_lapMatrix ℝ).eigenvalues₀_mem_spectrum_real _
  obtain ⟨f, hf, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
  have hd (v : V) : (0 : ℝ) < G.degree v :=
    Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial v)
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun v ↦ |f v| / G.degree v) univ_nonempty
  let M := |f a| / G.degree a
  have hbound (v : V) : |f v| ≤ M * G.degree v :=
    (div_le_iff₀ (hd v)).mp (ha v (mem_univ v))
  have hM : 0 < M := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hf
    exact (div_pos (abs_pos.mpr hv) (hd v)).trans_le (ha v (mem_univ v))
  -- The maximizers form a nonempty set with no edge leaving it.
  have hall (v : V) : |f v| = M * G.degree v := by
    by_contra hv
    obtain ⟨x, hx, y, hy, hxy⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
      (s := {w | |f w| = M * G.degree w}) (a := a) (b := v)
      (div_mul_cancel₀ _ (hd a).ne').symm hv
    exact hy (abs_eq_and_degree_add_degree_eq_of_max_ratio hM hbound heig hx hxy).1
  have hedge (x y : V) (hxy : G.Adj x y) :=
    (abs_eq_and_degree_add_degree_eq_of_max_ratio hM hbound heig (hall x) hxy).2
  rw [hG.preconnected.isBipartiteSemiregular_iff]
  refine ⟨⟨Coloring.mk (fun v ↦ if 0 < f v then 0 else 1) fun {x y} hxy ↦ ?_⟩,
    fun x y hxy ↦ (hedge x y hxy).2⟩
  simp only [(hedge x y hxy).1]
  by_cases hy : 0 < f y <;> simp [hy]

/-- The largest Laplacian eigenvalue of a connected graph is twice the maximum degree
exactly when the graph is bipartite and regular. -/
theorem Connected.largestLapEigenvalue_eq_two_mul_maxDegree_iff (hG : G.Connected) :
    G.largestLapEigenvalue = 2 * G.maxDegree ↔
      G.IsBipartite ∧ G.IsRegularOfDegree G.maxDegree := by
  have h₁ := G.largestLapEigenvalue_le_maxEdgeDegreeSum
  have h₂ : (G.maxEdgeDegreeSum : ℝ) ≤ 2 * G.maxDegree :=
    by exact_mod_cast G.maxEdgeDegreeSum_le_two_mul_maxDegree
  constructor
  · intro heq
    have hs := hG.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff.mp
      (h₁.antisymm (h₂.trans_eq heq.symm))
    refine ⟨hs.isBipartite, fun v ↦ ?_⟩
    cases subsingleton_or_nontrivial V
    · simp
    obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    have hD : G.maxEdgeDegreeSum = 2 * G.maxDegree := by
      exact_mod_cast h₂.antisymm (heq.symm.trans_le h₁)
    have hsum := hs.degree_add_degree_eq_maxEdgeDegreeSum hvw
    have hw := G.degree_le_maxDegree w
    have hv := G.degree_le_maxDegree v
    omega
  · rintro ⟨hb, hr⟩
    rw [(hb.isBipartiteSemiregular hr).largestLapEigenvalue_eq_maxEdgeDegreeSum]
    refine h₂.antisymm ?_
    by_cases h : G = ⊥
    · simp [(G.maxDegree_eq_zero_iff).mpr h]
    obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp h
    have := hxy.degree_add_degree_le_maxEdgeDegreeSum
    rw [hr x, hr y, ← two_mul] at this
    exact_mod_cast this

end SimpleGraph
