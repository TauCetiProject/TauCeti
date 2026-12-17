/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import TauCeti.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement

/-!
# Spectral determination and spectral recognition

A finite graph `G` is determined by its adjacency spectrum when every graph with the same
adjacency spectrum is isomorphic to `G`; likewise for the Laplacian and the signless Laplacian
spectrum. Graphs on `Fin n` represent all graphs of order `n`, so the definitions quantify over
graphs on `Fin (Fintype.card V)`. Each predicate is invariant under isomorphism.

A property of graphs is recognized by a spectrum when every graph with the same spectrum as a
graph with the property has it. The adjacency spectrum recognizes the number of edges, since
`∑ θᵢ² = 2m`, and each of the three spectra recognizes `k`-regularity: the adjacency spectrum
through `n θ₁ = 2m` for regular graphs, the Laplacian and signless Laplacian spectra through
`∑ dᵥ = 2m` and `∑ dᵥ² = ∑ νᵢ² - 2m`, since equal degrees are the equality case of
`(∑ dᵥ)² ≤ n ∑ dᵥ²`. The adjacency spectrum also recognizes bipartiteness, through the symmetry
of the spectrum about `0`, and, among regular graphs, the number of connected components, which
is the multiplicity of the degree as an eigenvalue.

These recognize the complete graphs `Kₙ`, the regular complete bipartite graphs `K_{m,m}` and the
cycles `Cₙ` from their adjacency spectra. A graph cospectral with `Kₙ` has `n(n - 1)/2` edges,
so it is complete. One cospectral with `K_{m,m}` is `m`-regular and bipartite on `2m` vertices,
so it is `K_{m,m}`. One cospectral with `Cₙ` is `2`-regular and connected, so it is a cycle
through all `n` vertices.

## Main definitions

* `SimpleGraph.IsDeterminedByAdjSpectrum`, `SimpleGraph.IsDeterminedByLapSpectrum`,
  `SimpleGraph.IsDeterminedBySignlessLapSpectrum`: `G` is determined by the spectrum of its
  adjacency matrix, Laplacian or signless Laplacian.

## Main results

* `SimpleGraph.IsDeterminedByAdjSpectrum.nonempty_iso` and its Laplacian and signless Laplacian
  analogues: apply spectral determination to a graph on any finite vertex type.
* `SimpleGraph.Iso.isDeterminedByAdjSpectrum_iff` and its Laplacian and signless Laplacian
  analogues: the predicates are invariant under isomorphism.
* `SimpleGraph.card_edgeFinset_eq_of_adjSpectrum_eq` and its Laplacian and signless Laplacian
  analogues: each spectrum determines the number of edges.
* `SimpleGraph.IsRegularOfDegree.of_sum_degree_sq_eq`: a graph with as many vertices and edges
  as a `k`-regular graph and the same sum of squared degrees is `k`-regular.
* `SimpleGraph.IsRegularOfDegree.of_spectrum_eq`: each of the three spectra recognizes
  `k`-regularity.
* `SimpleGraph.IsRegularOfDegree.adjSpectrum_compl_eq_of_adjSpectrum_eq`: graphs with the same
  adjacency spectrum as a regular graph have complements with the same adjacency spectrum.
* `SimpleGraph.IsRegularOfDegree.isDeterminedBySpectrum_iff`: for a regular graph the three
  spectral determinations agree, and agree for the complement
  (`SimpleGraph.IsRegularOfDegree.isDeterminedByLapSpectrum_iff`,
  `SimpleGraph.IsRegularOfDegree.isDeterminedBySignlessLapSpectrum_iff`,
  `SimpleGraph.IsRegularOfDegree.isDeterminedByAdjSpectrum_compl_iff`).
* `SimpleGraph.IsBipartite.of_adjSpectrum_eq`: the adjacency spectrum recognizes bipartiteness.
* `SimpleGraph.IsRegularOfDegree.card_connectedComponent_eq_of_adjSpectrum_eq`,
  `SimpleGraph.IsRegularOfDegree.connected_of_adjSpectrum_eq`: for regular graphs the adjacency
  spectrum recognizes the number of connected components, hence connectedness.
* `SimpleGraph.isDeterminedByAdjSpectrum_top`,
  `SimpleGraph.isDeterminedByAdjSpectrum_completeBipartiteGraph`,
  `SimpleGraph.isDeterminedByAdjSpectrum_cycleGraph`: `Kₙ`, `K_{m,m}` and `Cₙ` are determined by
  their adjacency spectra.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 14.4.1, p. 206, Corollary 14.4.2, p. 207, Lemma 14.4.3, p. 207, and
  Proposition 14.4.4, p. 208.

The definitions, and the recognition of the number of edges and of regularity, are adapted from
`ASGT/LineSystemsAndSwitching/SpectralDetermination.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).
-/

public section

universe u

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Graphs determined by their spectrum -/

/-- `G` is **determined by its adjacency spectrum**: every graph on `Fin n`, `n = |V|`, with the
same adjacency spectrum is isomorphic to `G`. Graphs on `Fin n` represent all finite graphs of
order `n`. -/
def IsDeterminedByAdjSpectrum : Prop :=
  ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
    H.adjSpectrum = G.adjSpectrum → Nonempty (H ≃g G)

/-- `G` is **determined by its Laplacian spectrum**: every graph on `Fin n`, `n = |V|`, with the
same Laplacian spectrum is isomorphic to `G`. -/
def IsDeterminedByLapSpectrum : Prop :=
  ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
    H.lapSpectrum = G.lapSpectrum → Nonempty (H ≃g G)

/-- `G` is **determined by its signless Laplacian spectrum**: every graph on `Fin n`, `n = |V|`,
with the same signless Laplacian spectrum is isomorphic to `G`. -/
def IsDeterminedBySignlessLapSpectrum : Prop :=
  ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
    H.signlessLapSpectrum = G.signlessLapSpectrum → Nonempty (H ≃g G)

/-- Unfolds `IsDeterminedByAdjSpectrum`. -/
theorem isDeterminedByAdjSpectrum_iff :
    G.IsDeterminedByAdjSpectrum ↔ ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
      H.adjSpectrum = G.adjSpectrum → Nonempty (H ≃g G) :=
  Iff.rfl

/-- Unfolds `IsDeterminedByLapSpectrum`. -/
theorem isDeterminedByLapSpectrum_iff :
    G.IsDeterminedByLapSpectrum ↔ ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
      H.lapSpectrum = G.lapSpectrum → Nonempty (H ≃g G) :=
  Iff.rfl

/-- Unfolds `IsDeterminedBySignlessLapSpectrum`. -/
theorem isDeterminedBySignlessLapSpectrum_iff :
    G.IsDeterminedBySignlessLapSpectrum ↔
      ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj],
        H.signlessLapSpectrum = G.signlessLapSpectrum → Nonempty (H ≃g G) :=
  Iff.rfl

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-- A graph with the same adjacency spectrum as a graph determined by that spectrum
is isomorphic to it, on any finite vertex type. -/
theorem IsDeterminedByAdjSpectrum.nonempty_iso (hG : G.IsDeterminedByAdjSpectrum)
    (h : H.adjSpectrum = G.adjSpectrum) : Nonempty (H ≃g G) := by
  classical
  have hc : Fintype.card W = Fintype.card V := by simpa using congrArg Multiset.card h
  exact nonempty_iso_of_forall_iso (Fintype.equivFinOfCardEq hc).symm fun K e ↦
    hG K (e.adjSpectrum_eq.trans h)

/-- A graph is determined by its adjacency spectrum exactly when every finite graph
with that spectrum is isomorphic to it, independently of the vertex type. -/
theorem isDeterminedByAdjSpectrum_iff_forall :
    G.IsDeterminedByAdjSpectrum ↔
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        H.adjSpectrum = G.adjSpectrum → Nonempty (H ≃g G) := by
  classical
  exact ⟨fun hG _ _ _ _ _ h ↦ hG.nonempty_iso h, fun h K _ hK ↦
    nonempty_iso_of_forall_iso Equiv.ulift.{u} fun K' e ↦ h K' (e.adjSpectrum_eq.trans hK)⟩

/-- A graph with the same Laplacian spectrum as a graph determined by that spectrum
is isomorphic to it, on any finite vertex type. -/
theorem IsDeterminedByLapSpectrum.nonempty_iso (hG : G.IsDeterminedByLapSpectrum)
    (h : H.lapSpectrum = G.lapSpectrum) : Nonempty (H ≃g G) := by
  classical
  have hc : Fintype.card W = Fintype.card V := by simpa using congrArg Multiset.card h
  exact nonempty_iso_of_forall_iso (Fintype.equivFinOfCardEq hc).symm fun K e ↦
    hG K (e.lapSpectrum_eq.trans h)

/-- A graph is determined by its Laplacian spectrum exactly when every finite graph
with that spectrum is isomorphic to it, independently of the vertex type. -/
theorem isDeterminedByLapSpectrum_iff_forall :
    G.IsDeterminedByLapSpectrum ↔
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        H.lapSpectrum = G.lapSpectrum → Nonempty (H ≃g G) := by
  classical
  exact ⟨fun hG _ _ _ _ _ h ↦ hG.nonempty_iso h, fun h K _ hK ↦
    nonempty_iso_of_forall_iso Equiv.ulift.{u} fun K' e ↦ h K' (e.lapSpectrum_eq.trans hK)⟩

/-- A graph with the same signless Laplacian spectrum as a graph determined by that spectrum
is isomorphic to it, on any finite vertex type. -/
theorem IsDeterminedBySignlessLapSpectrum.nonempty_iso (hG : G.IsDeterminedBySignlessLapSpectrum)
    (h : H.signlessLapSpectrum = G.signlessLapSpectrum) : Nonempty (H ≃g G) := by
  classical
  have hc : Fintype.card W = Fintype.card V := by simpa using congrArg Multiset.card h
  exact nonempty_iso_of_forall_iso (Fintype.equivFinOfCardEq hc).symm fun K e ↦
    hG K (e.signlessLapSpectrum_eq.trans h)

/-- A graph is determined by its signless Laplacian spectrum exactly when every finite graph
with that spectrum is isomorphic to it, independently of the vertex type. -/
theorem isDeterminedBySignlessLapSpectrum_iff_forall :
    G.IsDeterminedBySignlessLapSpectrum ↔
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        H.signlessLapSpectrum = G.signlessLapSpectrum → Nonempty (H ≃g G) := by
  classical
  exact ⟨fun hG _ _ _ _ _ h ↦ hG.nonempty_iso h, fun h K _ hK ↦
    nonempty_iso_of_forall_iso Equiv.ulift.{u} fun K' e ↦ h K' (e.signlessLapSpectrum_eq.trans hK)⟩

/-- Being determined by the adjacency spectrum is invariant under isomorphism. -/
theorem Iso.isDeterminedByAdjSpectrum_iff (e : G ≃g H) :
    G.IsDeterminedByAdjSpectrum ↔ H.IsDeterminedByAdjSpectrum :=
  ⟨fun hG _ _ hK ↦ (hG.nonempty_iso (hK.trans e.adjSpectrum_eq.symm)).map (·.trans e),
    fun hH _ _ hK ↦ (hH.nonempty_iso (hK.trans e.adjSpectrum_eq)).map (·.trans e.symm)⟩

/-- Being determined by the Laplacian spectrum is invariant under isomorphism. -/
theorem Iso.isDeterminedByLapSpectrum_iff (e : G ≃g H) :
    G.IsDeterminedByLapSpectrum ↔ H.IsDeterminedByLapSpectrum :=
  ⟨fun hG _ _ hK ↦ (hG.nonempty_iso (hK.trans e.lapSpectrum_eq.symm)).map (·.trans e),
    fun hH _ _ hK ↦ (hH.nonempty_iso (hK.trans e.lapSpectrum_eq)).map (·.trans e.symm)⟩

/-- Being determined by the signless Laplacian spectrum is invariant under isomorphism. -/
theorem Iso.isDeterminedBySignlessLapSpectrum_iff (e : G ≃g H) :
    G.IsDeterminedBySignlessLapSpectrum ↔ H.IsDeterminedBySignlessLapSpectrum :=
  ⟨fun hG _ _ hK ↦ (hG.nonempty_iso (hK.trans e.signlessLapSpectrum_eq.symm)).map (·.trans e),
    fun hH _ _ hK ↦ (hH.nonempty_iso (hK.trans e.signlessLapSpectrum_eq)).map (·.trans e.symm)⟩

/-! ### Spectral recognition -/

/-- **The adjacency spectrum determines the number of edges**, since `∑ θᵢ² = 2m`. -/
theorem card_edgeFinset_eq_of_adjSpectrum_eq (h : G.adjSpectrum = H.adjSpectrum) :
    #G.edgeFinset = #H.edgeFinset := by
  have hG := G.sum_map_sq_adjSpectrum
  rw [h, H.sum_map_sq_adjSpectrum] at hG
  exact_mod_cast (mul_left_cancel₀ two_ne_zero hG).symm

/-- The Laplacian spectrum determines the number of edges, since `∑ νᵢ = 2m`. -/
theorem card_edgeFinset_eq_of_lapSpectrum_eq (h : G.lapSpectrum = H.lapSpectrum) :
    #G.edgeFinset = #H.edgeFinset := by
  have he := congrArg Multiset.sum h
  rw [sum_lapSpectrum, sum_lapSpectrum] at he
  exact_mod_cast mul_left_cancel₀ two_ne_zero he

/-- The signless Laplacian spectrum determines the number of edges, since `∑ qᵢ = 2m`. -/
theorem card_edgeFinset_eq_of_signlessLapSpectrum_eq
    (h : G.signlessLapSpectrum = H.signlessLapSpectrum) :
    #G.edgeFinset = #H.edgeFinset := by
  have he := congrArg Multiset.sum h
  rw [sum_signlessLapSpectrum, sum_signlessLapSpectrum] at he
  exact_mod_cast mul_left_cancel₀ two_ne_zero he

omit [DecidableEq V] [DecidableEq W] in
/-- A graph with as many vertices and edges as a `k`-regular graph, and the same sum of squared
degrees, is `k`-regular: equal degrees are the equality case of `(∑ dᵥ)² ≤ n ∑ dᵥ²`. -/
theorem IsRegularOfDegree.of_sum_degree_sq_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (hc : Fintype.card V = Fintype.card W) (hE : #G.edgeFinset = #H.edgeFinset)
    (hsq : ∑ v, (G.degree v : ℝ) ^ 2 = ∑ w, (H.degree w : ℝ) ^ 2) : H.IsRegularOfDegree k := by
  have hsum : ∑ w, (H.degree w : ℝ) = Fintype.card W * k := by
    have hH : ∑ w, (H.degree w : ℝ) = 2 * #H.edgeFinset := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hH, ← hE, ← hc]
    exact_mod_cast hG.two_mul_card_edgeFinset
  have hsq' : ∑ w, (H.degree w : ℝ) ^ 2 = Fintype.card W * k ^ 2 := by
    simp [← hsq, ← hc, hG.degree_eq]
  -- The degrees of `H` have variance zero.
  have h0 : ∑ w, ((H.degree w : ℝ) - k) ^ 2 = 0 := by
    calc ∑ w, ((H.degree w : ℝ) - k) ^ 2 =
          ∑ w, (H.degree w : ℝ) ^ 2 - 2 * k * ∑ w, (H.degree w : ℝ) + Fintype.card W * k ^ 2 := by
          simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
            ← sum_mul, ← mul_sum]
          ring
      _ = 0 := by rw [hsum, hsq']; ring
  intro w
  exact_mod_cast sub_eq_zero.1 ((Finset.sum_sq_eq_zero_iff _ _).1 h0 w (mem_univ w))

/-- **The adjacency spectrum recognizes `k`-regularity**: a graph with the same adjacency spectrum
as a `k`-regular graph is `k`-regular. -/
theorem IsRegularOfDegree.of_adjSpectrum_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (h : G.adjSpectrum = H.adjSpectrum) : H.IsRegularOfDegree k := by
  have hc : Fintype.card V = Fintype.card W := by
    simpa using congrArg Multiset.card h
  cases isEmpty_or_nonempty W with
  | inl _ => exact fun w ↦ isEmptyElim w
  | inr _ =>
    have : Nonempty V := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
    have hθ : H.largestEigenvalue = k :=
      (largestEigenvalue_eq_of_adjSpectrum_eq h).symm.trans hG.largestEigenvalue_eq
    obtain ⟨d, hd⟩ := H.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.1 <| by
      rw [hθ, ← card_edgeFinset_eq_of_adjSpectrum_eq h, ← hc]
      exact_mod_cast hG.two_mul_card_edgeFinset.symm
    have hdk : (d : ℝ) = k := hd.largestEigenvalue_eq.symm.trans hθ
    exact Nat.cast_injective hdk ▸ hd

/-- **The Laplacian spectrum recognizes `k`-regularity**: it gives the number of vertices, the
number of edges (`∑ νᵢ = 2m`) and the sum of squared degrees (`∑ νᵢ² = ∑ᵥ dᵥ² + 2m`). -/
theorem IsRegularOfDegree.of_lapSpectrum_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (h : G.lapSpectrum = H.lapSpectrum) : H.IsRegularOfDegree k := by
  have hE := card_edgeFinset_eq_of_lapSpectrum_eq h
  have hsq := congrArg (fun s : Multiset ℝ ↦ (s.map (· ^ 2)).sum) h
  simp only [sum_map_sq_lapSpectrum, hE] at hsq
  exact hG.of_sum_degree_sq_eq (by simpa using congrArg Multiset.card h) hE (add_right_cancel hsq)

/-- **The signless Laplacian spectrum recognizes `k`-regularity**: it gives the number of
vertices, the number of edges (`∑ qᵢ = 2m`) and the sum of squared degrees
(`∑ qᵢ² = ∑ᵥ dᵥ² + 2m`). -/
theorem IsRegularOfDegree.of_signlessLapSpectrum_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (h : G.signlessLapSpectrum = H.signlessLapSpectrum) : H.IsRegularOfDegree k := by
  have hE := card_edgeFinset_eq_of_signlessLapSpectrum_eq h
  have hsq := congrArg (fun s : Multiset ℝ ↦ (s.map (· ^ 2)).sum) h
  simp only [sum_map_sq_signlessLapSpectrum, hE] at hsq
  exact hG.of_sum_degree_sq_eq (by simpa using congrArg Multiset.card h) hE (add_right_cancel hsq)

/-- **Each of the three spectra recognizes `k`-regularity**: a graph with the same adjacency,
Laplacian or signless Laplacian spectrum as a `k`-regular graph is `k`-regular. -/
theorem IsRegularOfDegree.of_spectrum_eq {k : ℕ} (hG : G.IsRegularOfDegree k) :
    (G.adjSpectrum = H.adjSpectrum → H.IsRegularOfDegree k) ∧
      (G.lapSpectrum = H.lapSpectrum → H.IsRegularOfDegree k) ∧
      (G.signlessLapSpectrum = H.signlessLapSpectrum → H.IsRegularOfDegree k) :=
  ⟨hG.of_adjSpectrum_eq, hG.of_lapSpectrum_eq, hG.of_signlessLapSpectrum_eq⟩

/-- **The adjacency spectrum recognizes bipartiteness**: a graph with the same adjacency spectrum
as a bipartite graph is bipartite. -/
theorem IsBipartite.of_adjSpectrum_eq (hG : G.IsBipartite) (h : G.adjSpectrum = H.adjSpectrum) :
    H.IsBipartite := by
  have hχ : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [charpoly_adjMatrix_eq_prod, charpoly_adjMatrix_eq_prod, h]
  rw [isBipartite_iff_rootMultiplicity_neg] at hG ⊢
  simpa only [hχ] using hG

/-- Graphs with equal adjacency spectra are bipartite simultaneously. -/
theorem isBipartite_iff_of_adjSpectrum_eq (h : G.adjSpectrum = H.adjSpectrum) :
    G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun hb ↦ hb.of_adjSpectrum_eq h, fun hb ↦ hb.of_adjSpectrum_eq h.symm⟩

/-! ### Regular graphs -/

/-- If a `k`-regular graph and another finite graph have the same adjacency spectrum, so do their
complements: the second graph is `k`-regular as well, and the spectrum of the complement of a
regular graph is determined by its degree and its spectrum. -/
theorem IsRegularOfDegree.adjSpectrum_compl_eq_of_adjSpectrum_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : G.adjSpectrum = H.adjSpectrum) :
    Gᶜ.adjSpectrum = Hᶜ.adjSpectrum := by
  have hc : Fintype.card V = Fintype.card W := by simpa using congrArg Multiset.card h
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.1 (hc ▸ Fintype.card_eq_zero)
    rw [Multiset.card_eq_zero.1 (by simp : Multiset.card Gᶜ.adjSpectrum = 0),
      Multiset.card_eq_zero.1 (by simp : Multiset.card Hᶜ.adjSpectrum = 0)]
  | inr _ =>
    have : Nonempty W := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
    rw [hG.adjSpectrum_compl, (hG.of_adjSpectrum_eq h).adjSpectrum_compl, h, hc]

/-- A regular graph is determined by its Laplacian spectrum exactly when it is determined by its
adjacency spectrum, since `L = kI - A`. -/
theorem IsRegularOfDegree.isDeterminedByLapSpectrum_iff {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.IsDeterminedByLapSpectrum ↔ G.IsDeterminedByAdjSpectrum := by
  refine ⟨fun h K _ hK ↦ h K ?_, fun h K _ hK ↦ h K ?_⟩
  · rw [(hG.of_adjSpectrum_eq hK.symm).lapSpectrum_eq_map_adjSpectrum, hK,
      hG.lapSpectrum_eq_map_adjSpectrum]
  · rw [(hG.of_lapSpectrum_eq hK.symm).lapSpectrum_eq_map_adjSpectrum,
      hG.lapSpectrum_eq_map_adjSpectrum] at hK
    exact Multiset.map_injective sub_right_injective hK

/-- A regular graph is determined by its signless Laplacian spectrum exactly when it is
determined by its adjacency spectrum, since `Q = kI + A`. -/
theorem IsRegularOfDegree.isDeterminedBySignlessLapSpectrum_iff {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    G.IsDeterminedBySignlessLapSpectrum ↔ G.IsDeterminedByAdjSpectrum := by
  refine ⟨fun h K _ hK ↦ h K ?_, fun h K _ hK ↦ h K ?_⟩
  · rw [(hG.of_adjSpectrum_eq hK.symm).signlessLapSpectrum_eq_map_adjSpectrum, hK,
      hG.signlessLapSpectrum_eq_map_adjSpectrum]
  · rw [(hG.of_signlessLapSpectrum_eq hK.symm).signlessLapSpectrum_eq_map_adjSpectrum,
      hG.signlessLapSpectrum_eq_map_adjSpectrum] at hK
    exact Multiset.map_injective (add_right_injective _) hK

/-- A regular graph is determined by its adjacency spectrum exactly when its complement is. -/
theorem IsRegularOfDegree.isDeterminedByAdjSpectrum_compl_iff {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    Gᶜ.IsDeterminedByAdjSpectrum ↔ G.IsDeterminedByAdjSpectrum := by
  refine ⟨fun h K _ hK ↦ ?_, fun h K _ hK ↦ ?_⟩
  · obtain ⟨e⟩ := h Kᶜ (hG.adjSpectrum_compl_eq_of_adjSpectrum_eq hK.symm).symm
    simpa only [compl_compl] using (⟨e.compl⟩ : Nonempty (Kᶜᶜ ≃g Gᶜᶜ))
  · have hGG : Gᶜᶜ.adjSpectrum = G.adjSpectrum := by simp only [compl_compl]
    obtain ⟨e⟩ :=
      h Kᶜ (hGG.symm.trans (hG.compl.adjSpectrum_compl_eq_of_adjSpectrum_eq hK.symm)).symm
    simpa only [compl_compl] using (⟨e.compl⟩ : Nonempty (Kᶜᶜ ≃g Gᶜ))

/-- **For regular graphs the three spectral determinations agree, and agree for the
complement** (Brouwer–Haemers, Corollary 14.4.2). A regular graph is determined by its Laplacian
spectrum, or by its signless Laplacian spectrum, exactly when it is determined by its adjacency
spectrum, and its complement is determined by its adjacency spectrum exactly when it is. -/
theorem IsRegularOfDegree.isDeterminedBySpectrum_iff {k : ℕ} (hG : G.IsRegularOfDegree k) :
    (G.IsDeterminedByLapSpectrum ↔ G.IsDeterminedByAdjSpectrum) ∧
      (G.IsDeterminedBySignlessLapSpectrum ↔ G.IsDeterminedByAdjSpectrum) ∧
      (Gᶜ.IsDeterminedByAdjSpectrum ↔ G.IsDeterminedByAdjSpectrum) :=
  ⟨hG.isDeterminedByLapSpectrum_iff, hG.isDeterminedBySignlessLapSpectrum_iff,
    hG.isDeterminedByAdjSpectrum_compl_iff⟩

/-- **For regular graphs the adjacency spectrum recognizes the number of connected
components**: a graph with the same adjacency spectrum as a regular graph has as many connected
components. -/
theorem IsRegularOfDegree.card_connectedComponent_eq_of_adjSpectrum_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : G.adjSpectrum = H.adjSpectrum) :
    Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent := by
  rw [← (hG.of_adjSpectrum_eq h).adjEigenMultiplicity_eq_card_connectedComponent,
    ← hG.adjEigenMultiplicity_eq_card_connectedComponent,
    adjEigenMultiplicity_eq_count_adjSpectrum, adjEigenMultiplicity_eq_count_adjSpectrum, h]

/-- For regular graphs the adjacency spectrum recognizes connectedness: a graph with the same
adjacency spectrum as a connected regular graph is connected. -/
theorem IsRegularOfDegree.connected_of_adjSpectrum_eq {k : ℕ} (hG : G.IsRegularOfDegree k)
    (hc : G.Connected) (h : G.adjSpectrum = H.adjSpectrum) : H.Connected := by
  rw [← card_connectedComponent_eq_one_iff] at hc ⊢
  rw [hG.card_connectedComponent_eq_of_adjSpectrum_eq h, hc]

/-- **The adjacency spectrum recognizes connected graphs among regular graphs.** -/
theorem IsRegularOfDegree.connected_iff_of_adjSpectrum_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : G.adjSpectrum = H.adjSpectrum) :
    G.Connected ↔ H.Connected := by
  rw [← card_connectedComponent_eq_one_iff, ← card_connectedComponent_eq_one_iff,
    hG.card_connectedComponent_eq_of_adjSpectrum_eq h]

/-! ### Graphs determined by their adjacency spectrum -/

/-- **The complete graph `Kₙ` is determined by its adjacency spectrum.** -/
theorem isDeterminedByAdjSpectrum_top : (⊤ : SimpleGraph V).IsDeterminedByAdjSpectrum := by
  intro K _ h
  have hK : K = ⊤ := by
    rw [← card_edgeFinset_eq_card_choose_two_iff, card_edgeFinset_eq_of_adjSpectrum_eq h,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  subst hK
  exact ⟨Iso.completeGraph (Fintype.equivFin V).symm⟩

/-- **The regular complete bipartite graph `K_{m,m}` is determined by its adjacency
spectrum.** -/
theorem isDeterminedByAdjSpectrum_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hαβ : Fintype.card α = Fintype.card β) :
    (completeBipartiteGraph α β).IsDeterminedByAdjSpectrum := by
  have hreg := isRegularOfDegree_completeBipartiteGraph hαβ
  intro K _ h
  exact (hreg.of_adjSpectrum_eq h.symm).nonempty_iso_completeBipartiteGraph
    ((IsBipartite.completeBipartiteGraph α β).of_adjSpectrum_eq h.symm)
    (by simp [two_mul, hαβ]) rfl hαβ.symm

/-- **The cycle `Cₙ` is determined by its adjacency spectrum.** For `n ≤ 2`, `cycleGraph n` is the
complete graph on `n` vertices. -/
theorem isDeterminedByAdjSpectrum_cycleGraph (n : ℕ) :
    (cycleGraph n).IsDeterminedByAdjSpectrum := by
  obtain hn | hn := lt_or_ge n 3
  · have e : cycleGraph n ≃g (⊤ : SimpleGraph (Fin n)) :=
      cycleGraph_eq_top_iff.2 hn.le ▸ Iso.refl
    exact e.isDeterminedByAdjSpectrum_iff.2 isDeterminedByAdjSpectrum_top
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  intro K _ h
  obtain ⟨k, ⟨e⟩⟩ := exists_iso_cycleGraph
    (hreg.connected_of_adjSpectrum_eq connected_cycleGraph_add_one h.symm)
    (hreg.of_adjSpectrum_eq h.symm)
  obtain rfl : k = m + 3 := by simpa using (Fintype.card_congr e.toEquiv).symm
  exact ⟨e⟩

end SimpleGraph
