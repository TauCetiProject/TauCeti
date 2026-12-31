/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import TauCeti.Combinatorics.SetFamily.GreedyCover
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Attainment
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Clique
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.Order.RelIso.Finite

/-!
# Bounds on the fractional chromatic number

For a graph `G` on `n` vertices with independence number `α` and chromatic number `χ`, the
fractional chromatic number satisfies `n / α ≤ χ_f ≤ χ`. Summing the covering constraints of a
fractional colouring `w` gives `n ≤ α Σ_s w s`, since every set of nonzero weight is a coclique
and so has at most `α` vertices. A proper colouring with `k` colours is a homomorphism into the
complete graph on `k` vertices, so homomorphism monotonicity and the vertex-count bound give
`χ_f ≤ k`.

Conversely, the greedy set-cover rule gives `χ ≤ H_n χ_f`, where `H_n` is the `n`-th harmonic
number. Index a set system by all finite vertex sets of a graph, keeping the cliques and replacing
every other set by the empty set. An optimal fractional colouring of the complement is a fractional
cover of this system. A complete greedy list covers every vertex, because each singleton is a
clique, and colouring each vertex by the first clique of the list that contains it colours the
complement properly. Applying this to the complement of `G` bounds the chromatic number of `G`.

## Main results

* `SimpleGraph.IsFractionalColoring.card_le_indepNum_mul_sum`: `n ≤ α Σ_s w s` for every
  fractional colouring `w`.
* `SimpleGraph.Coloring.fractionalChromaticNumber_le`,
  `SimpleGraph.Colorable.fractionalChromaticNumber_le`: a proper colouring with `k` colours gives
  `χ_f ≤ k`.
* `SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber`: `n / α ≤ χ_f ≤ χ`.
* `SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq`: `χ_f = n / α` for
  vertex-transitive graphs, by weighting the automorphic translates of a maximum coclique.
* `SimpleGraph.chromaticNumber_toNat_le_harmonic_mul`: `χ(G) ≤ H_n χ_f(G)` for a graph on
  `n` vertices.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, §7.1, p. 136, and
  Corollaries 7.5.2 and 7.5.3, p. 142.

* D. S. Johnson, *Approximation algorithms for combinatorial problems*, J. Comput. System Sci.
  9 (1974), 256-278.
* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13 (1975),
  383-390.

The lower bounds and the bound for vertex-transitive graphs are adapted from lean-ASGT,
<https://github.com/bjbraams/lean-ASGT>, file
`ASGT/CocliquesColouringsAndTheta/Colouring.lean`
(`card_div_indepNum_le_sum_of_fractionalColouring`,
`card_div_indepNum_le_fractionalChromaticNumber`,
`IsVertexTransitive.fractionalChromaticNumber_eq`).
-/

public section

open Finset
open scoped Pointwise

namespace SimpleGraph

variable {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Finset V → ℝ}

/-- **Summing the covering constraints.** For a fractional colouring `w` of a graph on `n`
vertices with independence number `α`, `n ≤ α Σ_s w s`: every vertex is covered with weight at
least `1`, and every set of nonzero weight is a coclique, with at most `α` vertices. -/
theorem IsFractionalColoring.card_le_indepNum_mul_sum (hw : G.IsFractionalColoring w) :
    (Fintype.card V : ℝ) ≤ G.indepNum * ∑ s, w s := by
  have hcover := (isFractionalColoring_iff_isFractionalCover.1 hw).1
  have hunion : (univ : Finset (Finset V)).biUnion id = univ :=
    eq_univ_of_forall fun x ↦ mem_biUnion.2 ⟨{x}, mem_univ _, mem_singleton_self x⟩
  calc
    (Fintype.card V : ℝ) ≤ ∑ s : Finset V, (#s : ℝ) * w s := by
      simpa [hunion] using hcover.sum_le_sum_mul (y := fun _ ↦ 1) (c := fun s ↦ (#s : ℝ))
        (fun _ _ ↦ zero_le_one) (fun _ ↦ by simp)
    _ ≤ ∑ s : Finset V, (G.indepNum : ℝ) * w s := by
      refine sum_le_sum fun s _ ↦ ?_
      rcases eq_or_ne (w s) 0 with hs | hs
      · simp [hs]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hw.isIndepSet hs).card_le_indepNum)
          (hw.nonneg s)
    _ = G.indepNum * ∑ s, w s := (mul_sum _ _ _).symm

/-- A proper colouring of `G` with colours in a finite type `α` gives `χ_f(G) ≤ |α|`: it is a
homomorphism into the complete graph on `α`, whose fractional chromatic number is at most
`|α|` by the vertex-count bound. -/
theorem Coloring.fractionalChromaticNumber_le [Fintype α] (C : G.Coloring α) :
    G.fractionalChromaticNumber ≤ Fintype.card α := by
  classical
  exact (fractionalChromaticNumber_mono_of_hom C).trans (fractionalChromaticNumber_le_card _)

/-- A graph colourable with `k` colours has fractional chromatic number at most `k`. -/
theorem Colorable.fractionalChromaticNumber_le {k : ℕ} (h : G.Colorable k) :
    G.fractionalChromaticNumber ≤ k := by
  simpa using h.some.fractionalChromaticNumber_le

variable (G) in
/-- **`n / α ≤ χ_f ≤ χ`.** For a graph on `n` vertices with independence number `α` and
chromatic number `χ`, the fractional chromatic number lies between `n / α` and `χ`. On the empty
vertex type all three are `0` (with `n / α = 0 / 0 = 0`). -/
theorem card_div_indepNum_le_fractionalChromaticNumber :
    (Fintype.card V : ℝ) / G.indepNum ≤ G.fractionalChromaticNumber ∧
      G.fractionalChromaticNumber ≤ G.chromaticNumber.toNat := by
  refine ⟨le_fractionalChromaticNumber fun w hw ↦ ?_, ?_⟩
  · rcases (Nat.zero_le G.indepNum).eq_or_lt with hα | hα
    · simpa [← hα] using hw.sum_nonneg
    · rw [div_le_iff₀' (by exact_mod_cast hα)]
      exact hw.card_le_indepNum_mul_sum
  · obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    exact Colorable.fractionalChromaticNumber_le ⟨C⟩

/-- **`χ_f = n / α` for finite vertex-transitive graphs.** This includes the empty graph, with
the convention `0 / 0 = 0`. -/
theorem IsVertexTransitive.fractionalChromaticNumber_eq (hG : G.IsVertexTransitive) :
    G.fractionalChromaticNumber = Fintype.card V / G.indepNum := by
  refine le_antisymm ?_ (card_div_indepNum_le_fractionalChromaticNumber G).1
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [fractionalChromaticNumber_eq_zero_of_isEmpty]
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  have : MulAction.IsPretransitive (G ≃g G) V := isVertexTransitive_iff_isPretransitive.1 hG
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  have hα : (0 : ℝ) < G.indepNum := Nat.cast_pos.2 G.indepNum_pos
  have hN : (0 : ℝ) < Fintype.card (G ≃g G) := by exact_mod_cast Fintype.card_pos
  set c : ℝ := Fintype.card V / (G.indepNum * Fintype.card (G ≃g G)) with hc
  have hindep (g : G ≃g G) : G.IsIndepSet ((g⁻¹ • T : Finset V) : Set V) := by
    rw [Finset.coe_smul_finset, ← Set.preimage_smul]
    simpa only [SimpleGraph.Embedding.coe_toHom, RelIso.coe_toRelEmbedding, RelIso.smul_def]
      using g.toHom.isIndepSet_preimage hT.isIndepSet
  have hcover (x : V) : 1 ≤ ∑ g : G ≃g G with x ∈ g⁻¹ • T, c := by
    have hcount := Finset.card_mul_card_filter_smul_mem (G := G ≃g G) T x
    rw [hT.card_eq] at hcount
    have hcount' : (Fintype.card V : ℝ) * #{g : G ≃g G | x ∈ g⁻¹ • T} =
        Fintype.card (G ≃g G) * G.indepNum := by
      simp only [Finset.mem_inv_smul_finset_iff]
      exact_mod_cast hcount
    rw [sum_const, nsmul_eq_mul, hc]
    refine le_of_eq ?_
    rw [← mul_div_assoc, eq_div_iff (mul_pos hα hN).ne']
    nlinarith [hcount']
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (G := G)
    (fun g : G ≃g G ↦ g⁻¹ • T) (fun _ ↦ c) (fun _ ↦ by positivity) (fun g _ ↦ hindep g) hcover
  refine (fractionalChromaticNumber_le_sum hw).trans_eq ?_
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp

section GreedyBound

open TauCeti

/-- The clique-cover family of `G`: a clique is kept, and any other finite set is replaced by
the empty set. -/
private noncomputable def cliqueCoverFamily (G : SimpleGraph V) (C : Finset V) : Finset V :=
  open Classical in
  if G.IsClique (C : Set V) then C else ∅

omit [Fintype V] in
private theorem cliqueCoverFamily_of_isClique {C : Finset V} (hC : G.IsClique (C : Set V)) :
    cliqueCoverFamily G C = C := by
  classical
  exact ite_eq_left hC

omit [Fintype V] in
private theorem isClique_of_mem_cliqueCoverFamily {C : Finset V} {v : V}
    (hv : v ∈ cliqueCoverFamily G C) : G.IsClique (C : Set V) ∧ v ∈ C := by
  classical
  unfold cliqueCoverFamily at hv
  split_ifs at hv with hC
  · exact ⟨hC, hv⟩
  · simp at hv

/-- An optimal fractional colouring of the complement is a fractional cover of the clique-cover
family, of the same total weight. -/
private theorem isFractionalCover_cliqueCoverFamily {w : Finset V → ℝ}
    (hw : Gᶜ.IsFractionalColoring w) : IsFractionalCover (cliqueCoverFamily G) w := by
  classical
  rw [isFractionalColoring_compl_iff] at hw
  refine ⟨hw.1, fun _C v _hv ↦ ?_⟩
  refine (hw.2.2 v).trans_eq ?_
  simp_rw [sum_filter]
  refine sum_congr rfl fun D _ ↦ ?_
  by_cases hD : v ∈ D
  · by_cases hC : G.IsClique (D : Set V)
    · simp [cliqueCoverFamily, hC, hD]
    · have hwD : w D = 0 := by
        by_contra hne
        exact hC (hw.2.1 D hne)
      simp [cliqueCoverFamily, hC, hD, hwD]
  · have : v ∉ cliqueCoverFamily G D := fun h ↦ hD (isClique_of_mem_cliqueCoverFamily h).2
    simp [hD, this]

omit [Fintype V] in
/-- Colouring each vertex by the first clique of a complete greedy list that contains it is a
proper colouring of the complement. -/
private theorem colorable_compl_length_of_gain_eq_zero {L : List (Finset V)}
    (hgain : ∀ C, gain (cliqueCoverFamily G) L C = 0) : Gᶜ.Colorable L.length := by
  classical
  have hcover (v : V) : ∃ C ∈ L, v ∈ cliqueCoverFamily G C := by
    have hv := hgain {v}
    rw [gain_eq_zero_iff] at hv
    have hsing : cliqueCoverFamily G {v} = {v} :=
      cliqueCoverFamily_of_isClique (by simp)
    exact hv v (by simp [hsing])
  by_cases hL : L.length = 0
  · rw [hL]
    refine colorable_zero_iff.2 ⟨fun v ↦ ?_⟩
    obtain ⟨C, hC, -⟩ := hcover v
    simp [List.length_eq_zero_iff.1 hL] at hC
  · let p (v : V) (C : Finset V) : Bool := decide (v ∈ cliqueCoverFamily G C)
    have hp (v : V) : ∃ C ∈ L, p v C := by
      obtain ⟨C, hC, hv⟩ := hcover v
      exact ⟨C, hC, by simp [p, hv]⟩
    have hlt (v : V) : L.findIdx (p v) < L.length := List.findIdx_lt_length.2 (hp v)
    refine ⟨Coloring.mk (fun v ↦ (⟨L.findIdx (p v), hlt v⟩ : Fin L.length)) fun {v w} hadj ↦ ?_⟩
    intro heq
    have hidx : L.findIdx (p v) = L.findIdx (p w) := congrArg Fin.val heq
    have hvmem : v ∈ cliqueCoverFamily G (L[L.findIdx (p v)]'(hlt v)) := by
      simpa [p] using List.findIdx_getElem (xs := L) (p := p v) (w := hlt v)
    have hwmem : w ∈ cliqueCoverFamily G (L[L.findIdx (p v)]'(hlt v)) := by
      simpa [p, hidx] using List.findIdx_getElem (xs := L) (p := p w) (w := hlt w)
    obtain ⟨hC, hvC⟩ := isClique_of_mem_cliqueCoverFamily hvmem
    obtain ⟨-, hwC⟩ := isClique_of_mem_cliqueCoverFamily hwmem
    exact ((compl_adj G v w).1 hadj).2 (hC hvC hwC hadj.ne)

/-- **The greedy clique-cover bound.** The clique cover number of a finite graph is at most the
harmonic number of the number of vertices, times the fractional clique cover number. -/
private theorem chromaticNumber_compl_toNat_le_harmonic_mul :
    (Gᶜ.chromaticNumber.toNat : ℝ) ≤
      harmonic (Fintype.card V) * Gᶜ.fractionalChromaticNumber := by
  classical
  obtain ⟨w, hw, -, hsum⟩ := Gᶜ.exists_isFractionalColoring_sum_eq
  obtain ⟨L, -, hgreedy, hgain⟩ :=
    (isGreedy_nil (c := fun _ : Finset V ↦ (1 : ℝ))
      (S := cliqueCoverFamily G)).exists_extension_cover
      (Set.toFinite _) fun _ ↦ zero_le_one
  have hχ : Gᶜ.chromaticNumber ≤ L.length :=
    chromaticNumber_le_iff_colorable.2 (colorable_compl_length_of_gain_eq_zero hgain)
  have hlen : (L.length : ℝ) ≤ harmonic (Fintype.card V) * ∑ C, w C := by
    have hcard : ∀ C, #(cliqueCoverFamily G C) ≤ Fintype.card V := fun C ↦ card_le_univ _
    simpa using hgreedy.sum_cost_le_harmonic_mul (fun _ ↦ zero_le_one) hcard
      (isFractionalCover_cliqueCoverFamily hw)
  have htoNat : Gᶜ.chromaticNumber.toNat ≤ L.length :=
    ENat.toNat_le_toNat hχ (ENat.natCast_ne_top _)
  refine (Nat.cast_le.2 htoNat).trans ?_
  simpa [hsum] using hlen

/-- **The greedy chromatic bound.** For a finite graph `G` with `n` vertices,
`χ(G) ≤ H_n χ_f(G)`, where `H_n = 1 + 1/2 + ⋯ + 1/n`. Applied to the complement, this bounds the
clique cover number by `H_n` times the fractional clique cover number. On the empty vertex type
both sides are `0`. -/
theorem chromaticNumber_toNat_le_harmonic_mul :
    (G.chromaticNumber.toNat : ℝ) ≤
      harmonic (Fintype.card V) * G.fractionalChromaticNumber := by
  simpa only [compl_compl] using (chromaticNumber_compl_toNat_le_harmonic_mul (G := Gᶜ))

end GreedyBound

end SimpleGraph
