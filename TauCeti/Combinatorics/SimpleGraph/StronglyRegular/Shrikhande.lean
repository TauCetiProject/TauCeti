/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Lattice
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The Shrikhande graph

The Shrikhande graph is the Cayley graph of `ℤ/4 × ℤ/4` with connection set
`{±(1, 0), ±(0, 1), ±(1, 1)}`. It is strongly regular with parameters `(16, 6, 2, 2)`, the
parameters of the lattice graph `K₄ □ K₄` (the rook's graph of a `4 × 4` board,
`TauCeti.top_boxProd_top_isSRGWith`). Since the spectrum of a strongly regular graph is determined
by its parameters, the two graphs are cospectral: both have the spectrum `6¹ 2⁶ (-2)⁹`. They are
not isomorphic, since the four cells of a row of the board form a clique of size four while the
Shrikhande graph has no such clique: no three neighbours of a vertex are pairwise adjacent (they
form a hexagon). So neither graph
is determined by its adjacency spectrum, and the parameters of a strongly regular graph do not
determine it up to isomorphism.

## Main definitions

* `TauCeti.shrikhandeGraph`: the Shrikhande graph on `ZMod 4 × ZMod 4`.

## Main results

* `TauCeti.shrikhandeGraph_adj`: two vertices are adjacent when they differ by `±(1, 0)`,
  `±(0, 1)` or `±(1, 1)`.
* `TauCeti.shrikhandeGraph_isSRGWith`: the Shrikhande graph has parameters `(16, 6, 2, 2)`.
* `TauCeti.adjSpectrum_shrikhandeGraph`: its adjacency spectrum is `6¹ 2⁶ (-2)⁹`.
* `TauCeti.shrikhandeGraph_cliqueFree_four`: it has no clique of size four.
* `TauCeti.adjSpectrum_shrikhandeGraph_eq_adjSpectrum_top_boxProd_top`,
  `TauCeti.isEmpty_shrikhandeGraph_iso_top_boxProd_top`: it is cospectral with the lattice graph
  `K₄ □ K₄`, but not isomorphic to it, nor to any other lattice graph.
* `TauCeti.not_isDeterminedByAdjSpectrum_shrikhandeGraph`,
  `TauCeti.not_isDeterminedByAdjSpectrum_top_boxProd_top`: neither graph is determined by its
  adjacency spectrum.

## References

* S. S. Shrikhande, *The uniqueness of the L₂ association scheme*, Ann. Math. Statist. 30
  (1959), 781–798.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 9.1 (the spectrum of a strongly regular graph, Theorem 9.1.3).
-/

public section

open SimpleGraph

namespace TauCeti

/-- The **Shrikhande graph**: the Cayley graph of `ZMod 4 × ZMod 4` for the connection set
`{(1, 0), (0, 1), (1, 1)}`, whose two vertices are adjacent when they differ by `±(1, 0)`,
`±(0, 1)` or `±(1, 1)` (`TauCeti.shrikhandeGraph_adj`). -/
def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) :=
  addCayley {(1, 0), (0, 1), (1, 1)}

/-- Two vertices of the Shrikhande graph are adjacent when they differ by `±(1, 0)`, `±(0, 1)` or
`±(1, 1)`. -/
theorem shrikhandeGraph_adj {x y : ZMod 4 × ZMod 4} :
    shrikhandeGraph.Adj x y ↔
      y - x ∈ ({(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)} : Set (ZMod 4 × ZMod 4)) := by
  simp only [shrikhandeGraph, addCayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y
  decide

/-- Adjacency in the Shrikhande graph is decidable. -/
instance : DecidableRel shrikhandeGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ shrikhandeGraph_adj.symm

/-- Translations are automorphisms of the Shrikhande graph. -/
@[simp]
theorem shrikhandeGraph_adj_add_iff_right {a x y : ZMod 4 × ZMod 4} :
    shrikhandeGraph.Adj (a + x) (a + y) ↔ shrikhandeGraph.Adj x y :=
  addCayley_adj_add_iff_right

/-- **The Shrikhande graph** is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem shrikhandeGraph_isSRGWith : shrikhandeGraph.IsSRGWith 16 6 2 2 where
  card := rfl
  regular v := by revert v; decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by unfold Pairwise; decide +kernel

/-- The Shrikhande graph is not complete. -/
theorem shrikhandeGraph_ne_top : shrikhandeGraph ≠ ⊤ :=
  ne_top_iff_exists_not_adj.2 ⟨0, (2, 0), by decide, by decide⟩

/-- **The spectrum of the Shrikhande graph**: the eigenvalue `6` is simple, `2` has multiplicity
`6` and `-2` has multiplicity `9`. -/
@[simp]
theorem adjSpectrum_shrikhandeGraph :
    shrikhandeGraph.adjSpectrum =
      6 ::ₘ (Multiset.replicate 6 (2 : ℝ) + Multiset.replicate 9 (-2 : ℝ)) := by
  have h := shrikhandeGraph_isSRGWith
  have htop := shrikhandeGraph_ne_top
  have hΔ : √(srgDiscriminant 6 2 2) = 4 := by
    rw [srgDiscriminant_def, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hr : srgEigenvalueR 6 2 2 = 2 := by rw [srgEigenvalueR_def, hΔ]; norm_num
  have hs : srgEigenvalueS 6 2 2 = -2 := by rw [srgEigenvalueS_def, hΔ]; norm_num
  obtain ⟨-, hf, hg⟩ := h.adjEigenMultiplicity_spec two_pos htop
  rw [hΔ, hr] at hf
  rw [hΔ, hs] at hg
  push_cast at hf hg
  have hf6 : shrikhandeGraph.adjEigenMultiplicity 2 = 6 := by
    exact_mod_cast (by linarith : (shrikhandeGraph.adjEigenMultiplicity 2 : ℝ) = 6)
  have hg9 : shrikhandeGraph.adjEigenMultiplicity (-2) = 9 := by
    exact_mod_cast (by linarith : (shrikhandeGraph.adjEigenMultiplicity (-2) : ℝ) = 9)
  rw [h.adjSpectrum_eq two_pos htop, hr, hs, hf6, hg9]
  norm_num

/-- The Shrikhande graph has no clique of size four: no three neighbours of a vertex are pairwise
adjacent. -/
theorem shrikhandeGraph_cliqueFree_four : shrikhandeGraph.CliqueFree 4 := by
  -- By translation invariance it suffices to rule out a triangle among the neighbours of `0`.
  have key : ∀ b c d : ZMod 4 × ZMod 4, shrikhandeGraph.Adj 0 b → shrikhandeGraph.Adj 0 c →
      shrikhandeGraph.Adj 0 d → shrikhandeGraph.Adj b c → shrikhandeGraph.Adj b d →
      ¬shrikhandeGraph.Adj c d := by
    decide +kernel
  intro t ht
  obtain ⟨a, s, has, rfl, hs⟩ := Finset.card_eq_succ.1 ht.card_eq
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at has
  have hadj {x y : ZMod 4 × ZMod 4} (hx : x ∈ (insert a {b, c, d} : Finset (ZMod 4 × ZMod 4)))
      (hy : y ∈ (insert a {b, c, d} : Finset (ZMod 4 × ZMod 4))) (hxy : x ≠ y) :
      shrikhandeGraph.Adj (-a + x) (-a + y) := by
    rw [shrikhandeGraph_adj_add_iff_right]
    exact ht.isClique hx hy hxy
  have h0 : -a + a = 0 := neg_add_cancel a
  refine key (-a + b) (-a + c) (-a + d) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [← h0]) <;>
    exact hadj (by simp) (by simp) (by grind)

/-- The Shrikhande graph is cospectral with the lattice graph `K₄ □ K₄` on any vertex type
`α × α` with `|α| = 4`: both are strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem adjSpectrum_shrikhandeGraph_eq_adjSpectrum_top_boxProd_top {α : Type*} [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 4) :
    shrikhandeGraph.adjSpectrum = ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)).adjSpectrum := by
  have h := top_boxProd_top_isSRGWith α
  rw [hα] at h
  exact shrikhandeGraph_isSRGWith.adjSpectrum_eq_adjSpectrum h

/-- The Shrikhande graph is not isomorphic to any lattice graph `K_m □ K_m`. For `m = 4` both
have `16` vertices, but a row of the `4 × 4` board is a clique of size four. -/
theorem isEmpty_shrikhandeGraph_iso_top_boxProd_top (α : Type*) :
    IsEmpty (shrikhandeGraph ≃g (⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)) := by
  refine ⟨fun e ↦ ?_⟩
  have : Nonempty α := ⟨(e 0).1⟩
  have : Finite (α × α) := Finite.of_equiv _ e.toEquiv
  have : Finite α := Finite.prod_left α
  have : Fintype α := Fintype.ofFinite α
  have hα : Fintype.card α = 4 := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card] at h
    exact (Nat.mul_self_inj.1 h).symm
  have hrow : completeGraph (Fin 4) ⊑ (⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α) :=
    (Iso.completeGraph (Fintype.equivFinOfCardEq hα).symm).isContained.trans
      (boxProdLeft ⊤ ⊤ (Classical.arbitrary α)).isContained
  exact hrow.not_cliqueFree (shrikhandeGraph_cliqueFree_four.comap e.isContained')

/-- The Shrikhande graph is not determined by its adjacency spectrum. -/
theorem not_isDeterminedByAdjSpectrum_shrikhandeGraph :
    ¬shrikhandeGraph.IsDeterminedByAdjSpectrum := fun h ↦ by
  have hα := Fintype.card_fin 4
  obtain ⟨e⟩ :=
    h.nonempty_iso (adjSpectrum_shrikhandeGraph_eq_adjSpectrum_top_boxProd_top hα).symm
  exact (isEmpty_shrikhandeGraph_iso_top_boxProd_top (Fin 4)).false e.symm

/-- The lattice graph `K₄ □ K₄` is not determined by its adjacency spectrum, being cospectral with
the Shrikhande graph. -/
theorem not_isDeterminedByAdjSpectrum_top_boxProd_top {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 4) :
    ¬((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)).IsDeterminedByAdjSpectrum := fun h ↦
  (isEmpty_shrikhandeGraph_iso_top_boxProd_top α).false
    (h.nonempty_iso (adjSpectrum_shrikhandeGraph_eq_adjSpectrum_top_boxProd_top hα)).some

end TauCeti
