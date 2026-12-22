/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative.Basic

/-!
# Relative classes with local coefficients, computed on chains of the ambient space

Let `(X, A)` be a topological pair and `L` a local coefficient system on `X`. A class of the
relative cubical homology `Hₙ(X, A; L)` (`TopPair.twistedCubicalHomology`) is represented by a
normalized cubical chain `c` of `X` with coefficients in `L` whose image in the relative chains is a
relative cycle. This file computes the operations of relative homology on such representatives, so
that chain-level identities in `X`, typically congruences modulo the chains of `A`, can be read in
relative homology.

* The chains of `A` vanish in the relative chains
  (`TopPair.twistedCubicalChainComplexπ_f_map_eq_zero`), so two chains of `X` whose difference is a
  chain of `A` have the same image there
  (`TopPair.twistedCubicalChainComplexπ_f_eq_of_sub_mem_range`).
* **The connecting morphism on a representative.** If `c` represents a relative class and its
  boundary is the image of a cycle `z` of `A`, the connecting morphism
  `Hₙ₊₁(X, A; L) ⟶ Hₙ(A; L|_A)` sends the class of `c` to the class of `z`
  (`TopPair.twistedCubicalHomologyδ_homologyπ`).
* **The map to relative homology and a change of coefficients on a representative.** For a cycle
  `z` of `X` and a morphism of local systems `η : L ⟶ K`, the image of the class of `z` in
  `Hₙ(X, A; K)` is the class of any relative cycle lifted by the chain `η z`
  (`TopPair.homologyMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalHomologyπ`).

These are the local-coefficient forms of `TopPair.IsCubicalRepresentative.cubicalHomologyδ_eq` and
`TopPair.homologyMap_homologyπ_eq_of_isCubicalRepresentative` for constant coefficients.

## Main results

* `TopPair.twistedCubicalChainComplexπ_f_eq_of_sub_mem_range`: chains of `X` congruent modulo the
  chains of `A` have the same relative chain.
* `TopPair.twistedCubicalHomologyδ_homologyπ`: the connecting morphism on a representative.
* `TopPair.homologyMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalHomologyπ`: the map
  to relative homology followed by a change of coefficients, on a representative.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] {P : TopPair.{v}}
  {L : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- A chain of the subspace of a pair, with coefficients in the restriction of `L`, vanishes in the
relative chains with coefficients in `L`. -/
@[simp]
theorem twistedCubicalChainComplexπ_f_map_eq_zero {n : ℕ}
    (y : (P.subspaceSystem L).NormalizedTwistedCubicalChain n) :
    (P.twistedCubicalChainComplexπ L).f n (NormalizedTwistedCubicalChain.map P.map.hom L n y) =
      0 := by
  have hπ := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n)
    (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ L))
  simp only [HomologicalComplex.comp_f, normalizedTwistedCubicalChainComplexMap_f,
    HomologicalComplex.zero_f] at hπ
  exact hπ y

/-- Two chains of the ambient space of a pair whose difference is a chain of the subspace have the
same image in the relative chains with local coefficients. -/
theorem twistedCubicalChainComplexπ_f_eq_of_sub_mem_range {n : ℕ}
    {c c' : L.NormalizedTwistedCubicalChain n}
    (h : c - c' ∈ LinearMap.range (NormalizedTwistedCubicalChain.map P.map.hom L n)) :
    (P.twistedCubicalChainComplexπ L).f n c = (P.twistedCubicalChainComplexπ L).f n c' := by
  obtain ⟨y, hy⟩ := h
  have h₀ := twistedCubicalChainComplexπ_f_map_eq_zero (P := P) y
  rw [hy] at h₀
  exact sub_eq_zero.1 ((map_sub ((P.twistedCubicalChainComplexπ L).f n).hom c c').symm.trans h₀)

/-- **The connecting morphism on a representative.** Let `r` be a relative cycle of the pair
`(X, A)` with coefficients in `L`, lifted by an `(n + 1)`-chain `c` of `X`, and `z` an `n`-cycle of
`A` whose image in `X` is the boundary of `c`. Then the connecting morphism
`Hₙ₊₁(X, A; L) ⟶ Hₙ(A; L|_A)` sends the class of `r` to the class of `z`. -/
theorem twistedCubicalHomologyδ_homologyπ {n : ℕ}
    (r : (P.twistedCubicalChainComplex L).cycles (n + 1))
    (c : L.NormalizedTwistedCubicalChain (n + 1))
    (hc : (P.twistedCubicalChainComplexπ L).f (n + 1) c =
      (P.twistedCubicalChainComplex L).iCycles (n + 1) r)
    (z : (P.subspaceSystem L).normalizedTwistedCubicalChainComplex.cycles n)
    (hz : NormalizedTwistedCubicalChain.map P.map.hom L n
        ((P.subspaceSystem L).normalizedTwistedCubicalChainComplex.iCycles n z) =
      NormalizedTwistedCubicalChain.boundary L n c) :
    P.twistedCubicalHomologyδ L (n + 1) n rfl
        ((P.twistedCubicalChainComplex L).homologyπ (n + 1) r) =
      (P.subspaceSystem L).normalizedTwistedCubicalChainComplex.homologyπ n z :=
  (P.shortExact_twistedCubicalChainComplexShortComplex L).moduleCat_δ_homologyπ (n + 1) n
    (by simp) r c hc z (by
      simp only [normalizedTwistedCubicalChainComplexMap_f, normalizedTwistedCubicalChainComplex_d]
      exact hz)

/-- **The map to relative homology and a change of coefficients, on a representative.** Let `z` be
an `n`-cycle of the ambient space of a pair with coefficients in `L`, and `η : L ⟶ K` a morphism of
local systems. Then the image of the class of `z` in `Hₙ(X, A; L)`, followed by the change of
coefficients `Hₙ(X, A; L) ⟶ Hₙ(X, A; K)`, is the class of any relative cycle with coefficients in
`K` lifted by the chain `η z`. -/
theorem homologyMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalHomologyπ
    {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) {n : ℕ}
    (z : L.normalizedTwistedCubicalChainComplex.cycles n)
    (r : (P.twistedCubicalChainComplex K).cycles n)
    (hr : (P.twistedCubicalChainComplex K).iCycles n r =
      (P.twistedCubicalChainComplexπ K).f n
        (NormalizedTwistedCubicalChain.coefficientMap η n
          (L.normalizedTwistedCubicalChainComplex.iCycles n z))) :
    HomologicalComplex.homologyMap (P.twistedCubicalChainComplexCoefficientMap η) n
        (P.twistedCubicalHomologyπ L n (L.normalizedTwistedCubicalChainComplex.homologyπ n z)) =
      (P.twistedCubicalChainComplex K).homologyπ n r := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine congrArg _ ((P.twistedCubicalChainComplex K).moduleCat_iCycles_injective n ?_)
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hr]
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n)
    (P.twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexCoefficientMap η))
    (L.normalizedTwistedCubicalChainComplex.iCycles n z)
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    normalizedTwistedCubicalChainComplexCoefficientMap_f] at h
  exact h

end TopPair
