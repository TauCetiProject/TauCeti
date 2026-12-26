/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Join
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Initial objects are compact

For an initial vertex the projection from its coslice is a trivial fibration. The comparison
between comma objects for a filtered diagram and its cocone is therefore a weak homotopy
equivalence, since both indexing simplicial sets are weakly contractible.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w u

namespace SSet

variable {K L C : SSet.{u}} {x : C _⦋0⦌} {κ : Cardinal.{w}}

/-- For an initial vertex, the projection of any comma simplicial set to the indexing shape
is a trivial fibration. -/
theorem IsInitialVertex.rlp_comma_π (hx : C.IsInitialVertex x) (p : K ⟶ C) :
    (monomorphisms SSet.{u}).rlp (comma.π p x) := by
  have h := (isInitialVertex_iff_rlp_monomorphisms_π x).1 hx
  rw [yonedaEquiv_symm_zero] at h
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (comma.isPullback p x).flip h

/-- Under an initial vertex, reindexing a comma simplicial set is a weak homotopy equivalence
exactly when the map of indexing shapes is one. -/
theorem IsInitialVertex.isWeakHomotopyEquivalence_comma_map_iff (hx : C.IsInitialVertex x)
    {p : K ⟶ C} {q : L ⟶ C} (a : K ⟶ L) (h : a ≫ q = p) :
    IsWeakHomotopyEquivalence (comma.map a h (b := x)) ↔ IsWeakHomotopyEquivalence a := by
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (hx.rlp_comma_π p)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (hx.rlp_comma_π q)
  constructor
  · intro _
    have : IsWeakHomotopyEquivalence (comma.π p x ≫ a) := by
      rw [← comma.map_π a h]
      infer_instance
    exact .of_precomp (comma.π p x) a
  · intro _
    have : IsWeakHomotopyEquivalence (comma.map a h ≫ comma.π q x) := by
      rw [comma.map_π]
      infer_instance
    exact .of_postcomp _ (comma.π q x)

/-- In the presence of `κ`-filtered colimits, an initial vertex is `κ`-compact for any
infinite cardinal `κ`. -/
theorem IsInitialVertex.isCardinalCompact (hx : C.IsInitialVertex x)
    (hκ : Cardinal.aleph0 ≤ κ) [C.HasCardinalFilteredColimits κ] : IsCardinalCompact x κ where
  hasCardinalFilteredColimits := inferInstance
  isWeakHomotopyEquivalence_map K _ _ _ _ _ := by
    apply (hx.isWeakHomotopyEquivalence_comma_map_iff _ _).2
    have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ
    exact .of_postcomp _ (stdSimplex.isTerminalObj₀.from _)

/-- Every vertex of a terminal simplicial set is compact at every infinite cardinal. -/
lemma isCardinalCompact_of_isTerminal (hC : IsTerminal C) (x : C _⦋0⦌)
    (hκ : Cardinal.aleph0 ≤ κ) : IsCardinalCompact x κ :=
  have := hasCardinalFilteredColimits_of_isTerminal (κ := κ) hC
  (isInitialVertex_of_isTerminal hC x).isCardinalCompact hκ

end SSet
