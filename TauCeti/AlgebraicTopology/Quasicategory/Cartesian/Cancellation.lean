/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice.Basic

/-!
# Cancellation of Cartesian edges

Let `p : X ⟶ S` be an inner fibration, `r : S ⟶ Z` a map and `f` an edge of `X` whose image `p f`
is `r`-Cartesian. If `f` is `(p ≫ r)`-Cartesian, then it is `p`-Cartesian. With
`SSet.Edge.IsCartesian.comp`, this says that an edge `f` whose image `p f` is `r`-Cartesian is
`p`-Cartesian exactly when it is `(p ≫ r)`-Cartesian. The coCartesian statement follows by passing
to opposites.

For a coCartesian fibration `p : C^⊗ ⟶ O^⊗` over an `∞`-operad, this compares the `p`-coCartesian
edges with the edges that are coCartesian over `N(Fin_*)`.

## Main results

* `SSet.Edge.IsCartesian.of_comp`, `SSet.Edge.isCartesian_comp_iff`: cancellation for Cartesian
  edges.
* `SSet.Edge.IsCoCartesian.of_comp`, `SSet.Edge.isCoCartesian_comp_iff`: cancellation for
  coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.3 (3).
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.Edge

variable {X S Z : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y} {p : X ⟶ S} {r : S ⟶ Z}

/-- Let `p` be an inner fibration and `f` an edge whose image `p f` is `r`-Cartesian. If `f` is
`(p ≫ r)`-Cartesian, then it is `p`-Cartesian. -/
theorem IsCartesian.of_comp [InnerFibration p] (hf : f.IsCartesian (p ≫ r))
    (hpf : (f.map p).IsCartesian r) : f.IsCartesian p := by
  rw [isCartesian_iff, map_edge, ← yonedaEquiv_symm_comp] at hpf
  rw [isCartesian_iff, slice.restrictionMap_comp] at hf
  rw [isCartesian_iff]
  exact RightFibration.rlp_monomorphisms_of_comp _ _ hf
    ((monomorphisms SSet.{u}).rlp.of_isPullback (slice.isPullback_restrictionMapComp _ _ _ _) hpf)

/-- For an inner fibration `p` and an edge `f` whose image `p f` is `r`-Cartesian, `f` is
`(p ≫ r)`-Cartesian exactly when it is `p`-Cartesian. -/
theorem isCartesian_comp_iff [InnerFibration p] (hpf : (f.map p).IsCartesian r) :
    f.IsCartesian (p ≫ r) ↔ f.IsCartesian p :=
  ⟨fun hf ↦ hf.of_comp hpf, fun hf ↦ hf.comp hpf⟩

/-- Let `p` be an inner fibration and `f` an edge whose image `p f` is `r`-coCartesian. If `f` is
`(p ≫ r)`-coCartesian, then it is `p`-coCartesian. -/
theorem IsCoCartesian.of_comp [InnerFibration p] (hf : f.IsCoCartesian (p ≫ r))
    (hpf : (f.map p).IsCoCartesian r) : f.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv] at hf hpf ⊢
  rw [Functor.map_comp] at hf
  exact hf.of_comp (hpf.of_edge_eq (opEquiv_map_edge f p))

/-- For an inner fibration `p` and an edge `f` whose image `p f` is `r`-coCartesian, `f` is
`(p ≫ r)`-coCartesian exactly when it is `p`-coCartesian. -/
theorem isCoCartesian_comp_iff [InnerFibration p] (hpf : (f.map p).IsCoCartesian r) :
    f.IsCoCartesian (p ≫ r) ↔ f.IsCoCartesian p :=
  ⟨fun hf ↦ hf.of_comp hpf, fun hf ↦ hf.comp hpf⟩

end SSet.Edge
