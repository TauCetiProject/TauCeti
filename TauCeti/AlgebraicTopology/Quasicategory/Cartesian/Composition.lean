/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic

import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Composition of Cartesian and coCartesian edges

For an inner fibration `p : X ⟶ S` over a quasicategory, the long edge of a triangle in `X`
is `p`-Cartesian if both short edges are `p`-Cartesian. The dual result holds for
`p`-coCartesian edges. In particular, successive Cartesian lifts of arrows in the base
compose to a Cartesian lift of their composite.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.7.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} {p : X ⟶ S} [Quasicategory S] [InnerFibration p] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- A composite of two Cartesian edges of an inner fibration over a quasicategory
is Cartesian (HTT Proposition 2.4.1.7). -/
theorem IsCartesian.of_compStruct (hf : f.IsCartesian p) (hg : g.IsCartesian p)
    (c : CompStruct f g h) : h.IsCartesian p := by
  let σ := yonedaEquiv.symm c.simplex
  have h₀ : stdSimplex.δ 0 ≫ σ = yonedaEquiv.symm g.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
  have h₁ : stdSimplex.δ 1 ≫ σ = yonedaEquiv.symm h.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
  have h₂ : stdSimplex.δ 2 ≫ σ = yonedaEquiv.symm f.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]
  rw [isCartesian_iff] at hf hg ⊢
  rw [← h₁]
  apply slice.rlp_restrictionMap_of_comp leftAnodyneExtensions.δ_two_one
  rw [← dsimp% stdSimplex.δ_comp_δ_self (i := (0 : Fin 2))]
  apply slice.rlp_restrictionMap_comp_left
  · rw [h₀]
    exact hg
  rw [← horn.ι_ι 1 0 (by decide)]
  apply slice.rlp_restrictionMap_comp_left _ (slice.rlp_restrictionMap _
    (leftAnodyneExtensions.horn_ι (by decide)) _ _)
  apply slice.rlp_restrictionMap_of_isPushout horn₂₁.isPushout
  rw [horn.ι_ι_assoc, h₂]
  exact hf

/-- A composite of two coCartesian edges of an inner fibration over a quasicategory
is coCartesian. -/
theorem IsCoCartesian.of_compStruct (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p)
    (c : CompStruct f g h) : h.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv] at hf hg ⊢
  exact hg.of_compStruct hf (CompStruct.opEquiv c)

end SSet.Edge
