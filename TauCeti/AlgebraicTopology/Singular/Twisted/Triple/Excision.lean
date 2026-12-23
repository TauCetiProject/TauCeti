/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Excision maps and the quotients of the triple sequence

For a subset `U` of `X` and nested subsets `B' ⊆ B` of `X`, the excision maps
`(U, U ∩ B') ⟶ (X, B')` and `(U, U ∩ B) ⟶ (X, B)` intertwine the quotients
`C(U, U ∩ B'; L) ⟶ C(U, U ∩ B; L)` and `C(X, B'; L) ⟶ C(X, B; L)` of twisted chains
(`TopPair.twistedChainComplexTotalToOuter_comp_twistedChainComplexMap_excisionMap`). This is the
case of identical coefficients of
`TauCeti.TopTriple.twistedChainComplexTotalToOuter_naturality_of_fst_eq`.
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace TopPair

open TauCeti

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- **Excision commutes with relative quotients.** For a subset `U` of `X` and nested subsets
`B' ⊆ B` of `X`, the excision maps `C(U, U ∩ B'; L) ⟶ C(X, B'; L)` and
`C(U, U ∩ B; L) ⟶ C(X, B; L)` intertwine the quotients `C(U, U ∩ B'; L) ⟶ C(U, U ∩ B; L)` and
`C(X, B'; L) ⟶ C(X, B; L)`. -/
@[reassoc]
theorem twistedChainComplexTotalToOuter_comp_twistedChainComplexMap_excisionMap (U : Set X)
    {B B' : Set X} (h : B' ⊆ B) :
    (TopTriple.ofSubset (X := TopCat.of U) (Set.preimage_mono (f := Subtype.val) h)
        ).twistedChainComplexTotalToOuter
        ((LocalCoefficientSystem.pullback (X := TopCat.of U)
          ⟨Subtype.val, continuous_subtypeVal⟩).obj L) ≫
      twistedChainComplexMap (excisionMap U B) L =
    twistedChainComplexMap (excisionMap U B') L ≫
      (TopTriple.ofSubset h).twistedChainComplexTotalToOuter L := by
  have := (TopTriple.ofSubset (X := TopCat.of U) (Set.preimage_mono (f := Subtype.val) h)
    ).twistedChainComplexTotalToOuter_naturality_of_fst_eq (T' := TopTriple.ofSubset h) (S := L)
    _ (excisionMap U B) (excisionMap U B') rfl (𝟙 _) (𝟙 _) (Category.comp_id _)
  rw [twistedChainComplexCoefficientMap_id, Category.id_comp] at this
  -- The excision map for `B'` is the map of total pairs only up to unfolding, so the remaining
  -- identity coefficient map is removed by unification rather than by `rw`.
  exact this.trans ((congrArg (· ≫ _) (twistedChainComplexCoefficientMap_id _ _)).trans
    (Category.id_comp _))

end TopPair
