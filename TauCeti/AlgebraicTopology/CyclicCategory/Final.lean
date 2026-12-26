/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.SimplexHull
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ULift
import TauCeti.AlgebraicTopology.CyclicCategory.Interval.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Cofinality of the simplex category in the paracyclic category

The inclusion `Δᵒᵖ ⥤ Λ_∞ᵒᵖ` induces a final map of nerves. The comma category over a
paracyclic ordinal retracts up to homotopy onto the poset of nonempty integer intervals
of diameter at most one period. Its nerve is weakly contractible by clipping the endpoints
to bounded intervals. The criterion for finality of maps of nerves then applies.

As a consequence, the opposite paracyclic nerve is sifted and weakly contractible. In an
arbitrary quasicategory the cocones on the simplicial restriction of a cyclic object extend
to cocones on its paracyclic restriction, coherently and with the same cone points. This
identifies the colimit problem underlying the construction of the circle action.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, Theorem B.3,
  the first two assertions of Corollary B.4 and the proof of Proposition B.5.
-/

public section

universe u

open CategoryTheory SSet Simplicial

namespace TauCeti.ParacyclicCategory

/-- The interval hull induces a weak homotopy equivalence from the nerve of the comma
category to the nerve of the poset of windows. -/
instance (T : ParacyclicCategoryᵒᵖ) : IsWeakHomotopyEquivalence (nerveMap (toWindow T)) := by
  refine IsWeakHomotopyEquivalence.of_homotopy _ (g := nerveMap (fromWindow T)) ?_ ?_
  · rw [← Functor.nerveMap_comp, ← TauCeti.nerveMap_id]
    exact (windowAdjunction T).counit.nerveHomotopy
  · exact .ofEq (by rw [← Functor.nerveMap_comp, fromWindow_comp_toWindow, TauCeti.nerveMap_id])

/-- **Nikolaus–Scholze, Theorem B.3.** The inclusion of the opposite simplex category in
the opposite paracyclic category is cofinal as a functor of ∞-categories. -/
theorem isFinal_nerveMap_fromSimplex_op : SSet.IsFinal (nerveMap fromSimplex.op) := by
  rw [Functor.isFinal_nerveMap_iff]
  intro T
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (nerveMap (toWindow T))).2 inferInstance

instance : fromSimplex.op.Final :=
  Functor.final_of_isFinal_nerveMap _ isFinal_nerveMap_fromSimplex_op

instance : Mono (nerveMap fromSimplex.op) := by
  apply Functor.mono_nerveMap
  intro a b h
  apply Opposite.unop_injective
  exact SimplexCategory.ext (congrArg (fun t ↦ (Opposite.unop t).len) h)

/-- The cofinal inclusion is a monomorphism, hence right anodyne. -/
theorem rightAnodyneExtensions_nerveMap_fromSimplex_op :
    rightAnodyneExtensions (nerveMap fromSimplex.op) :=
  (isFinal_iff_rightAnodyneExtensions _).1 isFinal_nerveMap_fromSimplex_op

/-- **Nikolaus–Scholze, Corollary B.4**. The opposite paracyclic nerve is sifted,
i.e. nonempty with final diagonal. -/
instance : IsSifted (nerve ParacyclicCategoryᵒᵖ) :=
  IsSifted.of_isFinal isFinal_nerveMap_fromSimplex_op

/-- **Nikolaus–Scholze, Corollary B.4**. The opposite paracyclic nerve is weakly
contractible. -/
instance : IsWeaklyContractible (nerve ParacyclicCategoryᵒᵖ) := by
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    rightAnodyneExtensions_nerveMap_fromSimplex_op).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (nerveMap fromSimplex.op)).1 SimplexCategory.isTerminalZero.op.isWeaklyContractible_nerve

/-- The paracyclic category has weakly contractible nerve. -/
instance : IsWeaklyContractible (nerve ParacyclicCategory) :=
  (isWeaklyContractible_op_iff _).1 (IsWeaklyContractible.of_iso (nerve.opIso _))

/-- The universe lift of the nerve of the inclusion of the opposite simplex category
in the opposite paracyclic category is final. -/
theorem isFinal_uliftFunctor_map_nerveMap_fromSimplex_op :
    IsFinal (SSet.uliftFunctor.{u}.map (nerveMap fromSimplex.op)) :=
  rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map.isFinal

/-- The lifted opposite paracyclic nerve is sifted in every universe. -/
instance : IsSifted (SSet.uliftFunctor.{u}.obj (nerve ParacyclicCategoryᵒᵖ)) :=
  IsSifted.of_isFinal isFinal_uliftFunctor_map_nerveMap_fromSimplex_op

variable {C : SSet.{u}} (X : SSet.uliftFunctor.obj (nerve ParacyclicCategoryᵒᵖ) ⟶ C)

/-- Restrict a paracyclic cocone to the underlying simplicial diagram. -/
noncomputable def restrictCocones :
    coslice X ⟶ coslice (SSet.uliftFunctor.map (nerveMap fromSimplex.op) ≫ X) :=
  coslice.map (SSet.uliftFunctor.map (nerveMap fromSimplex.op)) (𝟙 C) (by simp)

lemma restrictCocones_def :
    restrictCocones X =
      coslice.map (SSet.uliftFunctor.map (nerveMap fromSimplex.op)) (𝟙 C) (by simp) :=
  (rfl)

/-- Restriction keeps the cone point. -/
@[reassoc]
lemma restrictCocones_π : restrictCocones X ≫ coslice.π _ = coslice.π X := by
  rw [restrictCocones_def, coslice.map_π, Category.comp_id]

-- The simp normal form of the left side of restrictCocones_π uses coslice.comp_π.
@[reassoc (attr := simp)]
lemma inr_homEquiv_restrictCocones :
    SSet.join.inr _ _ ≫ (coslice.homEquiv (restrictCocones X)).val = coslice.π X := by
  rw [← coslice.comp_π, restrictCocones_π]

/-- For a cyclic diagram, restriction along the paracyclic category computes the
underlying simplicial diagram. -/
@[reassoc]
lemma uliftFunctor_map_nerveMap_fromSimplex_op_comp_toCyclic_op :
    SSet.uliftFunctor.{u}.map (nerveMap fromSimplex.op) ≫
        SSet.uliftFunctor.map (nerveMap toCyclic.op) =
      SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) := by
  rw [← Functor.map_comp, ← Functor.nerveMap_comp]
  -- CyclicCategory.fromSimplex is defined by composing the paracyclic inclusion with toCyclic.
  rfl

variable [C.Quasicategory]

/-- The map restricting cocones is a trivial fibration. This controls all families of
extensions, including those already specified on a simplicial subset. -/
theorem rlp_restrictCocones :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictCocones X) := by
  rw [restrictCocones_def]
  exact coslice.rlp_map_of_rightAnodyneExtensions X
    rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map

/-- Every simplicial cocone on a paracyclic diagram extends coherently to a paracyclic
cocone. A single section works for all cocones, preserves their vertices and preserves
and detects the colimit property. -/
theorem exists_section_restrictCocones :
    ∃ s : coslice (SSet.uliftFunctor.map (nerveMap fromSimplex.op) ≫ X) ⟶ coslice X,
      s ≫ restrictCocones X = 𝟙 _ ∧
      s ≫ coslice.π _ = coslice.π _ ∧
      ∀ c, coslice.IsColimit _ (s.app _ c) ↔ coslice.IsColimit _ c := by
  rw [restrictCocones_def]
  exact coslice.exists_section_map_of_rightAnodyneExtensions X
    rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map _

/-- For a cyclic object, every cocone on its simplicial restriction extends coherently
to its paracyclic restriction, with the same vertex and colimit property. -/
theorem exists_section_restrictCocones_of_cyclic
    (Y : SSet.uliftFunctor.obj (nerve CyclicCategoryᵒᵖ) ⟶ C) :
    ∃ s : coslice (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ Y) ⟶
        coslice (SSet.uliftFunctor.map (nerveMap toCyclic.op) ≫ Y),
      s ≫ coslice.map (SSet.uliftFunctor.map (nerveMap fromSimplex.op)) (𝟙 C)
        (by rw [Category.comp_id,
          uliftFunctor_map_nerveMap_fromSimplex_op_comp_toCyclic_op_assoc]) =
        𝟙 (coslice (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ Y)) ∧
      s ≫ coslice.π _ = coslice.π _ ∧
      ∀ c, coslice.IsColimit _ (s.app _ c) ↔ coslice.IsColimit _ c := by
  exact coslice.exists_section_map_of_rightAnodyneExtensions _
    rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map _

end TauCeti.ParacyclicCategory
