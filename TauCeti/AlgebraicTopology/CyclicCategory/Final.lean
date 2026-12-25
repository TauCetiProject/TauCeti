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
import TauCeti.AlgebraicTopology.CyclicCategory.IntervalNerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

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

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial

namespace TauCeti.ParacyclicCategory

/-- Taking the interval hull is a homotopy equivalence on nerves, with inverse given by the
simplex listing every integer of the interval. -/
instance (T : ParacyclicCategoryᵒᵖ) : IsWeakHomotopyEquivalence (nerveMap (toWindow T)) := by
  refine IsWeakHomotopyEquivalence.of_homotopy _ (g := nerveMap (fromWindow T)) ?_ ?_
  · rw [← Functor.nerveMap_comp, ← TauCeti.nerveMap_id]
    exact (windowCounit T).nerveHomotopy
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

/-- **Nikolaus–Scholze, Corollary B.4**, siftedness of the opposite paracyclic nerve.
The diagonal of the simplex nerve and the product of two copies of the inclusion are
right anodyne. Cancelling the inclusion gives finality of the paracyclic diagonal. -/
instance : IsSifted (nerve ParacyclicCategoryᵒᵖ) := by
  let K := nerve SimplexCategoryᵒᵖ
  let L := nerve ParacyclicCategoryᵒᵖ
  let i : K ⟶ L := nerveMap fromSimplex.op
  have hi : rightAnodyneExtensions i := rightAnodyneExtensions_nerveMap_fromSimplex_op
  have : Quasicategory (K ⊗ K) := quasicategory_of_iso (nerve.prodIso _ _).symm
  have : Quasicategory (L ⊗ L) := quasicategory_of_iso (nerve.prodIso _ _).symm
  obtain ⟨x⟩ := IsSifted.nonempty (K := K)
  refine ⟨⟨i.app _ x⟩, (hi.isFinal_comp_iff _).1 ?_⟩
  have hd : rightAnodyneExtensions (lift (𝟙 K) (𝟙 K)) :=
    (isFinal_iff_rightAnodyneExtensions _).1 IsSifted.isFinal_diag
  have h : i ≫ lift (𝟙 L) (𝟙 L) = lift (𝟙 K) (𝟙 K) ≫ (i ⊗ₘ i) := by
    ext : 1 <;> simp
  rw [h, hd.isFinal_comp_iff, tensorHom_def]
  exact (rightAnodyneExtensions.comp_mem _ _ (hi.whiskerRight K) (hi.whiskerLeft L)).isFinal

/-- **Nikolaus–Scholze, Corollary B.4**, weak contractibility of the opposite paracyclic
nerve, by comparison with the simplex category whose opposite has an initial object. -/
instance : IsWeaklyContractible (nerve ParacyclicCategoryᵒᵖ) := by
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    rightAnodyneExtensions_nerveMap_fromSimplex_op).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (nerveMap fromSimplex.op)).1 SimplexCategory.isTerminalZero.op.isWeaklyContractible_nerve

/-- The paracyclic category has weakly contractible nerve. -/
instance : IsWeaklyContractible (nerve ParacyclicCategory) :=
  (isWeaklyContractible_op_iff _).1 (IsWeaklyContractible.of_iso (nerve.opIso _))

/-- Cofinality in the universe of a possibly large target quasicategory. -/
theorem isFinal_uliftFunctor_map_nerveMap_fromSimplex_op :
    IsFinal (SSet.uliftFunctor.{u}.map (nerveMap fromSimplex.op)) :=
  rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map.isFinal

variable {C : SSet.{u}} (X : SSet.uliftFunctor.obj (nerve CyclicCategoryᵒᵖ) ⟶ C)

/-- Restrict the paracyclic cocones on a cyclic diagram to its simplicial cocones. -/
noncomputable def restrictCocones :
    coslice (SSet.uliftFunctor.map (nerveMap toCyclic.op) ≫ X) ⟶
      coslice (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ X) :=
  coslice.map (SSet.uliftFunctor.map (nerveMap fromSimplex.op)) (𝟙 C) (by
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, ← Functor.nerveMap_comp]
    rfl)

variable [C.Quasicategory]

/-- The map restricting cocones is a trivial fibration. This controls all families of
extensions, including those already specified on a simplicial subset. -/
theorem rlp_restrictCocones :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictCocones X) := by
  exact coslice.rlp_map_of_rightAnodyneExtensions _
    rightAnodyneExtensions_nerveMap_fromSimplex_op.uliftFunctor_map

/-- Every simplicial cocone on the cyclic diagram extends coherently to a paracyclic
cocone. A single section works for all cocones, preserves their vertices and preserves
and detects the colimit property. -/
theorem exists_section_restrictCocones :
    ∃ s : coslice (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ X) ⟶
        coslice (SSet.uliftFunctor.map (nerveMap toCyclic.op) ≫ X),
      s ≫ restrictCocones X = 𝟙 _ ∧
      s ≫ coslice.π _ = coslice.π _ ∧
      ∀ c, coslice.IsColimit _ (s.app _ c) ↔ coslice.IsColimit _ c := by
  have := isSplitEpi_of_rlp_monomorphisms (rlp_restrictCocones X)
  let s := section_ (restrictCocones X)
  have hs : s ≫ restrictCocones X = 𝟙 _ := IsSplitEpi.id _
  refine ⟨s, hs, ?_, fun c ↦ ?_⟩
  · have h : restrictCocones X ≫ coslice.π _ = coslice.π _ := by
      rw [restrictCocones, coslice.map_π, Category.comp_id]
    rw [← h, ← Category.assoc, hs, Category.id_comp]
  · have h : (restrictCocones X).app _ (s.app _ c) = c :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs _) c
    have hc := isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_restrictCocones X) (s.app _ c)
    rw [h] at hc
    rw [coslice.isColimit_iff, coslice.isColimit_iff]
    exact hc.symm

end TauCeti.ParacyclicCategory
