/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
public import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible

import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Sifted quasicategories

A quasicategory `K` is *sifted* (`SSet.IsSifted`) when it is nonempty and its diagonal
`K ⟶ K ⊗ K` is final in the sense of `SSet.IsFinal`. Sifted quasicategories index the sifted
colimits of HTT §5.5.8; the basic example is the nerve of `SimplexCategoryᵒᵖ`, which indexes
geometric realizations of simplicial objects.

The definition is stated for quasicategories only. For a general simplicial set the condition is
not Lurie's notion (HTT Definition 5.5.8.1), which asks for a cofinal diagonal and is invariant
under categorical equivalence: the inner horn `Λ[2, 1]` is sifted in Lurie's sense, since its
inclusion into `Δ[2]` is a categorical equivalence and `Δ[2]` is sifted, but its diagonal is not
final in the sense of `SSet.IsFinal`, since the product has no edge from the vertex `(2, 0)` to a
vertex of the diagonal. Neither claim about `Λ[2, 1]` is proved here.

## The simplex category

The main result is HTT Lemma 5.5.8.4: the nerve of `SimplexCategoryᵒᵖ` is sifted
(`SSet.isSifted_nerve_simplexCategory_op`), also after lifting it to any universe
(`SSet.isSifted_uliftFunctor_nerve_simplexCategory_op`), which is the form needed to index
diagrams in a large quasicategory. Since the nerve of `D × D` is the product of two copies of
the nerve of `D`, the nerve of a nonempty category `D` is sifted exactly when the nerve of its
diagonal functor `D ⥤ D × D` is final (`SSet.isSifted_nerve_iff`). By the criterion
`CategoryTheory.Functor.isFinal_nerveMap_iff` for nerves, the nerve of the diagonal functor of
`SimplexCategoryᵒᵖ` is final
(`SSet.isFinal_nerveMap_diag_simplexCategory_op`) because, for all `m` and `n`, the category of
objects `⦋k⦌` with maps `⦋k⦌ ⟶ ⦋m⦌` and `⦋k⦌ ⟶ ⦋n⦌` has a weakly contractible nerve. Lurie
deduces this from the comparison of a simplicial set with the nerve of its category of simplices.
Here it follows from a zigzag of natural transformations instead: appending the last vertices
`m` and `n` to a simplex `⦋k⦌ ⟶ ⦋m⦌ × ⦋n⦌` gives a simplex `⦋k + 1⦌ ⟶ ⦋m⦌ × ⦋n⦌`, which
contains the original simplex as its first face and the vertex `(m, n)` as its last vertex.
These two inclusions are natural transformations joining the identity functor to a constant
functor (`CategoryTheory.Zigzag.isWeaklyContractible_nerve`).

The argument only uses an endofunctor `J` of the indexing category with natural transformations
from `J` to the identity, componentwise split epimorphisms, and from `J` to a constant functor
(`CategoryTheory.Functor.isSifted_nerve_of_natTrans`); for `SimplexCategoryᵒᵖ`, `J` is the join
with a final vertex `SimplexCategory.joinVertex`. A category with a terminal object is an instance
with `J` the identity functor (`CategoryTheory.Limits.IsTerminal.isSifted_nerve`).

## Checks

`Δ[0]` is sifted (`SSet.isSifted_stdSimplex_zero`), and a discrete simplicial set is sifted exactly
when it has exactly one vertex (`SSet.isSifted_const_iff`). In particular the empty simplicial set
and the simplicial set with two vertices and no nondegenerate edge are not sifted
(`SSet.not_isSifted_const_of_isEmpty`, `SSet.not_isSifted_const_of_nontrivial`): in the latter, no
edge leaves the vertex `(0, 1)` of the product for a vertex of the diagonal.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.5.8.1 and Lemma 5.5.8.4.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
  Simplicial CategoryTheory.Prod

namespace SSet

/-- A quasicategory `K` is *sifted* when it is nonempty and its diagonal `K ⟶ K ⊗ K` is final. -/
class IsSifted (K : SSet.{u}) [K.Quasicategory] : Prop where
  nonempty : K.Nonempty
  isFinal_diag : IsFinal (lift (𝟙 K) (𝟙 K))

/-- Unfolding `SSet.IsSifted`: `K` is sifted when it is nonempty with final diagonal. -/
lemma isSifted_iff (K : SSet.{u}) [K.Quasicategory] :
    IsSifted K ↔ K.Nonempty ∧ IsFinal (lift (𝟙 K) (𝟙 K)) :=
  ⟨fun h ↦ ⟨h.nonempty, h.isFinal_diag⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Being sifted is invariant under isomorphism of quasicategories. -/
lemma IsSifted.of_iso {K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory] (e : K ≅ L)
    [IsSifted K] : IsSifted L := by
  obtain ⟨x⟩ := IsSifted.nonempty (K := K)
  refine ⟨⟨e.hom.app _ x⟩, ?_⟩
  have h : lift (𝟙 L) (𝟙 L) = e.inv ≫ lift (𝟙 K) (𝟙 K) ≫ (e.hom ⊗ₘ e.hom) := by
    ext : 1 <;> simp
  rw [h, isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ e.inv),
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact IsSifted.isFinal_diag

/-- A quasicategory admitting a right anodyne map from a sifted quasicategory is sifted. -/
private theorem IsSifted.of_rightAnodyneExtensions {K L : SSet.{u}}
    [K.Quasicategory] [L.Quasicategory] [IsSifted K] {i : K ⟶ L}
    (hi : rightAnodyneExtensions i) : IsSifted L := by
  obtain ⟨x⟩ := IsSifted.nonempty (K := K)
  refine ⟨⟨i.app _ x⟩, (hi.isFinal_comp_iff _).1 ?_⟩
  have hd : rightAnodyneExtensions (lift (𝟙 K) (𝟙 K)) :=
    (isFinal_iff_rightAnodyneExtensions _).1 IsSifted.isFinal_diag
  have h : i ≫ lift (𝟙 L) (𝟙 L) = lift (𝟙 K) (𝟙 K) ≫ (i ⊗ₘ i) := by
    ext : 1 <;> simp
  rw [h, hd.isFinal_comp_iff, tensorHom_def]
  exact (rightAnodyneExtensions.comp_mem _ _ (hi.whiskerRight K) (hi.whiskerLeft L)).isFinal

/-- A quasicategory admitting a final map from a sifted quasicategory is sifted. -/
theorem IsSifted.of_isFinal {K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory]
    [IsSifted K] {i : K ⟶ L} (hi : IsFinal i) : IsSifted L := by
  obtain ⟨X, j, q, hj, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp i).mp hi
  have := (rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.mp hq).1
  have := quasicategory_of_innerFibration q
  have hs : IsSifted X := IsSifted.of_rightAnodyneExtensions hj
  obtain ⟨x⟩ := hs.nonempty
  refine ⟨⟨q.app _ x⟩, (isFinal_precomp_iff_of_rlp_monomorphisms hq).mp ?_⟩
  have h : q ≫ lift (𝟙 L) (𝟙 L) = lift (𝟙 X) (𝟙 X) ≫ (q ⊗ₘ q) := by
    ext : 1 <;> simp
  -- Each factor of the product is a base change of q, up to exchanging the coordinates.
  have hr (Y : SSet.{u}) : (monomorphisms SSet.{u}).rlp (q ▷ Y) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (TauCeti.isPullback_fst_whiskerRight q Y) hq
  have hl : (monomorphisms SSet.{u}).rlp (L ◁ q) := by
    rw [(Iso.eq_comp_inv (β_ L L)).mpr (BraidedCategory.braiding_naturality_right L q),
      cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp,
      cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact hr L
  rw [h, tensorHom_def, isFinal_postcomp_iff_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ (hr X) hl)]
  exact hs.isFinal_diag

/-- The diagonal of `Δ[0]` is an isomorphism, with inverse either projection. -/
instance isIso_lift_id_stdSimplex_zero : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])) :=
  ⟨fst _ _, by simp, by ext : 1 <;> exact stdSimplex.ext₀⟩

/-- `Δ[0]` is sifted. -/
instance isSifted_stdSimplex_zero : IsSifted (Δ[0] : SSet.{u}) := by
  refine ⟨⟨stdSimplex.obj₀Equiv.symm 0⟩, ?_⟩
  have h : lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) ≫ lift (𝟙 _) (𝟙 _) := by
    rw [stdSimplex.ext₀ (f := SSet.const _) (g := 𝟙 _), Category.id_comp]
  rw [h, isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact stdSimplex.isFinal_const_last 0

/-- A discrete simplicial set is sifted exactly when it has exactly one vertex. -/
theorem isSifted_const_iff (ι : Type u) :
    IsSifted ((Functor.const SimplexCategoryᵒᵖ).obj ι) ↔ Nonempty (Unique ι) := by
  refine ⟨fun h ↦ ?_, fun ⟨_⟩ ↦ ?_⟩
  · obtain ⟨i⟩ := h.nonempty
    refine ⟨⟨⟨i⟩, fun j ↦ ?_⟩⟩
    -- The vertex `(j, i)` of the product has an edge to a vertex `(k, k)` of the diagonal.
    obtain ⟨k, ⟨e⟩⟩ := h.isFinal_diag.exists_edge ((j, i) : ι × ι)
    -- The face maps of a product of discrete simplicial sets are identities, so the edge joins
    -- `(j, i)` to itself.
    have h' := e.src_eq.symm.trans e.tgt_eq
    exact (congrArg _root_.Prod.fst h').trans (congrArg _root_.Prod.snd h').symm
  · -- With a unique element, the discrete simplicial set is terminal, like `Δ[0]`.
    exact IsSifted.of_iso ((Functor.isTerminalConst SimplexCategoryᵒᵖ
      ((Types.isTerminalEquivUnique ι).symm ‹_›)).uniqueUpToIso stdSimplex.isTerminalObj₀).symm

/-- The empty simplicial set is not sifted. -/
lemma not_isSifted_const_of_isEmpty (ι : Type u) [IsEmpty ι] :
    ¬ IsSifted ((Functor.const SimplexCategoryᵒᵖ).obj ι) := by
  rw [isSifted_const_iff]
  exact fun ⟨h⟩ ↦ IsEmpty.false h.default

/-- A discrete simplicial set with two distinct vertices is not sifted. -/
lemma not_isSifted_const_of_nontrivial (ι : Type u) [Nontrivial ι] :
    ¬ IsSifted ((Functor.const SimplexCategoryᵒᵖ).obj ι) := by
  rw [isSifted_const_iff]
  exact fun ⟨h⟩ ↦ not_subsingleton ι inferInstance

/-- The nerve of a category `D` is sifted exactly when `D` is nonempty and the nerve of its
diagonal functor `D ⥤ D × D` is final. -/
theorem isSifted_nerve_iff (D : Type u) [Category.{u} D] :
    IsSifted (nerve D) ↔ Nonempty D ∧ IsFinal (nerveMap (Functor.diag D)) := by
  rw [isSifted_iff, ← nerve.nerveMap_diag_comp_prodIso_hom,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact and_congr_left' nerveEquiv.nonempty_congr

end SSet

namespace CategoryTheory.Functor

/-- The nerve of `D` is sifted when `D` has an endofunctor `J` with natural transformations to the
identity functor, componentwise split epimorphisms, and to a constant functor. -/
theorem isSifted_nerve_of_natTrans {D : Type u} [Category.{u} D] (J : D ⥤ D) (ι : J ⟶ 𝟭 D)
    [∀ Y, IsSplitEpi (ι.app Y)] {d : D} (τ : J ⟶ (Functor.const D).obj d) :
    SSet.IsSifted (nerve D) :=
  (SSet.isSifted_nerve_iff D).2 ⟨⟨d⟩, J.isFinal_nerveMap_diag_of_natTrans ι τ⟩

end CategoryTheory.Functor

namespace CategoryTheory.Limits.IsTerminal

/-- The nerve of a category with a terminal object is sifted: the arrows to the terminal object
form a natural transformation from the identity functor to a constant functor. -/
theorem isSifted_nerve {D : Type u} [Category.{u} D] {t : D} (ht : IsTerminal t) :
    SSet.IsSifted (nerve D) :=
  (𝟭 D).isSifted_nerve_of_natTrans (𝟙 _) ((Functor.isTerminalConst D ht).from (𝟭 D))

end CategoryTheory.Limits.IsTerminal

namespace SSet

open SimplexCategory

/-- **HTT Lemma 5.5.8.4**, in the form of a final diagonal: the nerve of the diagonal functor of
`SimplexCategoryᵒᵖ` is final. -/
theorem isFinal_nerveMap_diag_simplexCategory_op :
    IsFinal (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) := by
  -- The components are the opposites of the split monomorphisms `joinVertexInl`.
  have (Y : SimplexCategoryᵒᵖ) : IsSplitEpi ((NatTrans.op joinVertexInlNatTrans).app Y) := by
    rw [NatTrans.op_app, joinVertexInlNatTrans_app]
    exact inferInstanceAs (IsSplitEpi (joinVertexInl Y.unop).op)
  exact Functor.isFinal_nerveMap_diag_of_natTrans _ (NatTrans.op joinVertexInlNatTrans)
    (d := op ⦋0⦌) (NatTrans.op joinVertexInrNatTrans)

/-- **HTT Lemma 5.5.8.4**: the nerve of `SimplexCategoryᵒᵖ` is sifted. -/
instance isSifted_nerve_simplexCategory_op : IsSifted (nerve SimplexCategoryᵒᵖ) :=
  (isSifted_nerve_iff _).2 ⟨⟨op ⦋0⦌⟩, isFinal_nerveMap_diag_simplexCategory_op⟩

/-- **HTT Lemma 5.5.8.4**, in any universe: the nerve of `SimplexCategoryᵒᵖ`, lifted to the
universe `u`, is sifted. -/
instance isSifted_uliftFunctor_nerve_simplexCategory_op :
    IsSifted (uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ)) := by
  let e := AsSmall.equiv.{0, 0, u} (C := SimplexCategoryᵒᵖ)
  let ι := Functor.whiskerLeft e.inverse
    (Functor.whiskerRight (NatTrans.op joinVertexInlNatTrans) e.functor) ≫ e.counitIso.hom
  have (Y : AsSmall.{u} SimplexCategoryᵒᵖ) : IsSplitEpi (ι.app Y) := by
    -- The component of the opposite transformation is the opposite of `joinVertexInl`.
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.op_app,
      joinVertexInlNatTrans_app]
    exact inferInstanceAs (IsSplitEpi (e.functor.map (joinVertexInl _).op ≫ _))
  have : IsSifted (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) :=
    Functor.isSifted_nerve_of_natTrans (e.inverse ⋙ joinVertex.op ⋙ e.functor) ι
      (d := e.functor.obj (op ⦋0⦌))
      (Functor.whiskerLeft e.inverse
        (Functor.whiskerRight (NatTrans.op joinVertexInrNatTrans) e.functor))
  exact IsSifted.of_iso (nerve.asSmallIso.{u} SimplexCategoryᵒᵖ)

end SSet
