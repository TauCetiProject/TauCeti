/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible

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
diagrams in a large quasicategory. By the criterion `CategoryTheory.Functor.isFinal_nerveMap_iff`
for nerves, the nerve of the diagonal functor of `SimplexCategoryᵒᵖ` is final
(`SSet.isFinal_nerveMap_diag_simplexCategory_op`) because, for all `m` and `n`, the category of
objects `⦋k⦌` with maps `⦋k⦌ ⟶ ⦋m⦌` and `⦋k⦌ ⟶ ⦋n⦌` has a weakly contractible nerve. Lurie
deduces this from the comparison of a simplicial set with the nerve of its category of simplices.
Here it follows from a zigzag of natural transformations instead: appending the last vertices
`m` and `n` to a simplex `⦋k⦌ ⟶ ⦋m⦌ × ⦋n⦌` gives a simplex `⦋k + 1⦌ ⟶ ⦋m⦌ × ⦋n⦌`, which
contains the original simplex as its first face and the vertex `(m, n)` as its last vertex.
These two inclusions are natural transformations joining the identity functor to a constant
functor (`TauCeti.CategoryTheory.isWeaklyContractible_nerve_of_zigzag`).

The argument only uses an endofunctor `J` of the indexing category with natural transformations
from `J` to the identity, componentwise split epimorphisms, and from `J` to a constant functor
(`TauCeti.CategoryTheory.isSifted_nerve_of_natTrans`); for `SimplexCategoryᵒᵖ`, `J` is the join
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
  · let f : (Functor.const SimplexCategoryᵒᵖ).obj ι ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    -- The simplices of `Δ[0]` are the maps to `⦋0⦌`, so there is exactly one in each dimension.
    have h₀ {n : ℕ} (s t : (Δ[0] : SSet.{u}) _⦋n⦌) : s = t :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have : IsIso f := isIso_of_bijective_app_zero f (fun _ ↦ Function.surjective_id)
      (fun _ _ ↦ ⟨stdSimplex.obj₀Equiv.symm 0, h₀ _ _⟩)
      ⟨fun _ _ _ ↦ Subsingleton.elim (α := ι) _ _, fun _ ↦ ⟨(default : ι), h₀ _ _⟩⟩
    exact IsSifted.of_iso (asIso f).symm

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

end SSet

namespace TauCeti.CategoryTheory

open SSet

section

variable {D : Type u} [Category.{v} D] (J : D ⥤ D) (ι : J ⟶ 𝟭 D) {d : D}
  (τ : J ⟶ (Functor.const D).obj d) (x : D × D) [IsSplitEpi (ι.app x.1)] [IsSplitEpi (ι.app x.2)]

/-- The endofunctor of `StructuredArrow x (Functor.diag D)` applying `J` to an object `Y` with
maps `x.1 ⟶ Y` and `x.2 ⟶ Y`, precomposed with the sections of `ι` at `x.1` and `x.2`. -/
private noncomputable def coneFunctor :
    StructuredArrow x (Functor.diag D) ⥤ StructuredArrow x (Functor.diag D) where
  obj A := StructuredArrow.mk (Y := J.obj A.right)
    ((section_ (ι.app x.1) ≫ J.map A.hom.1) ×ₘ (section_ (ι.app x.2) ≫ J.map A.hom.2))
  map φ := StructuredArrow.homMk (J.map φ.right) (by
    have h₁ := congrArg _root_.Prod.fst (StructuredArrow.w φ)
    have h₂ := congrArg _root_.Prod.snd (StructuredArrow.w φ)
    dsimp at h₁ h₂ ⊢
    ext <;> simp only [Category.assoc, ← J.map_comp, h₁, h₂])
  map_id A := by ext; exact J.map_id _
  map_comp φ ψ := by ext; exact J.map_comp _ _

/-- The object `d` of `StructuredArrow x (Functor.diag D)`, with the maps given by `τ`. -/
private noncomputable def coneObj : StructuredArrow x (Functor.diag D) :=
  StructuredArrow.mk (Y := d)
    ((section_ (ι.app x.1) ≫ τ.app x.1) ×ₘ (section_ (ι.app x.2) ≫ τ.app x.2))

/-- `ι` gives a natural transformation from `coneFunctor` to the identity functor. -/
private noncomputable def coneFunctorToId : coneFunctor J ι x ⟶ 𝟭 _ where
  app A := StructuredArrow.homMk (ι.app A.right) (by
    have h₁ := ι.naturality A.hom.1
    have h₂ := ι.naturality A.hom.2
    dsimp at h₁ h₂ ⊢
    ext <;> simp [coneFunctor, h₁, h₂])
  naturality _ _ φ := by ext; exact ι.naturality φ.right

/-- `τ` gives a natural transformation from `coneFunctor` to the constant functor at `coneObj`. -/
private noncomputable def coneFunctorToConst :
    coneFunctor J ι x ⟶ (Functor.const _).obj (coneObj J ι τ x) where
  app A := StructuredArrow.homMk (τ.app A.right) (by
    have h₁ := τ.naturality A.hom.1
    have h₂ := τ.naturality A.hom.2
    dsimp at h₁ h₂ ⊢
    ext <;> simp [coneFunctor, coneObj, h₁, h₂])
  naturality _ _ φ := by ext; exact τ.naturality φ.right

include ι τ in
/-- Let `J` be an endofunctor of `D` with natural transformations `ι : J ⟶ 𝟭 D` and `τ` from `J`
to the constant functor at `d`. If the components of `ι` at the two components of `x : D × D` are
split epimorphisms, then the category of objects `Y` with maps `x.1 ⟶ Y` and `x.2 ⟶ Y` has a
weakly contractible nerve: `ι` and `τ` join its identity functor to a constant functor. -/
theorem isWeaklyContractible_nerve_structuredArrow_diag :
    IsWeaklyContractible (nerve (StructuredArrow x (Functor.diag D))) :=
  isWeaklyContractible_nerve_of_zigzag (c := coneObj J ι τ x)
    ((Zigzag.of_inv (coneFunctorToId J ι x)).trans (Zigzag.of_hom (coneFunctorToConst J ι τ x)))

end

variable {D : Type u} [Category.{u} D]

/-- The nerve of the diagonal functor of `D` is final when `D` has an endofunctor `J` with natural
transformations to the identity functor, componentwise split epimorphisms, and to a constant
functor. -/
theorem isFinal_nerveMap_diag_of_natTrans (J : D ⥤ D) (ι : J ⟶ 𝟭 D) [∀ Y, IsSplitEpi (ι.app Y)]
    {d : D} (τ : J ⟶ (Functor.const D).obj d) : SSet.IsFinal (nerveMap (Functor.diag D)) :=
  (Functor.isFinal_nerveMap_iff _).2 fun x ↦ isWeaklyContractible_nerve_structuredArrow_diag J ι τ x

/-- The nerve of `D` is sifted when `D` has an endofunctor `J` with natural transformations to the
identity functor, componentwise split epimorphisms, and to a constant functor. -/
theorem isSifted_nerve_of_natTrans (J : D ⥤ D) (ι : J ⟶ 𝟭 D) [∀ Y, IsSplitEpi (ι.app Y)]
    {d : D} (τ : J ⟶ (Functor.const D).obj d) : SSet.IsSifted (nerve D) := by
  refine ⟨⟨nerveEquiv.symm d⟩, ?_⟩
  rw [← nerve.nerveMap_diag_comp_prodComparison,
    SSet.isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact isFinal_nerveMap_diag_of_natTrans J ι τ

end TauCeti.CategoryTheory

namespace CategoryTheory.Limits.IsTerminal

open TauCeti.CategoryTheory

/-- The nerve of a category with a terminal object is sifted: the arrows to the terminal object
form a natural transformation from the identity functor to a constant functor. -/
theorem isSifted_nerve {D : Type u} [Category.{u} D] {t : D} (ht : IsTerminal t) :
    SSet.IsSifted (nerve D) :=
  isSifted_nerve_of_natTrans (𝟭 D) (𝟙 _) (d := t)
    { app := ht.from, naturality _ _ _ := ht.hom_ext _ _ }

end CategoryTheory.Limits.IsTerminal

namespace SSet

open SimplexCategory TauCeti.CategoryTheory

/-- The inclusions `m ⟶ m ⋆ ⦋0⦌`, as a natural transformation of endofunctors of
`SimplexCategoryᵒᵖ` from the join with a final vertex to the identity functor. -/
private def joinVertexInlOp : joinVertex.op ⟶ 𝟭 SimplexCategoryᵒᵖ where
  app Y := (joinVertexInl Y.unop).op
  naturality _ _ f := Quiver.Hom.unop_inj (joinVertexInl_comp_joinVertex_map f.unop)

/-- The final vertices `⦋0⦌ ⟶ m ⋆ ⦋0⦌`, as a natural transformation of endofunctors of
`SimplexCategoryᵒᵖ` from the join with a final vertex to the constant functor at `⦋0⦌`. -/
private def joinVertexInrOp : joinVertex.op ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (op ⦋0⦌) where
  app Y := (joinVertexInr Y.unop).op
  naturality _ _ f := Quiver.Hom.unop_inj (by simp)

/-- The inclusion `m ⟶ m ⋆ ⦋0⦌` is split by the codegeneracy collapsing the final vertex. -/
private instance (Y : SimplexCategoryᵒᵖ) : IsSplitEpi (joinVertexInlOp.app Y) :=
  ⟨⟨{ section_ := (σ (Fin.last Y.unop.len)).op
      id := Quiver.Hom.unop_inj <| by
        dsimp [joinVertexInlOp]
        -- `Y.unop` is `⦋Y.unop.len⦌` by definition, the form in which the inclusion is `δ`.
        rw [show joinVertexInl Y.unop = δ (Fin.last (Y.unop.len + 1)) from
          joinVertexInl_mk Y.unop.len]
        exact δ_comp_σ_succ' (Fin.succ_last _).symm }⟩⟩

/-- **HTT Lemma 5.5.8.4**, in the form of a final diagonal: the nerve of the diagonal functor of
`SimplexCategoryᵒᵖ` is final. -/
theorem isFinal_nerveMap_diag_simplexCategory_op :
    IsFinal (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) :=
  isFinal_nerveMap_diag_of_natTrans _ joinVertexInlOp joinVertexInrOp

/-- **HTT Lemma 5.5.8.4**: the nerve of `SimplexCategoryᵒᵖ` is sifted. -/
instance isSifted_nerve_simplexCategory_op : IsSifted (nerve SimplexCategoryᵒᵖ) :=
  isSifted_nerve_of_natTrans _ joinVertexInlOp joinVertexInrOp

/-- **HTT Lemma 5.5.8.4**, in any universe: the nerve of `SimplexCategoryᵒᵖ`, lifted to the
universe `u`, is sifted. -/
instance isSifted_uliftFunctor_nerve_simplexCategory_op :
    IsSifted (uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ)) := by
  let e := AsSmall.equiv.{0, 0, u} (C := SimplexCategoryᵒᵖ)
  let ι := Functor.whiskerLeft e.inverse (Functor.whiskerRight joinVertexInlOp e.functor) ≫
    e.counitIso.hom
  have (Y : AsSmall.{u} SimplexCategoryᵒᵖ) : IsSplitEpi (ι.app Y) := by
    dsimp only [ι, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  have : IsSifted (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) :=
    isSifted_nerve_of_natTrans (e.inverse ⋙ joinVertex.op ⋙ e.functor) ι
      (d := e.functor.obj (op ⦋0⦌))
      (Functor.whiskerLeft e.inverse (Functor.whiskerRight joinVertexInrOp e.functor))
  exact IsSifted.of_iso (nerve.asSmallIso.{u} SimplexCategoryᵒᵖ)

end SSet
