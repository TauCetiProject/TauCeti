/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.CategoryTheory.EqToHom

/-!
# The fpqc stack of vector bundles of fixed rank

A module over a scheme is a vector bundle of rank `n` if it is finite locally free and its rank is
`n` at every point (`AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank`). This property is
stable under pullback and can be checked on an fpqc cover, so the vector bundles of rank `n`, with
all their morphisms, form a full substack
`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor n` of the fpqc stack of quasi-coherent
modules. Its core is the stack of vector bundles of rank `n` and
their isomorphisms. Classically this is the classifying stack of `GL_n`; the comparison with
`GL_n`-torsors is not formalised here.

The fibre over a scheme `X` is the category `FiniteLocallyFreeSheaf.FixedRank X n`
(`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctorEquiv`), and the pullback functors are
those of `FiniteLocallyFreeSheaf.FixedRank`
(`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctorEquivPullbackIso`). In rank one this is
the stack of invertible modules
(`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor_one`).

The construction follows that of the stack of invertible modules in
`TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic` and
`TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc`, by Axel Delaval, Jie Xu and
Shitan Xu.

## References

* [Stacks Project, Lemma 05B2](https://stacks.math.columbia.edu/tag/05B2), descent of finite locally
  free modules.
-/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace Descent

variable (n : ℕ)

/-- Being a vector bundle of rank `n`, as a pullback-stable property of quasi-coherent modules. -/
def isVectorBundle : qcohPseudofunctor.{u}.ObjectProperty where
  prop T :=
    (Scheme.Modules.isVectorBundleOfRank T.as.unop n).inverseImage (isQuasicoherent.prop T).ι

@[simp]
lemma isVectorBundle_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : qcohPseudofunctor.obj T) :
    (isVectorBundle n).prop T M ↔ Scheme.Modules.isVectorBundleOfRank T.as.unop n M.obj :=
  Iff.rfl

instance : (isVectorBundle.{u} n).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := Scheme.Modules.isVectorBundleOfRank T.as.unop n) (isQuasicoherent.prop T).ι

instance : (isVectorBundle.{u} n).IsClosedUnderMapObj where
  map_obj {_ _} M hM f :=
    (isVectorBundle_prop_iff n _ _).2 <|
      (congrArg (Scheme.Modules.isVectorBundleOfRank _ n)
        (qcohPseudofunctor_map_toFunctor_obj_obj f M)).mpr
          (Scheme.Modules.isVectorBundleOfRank_pullback f.as.unop
            ((isVectorBundle_prop_iff n _ _).1 hM))

/-- The pseudofunctor of vector bundles of rank `n`, with all their morphisms. -/
@[expose]
noncomputable def vectorBundlePseudofunctor : SchPseudofunctor.{u} :=
  (isVectorBundle n).fullsubcategory

/-! The maps and comparisons of a full sub-pseudofunctor are by definition those of the ambient
pseudofunctor on underlying objects, so the following lemmas are those of `qcohPseudofunctor`. -/

/-- The underlying module of a pulled back vector bundle is the pullback of the underlying
module. -/
@[simp]
lemma vectorBundlePseudofunctor_map_toFunctor_obj_obj_obj {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (M : (vectorBundlePseudofunctor n).obj T) :
    (((vectorBundlePseudofunctor n).map f).toFunctor.obj M).obj.obj =
      (Scheme.Modules.pullback f.as.unop).obj M.obj.obj :=
  qcohPseudofunctor_map_toFunctor_obj_obj f M.obj

/-- The underlying morphism of a pulled back morphism of vector bundles is the pullback of the
underlying morphism. -/
@[simp]
lemma vectorBundlePseudofunctor_map_toFunctor_map_hom_hom {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') {M N : (vectorBundlePseudofunctor n).obj T} (φ : M ⟶ N) :
    (((vectorBundlePseudofunctor n).map f).toFunctor.map φ).hom.hom =
      (Scheme.Modules.pullback f.as.unop).map φ.hom.hom :=
  qcohPseudofunctor_map_toFunctor_map_hom f φ.hom

/-- The unit comparisons of vector bundles of rank `n` are those of pullback of modules. -/
@[simp]
lemma vectorBundlePseudofunctor_mapId_hom_toNatTrans_app_hom_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : (vectorBundlePseudofunctor n).obj T) :
    (((vectorBundlePseudofunctor n).mapId T).hom.toNatTrans.app M).hom.hom =
      (Scheme.Modules.pullbackId T.as.unop).hom.app M.obj.obj :=
  qcohPseudofunctor_mapId_hom_toNatTrans_app_hom T M.obj

/-- The inverse unit comparisons of vector bundles of rank `n` are those of pullback of
modules. -/
@[simp]
lemma vectorBundlePseudofunctor_mapId_inv_toNatTrans_app_hom_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : (vectorBundlePseudofunctor n).obj T) :
    (((vectorBundlePseudofunctor n).mapId T).inv.toNatTrans.app M).hom.hom =
      (Scheme.Modules.pullbackId T.as.unop).inv.app M.obj.obj :=
  qcohPseudofunctor_mapId_inv_toNatTrans_app_hom T M.obj

/-- The composition comparisons of vector bundles of rank `n` are those of pullback of modules. -/
@[simp]
lemma vectorBundlePseudofunctor_mapComp_hom_toNatTrans_app_hom_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : (vectorBundlePseudofunctor n).obj T) :
    (((vectorBundlePseudofunctor n).mapComp f g).hom.toNatTrans.app M).hom.hom =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app M.obj.obj :=
  qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom f g M.obj

/-- The inverse composition comparisons of vector bundles of rank `n` are those of pullback of
modules. -/
@[simp]
lemma vectorBundlePseudofunctor_mapComp_inv_toNatTrans_app_hom_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : (vectorBundlePseudofunctor n).obj T) :
    (((vectorBundlePseudofunctor n).mapComp f g).inv.toNatTrans.app M).hom.hom =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).hom.app M.obj.obj :=
  qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom f g M.obj

/-- Being a vector bundle of rank `n` is fpqc local: a quasi-coherent module is a vector bundle of
rank `n` if its pullback along every arrow of an fpqc covering sieve is one. -/
instance isLocal_isVectorBundle : (isVectorBundle.{u} n).IsLocal Scheme.fpqcTopology where
  prop_of_covering {X M R} hR h := by
    have : M.obj.IsQuasicoherent := M.property
    choose h₁ h₂ using fun (Y : Scheme.{u}) (f : Y ⟶ X) (hf : R f) ↦
      Scheme.Modules.isVectorBundleOfRank_iff.1 ((isVectorBundle_prop_iff n _ _).1 (h f hf))
    have hfin := Scheme.Modules.isFiniteLocallyFree_of_mem_fpqcTopology M.obj hR h₁
    refine (isVectorBundle_prop_iff n _ _).2 <| Scheme.Modules.isVectorBundleOfRank_iff.2 ⟨hfin,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).2 <|
        (FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology
          (fun g : R.arrows.category ↦ g.obj.hom) (by rwa [Sieve.ofArrows_category])
          ⟨M.obj, hfin⟩ n).2 fun g y ↦ ?_⟩
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
      ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply g.obj.hom ⟨M.obj, hfin⟩
        (h₁ _ _ g.property) y]
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).1 (h₂ _ _ g.property) y

/-- **Vector bundles of rank `n` form an fpqc stack.** -/
instance vectorBundlePseudofunctor_isStack_fpqcTopology :
    (vectorBundlePseudofunctor.{u} n).IsStack Scheme.fpqcTopology := by
  rw [vectorBundlePseudofunctor]
  infer_instance

/-- Vector bundles of rank `n` form an fppf stack. -/
instance vectorBundlePseudofunctor_isStack_fppfTopology :
    (vectorBundlePseudofunctor.{u} n).IsStack Scheme.fppfTopology :=
  .of_le Scheme.fppfTopology_le_fpqcTopology

/-- Being a vector bundle of rank one is being invertible. -/
@[simp]
lemma isVectorBundle_one : isVectorBundle.{u} 1 = isInvertible :=
  congrArg Pseudofunctor.ObjectProperty.mk (funext fun T ↦ congrArg
    (ObjectProperty.inverseImage · (isQuasicoherent.prop T).ι)
      Scheme.Modules.isVectorBundleOfRank_one)

/-- The pseudofunctor of vector bundles of rank one is the pseudofunctor of invertible modules. -/
@[simp]
lemma vectorBundlePseudofunctor_one :
    vectorBundlePseudofunctor.{u} 1 = invertiblePseudofunctor := by
  simp only [vectorBundlePseudofunctor, invertiblePseudofunctor, isVectorBundle_one]

/-- The fibre over `X` of the pseudofunctor of vector bundles of rank `n` is the category of finite
locally free sheaves of rank `n` on `X`. The equivalence is the identity on underlying modules. -/
noncomputable def vectorBundlePseudofunctorEquiv (X : Scheme.{u}) :
    (vectorBundlePseudofunctor n).obj (.mk (op X)) ≌ FiniteLocallyFreeSheaf.FixedRank X n where
  functor :=
    { obj M :=
        have h := Scheme.Modules.isVectorBundleOfRank_iff.1
          ((isVectorBundle_prop_iff n _ _).1 M.property)
        ⟨⟨M.obj.obj, h.1⟩, h.2⟩
      map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom.hom) }
  inverse :=
    { obj E := ⟨(FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj,
        (isVectorBundle_prop_iff n _ _).2 E.isVectorBundleOfRank_obj_obj⟩
      map φ := ObjectProperty.homMk ((FiniteLocallyFreeSheaf.toQuasicoherent X).map φ.hom) }
  -- Both composites only repackage the proofs of the properties, so they are the identity by
  -- definition.
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-! In the proofs below, the endpoints of some `eqToHom` agree by definition but not syntactically,
so `simp` does not remove it. It is removed by `eq_conj_eqToHom` or `eqToHom_self_comp`, whose
statements then match up to these definitional equalities. -/

/-- The fibre equivalence does not change the underlying module. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_functor_obj_obj_obj (X : Scheme.{u})
    (M : (vectorBundlePseudofunctor n).obj (.mk (op X))) :
    ((vectorBundlePseudofunctorEquiv n X).functor.obj M).obj.obj = M.obj.obj :=
  (rfl)

/-- The fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_functor_map_hom_hom (X : Scheme.{u})
    {M N : (vectorBundlePseudofunctor n).obj (.mk (op X))} (φ : M ⟶ N) :
    ((vectorBundlePseudofunctorEquiv n X).functor.map φ).hom.hom =
      eqToHom (vectorBundlePseudofunctorEquiv_functor_obj_obj_obj n X M) ≫ φ.hom.hom ≫
        eqToHom (vectorBundlePseudofunctorEquiv_functor_obj_obj_obj n X N).symm :=
  eq_conj_eqToHom φ.hom.hom

/-- The inverse fibre equivalence does not change the underlying module. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_inverse_obj_obj_obj (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X n) :
    ((vectorBundlePseudofunctorEquiv n X).inverse.obj E).obj.obj = E.obj.obj :=
  (rfl)

/-- The inverse fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma vectorBundlePseudofunctorEquiv_inverse_map_hom_hom (X : Scheme.{u})
    {E E' : FiniteLocallyFreeSheaf.FixedRank X n} (φ : E ⟶ E') :
    ((vectorBundlePseudofunctorEquiv n X).inverse.map φ).hom.hom =
      eqToHom (vectorBundlePseudofunctorEquiv_inverse_obj_obj_obj n X E) ≫ φ.hom.hom ≫
        eqToHom (vectorBundlePseudofunctorEquiv_inverse_obj_obj_obj n X E').symm :=
  eq_conj_eqToHom φ.hom.hom

/-- The fibre equivalences take pullback in the pseudofunctor to pullback of finite locally free
sheaves of rank `n`, on objects. -/
lemma vectorBundlePseudofunctorEquiv_pullback_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquiv n X).functor.obj
        (((vectorBundlePseudofunctor n).map f.op.toLoc).toFunctor.obj M) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
        ((vectorBundlePseudofunctorEquiv n Y).functor.obj M) := by
  refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ?_)
  rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
    vectorBundlePseudofunctorEquiv_functor_obj_obj_obj,
    vectorBundlePseudofunctorEquiv_functor_obj_obj_obj,
    vectorBundlePseudofunctor_map_toFunctor_obj_obj_obj, Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]

/-- Under the fibre equivalences, the pullback functors of the pseudofunctor of vector bundles of
rank `n` are the pullback functors of finite locally free sheaves of rank `n`. -/
noncomputable def vectorBundlePseudofunctorEquivPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((vectorBundlePseudofunctor n).map f.op.toLoc).toFunctor ⋙
        (vectorBundlePseudofunctorEquiv n X).functor ≅
      (vectorBundlePseudofunctorEquiv n Y).functor ⋙
        FiniteLocallyFreeSheaf.FixedRank.pullback f :=
  NatIso.ofComponents
    (fun M ↦ eqToIso (vectorBundlePseudofunctorEquiv_pullback_obj n f M))
    (fun φ ↦ by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      simp only [Functor.comp_map, vectorBundlePseudofunctorEquiv_functor_map_hom_hom,
        ObjectProperty.FullSubcategory.comp_hom, eqToIso.hom, ObjectProperty.eqToHom_hom,
        FiniteLocallyFreeSheaf.FixedRank.pullback_map_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      exact (eqToHom_self_comp _ ((Scheme.Modules.pullback f).map φ.hom.hom ≫ eqToHom _)).symm)

/-- The comparison of pullback functors is an equality of underlying modules. -/
@[simp]
lemma vectorBundlePseudofunctorEquivPullbackIso_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquivPullbackIso n f).hom.app M =
      eqToHom (vectorBundlePseudofunctorEquiv_pullback_obj n f M) :=
  (rfl)

/-- The inverse comparison of pullback functors is an equality of underlying modules. -/
@[simp]
lemma vectorBundlePseudofunctorEquivPullbackIso_inv_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquivPullbackIso n f).inv.app M =
      eqToHom (vectorBundlePseudofunctorEquiv_pullback_obj n f M).symm :=
  (rfl)

/-- The fibre comparison identifies the unit of the pseudofunctor with the unit of pullback of
finite locally free sheaves of rank `n`. -/
theorem vectorBundlePseudofunctorEquivPullbackIso_id (X : Scheme.{u})
    (M : (vectorBundlePseudofunctor n).obj (.mk (op X))) :
    (vectorBundlePseudofunctorEquiv n X).functor.map
        (((vectorBundlePseudofunctor n).mapId (.mk (op X))).hom.toNatTrans.app M) =
      (vectorBundlePseudofunctorEquivPullbackIso n (𝟙 X)).hom.app M ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackId X n).hom.app
          ((vectorBundlePseudofunctorEquiv n X).functor.obj M) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  simp only [vectorBundlePseudofunctorEquiv_functor_map_hom_hom,
    vectorBundlePseudofunctor_mapId_hom_toNatTrans_app_hom_hom,
    ObjectProperty.FullSubcategory.comp_hom, vectorBundlePseudofunctorEquivPullbackIso_hom_app,
    ObjectProperty.eqToHom_hom, FiniteLocallyFreeSheaf.FixedRank.pullbackId_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, eqToHom_trans_assoc]
  exact (eqToHom_self_comp _ ((Scheme.Modules.pullbackId X).hom.app M.obj.obj)).symm

/-- The fibre comparison identifies the composition comparison of the pseudofunctor with that of
pullback of finite locally free sheaves of rank `n`. -/
theorem vectorBundlePseudofunctorEquivPullbackIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : (vectorBundlePseudofunctor n).obj (.mk (op Z))) :
    (vectorBundlePseudofunctorEquiv n X).functor.map
        (((vectorBundlePseudofunctor n).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M) ≫
      (vectorBundlePseudofunctorEquivPullbackIso n f).hom.app
        (((vectorBundlePseudofunctor n).map g.op.toLoc).toFunctor.obj M) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).map
        ((vectorBundlePseudofunctorEquivPullbackIso n g).hom.app M) =
    (vectorBundlePseudofunctorEquivPullbackIso n (f ≫ g)).hom.app M ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).inv.app
        ((vectorBundlePseudofunctorEquiv n Z).functor.obj M) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  simp only [vectorBundlePseudofunctorEquiv_functor_map_hom_hom,
    vectorBundlePseudofunctor_mapComp_hom_toNatTrans_app_hom_hom,
    ObjectProperty.FullSubcategory.comp_hom, vectorBundlePseudofunctorEquivPullbackIso_hom_app,
    ObjectProperty.eqToHom_hom, eqToHom_map, eqToHom_trans,
    FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, Category.assoc, eqToHom_trans_assoc]
  exact (eqToHom_self_comp _
    ((Scheme.Modules.pullbackComp f g).inv.app M.obj.obj ≫ eqToHom _)).symm

end Descent

end TauCeti.AlgebraicGeometry
