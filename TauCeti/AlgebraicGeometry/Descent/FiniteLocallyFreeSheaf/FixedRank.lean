/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# The fpqc stack of vector bundles of fixed rank

A module over a scheme is a vector bundle of rank `n` if it is finite locally free and its rank is
`n` at every point. This property is stable under pullback and can be checked on an fpqc cover, so
the vector bundles of rank `n`, with all their morphisms, form a full substack
`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor n` of the fpqc stack of quasi-coherent
modules. Its core is the stack of vector bundles of rank `n` and their isomorphisms, which is the
classifying stack of `GL_n`.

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

section Module

/-- A module over a scheme is a vector bundle of rank `n` if it is finite locally free and its rank
is `n` at every point. -/
@[expose]
def isVectorBundleOfRank (X : Scheme.{u}) (n : ℕ) : ObjectProperty X.Modules :=
  fun M ↦ ∃ h : Scheme.Modules.isFiniteLocallyFree X M,
    FiniteLocallyFreeSheaf.isConstantRank X n ⟨M, h⟩

variable {X Y : Scheme.{u}} {n : ℕ}

instance (X : Scheme.{u}) (n : ℕ) : (isVectorBundleOfRank X n).IsClosedUnderIsomorphisms where
  of_iso {M M'} e := fun ⟨h, hn⟩ ↦
    have h' := (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso e h
    ⟨h', (FiniteLocallyFreeSheaf.isConstantRank X n).prop_of_iso
      (ObjectProperty.isoMk _ e : (⟨M, h⟩ : FiniteLocallyFreeSheaf X) ≅ ⟨M', h'⟩) hn⟩

/-- The pullback of a vector bundle of rank `n` is a vector bundle of rank `n`. -/
lemma isVectorBundleOfRank_pullback (f : X ⟶ Y) {M : Y.Modules}
    (hM : isVectorBundleOfRank Y n M) :
    isVectorBundleOfRank X n ((Scheme.Modules.pullback f).obj M) :=
  let E := FiniteLocallyFreeSheaf.pullbackFixedRank f ⟨M, hM.1⟩ fun x ↦
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).1 hM.2 (f x)
  ⟨E.obj.property, E.property⟩

/-- The vector bundles of rank one are the invertible modules. -/
@[simp]
lemma isVectorBundleOfRank_one : isVectorBundleOfRank X 1 = SheafOfModules.isInvertible X := by
  ext M
  refine ⟨fun ⟨h, hM⟩ ↦ (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨M, h⟩).2
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ 1).1 hM), fun h ↦ ?_⟩
  have h' : Scheme.Modules.isFiniteLocallyFree X M :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj ⟨M, h⟩).property
  exact ⟨h', (FiniteLocallyFreeSheaf.isConstantRank_iff _ 1).2
    ((FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨M, h'⟩).1 h)⟩

end Module

namespace Descent

variable (n : ℕ)

/-- Being a vector bundle of rank `n`, as a pullback-stable property of quasi-coherent modules. -/
@[expose]
def isVectorBundle : qcohPseudofunctor.{u}.ObjectProperty where
  prop T := (isVectorBundleOfRank T.as.unop n).inverseImage (isQuasicoherent.prop T).ι

@[simp]
lemma isVectorBundle_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : qcohPseudofunctor.obj T) :
    (isVectorBundle n).prop T M ↔ isVectorBundleOfRank T.as.unop n M.obj :=
  Iff.rfl

instance : (isVectorBundle.{u} n).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := isVectorBundleOfRank T.as.unop n) (isQuasicoherent.prop T).ι

instance : (isVectorBundle.{u} n).IsClosedUnderMapObj where
  map_obj {_ _} M hM f :=
    (isVectorBundle_prop_iff n _ _).2 <|
      (congrArg (isVectorBundleOfRank _ n) (qcohPseudofunctor_map_toFunctor_obj_obj f M)).mpr
        (isVectorBundleOfRank_pullback f.as.unop ((isVectorBundle_prop_iff n _ _).1 hM))

/-- The pseudofunctor of vector bundles of rank `n`, with all their morphisms. -/
@[expose]
noncomputable def vectorBundlePseudofunctor : SchPseudofunctor.{u} :=
  (isVectorBundle n).fullsubcategory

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

/-- Being a vector bundle of rank `n` is fpqc local: a quasi-coherent module is a vector bundle of
rank `n` if its pullback along every arrow of an fpqc covering sieve is one. -/
instance isLocal_isVectorBundle : (isVectorBundle.{u} n).IsLocal Scheme.fpqcTopology where
  prop_of_covering {X M R} hR h := by
    have : M.obj.IsQuasicoherent := M.property
    have h' (Y : Scheme.{u}) (f : Y ⟶ X) (hf : R f) :
        isVectorBundleOfRank Y n ((Scheme.Modules.pullback f).obj M.obj) :=
      (isVectorBundle_prop_iff n _ _).1 (h f hf)
    have hfin := Scheme.Modules.isFiniteLocallyFree_of_mem_fpqcTopology M.obj hR
      fun Y f hf ↦ (h' Y f hf).1
    refine (isVectorBundle_prop_iff n _ _).2 ⟨hfin,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).2 <|
        (FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology
          (fun g : R.arrows.category ↦ g.obj.hom) (by rwa [Sieve.ofArrows_category])
          ⟨M.obj, hfin⟩ n).2 fun g y ↦ ?_⟩
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
      ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply g.obj.hom ⟨M.obj, hfin⟩
        (h' _ _ g.property).1 y]
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).1 (h' _ _ g.property).2 y

/-- **Vector bundles of rank `n` form an fpqc stack.** -/
instance vectorBundlePseudofunctor_isStack_fpqcTopology :
    (vectorBundlePseudofunctor.{u} n).IsStack Scheme.fpqcTopology :=
  inferInstanceAs ((isVectorBundle n).fullsubcategory.IsStack Scheme.fpqcTopology)

/-- Vector bundles of rank `n` form an fppf stack. -/
instance vectorBundlePseudofunctor_isStack_fppfTopology :
    (vectorBundlePseudofunctor.{u} n).IsStack Scheme.fppfTopology :=
  .of_le Scheme.fppfTopology_le_fpqcTopology

/-- Being a vector bundle of rank one is being invertible. -/
@[simp]
lemma isVectorBundle_one : isVectorBundle.{u} 1 = isInvertible :=
  congrArg Pseudofunctor.ObjectProperty.mk (funext fun T ↦ congrArg
    (ObjectProperty.inverseImage · (isQuasicoherent.prop T).ι) isVectorBundleOfRank_one)

/-- The pseudofunctor of vector bundles of rank one is the pseudofunctor of invertible modules. -/
@[simp]
lemma vectorBundlePseudofunctor_one :
    vectorBundlePseudofunctor.{u} 1 = invertiblePseudofunctor := by
  simp only [vectorBundlePseudofunctor, invertiblePseudofunctor, isVectorBundle_one]

/-- The fibre over `X` of the pseudofunctor of vector bundles of rank `n` is the category of finite
locally free sheaves of rank `n` on `X`. The equivalence is the identity on underlying modules. -/
@[expose, simps! functor_obj_obj_obj functor_map_hom_hom inverse_obj_obj_obj inverse_map_hom_hom]
noncomputable def vectorBundlePseudofunctorEquiv (X : Scheme.{u}) :
    (vectorBundlePseudofunctor n).obj (.mk (op X)) ≌ FiniteLocallyFreeSheaf.FixedRank X n where
  functor :=
    { obj M := ⟨⟨M.obj.obj, M.property.1⟩, M.property.2⟩
      map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom.hom) }
  inverse :=
    { obj E := ⟨(FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj, E.obj.property, E.property⟩
      map φ := ObjectProperty.homMk ((FiniteLocallyFreeSheaf.toQuasicoherent X).map φ.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The fibre equivalences take pullback in the pseudofunctor to pullback of finite locally free
sheaves of rank `n`, on objects. -/
lemma vectorBundlePseudofunctorEquiv_pullback_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquiv n X).functor.obj
        (((vectorBundlePseudofunctor n).map f.op.toLoc).toFunctor.obj M) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
        ((vectorBundlePseudofunctorEquiv n Y).functor.obj M) := by
  refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ?_)
  rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact qcohPseudofunctor_map_toFunctor_obj_obj f.op.toLoc M.obj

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
      -- The first `eqToHom` is between objects that are equal by definition only.
      have key {A B D : X.Modules} (g : A ⟶ B) (h : A = A) (h' : B = D) :
          g ≫ eqToHom h' = eqToHom h ≫ g ≫ eqToHom h' := by simp
      exact key ((Scheme.Modules.pullback f).map φ.hom.hom) _ _)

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
    ObjectProperty.FullSubcategory.comp_hom, vectorBundlePseudofunctorEquivPullbackIso_hom_app,
    ObjectProperty.eqToHom_hom, FiniteLocallyFreeSheaf.FixedRank.pullbackId_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, eqToHom_trans_assoc]
  -- The remaining `eqToHom` is between objects that are equal by definition.
  have key {A D : X.Modules} (a : A ⟶ D) (h : A = A) : a = eqToHom h ≫ a := by simp
  have hc : (((vectorBundlePseudofunctor n).mapId (.mk (op X))).hom.toNatTrans.app M).hom.hom =
      (Scheme.Modules.pullbackId X).hom.app M.obj.obj :=
    qcohPseudofunctor_mapId_hom_toNatTrans_app_hom (.mk (op X)) M.obj
  exact hc.trans (key ((Scheme.Modules.pullbackId X).hom.app M.obj.obj) _)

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
    ObjectProperty.FullSubcategory.comp_hom, vectorBundlePseudofunctorEquivPullbackIso_hom_app,
    ObjectProperty.eqToHom_hom, eqToHom_map, eqToHom_trans,
    FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, Category.assoc, eqToHom_trans_assoc]
  -- The `eqToHom` on the left is between objects that are equal by definition.
  have key {A D D' : X.Modules} (a : A ⟶ D) (h : A = A) (k : D = D') :
      a ≫ eqToHom k = eqToHom h ≫ a ≫ eqToHom k := by simp
  have hc : (((vectorBundlePseudofunctor n).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app
      M).hom.hom = (Scheme.Modules.pullbackComp f g).inv.app M.obj.obj :=
    qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom g.op.toLoc f.op.toLoc M.obj
  refine (congrArg (· ≫ eqToHom _) hc).trans ?_
  exact key ((Scheme.Modules.pullbackComp f g).inv.app M.obj.obj) _ _

end Descent

end TauCeti.AlgebraicGeometry
