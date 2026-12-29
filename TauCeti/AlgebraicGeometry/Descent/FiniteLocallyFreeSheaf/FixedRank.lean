/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.CategoryTheory.Core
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
(`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctorEquivPullbackIso`). The same holds on
cores (`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctorCoreEquivPullbackIso`),
compatibly with composites and commutative squares. In rank
one this is the stack of invertible modules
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
def isVectorBundleOfRank : qcohPseudofunctor.{u}.ObjectProperty where
  prop T :=
    (Scheme.Modules.isVectorBundleOfRank T.as.unop n).inverseImage (isQuasicoherent.prop T).ι

@[simp]
lemma isVectorBundleOfRank_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (M : qcohPseudofunctor.obj T) :
    (isVectorBundleOfRank n).prop T M ↔ Scheme.Modules.isVectorBundleOfRank T.as.unop n M.obj :=
  Iff.rfl

instance : (isVectorBundleOfRank.{u} n).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := Scheme.Modules.isVectorBundleOfRank T.as.unop n) (isQuasicoherent.prop T).ι

instance : (isVectorBundleOfRank.{u} n).IsClosedUnderMapObj where
  map_obj {_ _} M hM f :=
    (isVectorBundleOfRank_prop_iff n _ _).2 <|
      (congrArg (Scheme.Modules.isVectorBundleOfRank _ n)
        (qcohPseudofunctor_map_toFunctor_obj_obj f M)).mpr
          (Scheme.Modules.isVectorBundleOfRank_pullback f.as.unop
            ((isVectorBundleOfRank_prop_iff n _ _).1 hM))

/-- The pseudofunctor of vector bundles of rank `n`, with all their morphisms. -/
@[expose]
noncomputable def vectorBundlePseudofunctor : SchPseudofunctor.{u} :=
  (isVectorBundleOfRank n).fullsubcategory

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
instance isLocal_isVectorBundleOfRank :
    (isVectorBundleOfRank.{u} n).IsLocal Scheme.fpqcTopology where
  prop_of_covering {_ M _} hR h :=
    have : M.obj.IsQuasicoherent := M.property
    (isVectorBundleOfRank_prop_iff n _ _).2 <|
      Scheme.Modules.isVectorBundleOfRank_of_mem_fpqcTopology M.obj hR
        fun _ f hf ↦ (isVectorBundleOfRank_prop_iff n _ _).1 (h f hf)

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
lemma isVectorBundleOfRank_one : isVectorBundleOfRank.{u} 1 = isInvertible :=
  congrArg Pseudofunctor.ObjectProperty.mk (funext fun T ↦ congrArg
    (ObjectProperty.inverseImage · (isQuasicoherent.prop T).ι)
      Scheme.Modules.isVectorBundleOfRank_one)

/-- The pseudofunctor of vector bundles of rank one is the pseudofunctor of invertible modules. -/
@[simp]
lemma vectorBundlePseudofunctor_one :
    vectorBundlePseudofunctor.{u} 1 = invertiblePseudofunctor := by
  simp only [vectorBundlePseudofunctor, invertiblePseudofunctor, isVectorBundleOfRank_one]

/-- The fibre over `X` of the pseudofunctor of vector bundles of rank `n` is the category of finite
locally free sheaves of rank `n` on `X`. The equivalence is the identity on underlying modules. -/
-- The morphism equations of both directions use the object maps of the equivalence in their types.
@[expose]
noncomputable def vectorBundlePseudofunctorEquiv (X : Scheme.{u}) :
    (vectorBundlePseudofunctor n).obj (.mk (op X)) ≌ FiniteLocallyFreeSheaf.FixedRank X n where
  functor :=
    { obj M :=
        have h := Scheme.Modules.isVectorBundleOfRank_iff.1
          ((isVectorBundleOfRank_prop_iff n _ _).1 M.property)
        ⟨⟨M.obj.obj, h.1⟩, h.2⟩
      map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom.hom) }
  inverse :=
    { obj E := ⟨(FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj,
        (isVectorBundleOfRank_prop_iff n _ _).2 E.isVectorBundleOfRank_obj_obj⟩
      map φ := ObjectProperty.homMk ((FiniteLocallyFreeSheaf.toQuasicoherent X).map φ.hom) }
  -- Both composites only repackage the proofs of the properties, so they are the identity by
  -- definition.
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-! In the proofs below, the endpoints of some `eqToHom` agree by definition but not syntactically,
so `simp` does not remove it. It is removed by `eqToHom_self_comp`, whose statement then matches up
to these definitional equalities. -/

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
    ((vectorBundlePseudofunctorEquiv n X).functor.map φ).hom.hom = φ.hom.hom :=
  (rfl)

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
    ((vectorBundlePseudofunctorEquiv n X).inverse.map φ).hom.hom = φ.hom.hom :=
  (rfl)

/-- The fibre equivalences take pullback in the pseudofunctor to pullback of finite locally free
sheaves of rank `n`, on objects. -/
lemma vectorBundlePseudofunctorEquiv_functor_obj_map_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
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
    (fun M ↦ eqToIso (vectorBundlePseudofunctorEquiv_functor_obj_map_obj n f M))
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
      eqToHom (vectorBundlePseudofunctorEquiv_functor_obj_map_obj n f M) :=
  (rfl)

/-- The inverse comparison of pullback functors is an equality of underlying modules. -/
@[simp]
lemma vectorBundlePseudofunctorEquivPullbackIso_inv_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquivPullbackIso n f).inv.app M =
      eqToHom (vectorBundlePseudofunctorEquiv_functor_obj_map_obj n f M).symm :=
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

/-! ### Pullback in the core

The core of `vectorBundlePseudofunctor n` is the stack of vector bundles of rank `n` and their
isomorphisms. The comparisons above induce comparisons of its pullback functors with the cores of
the pullback functors of finite locally free sheaves of rank `n`. -/

section Core

variable {X Y Z : Scheme.{u}}

/-- The fibre equivalences take pullback in the core of the pseudofunctor to pullback of finite
locally free sheaves of rank `n`, on objects. -/
lemma vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Y))) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.obj
        (((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor.obj M) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).core.obj
        ((vectorBundlePseudofunctorEquiv n Y).functor.core.obj M) :=
  -- An object of the core is by definition the underlying object, wrapped by `Core.mk`.
  congrArg Core.mk (vectorBundlePseudofunctorEquiv_functor_obj_map_obj n f M.of)

/-- Under the fibre equivalences, the pullback functors of the core of the pseudofunctor of vector
bundles of rank `n` are the cores of the pullback functors of finite locally free sheaves of
rank `n`. -/
noncomputable def vectorBundlePseudofunctorCoreEquivPullbackIso (f : X ⟶ Y) :
    ((vectorBundlePseudofunctor n).core.map f.op.toLoc).toFunctor ⋙
        (vectorBundlePseudofunctorEquiv n X).functor.core ≅
      (vectorBundlePseudofunctorEquiv n Y).functor.core ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback f).core :=
  -- The core of a composite of functors is by definition the composite of the cores.
  Iso.core (vectorBundlePseudofunctorEquivPullbackIso n f)

/-- The morphism of vector bundles underlying a component of the comparison on cores is the
component of `vectorBundlePseudofunctorEquivPullbackIso`. -/
lemma vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app_iso_hom (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Y))) :
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app M).iso.hom =
      (vectorBundlePseudofunctorEquivPullbackIso n f).hom.app M.of := by
  rw [vectorBundlePseudofunctorCoreEquivPullbackIso]
  exact Iso.core_hom_app_iso_hom _ _

/-- The comparison of pullback functors on cores is an equality of underlying modules. -/
@[simp]
lemma vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Y))) :
    (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app M =
      eqToHom (vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj n f M) :=
  Core.hom_ext <| by
    rw [vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app_iso_hom,
      vectorBundlePseudofunctorEquivPullbackIso_hom_app, Core.eqToHom_iso, eqToIso.hom]

/-- The inverse comparison of pullback functors on cores is an equality of underlying modules. -/
@[simp]
lemma vectorBundlePseudofunctorCoreEquivPullbackIso_inv_app (f : X ⟶ Y)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Y))) :
    (vectorBundlePseudofunctorCoreEquivPullbackIso n f).inv.app M =
      eqToHom (vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj n f M).symm := by
  rw [← cancel_epi ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app M),
    Iso.hom_inv_id_app, vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app, eqToHom_trans,
    eqToHom_refl]

/-- The comparison on cores identifies the unit of the core of the pseudofunctor with the unit of
pullback of finite locally free sheaves of rank `n`. -/
theorem vectorBundlePseudofunctorCoreEquivPullbackIso_id (X : Scheme.{u})
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op X))) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapId (.mk (op X))).hom.toNatTrans.app M) =
      (vectorBundlePseudofunctorCoreEquivPullbackIso n (𝟙 X)).hom.app M ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullbackId X n).core ≪≫ Functor.coreId _).hom.app
          ((vectorBundlePseudofunctorEquiv n X).functor.core.obj M) := by
  have hid (F : Core (FiniteLocallyFreeSheaf.FixedRank X n)) :
      (((FiniteLocallyFreeSheaf.FixedRank.pullbackId X n).core.hom ≫ (Functor.coreId _).hom).app
        F).iso.hom = (FiniteLocallyFreeSheaf.FixedRank.pullbackId X n).hom.app F.of := by
    simp
  apply Core.hom_ext
  simp only [coreCategory_comp_iso, Iso.trans_hom,
    vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app_iso_hom, Functor.core_map_iso_hom,
    Pseudofunctor.core_mapId_hom_app_iso_hom, hid]
  -- The remaining objects of the core are images of `M`, whose underlying objects are by definition
  -- the images of `M.of`.
  exact vectorBundlePseudofunctorEquivPullbackIso_id n X M.of

/-- `vectorBundlePseudofunctorCoreEquivPullbackIso_id` at a morphism equal to an identity,
such as the image of an identity under a functor. -/
theorem vectorBundlePseudofunctorCoreEquivPullbackIso_id' {X : Scheme.{u}} (e : X ⟶ X)
    (he : e = 𝟙 X) (M : (vectorBundlePseudofunctor n).core.obj (.mk (op X))) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapId' e.op.toLoc
          (by rw [he]; rfl)).hom.toNatTrans.app M) =
      (vectorBundlePseudofunctorCoreEquivPullbackIso n e).hom.app M ≫
        eqToHom (by rw [he, Functor.comp_obj]) ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullbackId X n).core ≪≫ Functor.coreId _).hom.app
          ((vectorBundlePseudofunctorEquiv n X).functor.core.obj M) := by
  subst he
  have hc : (vectorBundlePseudofunctor n).core.mapId' (𝟙 X).op.toLoc rfl =
      (vectorBundlePseudofunctor n).core.mapId (.mk (op X)) :=
    Pseudofunctor.mapId'_eq_mapId _ _
  rw [hc, eqToHom_refl, Category.id_comp]
  exact vectorBundlePseudofunctorCoreEquivPullbackIso_id n X M

/-- The comparison on cores identifies the composition comparison of the core of the pseudofunctor
with that of pullback of finite locally free sheaves of rank `n`. -/
theorem vectorBundlePseudofunctorCoreEquivPullbackIso_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M) ≫
      (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app
        (((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj M) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).core.map
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app M) =
    (vectorBundlePseudofunctorCoreEquivPullbackIso n (f ≫ g)).hom.app M ≫
      ((Functor.coreComp _ _).symm ≪≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).core).inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.core.obj M) := by
  have hcomp (F : Core (FiniteLocallyFreeSheaf.FixedRank Z n)) :
      (((Functor.coreComp _ _).symm ≪≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).core).inv.app F).iso.hom =
          (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).inv.app F.of := by
    simp
  apply Core.hom_ext
  simp only [coreCategory_comp_iso, Iso.trans_hom,
    vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app_iso_hom, Functor.core_map_iso_hom,
    Pseudofunctor.core_mapComp_hom_app_iso_hom, hcomp]
  -- As in `vectorBundlePseudofunctorCoreEquivPullbackIso_id`, the objects of the core agree by
  -- definition.
  exact vectorBundlePseudofunctorEquivPullbackIso_comp n f g M.of

/-- `vectorBundlePseudofunctorCoreEquivPullbackIso_comp` at a morphism equal to a composite,
such as the image of a composite under a functor. -/
theorem vectorBundlePseudofunctorCoreEquivPullbackIso_comp' (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (hh : f ≫ g = h)
    (M : (vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
          (by rw [← hh]; rfl)).hom.toNatTrans.app M) ≫
      (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app
        (((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj M) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).core.map
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app M) =
    (vectorBundlePseudofunctorCoreEquivPullbackIso n h).hom.app M ≫
      eqToHom (by rw [hh, Functor.comp_obj]) ≫
      ((Functor.coreComp _ _).symm ≪≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).core).inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.core.obj M) := by
  subst hh
  have hc : (vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc
      (f ≫ g).op.toLoc rfl =
        (vectorBundlePseudofunctor n).core.mapComp g.op.toLoc f.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [hc, eqToHom_refl, Category.id_comp]
  exact vectorBundlePseudofunctorCoreEquivPullbackIso_comp n f g M

section Sheaves

open FiniteLocallyFreeSheaf

/-- **Pullback along a composite, on sheaves.** Through the fibre equivalences, the composition
comparison `h^* E ≅ f^* g^* E` of the stack of vector bundles, for `f ≫ g = h`, is that of
`FiniteLocallyFreeSheaf.pullbackCompIsoOfEq`. -/
lemma vectorBundlePseudofunctorCoreEquivPullbackIso_comp'_iso_hom_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (hh : f ≫ g = h)
    (E : (vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n h).inv.app E ≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
          (by rw [← hh]; rfl)).hom.toNatTrans.app E) ≫
      (vectorBundlePseudofunctorCoreEquivPullbackIso n f).hom.app
        (((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj E) ≫
      (FixedRank.pullback f).core.map
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app E)).iso.hom.hom =
      (pullbackCompIsoOfEq hh).inv.app
        ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of).obj := by
  subst hh
  rw [vectorBundlePseudofunctorCoreEquivPullbackIso_comp' n f g _ rfl E,
    Iso.inv_hom_id_app_assoc, eqToHom_refl, Category.id_comp, pullbackCompIsoOfEq_rfl]
  have hc : (((Functor.coreComp _ _).symm ≪≫ (FixedRank.pullbackComp f g).core).inv.app
      ((vectorBundlePseudofunctorEquiv n Z).functor.core.obj E)).iso.hom =
        (FixedRank.pullbackComp f g).inv.app
          ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of) := by simp
  -- The `eqToHom`s of `FixedRank.pullbackComp_inv_app_hom` are identities by definition.
  exact (congrArg (fun q ↦ q.hom) hc).trans ((FixedRank.pullbackComp_inv_app_hom f g _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- **Pullback around a commutative square, on sheaves.** Through the fibre equivalences, the
comparison `f^* g^* E ≅ f'^* g'^* E` of the stack of vector bundles, for `f ≫ g = f' ≫ g'`, is
that of `FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq`. -/
lemma vectorBundlePseudofunctorCoreEquivPullbackIso_commSq_iso_hom_hom {Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
    (sq : CommSq f f' g g') (E : (vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).inv.app
        (((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj E) ≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.map
        (((vectorBundlePseudofunctor n).core.isoMapOfCommSq
          sq.op.flip.toLoc).hom.toNatTrans.app E) ≫
      (vectorBundlePseudofunctorCoreEquivPullbackIso n f').hom.app
        (((vectorBundlePseudofunctor n).core.map g'.op.toLoc).toFunctor.obj E) ≫
      (FixedRank.pullback f').core.map
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n g').hom.app E)).iso.hom.hom =
    (FiniteLocallyFreeSheaf.pullback f).map
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).hom.app E).iso.hom.hom ≫
      (pullbackCompIsoOfCommSq sq).hom.app
        ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of).obj := by
  -- `e u v h` is the isomorphism of the previous lemma for `u ≫ v = f' ≫ g'`.
  let e {W : Scheme.{u}} (u : X ⟶ W) (v : W ⟶ Z) (h : u ≫ v = f' ≫ g') :=
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n (f' ≫ g')).app E).symm ≪≫
      (vectorBundlePseudofunctorEquiv n X).functor.core.mapIso
        ((Cat.Hom.toNatIso ((vectorBundlePseudofunctor n).core.mapComp' v.op.toLoc u.op.toLoc
          (f' ≫ g').op.toLoc (by rw [← h]; rfl))).app E) ≪≫
      (vectorBundlePseudofunctorCoreEquivPullbackIso n u).app
        (((vectorBundlePseudofunctor n).core.map v.op.toLoc).toFunctor.obj E) ≪≫
      (FixedRank.pullback u).core.mapIso
        ((vectorBundlePseudofunctorCoreEquivPullbackIso n v).app E)
  let G := Core.inclusion (FixedRank X n) ⋙ FixedRank.toFiniteLocallyFree X n
  have h₁ : G.map (e f g sq.w).inv = (pullbackCompIsoOfEq sq.w).hom.app
      ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of).obj :=
    congrArg Iso.inv (Iso.ext (α := G.mapIso (e f g sq.w))
      (β := (pullbackCompIsoOfEq sq.w).symm.app _)
      (vectorBundlePseudofunctorCoreEquivPullbackIso_comp'_iso_hom_hom n f g (f' ≫ g') sq.w E))
  have h₂ : G.map (e f' g' rfl).hom = (pullbackCompIsoOfEq rfl).inv.app
      ((vectorBundlePseudofunctorEquiv n Z).functor.obj E.of).obj :=
    vectorBundlePseudofunctorCoreEquivPullbackIso_comp'_iso_hom_hom n f' g' (f' ≫ g') rfl E
  have key {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Core (FixedRank X n)} (D : a₂ ≅ a₀) (A : a₁ ≅ a₂)
      (m₁ : a₃ ≅ a₁) (P : a₃ ≅ a₇) (m₂ : a₃ ≅ a₄) (B : a₄ ≅ a₅) (C' : a₅ ≅ a₆) :
      A.inv ≫ (m₁.inv ≫ m₂.hom) ≫ B.hom ≫ C'.hom =
        D.hom ≫ (P.symm ≪≫ m₁ ≪≫ A ≪≫ D).inv ≫ (P.symm ≪≫ m₂ ≪≫ B ≪≫ C').hom := by
    simp
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f' ≫ g').op.toLoc (by rw [← sq.w]; rfl), Iso.trans_hom,
    Iso.symm_hom, Cat.Hom₂.comp_app, Functor.map_comp, pullbackCompIsoOfCommSq_eq, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, ← h₁, ← h₂]
  have h₃ := key ((FixedRank.pullback f).core.mapIso
      ((vectorBundlePseudofunctorCoreEquivPullbackIso n g).app E))
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n f).app
      (((vectorBundlePseudofunctor n).core.map g.op.toLoc).toFunctor.obj E))
    ((vectorBundlePseudofunctorEquiv n X).functor.core.mapIso
      ((Cat.Hom.toNatIso ((vectorBundlePseudofunctor n).core.mapComp' g.op.toLoc f.op.toLoc
        (f' ≫ g').op.toLoc (by rw [← sq.w]; rfl))).app E))
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n (f' ≫ g')).app E)
    ((vectorBundlePseudofunctorEquiv n X).functor.core.mapIso
      ((Cat.Hom.toNatIso ((vectorBundlePseudofunctor n).core.mapComp' g'.op.toLoc f'.op.toLoc
        (f' ≫ g').op.toLoc rfl)).app E))
    ((vectorBundlePseudofunctorCoreEquivPullbackIso n f').app
      (((vectorBundlePseudofunctor n).core.map g'.op.toLoc).toFunctor.obj E))
    ((FixedRank.pullback f').core.mapIso
      ((vectorBundlePseudofunctorCoreEquivPullbackIso n g').app E))
  -- The components of `e` are the morphisms of the claim, by definition.
  exact (congrArg G.map h₃).trans
    ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _)))

end Sheaves

end Core

end Descent

end TauCeti.AlgebraicGeometry
