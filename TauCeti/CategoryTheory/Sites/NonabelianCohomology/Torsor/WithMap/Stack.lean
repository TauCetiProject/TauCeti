/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap

/-!
# The stack of torsors with an equivariant map

Let `G` be a sheaf of groups on a site `(C, J)` and `X` a sheaf of sets with an action of `G`. This
file proves that the pseudofunctor `MulActionSheaf.torsorWithMapPseudofunctor X` of torsors with an
equivariant map to `X` (`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap`) is a
stack for `J` (`CategoryTheory.Sheaf.MulActionSheaf.isStack_torsorWithMapPseudofunctor`).

The proof writes no new gluing. Let `f i : Y i ⟶ S` be a family generating a covering sieve and `D`
a descent datum of torsors with a map to `X` along `f`. Forgetting the maps gives a descent datum of
torsors (`StrongTrans.mapDescentData` of `MulActionSheaf.torsorWithMapForget X`), which is effective
because torsors form a stack (`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`): it is the
descent datum of a torsor `P`. The maps of `D`, composed with the identifications of the
restrictions of `P` with the torsors of `D`, are then a morphism from the descent datum of the sheaf
of `P` to that of `X.over S`, which glues to a morphism of sheaves `P ⟶ X.over S` because sheaves on
slices form a stack (`GrothendieckTopology.isStack_pseudofunctorOver`). This morphism is equivariant
because it is so after restriction along the covering family. Morphisms glue in the same way: a
morphism of descent data glues to a morphism of torsors, which commutes with the maps to `X` because
it does so after restriction.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.isStack_torsorWithMapPseudofunctor`: torsors with an
  equivariant map to `X` form a stack, with an instance for sheaves of groups with values in
  `Type (max u v)`.
-/

public section

universe w t v u

namespace CategoryTheory.Sheaf.MulActionSheaf

open Opposite Bicategory Pseudofunctor GrothendieckTopology pseudofunctorOver TorsorWithMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace torsorWithMapPseudofunctor

variable {G : Sheaf J GrpCat.{w}} {X : MulActionSheaf G} {ι : Type t} {S : C} {Y : ι → C}
  {f : ∀ i, Y i ⟶ S}

/-- Composing with endomorphisms equal to identities. It is applied by unification to naturality
isomorphisms of `torsorWithMapForget`, whose sources and targets agree only up to unfolding. -/
private lemma comp_comp_eq_of_eq_id {E : Type*} [Category* E] {M N : E} {a : M ⟶ M} {b : N ⟶ N}
    (ha : a = 𝟙 M) (hb : b = 𝟙 N) (φ : M ⟶ N) : a ≫ φ ≫ b = φ := by
  simp [ha, hb]

variable (X f) in
/-- The descent datum of torsors underlying a descent datum of torsors with a map to `X`. -/
abbrev toTorsorDescentData : (torsorWithMapPseudofunctor X).DescentData f ⥤
    (torsorPseudofunctor G).DescentData f :=
  (torsorWithMapForget X).mapDescentData f

/-- The gluing morphisms of the descent datum of torsors underlying a descent datum of torsors with
a map to `X` are those of the torsors. -/
@[simp]
lemma toTorsorDescentData_obj_hom (D : (torsorWithMapPseudofunctor X).DescentData f) ⦃Z : C⦄
    (q : Z ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Z ⟶ Y i₁) (f₂ : Z ⟶ Y i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    ((toTorsorDescentData X f).obj D).hom q f₁ f₂ hf₁ hf₂ = (D.hom q f₁ f₂ hf₁ hf₂).hom := by
  rw [StrongTrans.mapDescentData_obj_hom, StrongTrans.mapPullHom_def]
  -- The forgetful transformation has identity naturality maps and sends maps to their torsor maps.
  exact comp_comp_eq_of_eq_id
    (torsorWithMapForget_naturality_inv_toNatTrans_app X f₁.op.toLoc (D.obj i₁))
    (torsorWithMapForget_naturality_hom_toNatTrans_app X f₂.op.toLoc (D.obj i₂)) _

/-- The gluing morphisms of the descent datum of a torsor with a map to `X` are those of the
descent datum of its torsor. -/
private lemma toDescentData_obj_hom_hom (A : TorsorWithMap X S) ⦃Z : C⦄ (q : Z ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Z ⟶ Y i₁) (f₂ : Z ⟶ Y i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((((torsorWithMapPseudofunctor X).toDescentData f).obj A).hom q f₁ f₂ hf₁ hf₂).hom =
      (((torsorPseudofunctor G).toDescentData f).obj A.torsor).hom q f₁ f₂ hf₁ hf₂ := by
  refine (TorsorWithMap.comp_hom (X := X) _ _).trans ?_
  exact congrArg₂ (· ≫ ·)
    (torsorWithMapPseudofunctor_mapComp'_inv_app_hom X (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
      (by rw [← hf₁]; rfl) A)
    (torsorWithMapPseudofunctor_mapComp'_hom_app_hom X (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
      (by rw [← hf₂]; rfl) A)

/-- The gluing morphisms of the descent datum of the sheaf `X.over S` are identities. -/
private lemma toDescentData_over_hom {Z : C} (q : Z ⟶ S) {i₁ i₂ : ι} (f₁ : Z ⟶ Y i₁)
    (f₂ : Z ⟶ Y i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (((J.pseudofunctorOver (Type w)).toDescentData f).obj (X.over S).sheaf).hom q f₁ f₂ hf₁ hf₂ =
      𝟙 (X.over Z).sheaf := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨W⟩ ↦ ?_))
  obtain ⟨W, g, rfl⟩ := Over.mk_surjective W
  ext x
  exact (ConcreteCategory.congr_hom (pseudofunctorOver_toDescentData_obj_hom_hom_app f
    (X.over S).sheaf q f₁ f₂ hf₁ hf₂ (Over.mk g)) x).trans
      (Sheaf.over_obj_map_apply_of_left_eq_id (U := S) X.sheaf _ rfl x)


/-- Forgetting the maps commutes with taking descent data through identities. -/
private lemma toDescentDataCompMapDescentDataIso_hom_app_hom (A : TorsorWithMap X S) (i : ι) :
    (((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).hom.app A).hom i =
      𝟙 (((torsorPseudofunctor G).map (f i).op.toLoc).toFunctor.obj A.torsor) :=
  torsorWithMapForget_naturality_hom_toNatTrans_app X (f i).op.toLoc A

/-- Forgetting the maps commutes with taking descent data through identities, for the inverse. -/
private lemma toDescentDataCompMapDescentDataIso_inv_app_hom (A : TorsorWithMap X S) (i : ι) :
    (((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).inv.app A).hom i =
      𝟙 (((torsorPseudofunctor G).map (f i).op.toLoc).toFunctor.obj A.torsor) :=
  torsorWithMapForget_naturality_inv_toNatTrans_app X (f i).op.toLoc A

variable {G : Sheaf J GrpCat.{max t u v w}} {X : MulActionSheaf G}

/-- For a covering family `f`, a section of a sheaf on `J.over S` over `T` is determined by its
restrictions along the morphisms `(Over.map (f i)).obj Z ⟶ T`. -/
private lemma eq_of_forall_map_eq (hf : Sieve.ofArrows Y f ∈ J S)
    {M : Sheaf (J.over S) (Type (max t u v w))} {T : Over S} {m m' : M.obj.obj (op T)}
    (h : ∀ (i : ι) (Z : Over (Y i)) (r : (Over.map (f i)).obj Z ⟶ T),
      M.obj.map r.op m = M.obj.map r.op m') : m = m' :=
  (bijective_toGlue_app (M := M) hf (op T)).1 (GlueSection.ext (funext fun i ↦ funext fun Z ↦
    funext fun g ↦ funext fun hg ↦ by
      rw [toGlue_app_apply, toGlue_app_apply, toGlueSection_val, toGlueSection_val]
      exact h i Z _))

/-- For a covering family `f`, two morphisms of sheaves on `J.over S` agree if they agree on the
sections over the objects `(Over.map (f i)).obj Z`. -/
private lemma hom_ext_of_restrict (hf : Sieve.ofArrows Y f ∈ J S)
    {P M : Sheaf (J.over S) (Type (max t u v w))} {a b : P ⟶ M}
    (h : ∀ (i : ι) (Z : Over (Y i)) (p : P.obj.obj (op ((Over.map (f i)).obj Z))),
      a.hom.app _ p = b.hom.app _ p) : a = b := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨T⟩ ↦ ?_))
  ext p
  exact eq_of_forall_map_eq hf fun i Z r ↦ (NatTrans.naturality_apply a.hom r.op p).symm.trans
    ((h i Z _).trans (NatTrans.naturality_apply b.hom r.op p))

/-- For a covering family `f`, a morphism of sheaves from a torsor to `X.over S` is equivariant if
it is so over the objects `(Over.map (f i)).obj Z`. -/
private lemma map_smul_of_restrict (hf : Sieve.ofArrows Y f ∈ J S) {P : Torsor (G.over S)}
    (ψ : P.sheaf ⟶ (X.over S).sheaf)
    (hψ : ∀ (i : ι) (Z : Over (Y i)) (g : (G.over S).obj.obj (op ((Over.map (f i)).obj Z)))
      (p : P.sheaf.obj.obj (op ((Over.map (f i)).obj Z))),
      ψ.hom.app _ (g • p) = g • ψ.hom.app _ p)
    (T : (Over S)ᵒᵖ) (g : (G.over S).obj.obj T) (p : P.sheaf.obj.obj T) :
    ψ.hom.app T (g • p) = g • ψ.hom.app T p := by
  obtain ⟨T⟩ := T
  refine eq_of_forall_map_eq (M := (X.over S).sheaf) hf fun i Z r ↦ ?_
  rw [(X.over S).map_smul, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, P.map_smul,
    hψ]

/-- For a covering family, the functor from torsors with a map to `X` over `S` to their descent
data is faithful, because the functor from torsors to descent data of torsors is. -/
private lemma faithful_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).Faithful := by
  have := isStack_torsorPseudofunctor.{max t w} G
  have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
  let : ((torsorWithMapForget X).app (.mk (op S))).toFunctor.Faithful :=
    inferInstanceAs (TorsorWithMap.toTorsor X S).Faithful
  exact Functor.Faithful.of_comp_iso
    ((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f)

/-- For a covering family, the functor from torsors with a map to `X` over `S` to their descent
data is full: a morphism of descent data glues to a morphism of torsors, which commutes with the
maps to `X` because it does so after restriction to the `Y i`. -/
private lemma full_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).Full where
  map_surjective {A B} Φ := by
    -- `A'` and `B'` are `A` and `B` typed as torsors with a map to `X`.
    let A' : TorsorWithMap X S := A
    let B' : TorsorWithMap X S := B
    have := isStack_torsorPseudofunctor.{max t w} G
    have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
    -- Glue the underlying morphism of descent data of torsors.
    obtain ⟨α, hα⟩ := ((torsorPseudofunctor G).toDescentData f).map_surjective
      (((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).inv.app A ≫
        (toTorsorDescentData X f).map Φ ≫
          ((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).hom.app B)
    have hα' (i : ι) : ((torsorPseudofunctor G).map (f i).op.toLoc).toFunctor.map α =
        (Φ.hom i).hom := by
      have h := congr(($hα).hom i)
      rw [DescentData.comp_hom, DescentData.comp_hom] at h
      exact h.trans (comp_comp_eq_of_eq_id
        (toDescentDataCompMapDescentDataIso_inv_app_hom (X := X) (f := f) A i)
        (toDescentDataCompMapDescentDataIso_hom_app_hom (X := X) (f := f) B i) _)
    refine ⟨⟨α, hom_ext_of_restrict hf fun i Z p ↦ ?_⟩,
      DescentData.hom_ext fun i ↦ TorsorWithMap.hom_ext (hα' i)⟩
    -- After restriction, `α` is the morphism `Φ.hom i`, which commutes with the maps to `X`.
    have key :
        α.hom.hom.app (op ((Over.map (f i)).obj Z)) p = (Φ.hom i).hom.hom.hom.app (op Z) p :=
      congrArg (fun χ : (Torsor.overMapPullback (f i)).obj A'.torsor ⟶
        (Torsor.overMapPullback (f i)).obj B'.torsor ↦ χ.hom.hom.app (op Z) p) (hα' i)
    exact (congrArg (B'.hom.hom.app (op ((Over.map (f i)).obj Z))) key).trans
      (congrArg (fun χ : ((overMapPullback (f i)).obj A').torsor.sheaf ⟶
        (X.over (Y i)).sheaf ↦ χ.hom.app (op Z) p) (Φ.hom i).comm)


/-- The maps to `X` of the objects of a descent datum `D` of torsors with a map to `X`, as a
morphism from the underlying descent datum of sheaves to the descent datum of `X.over S`, whose
gluing morphisms are identities. -/
private def toOverDescentData (D : (torsorWithMapPseudofunctor X).DescentData f) :
    (torsorPseudofunctor.toSheafDescentData f).obj ((toTorsorDescentData X f).obj D) ⟶
      ((J.pseudofunctorOver (Type (max t u v w))).toDescentData f).obj (X.over S).sheaf where
  hom i := (D.obj i).hom
  comm Z q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    refine (congrArg (_ ≫ ·) (toDescentData_over_hom (X := X) q f₁ f₂ hf₁ hf₂)).trans
      ((Category.comp_id _).trans (Eq.trans ?_ (congrArg (· ≫ _)
        ((torsorPseudofunctor.toSheafDescentData_obj_hom _ q f₁ f₂ hf₁ hf₂).trans
          (congrArg Torsor.Hom.hom (toTorsorDescentData_obj_hom D q f₁ f₂ hf₁ hf₂)))).symm))
    exact (D.hom q f₁ f₂ hf₁ hf₂).comm.symm

/-- For a covering family, every descent datum of torsors with a map to `X` is effective: the
underlying descent datum of torsors is the descent datum of a torsor `P`, and the maps to `X` glue
to a morphism of sheaves from `P` to `X.over S`, which is equivariant because it is so after
restriction to the `Y i`. -/
private lemma essSurj_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).EssSurj where
  mem_essImage D := by
    have := isStack_torsorPseudofunctor.{max t w} G
    have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
    have := isStack_pseudofunctorOver.{max t w} J
    have := (J.pseudofunctorOver (Type (max t u v w))).isEquivalence_toDescentData f hf
    -- The torsor `P` glued from the underlying descent datum of torsors.
    let P : Torsor (G.over S) :=
      ((torsorPseudofunctor G).toDescentData f).objPreimage ((toTorsorDescentData X f).obj D)
    let eP := ((torsorPseudofunctor G).toDescentData f).objObjPreimageIso
      ((toTorsorDescentData X f).obj D)
    -- Glue the maps to `X`.
    obtain ⟨φ, hφ⟩ := ((J.pseudofunctorOver (Type (max t u v w))).toDescentData f).map_surjective
      (((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f).inv.app P ≫
        (torsorPseudofunctor.toSheafDescentData f).map eP.hom ≫ toOverDescentData D)
    have hφ' (i : ι) : ((J.pseudofunctorOver _).map (f i).op.toLoc).toFunctor.map φ =
        (eP.hom.hom i).hom ≫ (D.obj i).hom := by
      have h := congr(($hφ).hom i)
      rw [DescentData.comp_hom, DescentData.comp_hom] at h
      exact h.trans ((congrArg (· ≫ _)
        (torsorPseudofunctorForget_naturality_inv_toNatTrans_app G (f i).op.toLoc P)).trans
          (Category.id_comp _))
    have key (i : ι) (Z : Over (Y i)) (x : P.sheaf.obj.obj (op ((Over.map (f i)).obj Z))) :
        φ.hom.app (op ((Over.map (f i)).obj Z)) x =
          (D.obj i).hom.hom.app (op Z) ((eP.hom.hom i).hom.hom.app (op Z) x) :=
      congrArg (fun χ : (J.overMapPullback _ (f i)).obj P.sheaf ⟶
        (J.overMapPullback _ (f i)).obj (X.over S).sheaf ↦ χ.hom.app (op Z) x) (hφ' i)
    let A : TorsorWithMap X S :=
      { torsor := P
        hom := φ
        map_smul := map_smul_of_restrict hf φ fun i Z g p ↦ (key i Z _).trans
          ((congrArg ((D.obj i).hom.hom.app (op Z)) ((eP.hom.hom i).map_smul (op Z) g p)).trans
            (((D.obj i).map_smul (op Z) g _).trans
              (congrArg (fun x : (X.over (Y i)).sheaf.obj.obj (op Z) ↦
                (show (G.over (Y i)).obj.obj (op Z) from g) • x)
                (key i Z p).symm))) }
    -- The components of `eP`, as isomorphisms of torsors.
    let eI (i : ι) : (Torsor.overMapPullback (f i)).obj P ≅ (D.obj i).torsor :=
      { hom := eP.hom.hom i
        inv := eP.inv.hom i
        hom_inv_id := congr(($eP.hom_inv_id).hom i)
        inv_hom_id := congr(($eP.inv_hom_id).hom i) }
    refine ⟨A, ⟨DescentData.isoMk (fun i ↦ TorsorWithMap.isoMk (eI i) (hφ' i).symm)
      (fun Z q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ TorsorWithMap.hom_ext ?_)⟩⟩
    refine (TorsorWithMap.comp_hom (X := X) _ _).trans
      (Eq.trans ?_ (TorsorWithMap.comp_hom (X := X) _ _).symm)
    rw [toDescentData_obj_hom_hom]
    have h := eP.hom.comm q f₁ f₂ hf₁ hf₂
    rw [toTorsorDescentData_obj_hom] at h
    exact h

/-- **Descent of torsors with a map to `X`.** For a family `f` generating a covering sieve, the
functor from torsors with a map to `X` over `S` to their descent data along `f` is an
equivalence. -/
private theorem isEquivalence_toDescentData_aux (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).IsEquivalence :=
  have := faithful_toDescentData (X := X) hf
  have := full_toDescentData (X := X) hf
  have := essSurj_toDescentData (X := X) hf
  { }

end torsorWithMapPseudofunctor

variable {G : Sheaf J GrpCat.{max u v w}} (X : MulActionSheaf G)

/-- **Torsors with an equivariant map to `X` form a stack**: the pseudofunctor
`U ↦ TorsorWithMap X U` is a stack for `J`. The underlying torsors descend because torsors form a
stack (`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`), and the maps to `X` descend because
sheaves on slices form a stack (`GrothendieckTopology.isStack_pseudofunctorOver`). -/
theorem isStack_torsorWithMapPseudofunctor : (torsorWithMapPseudofunctor X).IsStack J :=
  IsStack.of_isStackFor fun _ R hR ↦ ⟨torsorWithMapPseudofunctor.isEquivalence_toDescentData_aux
    (X := X) (f := fun (f : R.arrows.category) ↦ f.obj.hom) (by rwa [Sieve.ofArrows_category])⟩

/-- `isStack_torsorWithMapPseudofunctor` for sheaves of groups with values in `Type (max u v)`, as
an instance: for the big site of a scheme `S : Scheme.{u}`, these are the sheaves of groups with
values in `Type (u + 1)`. The universe of `isStack_torsorWithMapPseudofunctor` cannot be inferred
from `Type (max u v)` by instance search. -/
instance {G : Sheaf J GrpCat.{max u v}} (X : MulActionSheaf G) :
    (torsorWithMapPseudofunctor X).IsStack J :=
  isStack_torsorWithMapPseudofunctor.{0} X

end CategoryTheory.Sheaf.MulActionSheaf
