/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.CategoryTheory.Tannaka.FiberFunctor.Basic
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Base change of fiber functors

Let `k` be a field and `C` an abelian `k`-linear braided monoidal category. For a morphism
`f : R →ₐ[k] S` of commutative `k`-algebras, a fiber functor `ω` on `C` over `R` has a base change
`X ↦ S ⊗[R] ω X`, which is a fiber functor over `S`. It is exact although `f` need not be flat: `ω`
sends a short exact sequence to one with projective quotient, which splits, and extension of scalars
preserves split sequences.

Base change is functorial in `f` up to the coherent isomorphisms
`TauCeti.FiberFunctor.baseChangeId` and `TauCeti.FiberFunctor.baseChangeComp`, so the categories of
fiber functors form a pseudofunctor `TauCeti.FiberFunctor.pseudofunctor` on commutative
`k`-algebras. Read on affine `k`-schemes, this is the fibred category of fiber functors on `C`. In
particular a fiber functor over `k` with values in finite-dimensional vector spaces gives one over
every commutative `k`-algebra; for the identity of `FGModuleCat k` this is `V ↦ R ⊗[k] V`.

## Main declarations

* `TauCeti.FiberFunctor.baseChange`: base change of fiber functors along a morphism of algebras.
* `TauCeti.FiberFunctor.baseChangeId` and `TauCeti.FiberFunctor.baseChangeComp`: the unit and
  composition isomorphisms, with the coherences `TauCeti.FiberFunctor.baseChangeComp_assoc`,
  `TauCeti.FiberFunctor.baseChangeComp_id_comp` and `TauCeti.FiberFunctor.baseChangeComp_comp_id`.
* `TauCeti.FiberFunctor.pseudofunctor`: the pseudofunctor `R ↦ FiberFunctor k C R`.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §3.
* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87
  (1990), 1.9.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v₁ u u₁

namespace TauCeti.FiberFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]
variable {R S T U : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T]
  [Algebra k T] [CommRing U] [Algebra k U]

omit [Algebra k S] in
/-- The values of a fiber functor are projective, so its composite with extension of scalars along
any ring homomorphism, flat or not, is exact. -/
private theorem exact_comp_extendScalars (ω : FiberFunctor k C R) (f : R →+* S) :
    PreservesFiniteLimits (ω.toFunctor ⋙ ModuleCat.extendScalars.{u, u, u} f) ∧
      PreservesFiniteColimits (ω.toFunctor ⋙ ModuleCat.extendScalars.{u, u, u} f) :=
  have (X : C) : Projective (ω.obj X) := inferInstance
  ω.toFunctor.preservesFiniteLimits_and_preservesFiniteColimits_comp_of_projective _

variable (C) in
/-- **Base change** of fiber functors along a morphism `f : R →ₐ[k] S` of commutative `k`-algebras:
`ω` is sent to `X ↦ S ⊗[R] ω X`. No flatness of `f` is needed. -/
-- Exposed so that the objects `(baseChange C (g.comp f)).obj ω` and
-- `(baseChange C g).obj ((baseChange C f).obj ω)` have computable values in statements.
@[expose] noncomputable def baseChange (f : R →ₐ[k] S) :
    FiberFunctor k C R ⥤ FiberFunctor k C S where
  obj ω :=
    { toBraidedFunctor := ω.toBraidedFunctor.comp <|
        (.of (ModuleCat.extendScalars.{u, u, u} (f : R →+* S)))
      linear := ⟨fun φ c ↦ by
        -- `k` acts on the morphisms of `ModuleCat S` through `algebraMap k S`, by definition.
        have h {M N : ModuleCat.{u} S} (g : M ⟶ N) : c • g = algebraMap k S c • g := rfl
        rw [h, Functor.comp_map, Functor.comp_map, ω.map_smul, ModuleCat.extendScalars_map_smul,
          RingHom.coe_coe, f.commutes]⟩
      preservesFiniteLimits := by exact (ω.exact_comp_extendScalars _).1
      preservesFiniteColimits := by exact (ω.exact_comp_extendScalars _).2
      finite X := ModuleCat.finite_extendScalars_obj (f : R →+* S) (ω.obj X)
      projective X := ModuleCat.projective_extendScalars_obj (f : R →+* S) (ω.obj X) }
  map u := InducedCategory.homMk <|
    (BraidedFunctor.whiskeringRight C
      (.of (ModuleCat.extendScalars.{u, u, u} (f : R →+* S)))).map u.hom

/-- The underlying braided functor of a base change is the composite with extension of scalars. -/
@[simp]
theorem baseChange_obj_toBraidedFunctor (f : R →ₐ[k] S) (ω : FiberFunctor k C R) :
    ((baseChange C f).obj ω).toBraidedFunctor =
      ω.toBraidedFunctor.comp (.of (ModuleCat.extendScalars.{u, u, u} (f : R →+* S))) :=
  rfl

/-- Base change acts on a morphism of fiber functors by extending the scalars of its components. -/
@[simp]
theorem baseChange_map_hom_hom_app (f : R →ₐ[k] S) {ω ω' : FiberFunctor k C R} (u : ω ⟶ ω')
    (X : C) : ((baseChange C f).map u).hom.hom.app X =
      (ModuleCat.extendScalars.{u, u, u} (f : R →+* S)).map (u.hom.hom.app X) :=
  (rfl)

/-- The component of `baseChangeId` at a fiber functor. -/
private noncomputable def baseChangeIdApp (ω : FiberFunctor k C R) :
    (baseChange C (AlgHom.id k R)).obj ω ≅ ω :=
  InducedCategory.isoMk <|
    (BraidedFunctor.whiskeringLeft ω.toBraidedFunctor _).mapIso
      (BraidedFunctor.isoMk (F := .of (ModuleCat.extendScalars.{u, u, u} (AlgHom.id k R : R →+* R)))
        (G := .id _) (ModuleCat.extendScalarsId' (AlgHom.id_toRingHom k R))) ≪≫
      BraidedFunctor.rightUnitor ω.toBraidedFunctor

private theorem baseChangeIdApp_hom_hom_hom_app (ω : FiberFunctor k C R) (X : C) :
    (baseChangeIdApp ω).hom.hom.hom.app X =
      (ModuleCat.extendScalarsId' (AlgHom.id_toRingHom k R)).hom.app (ω.obj X) := by
  -- The source and target of `baseChangeIdApp ω` are composites of braided functors only by
  -- unfolding `baseChange`, so `simp` cannot use the projection lemmas. By definition the left side
  -- is a component of `extendScalarsId'` followed by one of the right unitor, an identity.
  exact Category.comp_id _

/-- The component of `baseChangeComp` at a fiber functor. -/
private noncomputable def baseChangeCompApp (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (ω : FiberFunctor k C R) :
    (baseChange C (g.comp f)).obj ω ≅ (baseChange C g).obj ((baseChange C f).obj ω) :=
  InducedCategory.isoMk <|
    (BraidedFunctor.whiskeringLeft ω.toBraidedFunctor _).mapIso
      (BraidedFunctor.isoMk (F := .of (ModuleCat.extendScalars.{u, u, u} (g.comp f : R →+* T)))
        (G := (BraidedFunctor.of (ModuleCat.extendScalars.{u, u, u} (f : R →+* S))).comp
          (.of (ModuleCat.extendScalars.{u, u, u} (g : S →+* T))))
        (ModuleCat.extendScalarsComp' (f : R →+* S) (g : S →+* T) _
          (AlgHom.comp_toRingHom g f))) ≪≫
      (BraidedFunctor.associator ω.toBraidedFunctor
        (.of (ModuleCat.extendScalars.{u, u, u} (f : R →+* S)))
        (.of (ModuleCat.extendScalars.{u, u, u} (g : S →+* T)))).symm

private theorem baseChangeCompApp_hom_hom_hom_app (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (ω : FiberFunctor k C R) (X : C) :
    (baseChangeCompApp f g ω).hom.hom.hom.app X =
      (ModuleCat.extendScalarsComp' (f : R →+* S) (g : S →+* T) _
        (AlgHom.comp_toRingHom g f)).hom.app (ω.obj X) := by
  -- As for `baseChangeIdApp`, `simp` cannot use the projection lemmas. By definition the left side
  -- is a component of `extendScalarsComp'` followed by one of an associator, an identity.
  exact Category.comp_id _

variable (k C R) in
/-- Base change along the identity of `R` is isomorphic to the identity functor, by
`1 ⊗ m ↦ m`. -/
noncomputable def baseChangeId : baseChange C (AlgHom.id k R) ≅ 𝟭 (FiberFunctor k C R) :=
  NatIso.ofComponents baseChangeIdApp fun u ↦ hom_ext <| NatTrans.ext <| funext fun X ↦ by
    simp only [comp_hom, BraidedFunctor.comp_hom, NatTrans.comp_app, baseChange_map_hom_hom_app,
      baseChangeIdApp_hom_hom_hom_app]
    exact (ModuleCat.extendScalarsId' (AlgHom.id_toRingHom k R)).hom.naturality (u.hom.hom.app X)

variable (C) in
/-- Base change along a composite is isomorphic to the composite of the base changes, by
`1 ⊗ m ↦ 1 ⊗ (1 ⊗ m)`. -/
noncomputable def baseChangeComp (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    baseChange C (g.comp f) ≅ baseChange C f ⋙ baseChange C g :=
  NatIso.ofComponents (baseChangeCompApp f g) fun u ↦ hom_ext <| NatTrans.ext <| funext fun X ↦ by
    simp only [comp_hom, BraidedFunctor.comp_hom, NatTrans.comp_app, baseChange_map_hom_hom_app,
      baseChangeCompApp_hom_hom_hom_app, Functor.comp_map]
    exact (ModuleCat.extendScalarsComp' (f : R →+* S) (g : S →+* T) _
      (AlgHom.comp_toRingHom g f)).hom.naturality (u.hom.hom.app X)

/-- The components of `baseChangeId` are those of the unit isomorphism of extension of scalars. -/
@[simp]
theorem baseChangeId_hom_app_hom_hom_app (ω : FiberFunctor k C R) (X : C) :
    ((baseChangeId k C R).hom.app ω).hom.hom.app X =
      (ModuleCat.extendScalarsId' (AlgHom.id_toRingHom k R)).hom.app (ω.obj X) := by
  simp only [baseChangeId, NatIso.ofComponents_hom_app]
  exact baseChangeIdApp_hom_hom_hom_app ω X

/-- The components of `baseChangeComp` are those of the composition isomorphism of extension of
scalars. -/
@[simp]
theorem baseChangeComp_hom_app_hom_hom_app (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (ω : FiberFunctor k C R) (X : C) :
    ((baseChangeComp C f g).hom.app ω).hom.hom.app X =
      (ModuleCat.extendScalarsComp' (f : R →+* S) (g : S →+* T) _
        (AlgHom.comp_toRingHom g f)).hom.app (ω.obj X) := by
  simp only [baseChangeComp, NatIso.ofComponents_hom_app]
  exact baseChangeCompApp_hom_hom_hom_app f g ω X

/-- The components of the inverse of `baseChangeId`. -/
@[simp]
theorem baseChangeId_inv_app_hom_hom_app (ω : FiberFunctor k C R) (X : C) :
    ((baseChangeId k C R).inv.app ω).hom.hom.app X =
      (ModuleCat.extendScalarsId' (AlgHom.id_toRingHom k R)).inv.app (ω.obj X) := by
  simp only [baseChangeId, NatIso.ofComponents_inv_app]
  -- As in `baseChangeIdApp_hom_hom_hom_app`, with the identity component of the unitor first.
  exact Category.id_comp _

/-- The components of the inverse of `baseChangeComp`. -/
@[simp]
theorem baseChangeComp_inv_app_hom_hom_app (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (ω : FiberFunctor k C R) (X : C) :
    ((baseChangeComp C f g).inv.app ω).hom.hom.app X =
      (ModuleCat.extendScalarsComp' (f : R →+* S) (g : S →+* T) _
        (AlgHom.comp_toRingHom g f)).inv.app (ω.obj X) := by
  simp only [baseChangeComp, NatIso.ofComponents_inv_app]
  -- As in `baseChangeCompApp_hom_hom_hom_app`, with the identity component of the associator first.
  exact Category.id_comp _

/-- The composition isomorphisms of base change are associative. -/
@[reassoc]
theorem baseChangeComp_assoc (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : T →ₐ[k] U)
    (ω : FiberFunctor k C R) :
    (baseChangeComp C (g.comp f) h).hom.app ω ≫
        (baseChange C h).map ((baseChangeComp C f g).hom.app ω) =
      (baseChangeComp C f (h.comp g)).hom.app ω ≫
        (baseChangeComp C g h).hom.app ((baseChange C f).obj ω) := by
  refine hom_ext <| NatTrans.ext <| funext fun X ↦ ?_
  simp only [comp_hom, BraidedFunctor.comp_hom, NatTrans.comp_app, baseChange_map_hom_hom_app,
    baseChangeComp_hom_app_hom_hom_app]
  have key := NatTrans.congr_app (ModuleCat.extendScalarsComp'_assoc (f : R →+* S) (g : S →+* T)
    (g.comp f : R →+* T) (AlgHom.comp_toRingHom g f) (h : T →+* U) (h.comp g : S →+* U)
    (h.comp (g.comp f) : R →+* U) (AlgHom.comp_toRingHom h _) (AlgHom.comp_toRingHom h g)
    (AlgHom.comp_toRingHom (h.comp g) f)) (ω.obj X)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id] at key
  exact key

/-- Left unit coherence: the composition isomorphism for `AlgHom.id k R` and `f`, followed by the
base change along `f` of the unit isomorphism, is the identity. -/
@[reassoc]
theorem baseChangeComp_id_comp (f : R →ₐ[k] S) (ω : FiberFunctor k C R) :
    (baseChangeComp C (AlgHom.id k R) f).hom.app ω ≫
        (baseChange C f).map ((baseChangeId k C R).hom.app ω) = 𝟙 _ := by
  refine hom_ext <| NatTrans.ext <| funext fun X ↦ ?_
  simp only [comp_hom, BraidedFunctor.comp_hom, NatTrans.comp_app, baseChange_map_hom_hom_app,
    baseChangeComp_hom_app_hom_hom_app, baseChangeId_hom_app_hom_hom_app]
  simpa using NatTrans.congr_app (ModuleCat.extendScalarsComp'_hom_id_comp (f : R →+* S)
    (AlgHom.id_toRingHom k R) (AlgHom.comp_toRingHom f (AlgHom.id k R))) (ω.obj X)

/-- Right unit coherence: the composition isomorphism for `f` and `AlgHom.id k S`, followed by the
unit isomorphism at the base change of `ω`, is the identity. -/
@[reassoc]
theorem baseChangeComp_comp_id (f : R →ₐ[k] S) (ω : FiberFunctor k C R) :
    (baseChangeComp C f (AlgHom.id k S)).hom.app ω ≫
        (baseChangeId k C S).hom.app ((baseChange C f).obj ω) = 𝟙 _ := by
  refine hom_ext <| NatTrans.ext <| funext fun X ↦ ?_
  simp only [comp_hom, BraidedFunctor.comp_hom, NatTrans.comp_app,
    baseChangeComp_hom_app_hom_hom_app, baseChangeId_hom_app_hom_hom_app]
  simpa using NatTrans.congr_app (ModuleCat.extendScalarsComp'_hom_comp_id (f : R →+* S)
    (AlgHom.id_toRingHom k S) (AlgHom.comp_toRingHom (AlgHom.id k S) f)) (ω.obj X)

/-- Cancel two isomorphisms on the right of an equation between composites. -/
private theorem comp_comp_inv_inv {D : Type*} [Category* D] {V W X Y : D} {a : V ⟶ W} {b : W ⟶ X}
    {c : V ≅ Y} {d : Y ≅ X} (h : a ≫ b = c.hom ≫ d.hom) : a ≫ b ≫ d.inv ≫ c.inv = 𝟙 _ := by
  rw [reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

variable (k C) in
/-- **Fiber functors form a pseudofunctor**: a commutative `k`-algebra `R` is sent to the category
of fiber functors on `C` over `R`, and a morphism of algebras to base change along it, with the
unit and composition isomorphisms `baseChangeId` and `baseChangeComp`. -/
@[expose, simps! obj map mapId mapComp]
noncomputable def pseudofunctor : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat :=
  LocallyDiscrete.mkPseudofunctor (fun R ↦ Cat.of (FiberFunctor k C R))
    (fun f ↦ (baseChange C f.hom).toCatHom)
    (fun R ↦ Cat.Hom.isoMk (baseChangeId k C R))
    (fun f g ↦ Cat.Hom.isoMk (baseChangeComp C f.hom g.hom))
    -- In each coherence, `eqToHom` is an identity by definition: it relates base changes along
    -- composites of algebra morphisms that agree by `rfl`, such as `(h.comp g).comp f` and
    -- `h.comp (g.comp f)`. These types also keep `rw` from using the coherences of `baseChange`.
    (fun f g h ↦ by
      ext ω : 3
      simp only [CommAlgCat.hom_comp, Functor.toCatHom_toFunctor, Cat.Hom.isoMk_hom,
        Cat.Hom.isoMk_inv, Cat.Hom.toNatTrans_comp, Cat.Hom.comp_toFunctor,
        NatTrans.toCatHom₂_toNatTrans, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
        Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
      exact comp_comp_inv_inv (c := (baseChangeComp C f.hom (h.hom.comp g.hom)).app ω)
        (d := (baseChangeComp C g.hom h.hom).app ((baseChange C f.hom).obj ω))
        (baseChangeComp_assoc f.hom g.hom h.hom ω))
    (fun f ↦ by
      ext ω : 3
      simp only [CommAlgCat.hom_id, Functor.toCatHom_toFunctor, Cat.Hom.isoMk_hom,
        Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, NatTrans.toCatHom₂_toNatTrans,
        Cat.leftUnitor_hom_toNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.leftUnitor_hom_app]
      exact baseChangeComp_id_comp f.hom ω)
    (fun f ↦ by
      ext ω : 3
      simp only [CommAlgCat.hom_id, Functor.toCatHom_toFunctor, Cat.Hom.isoMk_hom,
        Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, NatTrans.toCatHom₂_toNatTrans,
        Cat.rightUnitor_hom_toNatTrans, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.rightUnitor_hom_app]
      exact baseChangeComp_comp_id f.hom ω)

/-- Scalar extension `V ↦ R ⊗[k] V` is a fiber functor on finite-dimensional vector spaces over
every commutative `k`-algebra `R`. -/
noncomputable example {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] :
    FiberFunctor k (FGModuleCat.{u} k) R :=
  (baseChange _ (Algebra.ofId k R)).obj (ofFGModuleCat (𝟭 _))

end TauCeti.FiberFunctor
