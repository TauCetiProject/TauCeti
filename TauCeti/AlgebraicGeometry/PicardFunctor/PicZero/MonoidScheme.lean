/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The translation-invariant rigidified Picard functor of a monoid scheme

Let `G` be a monoid scheme over `S`, rigidified along its unit section `e`. For a scheme `T` over
`S`, the rigidified Picard functor sends `T` to the group of classes of line bundles on
`G_T = T ×_S G` rigidified along `e_T`. This file defines its subfunctor `Pic⁰`: a rigidified
class `ξ` lies in `Pic⁰(T)` when, for every point `t : Spec Ω ⟶ T` with values in an algebraically
closed field, the restriction `ξ_t` of `ξ` to the geometric fibre `G_t = Spec Ω ×_S G` has trivial
normalized Mumford class `m^*ξ_t ⊗ p₁^*ξ_t⁻¹ ⊗ p₂^*ξ_t⁻¹ ⊗ π^*e^*ξ_t` on `G_t ×_Ω G_t`.
Restricting this class to `G_t × {x}` shows that such `ξ_t` is invariant under translation by every
`Ω`-point `x` of `G_t`, `t_x^*ξ_t ≅ ξ_t`; for an abelian variety the converse is the seesaw
theorem. No condition is imposed on `ξ` over `T` beyond its geometric fibres, so infinitesimal
deformations of trivial classes over nonreduced `T` are kept.

For an abelian variety `A` over an algebraically closed field, the line bundles with trivial
Mumford class are exactly those in the identity component of the Picard scheme
(Mumford, *Abelian Varieties*, §8 and §13). So for an abelian scheme `A/S` this is the
functor `Pic⁰_{A/S}` of rigidified line bundles lying fibrewise in the identity component, which
the dual abelian scheme represents; that comparison with the identity component of a represented
Picard scheme is not proved here.

The definition is stable under pullback, so `Pic⁰` is a presheaf of commutative groups with an
inclusion into the rigidified Picard functor, a monomorphism injective on every test scheme, and
a universal property for morphisms landing in it. At a geometric point `g : Spec Ω ⟶ S` its
value is exactly the kernel of the Mumford class of the fibre
(`mem_rigidifiedPicardZeroSubgroup_mk_iff`): the condition at all
other points with values in algebraically closed fields follows from the one at `g`, because
the Mumford class commutes with restriction to fibres. Formation of `Pic⁰` commutes with
arbitrary base change `S' ⟶ S` (`rigidifiedPicardZeroFunctorBaseChangeIso`).

## Main declarations

* `TauCeti.GroupScheme.rigidifiedPicardZeroSubgroup`: the subgroup of rigidified classes on
  `G_T` whose restrictions to all geometric fibres have trivial Mumford class;
* `TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`: these subgroups as a presheaf of
  commutative groups, with inclusion `TauCeti.GroupScheme.rigidifiedPicardZeroFunctorι` and
  lifts `TauCeti.GroupScheme.rigidifiedPicardZeroFunctor.lift`;
* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_mk_iff`: over a geometric point of the
  base, membership is triviality of the Mumford class;
* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mem`: membership over
  `T` can be checked after pullback to the geometric points of `T`;
* `TauCeti.GroupScheme.rigidifiedPicardZeroFunctorBaseChangeIso`: base change of `Pic⁰`, the
  restriction of `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorBaseChangeIso`.

## References

* D. Mumford, *Abelian Varieties*, §8 (the group `Pic⁰` of translation-invariant line bundles)
  and §13 (its identification with the identity component of the Picard scheme).
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.5.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- **The translation-invariant rigidified classes.** For a scheme `T` over `S`, the subgroup of
classes of line bundles on `G_T = T ×_S G` rigidified along the unit section whose restriction to
every geometric fibre `Spec Ω ×_S G`, for `t : Spec Ω ⟶ T` with `Ω` algebraically closed, has
trivial Mumford class. For an abelian scheme these are the rigidified classes lying fibrewise in
`Pic⁰`. -/
def rigidifiedPicardZeroSubgroup (T : Over S) :
    Subgroup (RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) where
  carrier := {a | ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
    mumfordClass (Over.mk (pullback.fst (t ≫ T.hom) G.hom))
      (LineBundleClass.pullback (fiberToBaseChange G.hom t)
        (RigidifiedLineBundleClass.toLineBundleClass a)) = 1}
  one_mem' _ _ _ _ := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_one, LineBundleClass.pullback_one, map_one]
  mul_mem' ha hb Ω _ _ t := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_mul, LineBundleClass.pullback_mul, map_mul,
      ha Ω t, hb Ω t, _root_.mul_one]
  inv_mem' ha Ω _ _ t := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_inv, LineBundleClass.pullback_inv, map_inv,
      ha Ω t, inv_one]

/-- A rigidified class lies in `Pic⁰` exactly when its restriction to every geometric fibre has
trivial Mumford class. -/
lemma mem_rigidifiedPicardZeroSubgroup_iff {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    a ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
        mumfordClass (Over.mk (pullback.fst (t ≫ T.hom) G.hom))
          (LineBundleClass.pullback (fiberToBaseChange G.hom t)
            (RigidifiedLineBundleClass.toLineBundleClass a)) = 1 :=
  Iff.rfl

/-- A rigidified class on `G_T` whose Mumford class on `G_T ×_T G_T` is trivial lies in `Pic⁰`:
the Mumford class of its restriction to each geometric fibre is the restriction of its Mumford
class. -/
lemma mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : mumfordClass (Over.mk (pullback.fst T.hom G.hom))
      (RigidifiedLineBundleClass.toLineBundleClass a) = 1) :
    a ∈ rigidifiedPicardZeroSubgroup G T := fun _ _ _ t ↦ by
  rw [← pullback_map_mumfordClass_baseChange, ha, LineBundleClass.pullback_one]

/-- **`Pic⁰` at a geometric point.** Over a point `g : Spec Ω ⟶ S` with values in an
algebraically closed field, a rigidified class on the fibre `Spec Ω ×_S G` lies in `Pic⁰` exactly
when its Mumford class is trivial: the conditions at the other geometric points of `Spec Ω` follow
by restriction. -/
@[simp]
theorem mem_rigidifiedPicardZeroSubgroup_mk_iff {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (g : Spec (.of Ω) ⟶ S)
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))) :
    a ∈ rigidifiedPicardZeroSubgroup G (Over.mk g) ↔
      mumfordClass (Over.mk (pullback.fst g G.hom))
        (RigidifiedLineBundleClass.toLineBundleClass a) = 1 := by
  refine ⟨fun ha ↦ ?_, mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G (T := Over.mk g)⟩
  · have h := ha Ω (𝟙 (Over.mk g).left)
    rwa [fiberToBaseChange_id, mumfordClass_pullback_congrHom_eq_one_iff] at h

/-- **Fibres of a pulled-back class.** Let `φ : T' ⟶ T` be a morphism of test schemes and
`t : P ⟶ T'` a point with values in a scheme `P`. The fibre of `G_{T'}` over `t` is the fibre of
`G_T` over `φ(t)`, and the restriction to it of the pullback along `φ` of a rigidified class `a` on
`G_T` has trivial Mumford class exactly when the restriction of `a` does. -/
lemma mumfordClass_fiber_pullback_eq_one_iff {T T' : Over S} (φ : T' ⟶ T) {P : Scheme.{u}}
    (t : P ⟶ T'.left)
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) :
    mumfordClass (Over.mk (pullback.fst (t ≫ T'.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom t)
          (RigidifiedLineBundleClass.toLineBundleClass (RigidifiedLineBundleClass.pullback
            (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ φ) a))) = 1 ↔
      mumfordClass (Over.mk (pullback.fst ((t ≫ φ.left) ≫ T.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (t ≫ φ.left))
          (RigidifiedLineBundleClass.toLineBundleClass a)) = 1 := by
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, LineBundleClass.pullback_comp,
    fiberToBaseChange_comp_baseChangeMap, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_congrHom_eq_one_iff]

/-- Pullback along a morphism of test schemes preserves `Pic⁰`. -/
lemma pullback_mem_rigidifiedPicardZeroSubgroup {T T' : Over S} (φ : T' ⟶ T)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T) :
    RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ φ) a ∈
      rigidifiedPicardZeroSubgroup G T' :=
  (mem_rigidifiedPicardZeroSubgroup_iff G).mpr fun Ω _ _ t' ↦
    (mumfordClass_fiber_pullback_eq_one_iff G φ t' a).mpr <|
      (mem_rigidifiedPicardZeroSubgroup_iff G).mp ha Ω (t' ≫ φ.left)

/-- **`Pic⁰` is determined at geometric points.** A rigidified class on `G_T` lies in `Pic⁰(T)`
exactly when its pullback along every geometric point `t : Spec Ω ⟶ T`, seen as a morphism of test
schemes, lies in `Pic⁰(Spec Ω)`. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mem {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    a ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
        RigidifiedLineBundleClass.pullback
            (baseChangeSection_comp_baseChangeMap G.hom η[G].left _
              (Over.homMk t : Over.mk (t ≫ T.hom) ⟶ T)) a ∈
          rigidifiedPicardZeroSubgroup G (Over.mk (t ≫ T.hom)) := by
  refine ⟨fun ha Ω _ _ t ↦ pullback_mem_rigidifiedPicardZeroSubgroup G _ ha, fun ha ↦
    (mem_rigidifiedPicardZeroSubgroup_iff G).mpr fun Ω _ _ t ↦ ?_⟩
  -- the inclusion of the fibre over `t` is the base change to `G` of `t` as a morphism over `S`
  have ht : baseChangeMap G.hom (Over.homMk t : Over.mk (t ≫ T.hom) ⟶ T) =
      fiberToBaseChange G.hom t := by
    apply pullback.hom_ext <;> simp
  have h := (mem_rigidifiedPicardZeroSubgroup_mk_iff G (t ≫ T.hom) _).mp (ha Ω t)
  rwa [RigidifiedLineBundleClass.toLineBundleClass_pullback, ht] at h

/-- **The translation-invariant rigidified Picard functor** `Pic⁰` of a monoid scheme. It sends a
scheme `T` over `S` to the group of rigidified line-bundle classes on `G_T` whose restrictions to
all geometric fibres have trivial Mumford class, and a morphism of test schemes to pullback. -/
def rigidifiedPicardZeroFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (rigidifiedPicardZeroSubgroup G T.unop)
  map φ := CommGrpCat.ofHom <|
    ((RigidifiedLineBundleClass.pullbackHom
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ φ.unop)).comp
        (rigidifiedPicardZeroSubgroup G _).subtype).codRestrict _ fun a ↦ by
          simpa only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
            RigidifiedLineBundleClass.pullbackHom_apply] using
            pullback_mem_rigidifiedPicardZeroSubgroup G φ.unop a.property
  map_id T := by
    ext a
    simpa using RigidifiedLineBundleClass.pullback_id (by simp) (by simp) _ a.val
  map_comp φ ψ := by
    ext a
    simp only [CommGrpCat.hom_comp, CommGrpCat.hom_ofHom, MonoidHom.coe_comp,
      Function.comp_apply, MonoidHom.codRestrict_apply, Subgroup.coe_subtype,
      RigidifiedLineBundleClass.pullbackHom_apply]
    refine (RigidifiedLineBundleClass.pullback_comp ?_ (by simp) _ _ _ a.val).symm
    rw [unop_comp, baseChangeMap_comp]

/-- The value of `Pic⁰` at `T` is the subgroup of translation-invariant rigidified classes. -/
lemma rigidifiedPicardZeroFunctor_obj (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardZeroFunctor G).obj T =
      CommGrpCat.of (rigidifiedPicardZeroSubgroup G T.unop) :=
  (rfl)

/-- A translation-invariant rigidified class regarded as a section of `Pic⁰`. -/
def rigidifiedPicardZeroFunctor.mk {T : (Over S)ᵒᵖ}
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctor G).obj T :=
  ⟨a, ha⟩

/-- `Pic⁰` acts on sections by pullback of rigidified classes. -/
@[simp]
lemma rigidifiedPicardZeroFunctor_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctor G).map φ (rigidifiedPicardZeroFunctor.mk G a ha) =
      rigidifiedPicardZeroFunctor.mk G
        (RigidifiedLineBundleClass.pullback
          (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ φ.unop) a)
        (pullback_mem_rigidifiedPicardZeroSubgroup G φ.unop ha) :=
  Subtype.ext (RigidifiedLineBundleClass.pullbackHom_apply _ a)

/-- The inclusion of `Pic⁰` into the rigidified Picard functor. -/
def rigidifiedPicardZeroFunctorι :
    rigidifiedPicardZeroFunctor G ⟶
      rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) where
  app T := CommGrpCat.ofHom (rigidifiedPicardZeroSubgroup G T.unop).subtype

/-- The inclusion of `Pic⁰` forgets the proof of translation invariance. -/
@[simp]
lemma rigidifiedPicardZeroFunctorι_app_mk {T : (Over S)ᵒᵖ}
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctorι G).app T (rigidifiedPicardZeroFunctor.mk G a ha) = a :=
  (rfl)

/-- The inclusion of `Pic⁰` is injective on every test scheme. -/
lemma rigidifiedPicardZeroFunctorι_app_injective (T : (Over S)ᵒᵖ) :
    Function.Injective ((rigidifiedPicardZeroFunctorι G).app T) :=
  Subtype.val_injective

/-- A section of `Pic⁰` over `T` is determined by its line-bundle class on `T ×_S G`. -/
lemma toLineBundleClass_rigidifiedPicardZeroFunctorι_app_injective (T : (Over S)ᵒᵖ) :
    Function.Injective fun x : (rigidifiedPicardZeroFunctor G).obj T ↦
      RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app T x) :=
  -- The value of the rigidified Picard functor at `T` unfolds to rigidified classes on `T ×_S G`.
  (RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop)).comp
    (rigidifiedPicardZeroFunctorι_app_injective G T)

/-- A natural map `φ` from the points of `H` to `Pic⁰` is compatible with pullback: the pullback of
`φ(a)` along `b : T' ⟶ T` is the value of `φ` at the point `b ≫ a`. -/
lemma rigidifiedPicardZeroFunctor_map_app {H : Over S}
    (φ : uliftYoneda.{u + 1}.obj H ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat)
    {T T' : Over S} (b : T' ⟶ T) (a : T ⟶ H) :
    (rigidifiedPicardZeroFunctor G).map b.op (φ.app (op T) ⟨a⟩) = φ.app (op T') ⟨b ≫ a⟩ :=
  -- Here `(uliftYoneda.obj H).map b.op ⟨a⟩` unfolds to `⟨b ≫ a⟩`, and the map of the composite with
  -- the forgetful functor to the map of `Pic⁰`.
  (NatTrans.naturality_apply φ b.op ⟨a⟩).symm

/-- The inclusion of `Pic⁰` into the rigidified Picard functor is a monomorphism. -/
instance rigidifiedPicardZeroFunctorι_mono : Mono (rigidifiedPicardZeroFunctorι G) :=
  suffices ∀ T, Mono ((rigidifiedPicardZeroFunctorι G).app T) from NatTrans.mono_of_mono_app _
  fun T ↦ ConcreteCategory.mono_of_injective _ (rigidifiedPicardZeroFunctorι_app_injective G T)

/-- The image of a section of `Pic⁰` is translation-invariant. -/
lemma rigidifiedPicardZeroFunctorι_app_mem {T : (Over S)ᵒᵖ}
    (a : (rigidifiedPicardZeroFunctor G).obj T) :
    (rigidifiedPicardZeroFunctorι G).app T a ∈ rigidifiedPicardZeroSubgroup G T.unop :=
  a.property

/-- Lift a morphism into the rigidified Picard functor (restricted along `H`) whose sections are
all translation-invariant to a morphism into `Pic⁰`. -/
def rigidifiedPicardZeroFunctor.lift {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}}
    (α : F ⟶ H ⋙ rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    (hα : ∀ T c, α.app T c ∈ rigidifiedPicardZeroSubgroup G (H.obj T).unop) :
    F ⟶ H ⋙ rigidifiedPicardZeroFunctor G where
  app T := CommGrpCat.ofHom ((α.app T).hom.codRestrict _ (hα T))
  naturality _ _ φ := CommGrpCat.ext fun c ↦ Subtype.ext <|
    NatTrans.naturality_apply α φ c

/-- The lift of `α` followed by the inclusion of `Pic⁰` is `α`. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctor.lift_comp_ι {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}}
    (α : F ⟶ H ⋙ rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    (hα : ∀ T c, α.app T c ∈ rigidifiedPicardZeroSubgroup G (H.obj T).unop) :
    rigidifiedPicardZeroFunctor.lift G α hα ≫
        Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G) = α :=
  (rfl)

/-- Two morphisms into `Pic⁰` (restricted along `H`) are equal once they agree after the
inclusion into the rigidified Picard functor. -/
@[ext]
lemma rigidifiedPicardZeroFunctor.hom_ext {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}} {α β : F ⟶ H ⋙ rigidifiedPicardZeroFunctor G}
    (h : α ≫ Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G) =
      β ≫ Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G)) : α = β :=
  NatTrans.ext <| funext fun T ↦ CommGrpCat.hom_ext <| MonoidHom.ext fun c ↦
    rigidifiedPicardZeroFunctorι_app_injective G (H.obj T)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h T) c)

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

/-- The fibre over `t` of the base change of `G_{S'}` to `T` is the fibre over `t` of the base
change of `G` to `T`, regarded over `S`, and triviality of Mumford classes corresponds. -/
private lemma mumfordClass_fiber_baseChange_eq_one_iff {T : Over S'} {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ T.left)
    (c : LineBundleClass (pullback T.hom (Over.mk (pullback.fst g G.hom)).hom)) :
    mumfordClass (Over.mk (pullback.fst (t ≫ ((Over.map g).obj T).hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (T := (Over.map g).obj T) t)
          (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom T.hom).inv c)) = 1 ↔
      mumfordClass
          (Over.mk (pullback.fst (t ≫ T.hom) (Over.mk (pullback.fst g G.hom)).hom))
        (LineBundleClass.pullback (fiberToBaseChange (Over.mk (pullback.fst g G.hom)).hom t) c) =
        1 := by
  rw [LineBundleClass.pullback_comp, fiberToBaseChange_comp_pullbackRightPullbackFstIso_inv,
    ← LineBundleClass.pullback_comp, mumfordClass_pullback_congrHom_eq_one_iff,
    ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff]
  -- The shared lemma names the projection `pullback.fst g G.hom` rather than its `Over.mk`.
  exact Iff.rfl

/-- **`Pic⁰` commutes with base change.** For a scheme `T` over `S'`, pullback along
`T ×_S G ≅ T ×_{S'} G_{S'}` identifies the rigidified classes on the base change of
`G_{S'} = S' ×_S G` to `T` with those on the base change of `G` to `T` regarded over `S`
(`rigidifiedPicardFunctorBaseChangeIso`). A class is translation-invariant on the geometric
fibres of `G_{S'}` exactly when its image is so on those of `G`. -/
theorem pullback_mem_rigidifiedPicardZeroSubgroup_map_iff (T : Over S')
    (a : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g G.hom)
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)) T)) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullbackRightPullbackFstIso_inv
        G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) g T) a ∈
        rigidifiedPicardZeroSubgroup G ((Over.map g).obj T) ↔
      a ∈ rigidifiedPicardZeroSubgroup (Over.mk (pullback.fst g G.hom)) T := by
  -- The two subgroups live on the same carrier only up to unfolding the unit section of the
  -- base change, so the membership conditions are compared by `exact` rather than `rw`.
  refine (mem_rigidifiedPicardZeroSubgroup_iff G).trans (Iff.trans ?_
    (mem_rigidifiedPicardZeroSubgroup_iff _).symm)
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  exact (Iff.of_eq (congrArg
    (fun c ↦ mumfordClass (Over.mk (pullback.fst (t ≫ ((Over.map g).obj T).hom) G.hom))
      (LineBundleClass.pullback (fiberToBaseChange G.hom (T := (Over.map g).obj T) t) c) = 1)
    (RigidifiedLineBundleClass.toLineBundleClass_pullback _ a))).trans
      (mumfordClass_fiber_baseChange_eq_one_iff G g t _)

/-- The base-change comparison of rigidified Picard functors carries `Pic⁰` into `Pic⁰`. -/
private lemma rigidifiedPicardFunctorBaseChangeIso_hom_app_mem {T : (Over S')ᵒᵖ}
    (c : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj T) :
    (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).hom.app T
        ((rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app T c) ∈
      rigidifiedPicardZeroSubgroup G ((Over.map g).obj T.unop) := by
  have hb := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) T
    ((rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app T c)
  exact hb ▸ (pullback_mem_rigidifiedPicardZeroSubgroup_map_iff G g T.unop _).mpr
    (rigidifiedPicardZeroFunctorι_app_mem _ c)

/-- The inverse base-change comparison of rigidified Picard functors carries `Pic⁰` into
`Pic⁰`. -/
private lemma rigidifiedPicardFunctorBaseChangeIso_inv_app_mem {T : (Over S')ᵒᵖ}
    (c : ((Over.map g).op ⋙ rigidifiedPicardZeroFunctor G).obj T) :
    (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).inv.app T
        ((rigidifiedPicardZeroFunctorι G).app ((Over.map g).op.obj T) c) ∈
      rigidifiedPicardZeroSubgroup (Over.mk (pullback.fst g G.hom)) T.unop := by
  let e := rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom)
  let x := (rigidifiedPicardZeroFunctorι G).app ((Over.map g).op.obj T) c
  have hb := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) T (e.inv.app T x)
  rw [Iso.inv_hom_id_app_apply] at hb
  exact (pullback_mem_rigidifiedPicardZeroSubgroup_map_iff G g T.unop _).mp
    (hb ▸ rigidifiedPicardZeroFunctorι_app_mem G c)

/-- **Base change of `Pic⁰`.** For `g : S' ⟶ S`, the translation-invariant rigidified Picard
functor of the base change `G_{S'} = S' ×_S G` is that of `G` restricted to schemes over `S'`
along `Over.map g`. It is the restriction of `rigidifiedPicardFunctorBaseChangeIso`
(`rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι`). -/
def rigidifiedPicardZeroFunctorBaseChangeIso :
    rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ≅
      (Over.map g).op ⋙ rigidifiedPicardZeroFunctor G where
  hom := rigidifiedPicardZeroFunctor.lift G (H := (Over.map g).op)
    (rigidifiedPicardZeroFunctorι _ ≫ (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).hom)
    fun _ c ↦ rigidifiedPicardFunctorBaseChangeIso_hom_app_mem G g c
  inv := rigidifiedPicardZeroFunctor.lift _ (H := 𝟭 _)
    (Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) ≫
      (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).inv)
    fun _ c ↦ rigidifiedPicardFunctorBaseChangeIso_inv_app_mem G g c
  hom_inv_id := by
    apply rigidifiedPicardZeroFunctor.hom_ext (Over.mk (pullback.fst g G.hom)) (H := 𝟭 _)
    ext T c
    exact (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).hom_inv_id_app_apply T _
  inv_hom_id := by
    apply rigidifiedPicardZeroFunctor.hom_ext G (H := (Over.map g).op)
    ext T c
    exact (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).inv_hom_id_app_apply T _

/-- `rigidifiedPicardZeroFunctorBaseChangeIso` is the restriction of the base-change comparison
`rigidifiedPicardFunctorBaseChangeIso` of the rigidified Picard functors. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι :
    (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom ≫
        Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) =
      rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom)) ≫
        (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
          (η[G].w.trans Over.tensorUnit_hom)).hom :=
  rigidifiedPicardZeroFunctor.lift_comp_ι G _ _

/-- After inclusion in the full rigidified Picard functor, the forward base-change comparison
acts on classes by pullback along the iterated pullback isomorphism. -/
theorem rigidifiedPicardZeroFunctorι_app_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_apply
    {T : Over S'} (c : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj (op T)) :
    (rigidifiedPicardZeroFunctorι G).app (op ((Over.map g).obj T))
      ((rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op T) c) =
      RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_pullbackRightPullbackFstIso_inv G.hom η[G].left
          (η[G].w.trans Over.tensorUnit_hom) g T)
        ((rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app (op T) c) := by
  have hincl := ConcreteCategory.congr_hom
    (NatTrans.congr_app (rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι G g) (op T)) c
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    CommGrpCat.comp_apply, CommGrpCat.comp_apply] at hincl
  exact hincl.trans (rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) (op T) _)

/-- The inverse of `rigidifiedPicardZeroFunctorBaseChangeIso` is the restriction of the inverse of
the base-change comparison `rigidifiedPicardFunctorBaseChangeIso`. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctorBaseChangeIso_inv_comp_ι :
    (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv ≫
        rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom)) =
      Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) ≫
        (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
          (η[G].w.trans Over.tensorUnit_hom)).inv :=
  rigidifiedPicardZeroFunctor.lift_comp_ι _ _ _

end BaseChange

end

end TauCeti.GroupScheme
