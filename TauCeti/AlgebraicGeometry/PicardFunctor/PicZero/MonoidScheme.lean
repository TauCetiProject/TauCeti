/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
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
injective inclusion into the rigidified Picard functor and a universal property for morphisms
landing in it. At a geometric point `g : Spec Ω ⟶ S` its value is exactly the kernel of the
Mumford class of the fibre (`mem_rigidifiedPicardZeroSubgroup_mk_iff`): the condition at all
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

section Fiber

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- Restriction to the fibre over `b ≫ g` of a line-bundle class on the base change of `G`
along `g` commutes with the Mumford class. -/
private lemma pullback_map_mumfordClass_baseChange {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S)
    (b : S₂ ⟶ S₁) (c : LineBundleClass (pullback g G.hom)) :
    LineBundleClass.pullback
        (pullback.map (pullback.fst (b ≫ g) G.hom) (pullback.fst (b ≫ g) G.hom)
          (pullback.fst g G.hom) (pullback.fst g G.hom)
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp))
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp)) b
          (by simp) (by simp))
        (mumfordClass (Over.mk (pullback.fst g G.hom)) c) =
      mumfordClass (Over.mk (pullback.fst (b ≫ g) G.hom))
        (LineBundleClass.pullback
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp)) c) := by
  refine pullback_map_mumfordClass (G := Over.mk (pullback.fst g G.hom))
    (H := Over.mk (pullback.fst (b ≫ g) G.hom)) b _ _ ?_ ?_ c
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext
    · simp
    · simp only [Over.mk_hom, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [baseChangeMonObj_mul_left_snd, baseChangeMonObj_mul_left_snd, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp

/-- Transporting a line-bundle class along the identification of the base changes of `G` along
two equal morphisms does not change whether its Mumford class is trivial. -/
private lemma mumfordClass_pullback_congrHom_eq_one_iff {S' : Scheme.{u}} {g₁ g₂ : S' ⟶ S}
    (h : g₁ = g₂) (c : LineBundleClass (pullback g₂ G.hom)) :
    mumfordClass (Over.mk (pullback.fst g₁ G.hom))
        (LineBundleClass.pullback (pullback.congrHom h rfl).hom c) = 1 ↔
      mumfordClass (Over.mk (pullback.fst g₂ G.hom)) c = 1 := by
  subst h
  have hc : LineBundleClass.pullback (pullback.congrHom (rfl : g₁ = g₁) rfl).hom c = c := by
    rw [pullback.congrHom_hom, pullback.map_id]
    exact LineBundleClass.pullback_id c
  rw [hc]

/-- The fibre over `t` of the base change of `G` along `g` is the base change of `G` along
`t ≫ g`, through `pullbackRightPullbackFstIso`, and this identification preserves triviality of
Mumford classes. -/
private lemma mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff
    {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S) (t : S₂ ⟶ S₁)
    (x : LineBundleClass (pullback t (Over.mk (pullback.fst g G.hom)).hom)) :
    mumfordClass (Over.mk (pullback.fst (t ≫ g) G.hom))
        (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom t).inv x) = 1 ↔
      mumfordClass (Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)) x = 1 := by
  let e : pullback t (Over.mk (pullback.fst g G.hom)).hom ≅ pullback (t ≫ g) G.hom :=
    pullbackRightPullbackFstIso g G.hom t
  have hψ : (Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)).hom ≫ 𝟙 S₂ =
      e.hom ≫ (Over.mk (pullback.fst (t ≫ g) G.hom)).hom := by
    simp [e]
  have hone : η[Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)].left ≫ e.hom =
      𝟙 S₂ ≫ η[Over.mk (pullback.fst (t ≫ g) G.hom)].left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst, Category.id_comp]
      exact (baseChangeMonObj_one_left_fst (G := Over.mk (pullback.fst g G.hom)) t).trans
        (baseChangeMonObj_one_left_fst (t ≫ g)).symm
    · rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd, Category.id_comp]
      have h₁ := baseChangeMonObj_one_left_snd (G := Over.mk (pullback.fst g G.hom)) t
      simp only [Over.mk_hom] at h₁
      rw [reassoc_of% h₁]
      simp
  have hmul : μ[Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)].left ≫ e.hom =
      pullback.map _ _ _ _ e.hom e.hom (𝟙 S₂) hψ hψ ≫
        μ[Over.mk (pullback.fst (t ≫ g) G.hom)].left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst, Category.assoc,
        baseChangeMonObj_mul_left_fst (t ≫ g)]
      have h₁ := baseChangeMonObj_mul_left_fst (G := Over.mk (pullback.fst g G.hom)) t
      simp only [Over.mk_hom] at h₁
      rw [h₁]
      simp [e]
    · rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd, Category.assoc,
        baseChangeMonObj_mul_left_snd (t ≫ g)]
      have h₂ := baseChangeMonObj_mul_left_snd (G := Over.mk (pullback.fst g G.hom)) t
      simp only [Over.mk_hom] at h₂
      rw [reassoc_of% h₂, baseChangeMonObj_mul_left_snd, ← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [e]
  have key := pullback_map_mumfordClass (G := Over.mk (pullback.fst (t ≫ g) G.hom))
    (H := Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)) (𝟙 S₂) e.hom hψ hone hmul
    (LineBundleClass.pullback e.inv x)
  have hx : LineBundleClass.pullback e.hom (LineBundleClass.pullback e.inv x) = x := by
    rw [LineBundleClass.pullback_comp, e.hom_inv_id]
    exact LineBundleClass.pullback_id x
  rw [hx] at key
  rw [← key]
  have h := (LineBundleClass.pullbackEquiv
    (asIso (pullback.map _ _ _ _ e.hom e.hom (𝟙 S₂) hψ hψ))).map_eq_one_iff
    (x := mumfordClass (Over.mk (pullback.fst (t ≫ g) G.hom)) (LineBundleClass.pullback e.inv x))
  rw [LineBundleClass.pullbackEquiv_apply, asIso_hom] at h
  exact h.symm

end Fiber

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- The morphism from the fibre `Spec Ω ×_S G` over a point `t : Spec Ω ⟶ T` to the base change
`G_T = T ×_S G`. -/
private abbrev fiberToBaseChange {T : Over S} {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ T.left) : pullback (t ≫ T.hom) G.hom ⟶ pullback T.hom G.hom :=
  pullback.map _ _ _ _ t (𝟙 G.left) (𝟙 S) (by simp) (by simp)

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
      (LineBundleClass.pullback (fiberToBaseChange G t)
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
          (LineBundleClass.pullback
            (pullback.map (t ≫ T.hom) G.hom T.hom G.hom t (𝟙 G.left) (𝟙 S) (by simp) (by simp))
            (RigidifiedLineBundleClass.toLineBundleClass a)) = 1 :=
  Iff.rfl

/-- **`Pic⁰` at a geometric point.** Over a point `g : Spec Ω ⟶ S` with values in an
algebraically closed field, a rigidified class on the fibre `Spec Ω ×_S G` lies in `Pic⁰` exactly
when its Mumford class is trivial: the conditions at the other geometric points of `Spec Ω` follow
by restriction. -/
theorem mem_rigidifiedPicardZeroSubgroup_mk_iff {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (g : Spec (.of Ω) ⟶ S)
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))) :
    a ∈ rigidifiedPicardZeroSubgroup G (Over.mk g) ↔
      mumfordClass (Over.mk (pullback.fst g G.hom))
        (RigidifiedLineBundleClass.toLineBundleClass a) = 1 := by
  refine ⟨fun ha ↦ ?_, fun ha Ω' _ _ t ↦ ?_⟩
  · have h := ha Ω (𝟙 _)
    have hmap : fiberToBaseChange G (T := Over.mk g) (𝟙 _) =
        (pullback.congrHom (Category.id_comp g) rfl).hom := by
      apply pullback.hom_ext <;> simp [fiberToBaseChange]
    rwa [hmap, mumfordClass_pullback_congrHom_eq_one_iff] at h
  · exact (pullback_map_mumfordClass_baseChange g t _).symm.trans
      (by rw [ha, LineBundleClass.pullback_one])

omit [MonObj G] in
/-- The fibre over `t'` of the base change along `φ : T' ⟶ T` is the fibre over `t' ≫ φ`. -/
private lemma fiberToBaseChange_comp_pullback_map {T T' : Over S} (φ : T' ⟶ T) {Ω : Type u}
    [Field Ω] (t' : Spec (.of Ω) ⟶ T'.left) :
    fiberToBaseChange G t' ≫ ((Over.pullback G.hom).map φ).left =
      (pullback.congrHom (by rw [Category.assoc, Over.w φ]) rfl).hom ≫
        fiberToBaseChange G (t' ≫ φ.left) := by
  apply pullback.hom_ext <;> simp [fiberToBaseChange]

/-- Pullback along a morphism of test schemes preserves `Pic⁰`. -/
lemma pullback_mem_rigidifiedPicardZeroSubgroup {T T' : Over S} (φ : T' ⟶ T)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T) :
    RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ) a ∈
      rigidifiedPicardZeroSubgroup G T' := by
  intro Ω _ _ t'
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, LineBundleClass.pullback_comp,
    fiberToBaseChange_comp_pullback_map, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_congrHom_eq_one_iff]
  exact ha Ω (t' ≫ φ.left)

/-- **The translation-invariant rigidified Picard functor** `Pic⁰` of a monoid scheme. It sends a
scheme `T` over `S` to the group of rigidified line-bundle classes on `G_T` whose restrictions to
all geometric fibres have trivial Mumford class, and a morphism of test schemes to pullback. -/
def rigidifiedPicardZeroFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (rigidifiedPicardZeroSubgroup G T.unop)
  map φ := CommGrpCat.ofHom <|
    ((RigidifiedLineBundleClass.pullbackHom
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ.unop)).comp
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
    rw [← Over.comp_left, ← Functor.map_comp, ← unop_comp]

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
          (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ.unop) a)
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
        (LineBundleClass.pullback (fiberToBaseChange G (T := (Over.map g).obj T) t)
          (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom T.hom).inv c)) = 1 ↔
      mumfordClass
          (Over.mk (pullback.fst (t ≫ T.hom) (Over.mk (pullback.fst g G.hom)).hom))
        (LineBundleClass.pullback (fiberToBaseChange (Over.mk (pullback.fst g G.hom)) t) c) =
        1 := by
  have h : t ≫ ((Over.map g).obj T).hom = (t ≫ T.hom) ≫ g := (Category.assoc _ _ _).symm
  have hmap : fiberToBaseChange G (T := (Over.map g).obj T) t ≫
        (pullbackRightPullbackFstIso g G.hom T.hom).inv =
      (pullback.congrHom h rfl).hom ≫ (pullbackRightPullbackFstIso g G.hom (t ≫ T.hom)).inv ≫
        fiberToBaseChange (Over.mk (pullback.fst g G.hom)) t := by
    apply pullback.hom_ext
    · simp [fiberToBaseChange]
    · apply pullback.hom_ext <;> simp [fiberToBaseChange]
  rw [LineBundleClass.pullback_comp, hmap, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_congrHom_eq_one_iff, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff]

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
      (LineBundleClass.pullback (fiberToBaseChange G (T := (Over.map g).obj T) t) c) = 1)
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

end BaseChange

end

end TauCeti.GroupScheme
