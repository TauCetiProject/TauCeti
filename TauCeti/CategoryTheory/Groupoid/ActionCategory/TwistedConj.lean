/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Semiconj
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
public import TauCeti.GroupTheory.TwistedConjClasses

/-!
# The groupoid of twisted conjugation

Let `σ` be an endomorphism of a group `G`. The set `MonoidHom.TwistedConjClasses σ` of
`σ`-conjugacy classes identifies `b` with `g * b * (σ g)⁻¹`. The groupoid
`MonoidHom.TwistedConjGroupoid σ` also keeps the elements `g` that do so. Its objects are the
elements of `G`, and an arrow `b ⟶ c` is an element `g` with `g * b * (σ g)⁻¹ = c`, its
*conjugator*. The identity of `b` has conjugator `1`, and `g : b ⟶ c` followed by `h : c ⟶ d` has
conjugator `h * g`. This is Mathlib's `CategoryTheory.ActionCategory` of the action
`MonoidHom.twistedConjAction σ`, which is not an instance because it depends on `σ`; the
declarations here state its API in terms of conjugators.

There is an arrow `b ⟶ c` exactly when `b` and `c` have the same `σ`-conjugacy class, so the
isomorphism classes of the groupoid are the `σ`-conjugacy classes. The automorphism group of `b`
is the group of `g` with `b * σ g * b⁻¹ = g`. This is the stabilizer of `b` under twisted
conjugation, by `MonoidHom.stabilizer_twistedConjAction`.

The motivating case is `G = GL_n(L)` for the completed maximal unramified extension `L` of a local
field, with `σ` its Frobenius. Then `b` stands for the isocrystal `L^n` with Frobenius
`x ↦ b * σ x`, an arrow `b ⟶ c` for an isomorphism of isocrystals, and the automorphism group of
`b` for the group of automorphisms of the isocrystal.

## Main definitions

* `MonoidHom.TwistedConjGroupoid σ`: the action groupoid of `σ`-twisted conjugation.
* `MonoidHom.TwistedConjGroupoid.objEquiv σ`: its objects are the elements of `G`.
* `MonoidHom.TwistedConjGroupoid.conjugator f`: the group element labelling an arrow.
* `MonoidHom.TwistedConjGroupoid.homEquiv`: arrows `b ⟶ c` are the `g` with
  `g * b * (σ g)⁻¹ = c`.
* `MonoidHom.TwistedConjGroupoid.fixedSubgroupMulEquivAut σ b`: the automorphism group of `b`.
* `MonoidHom.TwistedConjGroupoid.isomorphismClassesEquiv σ`: the isomorphism classes are the
  `σ`-conjugacy classes.
* `MonoidHom.TwistedConjGroupoid.map κ hκ`: the functor induced by a homomorphism `κ` with
  `κ.comp σ = τ.comp κ`.
* `MonoidHom.TwistedConjGroupoid.congr e he`: the equivalence induced by an isomorphism `e`.

## Main results

* `MonoidHom.TwistedConjGroupoid.nonempty_hom_iff`: there is an arrow `b ⟶ c` exactly when `b`
  and `c` are `σ`-conjugate.
* `MonoidHom.TwistedConjGroupoid.autMulEquivOfIso_fixedSubgroupMulEquivAut`: transport of
  automorphisms along `g : b ⟶ g * b * (σ g)⁻¹` is conjugation by `g`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1.
-/

public section

open CategoryTheory TauCeti

namespace MonoidHom

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- **The groupoid of `σ`-twisted conjugation** on a group `G`: the action groupoid of
`MonoidHom.twistedConjAction σ`. Its objects are the elements of `G`, and an arrow `b ⟶ c` is an
element `g` with `g * b * (σ g)⁻¹ = c`. -/
abbrev TwistedConjGroupoid (σ : G →* G) : Type _ :=
  @ActionCategory G _ G σ.twistedConjAction

namespace TwistedConjGroupoid

section Basic

variable (σ : G →* G)

/-- The objects of the groupoid of twisted conjugation are the elements of the group. -/
def objEquiv : G ≃ σ.TwistedConjGroupoid :=
  letI := σ.twistedConjAction
  ActionCategory.objEquiv G G

variable {σ}

/-- The group element labelling an arrow of the groupoid of twisted conjugation. -/
def conjugator {a b : σ.TwistedConjGroupoid} (f : a ⟶ b) : G :=
  letI := σ.twistedConjAction
  f.hom

/-- An arrow `a ⟶ b` with conjugator `g` satisfies `g * a * (σ g)⁻¹ = b`. -/
@[simp]
theorem conjugator_mul_mul_inv {a b : σ.TwistedConjGroupoid} (f : a ⟶ b) :
    conjugator f * (objEquiv σ).symm a * (σ (conjugator f))⁻¹ = (objEquiv σ).symm b :=
  letI := σ.twistedConjAction
  (σ.twistedConjAction_smul (conjugator f) _).symm.trans f.map_val

/-- Arrows of the groupoid of twisted conjugation are determined by their conjugators. -/
@[ext]
theorem hom_ext {a b : σ.TwistedConjGroupoid} {f f' : a ⟶ b}
    (h : conjugator f = conjugator f') : f = f' :=
  letI := σ.twistedConjAction
  Functor.Elements.hom_ext h

/-- The arrow `b ⟶ c` given by an element `g` with `g * b * (σ g)⁻¹ = c`. -/
def homMk {b c : G} (g : G) (hg : g * b * (σ g)⁻¹ = c) : objEquiv σ b ⟶ objEquiv σ c :=
  letI := σ.twistedConjAction
  Functor.Elements.homMk g ((σ.twistedConjAction_smul g b).trans hg)

/-- The arrow given by `g` has conjugator `g`. -/
@[simp]
theorem conjugator_homMk {b c : G} (g : G) (hg : g * b * (σ g)⁻¹ = c) :
    conjugator (homMk g hg) = g :=
  (rfl)

/-- **The arrows of the groupoid of twisted conjugation** from `b` to `c` are the elements `g`
with `g * b * (σ g)⁻¹ = c`. -/
def homEquiv {b c : G} : (objEquiv σ b ⟶ objEquiv σ c) ≃ {g : G // g * b * (σ g)⁻¹ = c} where
  toFun f := ⟨conjugator f, by simpa using conjugator_mul_mul_inv f⟩
  invFun g := homMk g.val g.property
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The element corresponding to an arrow is its conjugator. -/
@[simp]
theorem coe_homEquiv_apply {b c : G} (f : objEquiv σ b ⟶ objEquiv σ c) :
    (homEquiv f : G) = conjugator f :=
  (rfl)

/-- The arrow corresponding to an element `g` is `homMk g`. -/
@[simp]
theorem homEquiv_symm_apply {b c : G} (g : {g : G // g * b * (σ g)⁻¹ = c}) :
    homEquiv.symm g = homMk g.val g.property :=
  (rfl)

/-- The identity arrow has conjugator `1`. -/
@[simp]
theorem conjugator_id (a : σ.TwistedConjGroupoid) : conjugator (𝟙 a) = 1 :=
  letI := σ.twistedConjAction
  ActionCategory.id_hom a

/-- The composite of an arrow with conjugator `g` followed by one with conjugator `h` has
conjugator `h * g`. -/
@[simp]
theorem conjugator_comp {a b c : σ.TwistedConjGroupoid} (f : a ⟶ b) (f' : b ⟶ c) :
    conjugator (f ≫ f') = conjugator f' * conjugator f :=
  letI := σ.twistedConjAction
  ActionCategory.comp_hom f f'

/-- An identity arrow written as `eqToHom` has conjugator `1`. -/
@[simp]
theorem conjugator_eqToHom {a b : σ.TwistedConjGroupoid} (h : a = b) :
    conjugator (eqToHom h) = 1 :=
  letI := σ.twistedConjAction
  ActionCategory.eqToHom_hom h

/-- The inverse of an arrow has the inverse conjugator. -/
@[simp]
theorem conjugator_inv {a b : σ.TwistedConjGroupoid} (f : a ⟶ b) :
    conjugator (inv f) = (conjugator f)⁻¹ :=
  letI := σ.twistedConjAction
  ActionCategory.inv_hom (X := G) f

end Basic

section Classes

variable {σ : G →* G}

/-- There is an arrow from `b` to `c` exactly when `b` and `c` have the same `σ`-twisted
conjugacy class. -/
theorem nonempty_hom_iff {b c : G} :
    Nonempty (objEquiv σ b ⟶ objEquiv σ c) ↔
      TwistedConjClasses.mk σ b = TwistedConjClasses.mk σ c := by
  rw [homEquiv.nonempty_congr, nonempty_subtype, eq_comm, TwistedConjClasses.mk_eq_mk_iff]

/-- Two elements are isomorphic in the groupoid of twisted conjugation exactly when they have the
same `σ`-twisted conjugacy class. -/
theorem isIsomorphic_objEquiv_iff {b c : G} :
    IsIsomorphic (objEquiv σ b) (objEquiv σ c) ↔
      TwistedConjClasses.mk σ b = TwistedConjClasses.mk σ c :=
  Groupoid.isIsomorphic_iff_nonempty_hom.trans nonempty_hom_iff

variable (σ) in
/-- **The isomorphism classes of the groupoid of twisted conjugation** are the `σ`-twisted
conjugacy classes. -/
def isomorphismClassesEquiv :
    Quotient (isIsomorphicSetoid σ.TwistedConjGroupoid) ≃ σ.TwistedConjClasses :=
  letI := σ.twistedConjAction
  (ActionCategory.orbitQuotientEquivIsomorphismClasses G G).symm

/-- The class of `b` corresponds to the isomorphism class of the object `b`. -/
@[simp]
theorem isomorphismClassesEquiv_symm_mk (b : G) :
    (isomorphismClassesEquiv σ).symm (TwistedConjClasses.mk σ b) =
      Quotient.mk _ (objEquiv σ b) :=
  letI := σ.twistedConjAction
  (congrArg _ (TwistedConjClasses.quotientMk_eq_mk σ b).symm).trans
    (ActionCategory.orbitQuotientEquivIsomorphismClasses_mk b)

/-- The isomorphism class of the object `b` corresponds to the class of `b`. -/
@[simp]
theorem isomorphismClassesEquiv_mk (b : G) :
    isomorphismClassesEquiv σ (Quotient.mk _ (objEquiv σ b)) = TwistedConjClasses.mk σ b :=
  (Equiv.eq_symm_apply _).mp (isomorphismClassesEquiv_symm_mk b).symm

end Classes

section Aut

variable (σ : G →* G)

/-- **The automorphisms of `b`** in the groupoid of twisted conjugation are the elements `g` with
`b * σ g * b⁻¹ = g`, the fixed points of the inner twist of `σ` by `b`. The multiplication
matches `g * h = h ≫ g`. By `MonoidHom.stabilizerTwistedConjActionEquiv` this group is the
stabilizer of `b` under twisted conjugation. -/
def fixedSubgroupMulEquivAut (b : G) :
    fixedSubgroup ((MulAut.conj b : G →* G).comp σ) ≃* Aut (objEquiv σ b) :=
  letI := σ.twistedConjAction
  (σ.stabilizerTwistedConjActionEquiv b).symm.trans
    (ActionCategory.stabilizerMulEquivAut G b)

variable {σ}

/-- The automorphism of `b` given by `g` has conjugator `g`. -/
@[simp]
theorem conjugator_fixedSubgroupMulEquivAut_hom (b : G)
    (g : fixedSubgroup ((MulAut.conj b : G →* G).comp σ)) :
    conjugator (fixedSubgroupMulEquivAut σ b g).asIso.hom = g :=
  letI := σ.twistedConjAction
  (ActionCategory.stabilizerMulEquivAut_apply_hom_hom b _).trans
    (σ.coe_stabilizerTwistedConjActionEquiv_symm_apply b g)

/-- The inverse of the automorphism of `b` given by `g` has conjugator `g⁻¹`. -/
@[simp]
theorem conjugator_fixedSubgroupMulEquivAut_inv (b : G)
    (g : fixedSubgroup ((MulAut.conj b : G →* G).comp σ)) :
    conjugator (fixedSubgroupMulEquivAut σ b g).asIso.inv = (g : G)⁻¹ :=
  letI := σ.twistedConjAction
  (ActionCategory.stabilizerMulEquivAut_apply_inv_hom b _).trans
    (congrArg _ (σ.coe_stabilizerTwistedConjActionEquiv_symm_apply b g))

/-- The fixed point of the inner twist corresponding to an automorphism is its conjugator. -/
@[simp]
theorem coe_fixedSubgroupMulEquivAut_symm_apply (b : G) (e : Aut (objEquiv σ b)) :
    ((fixedSubgroupMulEquivAut σ b).symm e : G) = conjugator e.asIso.hom :=
  letI := σ.twistedConjAction
  (σ.coe_stabilizerTwistedConjActionEquiv_apply b _).trans
    (ActionCategory.coe_stabilizerMulEquivAut_symm_apply b e)

/-- **Change of representative.** Transport of automorphisms along the arrow
`g : b ⟶ g * b * (σ g)⁻¹` is conjugation by `g`. -/
theorem autMulEquivOfIso_fixedSubgroupMulEquivAut (b g : G)
    (x : fixedSubgroup ((MulAut.conj b : G →* G).comp σ)) :
    Aut.autMulEquivOfIso ((Groupoid.isoEquivHom _ _).symm (homMk g rfl))
        (fixedSubgroupMulEquivAut σ b x) =
      fixedSubgroupMulEquivAut σ (g * b * (σ g)⁻¹) (σ.fixedSubgroupConjEquiv b g x) := by
  ext
  simp [mul_assoc]

end Aut

section Map

variable {σ : G →* G} {τ : G' →* G'} {υ : G'' →* G''}

/-- A homomorphism `κ` intertwining `σ` with `τ` induces a functor between the groupoids of
twisted conjugation. It sends `b` to `κ b` and the arrow with conjugator `g` to the arrow with
conjugator `κ g`. -/
def map (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) :
    σ.TwistedConjGroupoid ⥤ τ.TwistedConjGroupoid :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.map κ (twistedConjActionHom κ hκ)

/-- Equal homomorphisms induce equal functors. -/
theorem map_congr {κ κ' : G →* G'} (h : κ = κ') (hκ : κ.comp σ = τ.comp κ)
    (hκ' : κ'.comp σ = τ.comp κ') : map κ hκ = map κ' hκ' := by
  subst h
  rfl

variable (κ : G →* G') (hκ : κ.comp σ = τ.comp κ)

/-- The induced functor sends the object `b` to `κ b`. -/
@[simp]
theorem map_obj_objEquiv (b : G) : (map κ hκ).obj (objEquiv σ b) = objEquiv τ (κ b) :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  (ActionCategory.map_obj κ (twistedConjActionHom κ hκ) b).trans
    (congrArg (objEquiv τ) (twistedConjActionHom_apply κ hκ b))

/-- The element underlying the image of an object is the image of its element. -/
@[simp]
theorem objEquiv_symm_map_obj (a : σ.TwistedConjGroupoid) :
    (objEquiv τ).symm ((map κ hκ).obj a) = κ ((objEquiv σ).symm a) :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  (ActionCategory.back_map_obj κ (twistedConjActionHom κ hκ) a).trans
    (twistedConjActionHom_apply κ hκ _)

/-- The induced functor applies `κ` to conjugators. -/
@[simp]
theorem conjugator_map {a b : σ.TwistedConjGroupoid} (f : a ⟶ b) :
    conjugator ((map κ hκ).map f) = κ (conjugator f) :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.map_map_hom _ _ f

variable {κ hκ} in
/-- A functor equal to the one induced by `κ` applies `κ` to conjugators. This is for functors `F`
with a lemma `F = map κ hκ`: `rw` cannot use it in `conjugator (F.map f)`, because the type of
`F.map f` depends on `F`. -/
theorem conjugator_map_of_eq_map {F : σ.TwistedConjGroupoid ⥤ τ.TwistedConjGroupoid}
    (hF : F = map κ hκ) {a b : σ.TwistedConjGroupoid} (f : a ⟶ b) :
    conjugator (F.map f) = κ (conjugator f) := by
  subst hF
  exact conjugator_map κ hκ f

/-- The identity homomorphism induces the identity functor. -/
@[simp]
theorem map_id (h : (MonoidHom.id G).comp σ = σ.comp (MonoidHom.id G)) :
    map (MonoidHom.id G) h = 𝟭 σ.TwistedConjGroupoid :=
  letI := σ.twistedConjAction
  (ActionCategory.map_congr rfl (twistedConjActionHom_apply _ h)).trans (ActionCategory.map_id G G)

/-- The functor induced by a composite of homomorphisms is the composite of the induced
functors. -/
theorem map_comp (κ' : G' →* G'') (hκ' : κ'.comp τ = υ.comp κ')
    (h : (κ'.comp κ).comp σ = υ.comp (κ'.comp κ)) :
    map κ hκ ⋙ map κ' hκ' = map (κ'.comp κ) h :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  letI := υ.twistedConjAction
  have : MonoidHom.CompTriple κ κ' (κ'.comp κ) := .comp
  (ActionCategory.map_comp κ (twistedConjActionHom κ hκ) (twistedConjActionHom κ' hκ')).trans
    (ActionCategory.map_congr rfl fun g ↦ by
      simp only [MulActionHom.comp_apply, twistedConjActionHom_apply, MonoidHom.comp_apply])

/-- The functor induced by an injective homomorphism is faithful. -/
theorem faithful_map (hinj : Function.Injective κ) : (map κ hκ).Faithful :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.faithful_map _ _ hinj

/-- An isomorphism `e` intertwining `σ` with `τ` induces an equivalence between the groupoids of
twisted conjugation. -/
def congr (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) :
    σ.TwistedConjGroupoid ≌ τ.TwistedConjGroupoid :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence e (twistedConjActionHom (e : G →* G') he) e.symm
    (fun g ↦ (congrArg e.symm (twistedConjActionHom_apply _ he g)).trans (e.symm_apply_apply g))
    (fun g ↦ (twistedConjActionHom_apply _ he _).trans (e.apply_symm_apply g))

/-- The equivalence induced by an isomorphism `e` is the functor induced by `e`. -/
@[simp]
theorem congr_functor (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) :
    (congr e he).functor = map (e : G →* G') he :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence_functor e _ _ _ _

/-- The inverse of the equivalence induced by an isomorphism `e` is the functor induced by
`e.symm`. -/
@[simp]
theorem congr_inverse (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) :
    (congr e he).inverse =
      map (e.symm : G' →* G) (e.symm_comp_eq_comp_symm_iff.2 he) :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  (ActionCategory.mapEquivalence_inverse e _ _ _ _).trans <|
    ActionCategory.map_congr rfl fun g ↦
      (twistedConjActionHom_apply (e.symm : G' →* G) (e.symm_comp_eq_comp_symm_iff.2 he) g).symm

/-- The unit of the equivalence induced by an isomorphism has conjugator `1`. -/
@[simp]
theorem conjugator_congr_unit_app (e : G ≃* G')
    (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) (a : σ.TwistedConjGroupoid) :
    conjugator ((congr e he).unit.app a) = 1 :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence_unit_app_hom e _ _ _ _ _

/-- The inverse of the unit of the equivalence induced by an isomorphism has conjugator `1`. -/
@[simp]
theorem conjugator_congr_unitInv_app (e : G ≃* G')
    (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) (a : σ.TwistedConjGroupoid) :
    conjugator ((congr e he).unitInv.app a) = 1 :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence_unitInv_app_hom e _ _ _ _ _

/-- The counit of the equivalence induced by an isomorphism has conjugator `1`. -/
@[simp]
theorem conjugator_congr_counit_app (e : G ≃* G')
    (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) (b : τ.TwistedConjGroupoid) :
    conjugator ((congr e he).counit.app b) = 1 :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence_counit_app_hom e _ _ _ _ _

/-- The inverse of the counit of the equivalence induced by an isomorphism has conjugator `1`. -/
@[simp]
theorem conjugator_congr_counitInv_app (e : G ≃* G')
    (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) (b : τ.TwistedConjGroupoid) :
    conjugator ((congr e he).counitInv.app b) = 1 :=
  letI := σ.twistedConjAction
  letI := τ.twistedConjAction
  ActionCategory.mapEquivalence_counitInv_app_hom e _ _ _ _ _

end Map

end TwistedConjGroupoid

end MonoidHom
