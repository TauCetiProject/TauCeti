/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Isofibrations

A functor `p : 𝒳 ⥤ 𝒮` is an **isofibration** (`CategoryTheory.Functor.IsIsofibration`) if every
isomorphism `e : R ≅ p.obj a` in the base admits an isomorphic lift `φ : b ≅ a` in `𝒳`.

Isofibrations are self-dual (`p.op.IsIsofibration ↔ p.IsIsofibration`), include all fibrations
and opfibrations (`IsFibered` and `p.op.IsFibered`), and are closed under identity, composition,
and products. In the theory of fibered categories and equipments, isofibrations are the natural
hypothesis under which fibrations and fiberwise equivalences transfer across equivalences over a
base equivalence (see `TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic`).

## Main definitions and results

* `CategoryTheory.Functor.IsIsofibration`: class asserting that base isomorphisms lift to
  isomorphisms in the total category.
* `CategoryTheory.Functor.IsIsofibration.iff_exists_iso_lift` and
  `CategoryTheory.Functor.IsIsofibration.iff_exists_iso_lift_dom`: equivalent characterizations
  lifting isomorphisms into and out of `p.obj a`.
* `CategoryTheory.Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso` and
  `CategoryTheory.Functor.IsIsofibration.iff_exists_isStronglyCocartesian_iso`: characterizations
  via strongly cartesian and strongly cocartesian lifts of isomorphisms.
* `CategoryTheory.Functor.IsIsofibration.isClosedUnderIsomorphisms_ofObj` and
  `CategoryTheory.Functor.IsIsofibration.iff_isClosedUnderIsomorphisms_ofObj`: the strict image of
  an isofibration is replete, and the converse for full functors reflecting isomorphisms.
* `CategoryTheory.Functor.IsIsofibration.of_obj_surjective`: full functors that reflect
  isomorphisms and are surjective on objects are isofibrations.
* `CategoryTheory.Functor.IsIsofibration.chooseIsoLift`: a chosen lift of an isomorphism.
* `CategoryTheory.Functor.IsIsofibration.of_isDiscrete`: functors to a discrete category are
  isofibrations.
* `CategoryTheory.Functor.IsIsofibration.obj_surjective` and
  `CategoryTheory.Functor.isIsofibration_and_isEquivalence_iff`: an equivalence that is an
  isofibration is strictly surjective, and these two properties are equivalent to being surjective,
  full and faithful.
* `CategoryTheory.ObjectProperty.isIsofibration_ι_iff` and
  `CategoryTheory.ObjectProperty.isIsofibration_ι`: the inclusion of a full subcategory is an
  isofibration iff the subcategory is replete.
* `CategoryTheory.Functor.IsIsofibration.of_isFibered` and
  `CategoryTheory.Functor.IsIsofibration.of_isFibered_op`: fibrations and opfibrations are
  isofibrations.
* `CategoryTheory.Functor.IsIsofibration.isFibered_of_isGroupoid` and
  `CategoryTheory.Functor.IsIsofibration.isFibered_op_of_isGroupoid`: conversely, an isofibration
  over a groupoid is a fibration and an opfibration.
* `CategoryTheory.Functor.IsIsofibration.op_iff`: duality for opposite functors.
* `CategoryTheory.Functor.IsIsofibration.id`, `comp`, `prod`, `prod_fst`, `prod_snd`: closure
  and basic product projection witnesses.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
* Charles Rezk, *A model category for categories*, Proposition 2.1.
-/

public section

open CategoryTheory Category IsHomLift Opposite

namespace CategoryTheory.Functor

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]

/-- A functor `p : 𝒳 ⥤ 𝒮` is an *isofibration* if every isomorphism `e : R ≅ p.obj a` in `𝒮`
lifts to an isomorphism `φ : b ≅ a` in `𝒳`. -/
class IsIsofibration (p : 𝒳 ⥤ 𝒮) : Prop where
  exists_iso_lift' {a : 𝒳} {R : 𝒮} (e : R ≅ p.obj a) :
    ∃ (b : 𝒳) (φ : b ≅ a), p.IsHomLift e.hom φ.hom

namespace IsIsofibration

/-- Lift an isomorphism `e : R ≅ S` along `ha : p.obj a = S` to an isomorphism `φ : b ≅ a`. -/
lemma exists_iso_lift (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration] {a : 𝒳} {R S : 𝒮} (ha : p.obj a = S)
    (e : R ≅ S) : ∃ (b : 𝒳) (φ : b ≅ a), p.IsHomLift e.hom φ.hom := by
  subst ha
  exact exists_iso_lift' e

/-- A functor `p : 𝒳 ⥤ 𝒮` is an isofibration iff every isomorphism into `p.obj a` lifts to an
isomorphism into `a`. -/
lemma iff_exists_iso_lift (p : 𝒳 ⥤ 𝒮) :
    p.IsIsofibration ↔
      ∀ (a : 𝒳) (R : 𝒮) (e : R ≅ p.obj a), ∃ (b : 𝒳) (φ : b ≅ a), p.IsHomLift e.hom φ.hom :=
  ⟨fun _ _ _ e => exists_iso_lift' e, fun h => ⟨fun e => h _ _ e⟩⟩

/-- Lift an isomorphism `e : R ≅ S` along `ha : p.obj a = R` to an isomorphism `φ : a ≅ b`. -/
lemma exists_iso_lift_dom (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration] {a : 𝒳} {R S : 𝒮} (ha : p.obj a = R)
    (e : R ≅ S) : ∃ (b : 𝒳) (φ : a ≅ b), p.IsHomLift e.hom φ.hom := by
  obtain ⟨b, ψ, hψ⟩ := exists_iso_lift p ha e.symm
  exact ⟨b, ψ.symm, IsHomLift.inv_lift_inv p e.symm ψ⟩

/-- Construct an `IsIsofibration` instance from lifts of isomorphisms out of `p.obj a`. -/
lemma of_exists_iso_lift_dom {p : 𝒳 ⥤ 𝒮}
    (h : ∀ (a : 𝒳) (S : 𝒮) (e : p.obj a ≅ S), ∃ (b : 𝒳) (φ : a ≅ b), p.IsHomLift e.hom φ.hom) :
    p.IsIsofibration where
  exists_iso_lift' {a R} e := by
    obtain ⟨b, φ, hφ⟩ := h a R e.symm
    exact ⟨b, φ.symm, IsHomLift.inv_lift_inv p e.symm φ⟩

/-- The object selected for an isofibration lift. -/
noncomputable def chooseIsoLiftObj (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration]
    {a : 𝒳} {S : 𝒮} (e : p.obj a ≅ S) : 𝒳 :=
  (exists_iso_lift_dom p rfl e).choose

/-- The isomorphism selected for an isofibration lift. -/
noncomputable def chooseIsoLift (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration]
    {a : 𝒳} {S : 𝒮} (e : p.obj a ≅ S) : a ≅ chooseIsoLiftObj p e :=
  (exists_iso_lift_dom p rfl e).choose_spec.choose

/-- The selected isofibration lift lies over the given base isomorphism. -/
instance chooseIsoLift_hom (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration]
    {a : 𝒳} {S : 𝒮} (e : p.obj a ≅ S) :
    p.IsHomLift e.hom (chooseIsoLift p e).hom :=
  (exists_iso_lift_dom p rfl e).choose_spec.choose_spec

/-- The object selected for an isofibration lift lies strictly over the target of the given base
isomorphism. -/
@[simp] theorem obj_chooseIsoLiftObj (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration]
    {a : 𝒳} {S : 𝒮} (e : p.obj a ≅ S) : p.obj (chooseIsoLiftObj p e) = S :=
  IsHomLift.codomain_eq p e.hom (chooseIsoLift p e).hom

/-- Every functor to a discrete category is an isofibration. -/
instance of_isDiscrete {C D : Type*} [Category* C] [Category* D]
    (p : C ⥤ D) [IsDiscrete D] : p.IsIsofibration := by
  apply of_exists_iso_lift_dom
  intro a S e
  obtain rfl := IsDiscrete.eq_of_hom e.hom
  have h : p.IsHomLift e.hom (Iso.refl a).hom := by
    apply (Functor.isHomLift_iff_map_eq (p := p)).mpr
    apply Subsingleton.elim
  exact ⟨a, Iso.refl a, h⟩

/-- A functor `p : 𝒳 ⥤ 𝒮` is an isofibration iff every isomorphism out of `p.obj a` lifts to an
isomorphism out of `a`. -/
lemma iff_exists_iso_lift_dom (p : 𝒳 ⥤ 𝒮) :
    p.IsIsofibration ↔
      ∀ (a : 𝒳) (S : 𝒮) (e : p.obj a ≅ S), ∃ (b : 𝒳) (φ : a ≅ b), p.IsHomLift e.hom φ.hom :=
  ⟨fun _ _ _ e => exists_iso_lift_dom p rfl e, of_exists_iso_lift_dom⟩

/-- A functor is an isofibration iff every isomorphism into `p.obj a` admits a strongly cartesian
lift. -/
lemma iff_exists_isStronglyCartesian_iso (p : 𝒳 ⥤ 𝒮) :
    p.IsIsofibration ↔
      ∀ (a : 𝒳) (R : 𝒮) (e : R ≅ p.obj a),
        ∃ (b : 𝒳) (φ : b ⟶ a), p.IsStronglyCartesian e.hom φ := by
  constructor
  · intro _ a R e
    obtain ⟨b, φ, hφ⟩ := exists_iso_lift' (p := p) e
    exact ⟨b, φ.hom, IsStronglyCartesian.of_iso p e.hom φ⟩
  · intro h
    refine ⟨fun {a R} e => ?_⟩
    obtain ⟨b, φ, hφ⟩ := h a R e
    have : IsIso φ := IsStronglyCartesian.isIso_of_base_isIso p e.hom φ
    have : p.IsHomLift e.hom (asIso φ).hom := inferInstanceAs (p.IsHomLift e.hom φ)
    exact ⟨b, asIso φ, inferInstance⟩

/-- The strict image of an isofibration is replete: an object isomorphic to some `p.obj a` is
equal to some `p.obj b`. -/
lemma isClosedUnderIsomorphisms_ofObj (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration] :
    (ObjectProperty.ofObj p.obj).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ S e ⟨a⟩
    obtain ⟨b, φ, _⟩ := exists_iso_lift_dom p rfl e
    exact (ObjectProperty.ofObj_iff _ _).mpr ⟨b, IsHomLift.codomain_eq p e.hom φ.hom⟩

/-- A full functor that reflects isomorphisms is an isofibration iff its strict image is replete,
that is, iff every object isomorphic to some `p.obj a` is equal to some `p.obj b`. -/
lemma iff_isClosedUnderIsomorphisms_ofObj (p : 𝒳 ⥤ 𝒮) [p.Full] [p.ReflectsIsomorphisms] :
    p.IsIsofibration ↔ (ObjectProperty.ofObj p.obj).IsClosedUnderIsomorphisms := by
  refine ⟨fun _ => isClosedUnderIsomorphisms_ofObj p, fun _ => ⟨fun {a R} e => ?_⟩⟩
  obtain ⟨b, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp
    (ObjectProperty.prop_of_iso _ e.symm (ObjectProperty.ofObj_apply p.obj a))
  obtain ⟨φ, hφ⟩ := p.map_surjective e.hom
  have : IsIso (p.map φ) := hφ ▸ e.isIso_hom
  have : IsIso φ := isIso_of_reflects_iso φ p
  exact ⟨b, asIso φ, isHomLift_iff_map_eq.mpr hφ⟩

/-- A full functor that reflects isomorphisms and is surjective on objects is an isofibration. -/
lemma of_obj_surjective (p : 𝒳 ⥤ 𝒮) [p.Full] [p.ReflectsIsomorphisms]
    (hp : Function.Surjective p.obj) : p.IsIsofibration :=
  (iff_isClosedUnderIsomorphisms_ofObj p).mpr
    ⟨fun {_ S} _ _ => (ObjectProperty.ofObj_iff _ _).mpr (hp S)⟩

/-- The opposite of an isofibration is an isofibration. -/
instance op (p : 𝒳 ⥤ 𝒮) [p.IsIsofibration] : p.op.IsIsofibration where
  exists_iso_lift' {a R} e := by
    obtain ⟨b, φ, hφ⟩ := exists_iso_lift_dom p (R := p.obj a.unop) rfl e.unop
    have : p.IsHomLift e.hom.unop φ.hom := hφ
    exact ⟨Opposite.op b, φ.op, IsHomLift.op (p := p) e.hom.unop φ.hom⟩

/-- If `p.op` is an isofibration, then so is `p`. -/
lemma of_op (p : 𝒳 ⥤ 𝒮) [p.op.IsIsofibration] : p.IsIsofibration where
  exists_iso_lift' {a R} e := by
    obtain ⟨b, φ, hφ⟩ := exists_iso_lift_dom p.op (R := Opposite.op (p.obj a)) rfl e.op
    have : p.op.IsHomLift e.hom.op (φ.hom.unop).op := hφ
    exact ⟨b.unop, φ.unop, IsHomLift.of_op (p := p) e.hom φ.hom.unop⟩

/-- A functor is an isofibration iff its opposite functor is an isofibration. -/
@[simp]
lemma op_iff (p : 𝒳 ⥤ 𝒮) : p.op.IsIsofibration ↔ p.IsIsofibration :=
  ⟨fun _ => of_op p, fun _ => inferInstance⟩

/-- A functor is an isofibration iff every isomorphism out of `p.obj a` admits a strongly
cocartesian lift. -/
lemma iff_exists_isStronglyCocartesian_iso (p : 𝒳 ⥤ 𝒮) :
    p.IsIsofibration ↔
      ∀ (a : 𝒳) (S : 𝒮) (e : p.obj a ≅ S),
        ∃ (b : 𝒳) (φ : a ⟶ b), p.IsStronglyCocartesian e.hom φ := by
  rw [← op_iff, iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a S e
    obtain ⟨b, φ, hφ⟩ := h (Opposite.op a) (Opposite.op S) e.op
    have hφ' : p.op.IsStronglyCartesian e.hom.op φ := by
      simpa only [Iso.op_hom] using hφ
    exact ⟨b.unop, φ.unop, IsStronglyCocartesian.unop_of_isStronglyCartesian e.hom.op φ⟩
  · intro h a R e
    obtain ⟨b, φ, hφ⟩ := h a.unop R.unop e.unop
    have hφ' : p.op.IsStronglyCartesian e.unop.hom.op φ.op :=
      IsStronglyCartesian.op_of_isStronglyCocartesian e.unop.hom φ
    refine ⟨Opposite.op b, φ.op, ?_⟩
    simpa only [Iso.unop_hom, Quiver.Hom.op_unop] using hφ'

/-- Every fibered functor is an isofibration. -/
instance of_isFibered (p : 𝒳 ⥤ 𝒮) [p.IsFibered] : p.IsIsofibration :=
  (iff_exists_isStronglyCartesian_iso p).mpr fun a R e =>
    (IsFibered.iff_exists_isStronglyCartesian p).mp inferInstance a R e.hom

/-- Every opfibered functor (`p.op.IsFibered`) is an isofibration. -/
instance of_isFibered_op (p : 𝒳 ⥤ 𝒮) [p.op.IsFibered] : p.IsIsofibration :=
  of_op p

/-- An isofibration over a groupoid is fibred. -/
lemma isFibered_of_isGroupoid (p : 𝒳 ⥤ 𝒮) [IsGroupoid 𝒮] [p.IsIsofibration] : p.IsFibered :=
  (IsFibered.iff_exists_isStronglyCartesian p).mpr fun a R f =>
    (iff_exists_isStronglyCartesian_iso p).mp inferInstance a R (asIso f)

/-- An isofibration over a groupoid is opfibred. -/
lemma isFibered_op_of_isGroupoid (p : 𝒳 ⥤ 𝒮) [IsGroupoid 𝒮] [p.IsIsofibration] :
    p.op.IsFibered :=
  have : IsGroupoid 𝒮ᵒᵖ := ⟨fun f => (isIso_unop_iff f).1 inferInstance⟩
  isFibered_of_isGroupoid p.op

/-- The identity functor is an isofibration. -/
instance id (𝒮 : Type*) [Category* 𝒮] : (𝟭 𝒮).IsIsofibration where
  exists_iso_lift' {_ R} e := ⟨R, e, IsHomLift.map e.hom⟩

/-- The composite of two isofibrations is an isofibration. -/
instance comp {𝒯 : Type*} [Category* 𝒯] (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒯)
    [p.IsIsofibration] [q.IsIsofibration] : (p ⋙ q).IsIsofibration where
  exists_iso_lift' {a T} e := by
    obtain ⟨R, ψ, hψ⟩ := exists_iso_lift q rfl e
    have hR : q.obj R = T := IsHomLift.domain_eq q e.hom ψ.hom
    subst hR
    obtain ⟨b, φ, hφ⟩ := exists_iso_lift p rfl ψ
    have hb : p.obj b = R := IsHomLift.domain_eq p ψ.hom φ.hom
    subst hb
    have he := IsHomLift.eq_of_isHomLift q e.hom ψ.hom
    have hψ' := IsHomLift.eq_of_isHomLift p ψ.hom φ.hom
    exact ⟨b, φ, he ▸ hψ' ▸ IsHomLift.map (p := p ⋙ q) φ.hom⟩

/-- The product of two isofibrations is an isofibration. -/
instance prod {𝒮' 𝒳' : Type*} [Category* 𝒮'] [Category* 𝒳'] (p : 𝒳 ⥤ 𝒮) (q : 𝒳' ⥤ 𝒮')
    [p.IsIsofibration] [q.IsIsofibration] : (p.prod q).IsIsofibration where
  exists_iso_lift' {a R} e := by
    obtain ⟨b₁, φ₁, hφ₁⟩ := exists_iso_lift' (p := p) ((Prod.fst 𝒮 𝒮').mapIso e)
    obtain ⟨b₂, φ₂, hφ₂⟩ := exists_iso_lift' (p := q) ((Prod.snd 𝒮 𝒮').mapIso e)
    refine ⟨(b₁, b₂), φ₁.prod φ₂, IsHomLift.of_fac (p.prod q) e.hom (φ₁.prod φ₂).hom ?_ rfl ?_⟩
    · exact Prod.ext
        (IsHomLift.domain_eq p ((Prod.fst 𝒮 𝒮').mapIso e).hom φ₁.hom)
        (IsHomLift.domain_eq q ((Prod.snd 𝒮 𝒮').mapIso e).hom φ₂.hom)
    · ext
      · simpa using IsHomLift.fac p ((Prod.fst 𝒮 𝒮').mapIso e).hom φ₁.hom
      · simpa using IsHomLift.fac q ((Prod.snd 𝒮 𝒮').mapIso e).hom φ₂.hom

/-- The first projection from a product category is an isofibration. -/
instance prod_fst (𝒮 𝒯 : Type*) [Category* 𝒮] [Category* 𝒯] :
    (Prod.fst 𝒮 𝒯).IsIsofibration where
  exists_iso_lift' {a R} e :=
    ⟨(R, a.2), e.prod (Iso.refl a.2), by
      simpa using IsHomLift.map (p := Prod.fst 𝒮 𝒯) (e.prod (Iso.refl a.2)).hom⟩

/-- The second projection from a product category is an isofibration. -/
instance prod_snd (𝒮 𝒯 : Type*) [Category* 𝒮] [Category* 𝒯] :
    (Prod.snd 𝒮 𝒯).IsIsofibration where
  exists_iso_lift' {a R} e :=
    ⟨(a.1, R), (Iso.refl a.1).prod e, by
      simpa using IsHomLift.map (p := Prod.snd 𝒮 𝒯) ((Iso.refl a.1).prod e).hom⟩

/-- An essentially surjective isofibration is strictly surjective on objects. -/
theorem obj_surjective (p : 𝒳 ⥤ 𝒮) [p.EssSurj] [p.IsIsofibration] :
    Function.Surjective p.obj := by
  intro d
  obtain ⟨c, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage p d
  let _ := isClosedUnderIsomorphisms_ofObj p
  exact (ObjectProperty.ofObj_iff _ _).mp
    (ObjectProperty.prop_of_iso (ObjectProperty.ofObj p.obj) e
      (ObjectProperty.ofObj_apply p.obj c))

end IsIsofibration

/-- A functor is both an isofibration and an equivalence exactly when it is strictly surjective
on objects, full, and faithful. -/
theorem isIsofibration_and_isEquivalence_iff (p : 𝒳 ⥤ 𝒮) :
    p.IsIsofibration ∧ p.IsEquivalence ↔ Function.Surjective p.obj ∧ p.Full ∧ p.Faithful := by
  constructor
  · intro h
    let _ : p.IsIsofibration := h.1
    let _ : p.IsEquivalence := h.2
    exact ⟨IsIsofibration.obj_surjective p, inferInstance, inferInstance⟩
  · rintro ⟨hs, hf, hff⟩
    let _ : p.Full := hf
    let _ : p.Faithful := hff
    let _ : p.EssSurj := Functor.essSurj_of_surj hs
    have he : p.IsEquivalence := {}
    exact ⟨Functor.IsIsofibration.of_obj_surjective p hs, he⟩

end CategoryTheory.Functor

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C)

/-- The inclusion of a full subcategory is an isofibration iff the subcategory is replete. -/
@[simp]
lemma isIsofibration_ι_iff : P.ι.IsIsofibration ↔ P.IsClosedUnderIsomorphisms := by
  rw [Functor.IsIsofibration.iff_isClosedUnderIsomorphisms_ofObj, ofObj_ι_obj]

/-- The inclusion of a replete full subcategory is an isofibration. -/
instance isIsofibration_ι [P.IsClosedUnderIsomorphisms] : P.ι.IsIsofibration :=
  P.isIsofibration_ι_iff.mpr inferInstance

end CategoryTheory.ObjectProperty
