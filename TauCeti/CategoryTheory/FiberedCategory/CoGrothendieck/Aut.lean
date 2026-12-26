/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-!
# Automorphisms in the Grothendieck construction of a pseudofunctor

Let `F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `S` an object of `𝒮` and `x` an object
of `F.obj ⟨op S⟩`. An automorphism of the object `(S, x)` of the Grothendieck construction `∫ᶜ F`
is an automorphism `g` of `S` together with an isomorphism `x ≅ g^* x`, where `g^*` is the functor
`F.map g.op`. Composition of such pairs involves the composition isomorphisms
`(g ≫ h)^* ≅ h^* ⋙ g^*` of `F`, and the category structure of `∫ᶜ F` packages the coherence of
these isomorphisms, so `Aut (S, x)` is a group with no further work.

This file describes this group by the sequence of groups
`1 → Aut x → Aut (S, x) → Aut S`, where the first map is the fibre inclusion
`CoGrothendieck.ι F S` and the second the projection `CoGrothendieck.forget F`:

* the first map is injective and its image is the kernel of the second;
* an automorphism `g` of `S` is in the image of the second map exactly when `x ≅ g^* x`, and
  `CoGrothendieck.autMk g ψ` lifts `g` along such an isomorphism `ψ`;
* an automorphism `ι φ` of the fibre commutes with an automorphism `e` of `(S, x)` as soon as
  `φ` and `e^* φ` correspond under the fibre component of `e`.

Restricting to the automorphisms of `(S, x)` over a subgroup `H` of `Aut S`
(`CoGrothendieck.autOver x H`), and, for `H` the image of an injective homomorphism
`T : P →* Aut S`, reading off the element of `P` (`CoGrothendieck.autOverProj`), gives the sequence
`1 → Aut x → autOver x T.range → P` with the same exactness and image description.

For a group object `G` acting on a scheme and the pseudofunctor of sheaves of modules, this is the
structure of Mumford's theta group of a line bundle, an extension of a group of translations by
the automorphisms of the line bundle.

## Main declarations

* `CategoryTheory.Pseudofunctor.CoGrothendieck.autMk`: the automorphism of `(S, x)` given by an
  automorphism `g` of `S` and an isomorphism `x ≅ g^* x`; by `eq_autMk` every automorphism of
  `(S, x)` has this form, `autMk_inj` says it determines the isomorphism, `autMk_mul_autMk`
  computes products and `mapAut_ι_eq_autMk` describes the automorphisms of `x`.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.ker_mapAut_forget`: the kernel of
  `Aut (S, x) → Aut S` is the image of `Aut x`, which embeds since `ι F S` is faithful
  (`CategoryTheory.Functor.mapAut_injective`).
* `CategoryTheory.Pseudofunctor.CoGrothendieck.mem_range_mapAut_forget_iff`: the image of
  `Aut (S, x) → Aut S` consists of the `g` with `x ≅ g^* x`.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.commute_mapAut_ι`: the commutation criterion.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.autOver`, `autOverFiber`, `autOverProj`: the
  automorphisms over a subgroup of `Aut S`, with `ker_autOverProj`, `mem_range_autOverProj_iff`
  and `autOverFiber_mem_center`.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3.1.
* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  the theta group as the group of pairs of a translation and an isomorphism.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

variable {S : 𝒮} {x : F.obj ⟨op S⟩}

/-- The automorphism of the object `(S, x)` of `∫ᶜ F` given by an automorphism `g` of `S` and an
isomorphism `ψ : x ≅ g^* x`: the morphism with base `g` and fibre component `ψ`. -/
noncomputable def autMk (g : Aut S) (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) :
    Aut (⟨S, x⟩ : ∫ᶜ F) :=
  .of (@asIso _ _ _ _ ⟨g.asIso.hom, ψ.hom⟩ (isIso_of_isIso_base_of_isIso_fiber _))

/-- The base of `autMk g ψ` is `g`. -/
@[simp]
lemma autMk_asIso_hom_base (g : Aut S) (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) :
    (autMk g ψ).asIso.hom.base = g.asIso.hom := by
  unfold autMk
  rfl

/-- The morphism underlying `autMk g ψ` has base `g` and fibre component `ψ`. -/
lemma autMk_asIso_hom (g : Aut S) (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) :
    (autMk g ψ).asIso.hom = ⟨g.asIso.hom, ψ.hom⟩ := by
  unfold autMk
  rfl

/-- `autMk g ψ` lies over `g`. -/
@[simp]
lemma mapAut_forget_autMk (g : Aut S) (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) :
    (forget F).mapAut _ (autMk g ψ) = g :=
  Aut.ext (Iso.ext (autMk_asIso_hom_base g ψ))

/-- An automorphism `e` of `(S, x)` is `autMk g ψ` for any automorphism `g` of `S` with the same
underlying morphism as the base of `e`, where `ψ` is the fibre component of `e`. -/
lemma eq_autMk (e : Aut (⟨S, x⟩ : ∫ᶜ F)) {g : Aut S} (hg : g.asIso.hom = e.asIso.hom.base) :
    e = autMk g (@asIso _ _ _ _ e.asIso.hom.fiber (isIso_fiber _) ≪≫ eqToIso (by rw [hg])) := by
  refine Aut.ext (Iso.ext ?_)
  rw [autMk_asIso_hom]
  exact Hom.ext _ _ hg.symm (by simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- `autMk g ψ` determines `ψ`. -/
@[simp]
lemma autMk_inj {g : Aut S} {ψ ψ' : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x} :
    autMk g ψ = autMk g ψ' ↔ ψ = ψ' := by
  refine ⟨fun h ↦ Iso.ext ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg (fun e ↦ e.asIso.hom) h
  simp only [autMk_asIso_hom] at h'
  exact eq_of_heq (Hom.mk.inj h').2

/-- Transport of `autMk g ψ` along an equality `g = g'`. -/
lemma autMk_congr {g g' : Aut S} (h : g = g')
    (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) :
    autMk g ψ = autMk g' (ψ ≪≫ eqToIso (by rw [h])) := by
  subst h
  rw [eqToIso_refl, Iso.trans_refl]

/-- **The group law.** The product of `(g, ψ)` and `(h, ψ')` is `(gh, (h^* ψ) ∘ ψ')`, followed by
the composition isomorphism `h^* g^* ≅ (gh)^*` of `F`. -/
lemma autMk_mul_autMk (g h : Aut S) (ψ : x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x)
    (ψ' : x ≅ (F.map h.asIso.hom.op.toLoc).toFunctor.obj x) :
    autMk g ψ * autMk h ψ' = autMk (g * h) (ψ' ≪≫
      (F.map h.asIso.hom.op.toLoc).toFunctor.mapIso ψ ≪≫
      (Cat.Hom.toNatIso (F.mapComp g.asIso.hom.op.toLoc h.asIso.hom.op.toLoc)).symm.app x) := by
  refine Aut.ext (Iso.ext ?_)
  rw [Aut.mul_asIso, Iso.trans_hom, autMk_asIso_hom, autMk_asIso_hom, autMk_asIso_hom]
  ext
  · simp only [categoryStruct_comp_base, Aut.mul_asIso, Iso.trans_hom]
  · simp only [categoryStruct_comp_base, op_comp, Quiver.Hom.comp_toLoc, categoryStruct_comp_fiber,
      Aut.mul_asIso, Iso.trans_hom, Cat.Hom.comp_toFunctor, mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Cat.Hom.toNatIso_inv, eqToHom_naturality, eqToHom_refl, Category.id_comp]

/-- An automorphism of `x` lies over the identity of `S`. -/
@[simp]
lemma mapAut_forget_mapAut_ι (φ : Aut x) :
    (forget F).mapAut (⟨S, x⟩ : ∫ᶜ F) ((ι F S).mapAut x φ) = 1 :=
  Aut.ext (Iso.ext (ι_map_base F S φ.asIso.hom))

/-- The automorphism of `(S, x)` given by an automorphism `φ` of `x` is `(1, φ)`, followed by the
unit isomorphism `x ≅ 1^* x` of `F`. -/
lemma mapAut_ι_eq_autMk (φ : Aut x) :
    (ι F S).mapAut x φ = autMk 1 (φ.asIso ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).symm.app x) := by
  refine Aut.ext (Iso.ext ?_)
  rw [autMk_asIso_hom]
  ext
  · exact ι_map_base F S φ.asIso.hom
  · simp only [mapAut_apply_asIso, mapIso_hom, ι_map_fiber]
    -- The transport is along `(F.map (𝟙 S).op.toLoc).obj x = (F.map (𝟙 ⟨op S⟩)).obj x`, whose
    -- sides agree only up to unfolding; `simp` cannot rewrite the ill-typed target here.
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ rfl).symm)

/-- **The kernel of the projection.** An automorphism of `(S, x)` lies over the identity of `S`
exactly when it comes from an automorphism of `x`. -/
theorem ker_mapAut_forget (x : F.obj ⟨op S⟩) :
    ((forget F).mapAut (⟨S, x⟩ : ∫ᶜ F)).ker = ((ι F S).mapAut x).range := by
  ext e
  refine ⟨fun he ↦ ?_, ?_⟩
  · -- Write `e` as `autMk 1 ψ` and compare with the image of `ψ` followed by the unit of `F`.
    obtain ⟨ψ, rfl⟩ : ∃ ψ, e = autMk 1 ψ :=
      ⟨_, eq_autMk e (congrArg (fun a : Aut S ↦ a.asIso.hom) he).symm⟩
    refine ⟨.of (ψ ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).app x), ?_⟩
    -- The unit isomorphism of `F` and its inverse cancel.
    exact (mapAut_ι_eq_autMk _).trans (autMk_inj.2 ((Iso.trans_assoc _ _ _).trans
      ((congrArg (ψ ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl ψ))))
  · rintro ⟨φ, rfl⟩
    exact mapAut_forget_mapAut_ι φ

/-- **The image of the projection.** An automorphism `g` of `S` lifts to an automorphism of
`(S, x)` exactly when `x ≅ g^* x`. -/
theorem mem_range_mapAut_forget_iff (g : Aut S) :
    g ∈ ((forget F).mapAut (⟨S, x⟩ : ∫ᶜ F)).range ↔
      Nonempty (x ≅ (F.map g.asIso.hom.op.toLoc).toFunctor.obj x) := by
  refine ⟨?_, fun ⟨ψ⟩ ↦ ⟨autMk g ψ, mapAut_forget_autMk g ψ⟩⟩
  rintro ⟨e, rfl⟩
  exact ⟨@asIso _ _ _ _ _ (isIso_fiber e.asIso.hom)⟩

/-- **The commutation criterion.** An automorphism `e` of `(S, x)` commutes with the image of an
automorphism `φ` of `x` as soon as the fibre component of `e` intertwines `φ` and its pullback
along the base of `e`. -/
theorem commute_mapAut_ι (e : Aut (⟨S, x⟩ : ∫ᶜ F)) (φ : Aut x)
    (w : φ.asIso.hom ≫ e.asIso.hom.fiber =
      e.asIso.hom.fiber ≫ (F.map e.asIso.hom.base.op.toLoc).toFunctor.map φ.asIso.hom) :
    Commute e ((ι F S).mapAut x φ) :=
  Aut.ext (Iso.ext (ι_map_comp_eq_comp_ι_map e.asIso.hom w))

/-! ### Automorphisms over a subgroup of the base -/

section AutOver

variable (x : F.obj ⟨op S⟩) (H : Subgroup (Aut S))

/-- The automorphisms of `(S, x)` whose underlying automorphism of `S` lies in the subgroup `H`. -/
def autOver : Subgroup (Aut (⟨S, x⟩ : ∫ᶜ F)) :=
  H.comap ((forget F).mapAut _)

variable {x H} in
@[simp]
lemma mem_autOver_iff {e : Aut (⟨S, x⟩ : ∫ᶜ F)} : e ∈ autOver x H ↔ (forget F).mapAut _ e ∈ H :=
  Iff.rfl

/-- The automorphisms of `x`, as automorphisms of `(S, x)` over the identity of `S`. -/
noncomputable def autOverFiber : Aut x →* autOver x H :=
  ((ι F S).mapAut x : Aut x →* Aut (⟨S, x⟩ : ∫ᶜ F)).codRestrict (autOver x H) fun φ ↦
    (congrArg (· ∈ H) (mapAut_forget_mapAut_ι φ)).mpr H.one_mem

variable {x H} in
@[simp]
lemma coe_autOverFiber (φ : Aut x) :
    (autOverFiber x H φ : Aut (⟨S, x⟩ : ∫ᶜ F)) = (ι F S).mapAut x φ := by
  unfold autOverFiber
  rfl

lemma autOverFiber_injective : Function.Injective (autOverFiber x H) := by
  unfold autOverFiber
  exact (MonoidHom.injective_codRestrict _ _ _).2 ((ι F S).mapAut_injective x)

/-- **Central automorphisms of the fibre.** An automorphism `φ` of `x` is central among the
automorphisms of `(S, x)` over `H` as soon as the fibre component of each of them intertwines `φ`
and its pullback. -/
lemma autOverFiber_mem_center (φ : Aut x)
    (w : ∀ e ∈ autOver x H, φ.asIso.hom ≫ e.asIso.hom.fiber =
      e.asIso.hom.fiber ≫ (F.map e.asIso.hom.base.op.toLoc).toFunctor.map φ.asIso.hom) :
    autOverFiber x H φ ∈ Subgroup.center (autOver x H) := by
  rw [Subgroup.mem_center_iff]
  intro e
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, coe_autOverFiber] using
    (commute_mapAut_ι e.val φ (w e.val e.property)).eq

variable {P : Type*} [Group P] {T : P →* Aut S} (hT : Function.Injective T)

/-- For an injective homomorphism `T : P →* Aut S`, the homomorphism sending an automorphism of
`(S, x)` over the image of `T` to the element of `P` underlying its base. -/
noncomputable def autOverProj : autOver x T.range →* P :=
  (MonoidHom.ofInjective hT).symm.toMonoidHom.comp (((forget F).mapAut _).subgroupComap _)

variable {x} in
/-- The base of `e` is `T` of `autOverProj x hT e`. -/
@[simp]
lemma apply_autOverProj (e : autOver x T.range) :
    T (autOverProj x hT e) = (forget F).mapAut _ e.val := by
  unfold autOverProj
  exact MonoidHom.apply_ofInjective_symm hT _

/-- **Exactness in the middle.** An automorphism of `(S, x)` over the image of `T` projects to the
unit exactly when it is an automorphism of `x`. -/
lemma ker_autOverProj : (autOverProj x hT).ker = (autOverFiber x T.range).range := by
  ext e
  rw [MonoidHom.mem_ker, ← hT.eq_iff, apply_autOverProj, map_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := (ker_mapAut_forget x).le (MonoidHom.mem_ker.2 h)
    exact ⟨φ, Subtype.ext ((coe_autOverFiber φ).trans hφ)⟩
  · rintro ⟨φ, rfl⟩
    exact (congrArg ((forget F).mapAut _) (coe_autOverFiber φ)).trans (mapAut_forget_mapAut_ι φ)

/-- The automorphisms of `x` project to the unit. -/
@[simp]
lemma autOverProj_autOverFiber (φ : Aut x) : autOverProj x hT (autOverFiber x T.range φ) = 1 :=
  MonoidHom.mem_ker.1 ((ker_autOverProj x hT).ge ⟨φ, rfl⟩)

/-- **The image of the projection.** An element `p` is the projection of an automorphism of
`(S, x)` over the image of `T` exactly when `x ≅ g^* x` for the automorphism `g = T p`, given by
its underlying morphism. -/
lemma mem_range_autOverProj_iff {p : P} {g : S ⟶ S} (hg : (T p).asIso.hom = g) :
    p ∈ (autOverProj x hT).range ↔ Nonempty (x ≅ (F.map g.op.toLoc).toFunctor.obj x) := by
  subst hg
  refine Iff.trans ⟨?_, ?_⟩ (mem_range_mapAut_forget_iff (x := x) (T p))
  · rintro ⟨e, rfl⟩
    exact ⟨e.val, (apply_autOverProj hT e).symm⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e, ⟨p, he.symm⟩⟩, hT ((apply_autOverProj hT _).trans he)⟩

end AutOver

end CategoryTheory.Pseudofunctor.CoGrothendieck
