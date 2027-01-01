/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent

/-!
# Quotients of locally ringed spaces by groups

Let a group `G` act on a locally ringed space `X` by automorphisms, `ρ : G →* Aut X`. A morphism
`q : X ⟶ Y` is a *geometric quotient* of `X` by `G`
(`AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient`) when it is `G`-invariant, presents the
space `Y` as the orbit space `X / G` with the quotient topology, and identifies the structure sheaf
of `Y` with the sheaf of invariants: the sections of `𝒪_Y` over `U` are the `G`-invariant sections
of `𝒪_X` over `q⁻¹ U`. This file proves that

* a geometric quotient is a categorical quotient: every `G`-invariant morphism from `X` to a locally
  ringed space factors uniquely through `q` (`IsGeometricQuotient.isCategoricalQuotient`);
* geometric quotients exist (`exists_isGeometricQuotient`), and so every categorical quotient is
  geometric (`isGeometricQuotient_iff_isCategoricalQuotient`);
* geometric quotients are compatible with restriction to open subsets of `Y`
  (`IsGeometricQuotient.of_isOpenImmersion`).

There is no condition on the group or on the action.

Spaces modelled on a given class of local models, such as complex analytic spaces, are full
subcategories of the locally ringed spaces over a base, and the quotient of such a space by a finite
group is the locally ringed space here once it is shown to have local models of the same class. By
the compatibility with open subsets this is a local question on `Y`.

Mathlib constructs colimits of locally ringed spaces; the existence theorem computes the points and
the sections of the colimit of the action.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient ρ q`: `q` is the quotient of `X` by the
  action `ρ`, with the orbit space as underlying space and the sheaf of invariant sections as
  structure sheaf.

## Main results

* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient.isCategoricalQuotient`: the universal
  property.
* `AlgebraicGeometry.LocallyRingedSpace.exists_isGeometricQuotient`: existence.
* `AlgebraicGeometry.LocallyRingedSpace.isGeometricQuotient_iff_isCategoricalQuotient`: geometric
  and categorical quotients agree.
* `AlgebraicGeometry.LocallyRingedSpace.IsGeometricQuotient.of_isOpenImmersion`: restriction to open
  subsets of the quotient.
* `AlgebraicGeometry.LocallyRingedSpace.isGeometricQuotient_id`: the quotient by a trivial action.

## References

* H. Cartan, *Quotient d'un espace analytique par un groupe d'automorphismes*, in *Algebraic
  Geometry and Topology*, Princeton University Press (1957), 90–102.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti.CategoryTheory

universe u w

namespace AlgebraicGeometry.LocallyRingedSpace

variable {G : Type w} [Group G] {X Y : LocallyRingedSpace.{u}}

/-- A morphism `q : X ⟶ Y` of locally ringed spaces is a **geometric quotient** of `X` by an action
`ρ` of a group `G` when it is invariant, `Y` carries the quotient topology, the fibres of `q` are
the orbits of `G`, and the sections of `𝒪_Y` over `U` are the `G`-invariant sections of `𝒪_X` over
`q⁻¹ U`. -/
structure IsGeometricQuotient (ρ : G →* Aut X) (q : X ⟶ Y) : Prop where
  /-- The quotient morphism is invariant. -/
  asIso_hom_comp (g : G) : (ρ g).asIso.hom ≫ q = q
  /-- The quotient carries the quotient topology. -/
  isQuotientMap : IsQuotientMap q.base
  /-- Points with the same image lie in the same orbit. -/
  exists_base_eq {x y : X} : q.base x = q.base y → ∃ g, (ρ g).asIso.hom.base x = y
  /-- Sections of the quotient are determined by their pullbacks. -/
  injective_app (U : Opens Y) : Function.Injective (q.c.app (op U))
  /-- Every invariant section over the preimage of an open of the quotient is a pullback. -/
  exists_app_eq (U : Opens Y) (s : X.presheaf.obj (op ((Opens.map q.base).obj U))) :
    (∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s) → ∃ t, q.c.app (op U) t = s

/-! ### The universal property -/

namespace IsGeometricQuotient

attribute [reassoc] asIso_hom_comp

variable {ρ : G →* Aut X} {q : X ⟶ Y}

/-- If `f` is invariant under `φ`, then the sections pulled back along `f` are invariant. -/
private theorem appLE_appLE_of_comp_eq {Z : LocallyRingedSpace.{u}} {φ : X ⟶ X} {f : X ⟶ Z}
    (hf : φ ≫ f = f) {W : Opens Z} {V : Opens X} (e : V ≤ (Opens.map f.base).obj W)
    (e' : V ≤ (Opens.map φ.base).obj V) (s : Z.presheaf.obj (op W)) :
    φ.toHom.appLE V V e' (f.toHom.appLE W V e s) = f.toHom.appLE W V e s :=
  congr($((PresheafedSpace.Hom.appLE_comp_appLE φ.toHom f.toHom W V V e e').trans
    (PresheafedSpace.Hom.congr_appLE (congrArg Hom.toHom hf) _ e)) s)

variable (h : IsGeometricQuotient ρ q)
include h

/-- Two points have the same image in the quotient exactly when they lie in the same orbit. -/
theorem base_eq_base_iff {x y : X} :
    q.base x = q.base y ↔ ∃ g, (ρ g).asIso.hom.base x = y := by
  refine ⟨h.exists_base_eq, ?_⟩
  rintro ⟨g, rfl⟩
  exact congr($(congrArg (fun f : X ⟶ Y ↦ f.base) (h.asIso_hom_comp g)) x).symm

/-- **The structure sheaf of the quotient is the sheaf of invariants**: a section of `𝒪_X` over
`q⁻¹ U` comes from a section of `𝒪_Y` over `U` exactly when it is invariant. -/
theorem mem_range_app_iff {U : Opens Y} {s : X.presheaf.obj (op ((Opens.map q.base).obj U))} :
    s ∈ (q.c.app (op U)).hom.range ↔ ∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s := by
  refine ⟨?_, h.exists_app_eq U s⟩
  rintro ⟨t, rfl⟩ g e
  simpa only [PresheafedSpace.Hom.appLE_eq_app] using
    appLE_appLE_of_comp_eq (h.asIso_hom_comp g) le_rfl e t

/-- **A geometric quotient is a categorical quotient**: every invariant morphism to a locally ringed
space factors uniquely through it. -/
theorem isCategoricalQuotient : IsCategoricalQuotient ρ q :=
  .of_existsUnique_comp_eq h.asIso_hom_comp fun Z f hf ↦
    Hom.existsUnique_comp_eq_of_mem_range q h.isQuotientMap h.injective_app f
      (fun x y e ↦ by
        obtain ⟨g, rfl⟩ := h.exists_base_eq e
        exact congr($(congrArg (fun k : X ⟶ Z ↦ k.base) (hf g)) x).symm)
      fun W V e s ↦ h.exists_app_eq V _ fun g e' ↦ appLE_appLE_of_comp_eq (hf g) e e' s

omit h in
/-- **Geometric quotients only depend on the image of the action.** -/
theorem comp_iff_of_surjective {K : Type*} [Group K] {f : K →* G} (hf : Function.Surjective f) :
    IsGeometricQuotient (ρ.comp f) q ↔ IsGeometricQuotient ρ q := by
  constructor <;> intro h
  · refine ⟨hf.forall.2 h.asIso_hom_comp, h.isQuotientMap, fun e ↦ ?_, h.injective_app,
      fun U s hs ↦ h.exists_app_eq U s fun g ↦ hs (f g)⟩
    obtain ⟨g, hg⟩ := h.exists_base_eq e
    exact ⟨f g, hg⟩
  · exact ⟨fun g ↦ h.asIso_hom_comp (f g), h.isQuotientMap,
      fun e ↦ hf.exists.1 (h.exists_base_eq e), h.injective_app,
      fun U s hs ↦ h.exists_app_eq U s (hf.forall.2 hs)⟩

end IsGeometricQuotient

/-- The geometric quotient by a trivial action is the identity. There is no condition on `X`, which
may for instance have nilpotent sections. -/
theorem isGeometricQuotient_id {ρ : G →* Aut X} (hρ : ∀ g, ρ g = 1) :
    IsGeometricQuotient ρ (𝟙 X) where
  asIso_hom_comp g := by simp [hρ]
  isQuotientMap := .id
  exists_base_eq e := ⟨1, by rw [hρ]; exact e⟩
  injective_app U := by
    have : IsIso ((𝟙 X : X ⟶ X).c.app (op U)) :=
      inferInstanceAs (IsIso ((𝟙 X.toPresheafedSpace : _ ⟶ _).c.app (op U)))
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).injective
  exists_app_eq U s _ := by
    have : IsIso ((𝟙 X : X ⟶ X).c.app (op U)) :=
      inferInstanceAs (IsIso ((𝟙 X.toPresheafedSpace : _ ⟶ _).c.app (op U)))
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).surjective s

/-! ### Restriction to open subsets -/

section OpenImmersion

/-- An open immersion induces bijections between the sections over an open subset and those over its
image. -/
private theorem bijective_appLE_of_isOpenImmersion (i : X ⟶ Y) [IsOpenImmersion i] {U : Opens Y}
    {W : Opens X} (e : W ≤ (Opens.map i.base).obj U) (hU : (U : Set Y) = i.base '' (W : Set X)) :
    Function.Bijective (i.toHom.appLE U W e) := by
  obtain rfl : U = (PresheafedSpace.IsOpenImmersion.opensFunctor i.toHom).obj W := Opens.ext hU
  have he : (Opens.map i.base).obj
      ((PresheafedSpace.IsOpenImmersion.opensFunctor i.toHom).obj W) ≤ W := by
    rintro x ⟨y, hy, hxy⟩
    exact (PresheafedSpace.IsOpenImmersion.base_open (f := i.toHom)).injective hxy ▸ hy
  have : IsIso (homOfLE e) := ⟨homOfLE he, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [PresheafedSpace.Hom.appLE_def]
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- In a commutative square `j ∘ p' = p ∘ i` with `j` injective, for which the image of `i` contains
the preimage under `p` of the image of `j`, the preimage of the image of `W` is the image of the
preimage of `W`. -/
private theorem preimage_image_eq_image_preimage {S S' T T' : Type*} {p : T → S} {p' : T' → S'}
    {i : T' → T} {j : S' → S} (hj : Function.Injective j) (hsq : ∀ x, j (p' x) = p (i x))
    (hrange : p ⁻¹' Set.range j ⊆ Set.range i) (W : Set S') : p ⁻¹' (j '' W) = i '' (p' ⁻¹' W) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hwx⟩
    obtain ⟨x, rfl⟩ := hrange ⟨w, hwx⟩
    exact ⟨x, (hj (hwx.trans (hsq x).symm) ▸ hw : p' x ∈ W), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨p' x, hx, hsq x⟩

/-- A quotient map restricts to a quotient map over an open subset of its codomain. -/
private theorem isQuotientMap_of_isOpenEmbedding {S S' T T' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] [TopologicalSpace T] [TopologicalSpace T'] {p : T → S} {p' : T' → S'}
    {i : T' → T} {j : S' → S} (hp : IsQuotientMap p) (hp' : Continuous p') (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hsq : ∀ x, j (p' x) = p (i x))
    (hrange : p ⁻¹' Set.range j ⊆ Set.range i) : IsQuotientMap p' := by
  refine ⟨isCoinducing_iff.2 fun W ↦ ⟨fun hW ↦ ?_, fun hW ↦ hW.preimage hp'⟩, fun y ↦ ?_⟩
  · have := hp.isOpen_preimage.1
      ((preimage_image_eq_image_preimage hj.injective hsq hrange W).symm ▸ hi.isOpenMap _ hW)
    simpa only [Set.preimage_image_eq _ hj.injective] using this.preimage hj.continuous
  · obtain ⟨x, hx⟩ := hp.surjective (j y)
    obtain ⟨x, rfl⟩ := hrange ⟨y, hx.symm⟩
    exact ⟨x, hj.injective ((hsq x).trans hx)⟩

/-- The two ways around a commutative square agree on sections. -/
private theorem app_appLE_eq_of_comp_eq {X' Y' : LocallyRingedSpace.{u}} {q : X ⟶ Y} {q' : X' ⟶ Y'}
    {i : X' ⟶ X} {j : Y' ⟶ Y} (sq : q' ≫ j = i ≫ q) {U : Opens Y} {W : Opens Y'}
    (hj : W ≤ (Opens.map j.base).obj U)
    (hi : (Opens.map q'.base).obj W ≤ (Opens.map i.base).obj ((Opens.map q.base).obj U))
    (t : Y.presheaf.obj (op U)) :
    q'.c.app (op W) (j.toHom.appLE _ _ hj t) = i.toHom.appLE _ _ hi (q.c.app (op U) t) := by
  have h₁ := PresheafedSpace.Hom.appLE_comp_appLE q'.toHom j.toHom U W _ hj le_rfl
  have h₂ := PresheafedSpace.Hom.appLE_comp_appLE i.toHom q.toHom U _ _ le_rfl hi
  rw [PresheafedSpace.Hom.appLE_eq_app] at h₁ h₂
  exact congr($(h₁.trans ((PresheafedSpace.Hom.congr_appLE (congrArg Hom.toHom sq) _ _).trans
    h₂.symm)) t)

/-- **Geometric quotients restrict to open subsets.** In a commutative square
```
X' --i--> X
|         |
q'        q
v         v
Y' --j--> Y
```
with open immersions `i` and `j`, let `q` be a geometric quotient by `G`, let `i` be equivariant for
an action `ρ'` of `G` on `X'` and let the image of `i` contain the preimage of that of `j`. Then
`q'` is a geometric quotient by `G`. For an open subset `V` of `Y` this applies to
`X|_{q⁻¹ V} ⟶ Y|_V`. -/
theorem IsGeometricQuotient.of_isOpenImmersion {ρ : G →* Aut X} {q : X ⟶ Y}
    (h : IsGeometricQuotient ρ q) {X' Y' : LocallyRingedSpace.{u}} {ρ' : G →* Aut X'}
    {q' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (sq : q' ≫ j = i ≫ q) (hi : ∀ g, (ρ' g).asIso.hom ≫ i = i ≫ (ρ g).asIso.hom)
    (hrange : q.base ⁻¹' Set.range j.base ⊆ Set.range i.base) :
    IsGeometricQuotient ρ' q' := by
  have hio := PresheafedSpace.IsOpenImmersion.base_open (f := i.toHom)
  have hjo := PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)
  have hsq (x : X') : j.base (q'.base x) = q.base (i.base x) :=
    congr($(congrArg (fun f : X' ⟶ Y ↦ f.base) sq) x)
  have hinv (g : G) : (ρ' g).asIso.hom ≫ q' = q' := by
    rw [← cancel_mono j, Category.assoc, sq, reassoc_of% (hi g), h.asIso_hom_comp]
  -- On sections, the square compares `q'` over `W` with `q` over the image of `W`.
  let J (W : Opens Y') : Opens Y := (PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj W
  have hJ (W : Opens Y') : W ≤ (Opens.map j.base).obj (J W) := fun y hy ↦ ⟨y, hy, rfl⟩
  have hI (W : Opens Y') :
      (Opens.map q'.base).obj W ≤ (Opens.map i.base).obj ((Opens.map q.base).obj (J W)) :=
    fun x hx ↦ ⟨q'.base x, hx, hsq x⟩
  have hbj (W : Opens Y') := bijective_appLE_of_isOpenImmersion j (hJ W) rfl
  have hbi (W : Opens Y') := bijective_appLE_of_isOpenImmersion i (hI W)
    (preimage_image_eq_image_preimage hjo.injective hsq hrange _)
  have hsec (W : Opens Y') := app_appLE_eq_of_comp_eq sq (hJ W) (hI W)
  refine ⟨hinv, isQuotientMap_of_isOpenEmbedding h.isQuotientMap q'.base.hom.continuous hio hjo hsq
    hrange, fun {x y} e ↦ ?_, fun W ↦ ?_, fun W s hs ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_base_eq ((hsq x).symm.trans ((congrArg j.base e).trans (hsq y)))
    exact ⟨g, hio.injective
      (congr($(congrArg (fun f : X' ⟶ X ↦ f.base) (hi g)) x).trans hg)⟩
  · intro t₁ t₂ ht
    obtain ⟨t₁, rfl⟩ := (hbj W).surjective t₁
    obtain ⟨t₂, rfl⟩ := (hbj W).surjective t₂
    rw [hsec, hsec] at ht
    rw [h.injective_app _ ((hbi W).injective ht)]
  · obtain ⟨s, rfl⟩ := (hbi W).surjective s
    suffices ∀ g e, (ρ g).asIso.hom.toHom.appLE _ _ e s = s by
      obtain ⟨t, rfl⟩ := h.exists_app_eq (J W) s this
      exact ⟨_, hsec W t⟩
    refine fun g e ↦ (hbi W).injective ?_
    have e' : (Opens.map q'.base).obj W ≤
        (Opens.map (ρ' g).asIso.hom.base).obj ((Opens.map q'.base).obj W) :=
      PresheafedSpace.map_base_obj_le_of_comp_eq (φ := (ρ' g).asIso.hom.toHom) (q := q'.toHom)
        ((Category.id_comp _).trans (congrArg Hom.toHom (hinv g)).symm) W
    refine Eq.trans ?_ (hs g e')
    have h₁ := PresheafedSpace.Hom.appLE_comp_appLE i.toHom (ρ g).asIso.hom.toHom _ _ _ e (hI W)
    have h₂ := PresheafedSpace.Hom.appLE_comp_appLE (ρ' g).asIso.hom.toHom i.toHom _ _ _ (hI W) e'
    exact congr($(h₁.trans ((PresheafedSpace.Hom.congr_appLE
      (congrArg Hom.toHom (hi g).symm) _ _).trans h₂.symm)) s)

end OpenImmersion

/-! ### Existence -/

section Existence

/-- The categorical quotient of a topological space by a group is its orbit space. -/
private theorem isQuotientMap_and_exists_of_isCategoricalQuotient {T S : TopCat.{u}}
    {σ : G →* Aut T} {p : T ⟶ S} (h : IsCategoricalQuotient σ p) :
    IsQuotientMap p ∧ ∀ x y, p x = p y → ∃ g, (σ g).asIso.hom x = y := by
  let r : Setoid T :=
    { r x y := ∃ g, (σ g).asIso.hom x = y
      iseqv :=
        { refl x := ⟨1, by simp⟩
          symm := by
            rintro x _ ⟨g, rfl⟩
            have hg : (σ g).asIso.hom ≫ (σ g⁻¹).asIso.hom = 𝟙 T := by
              rw [map_inv]
              exact (σ g).asIso.hom_inv_id
            exact ⟨g⁻¹, congr($hg x)⟩
          trans := by
            rintro x _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
            exact ⟨k * g, by simp⟩ } }
  let π : T ⟶ TopCat.of (Quotient r) := TopCat.ofHom ⟨Quotient.mk r, continuous_quotient_mk'⟩
  have hπ : IsCategoricalQuotient σ π := by
    refine .of_existsUnique_comp_eq (fun g ↦ ?_) fun Z f hf ↦ ?_
    · ext x
      exact (Quotient.sound (s := r) ⟨g, rfl⟩ : Quotient.mk r x = _).symm
    · refine ⟨TopCat.ofHom ⟨Quotient.lift f ?_, f.hom.continuous.quotient_lift _⟩, rfl,
        fun k hk ↦ ?_⟩
      · rintro x _ ⟨g, rfl⟩
        exact congr($(hf g) x).symm
      · ext x
        induction x using Quotient.inductionOn with | _ x => exact congr($hk x)
  have hfac : π ≫ hπ.desc p h.asIso_hom_comp = p := hπ.comp_desc _ _
  have : IsIso (hπ.desc p h.asIso_hom_comp) := hπ.isIso_of_comp (by rwa [hfac])
  let e := TopCat.homeoOfIso (asIso (hπ.desc p h.asIso_hom_comp))
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [← hfac]
    exact e.isQuotientMap.comp isQuotientMap_quotient_mk'
  · rw [← hfac] at hxy
    exact Quotient.exact (e.injective hxy)

/-- The sections of a categorical quotient of presheafed spaces of commutative rings are the
invariant sections. -/
private theorem injective_and_exists_of_isCategoricalQuotient {H : Type u} [Group H]
    {T S : PresheafedSpace.{u, u + 1, u} CommRingCat.{u}} {σ : H →* Aut T} {p : T ⟶ S}
    (h : IsCategoricalQuotient σ p) (U : Opens S) :
    Function.Injective (p.c.app (op U)) ∧
      ∀ s, (∀ g e, (σ g).asIso.hom.appLE _ _ e s = s) → ∃ t, p.c.app (op U) t = s := by
  let F := SingleObj.functor ((Aut.toEnd (X := T)).comp σ)
  obtain ⟨hc⟩ := h.nonempty_isColimit
  obtain ⟨i, rfl⟩ : ∃ i : colimit F ≅ S, colimit.ι F (SingleObj.star H) ≫ i.hom = p :=
    ⟨colimit.isoColimitCocone ⟨_, hc⟩, colimit.isoColimitCocone_ι_hom ⟨_, hc⟩ _⟩
  let V := (Opens.map i.hom.base).obj U
  let L := PresheafedSpace.componentwiseDiagram F V
  let E := PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit F V
  have hi : Function.Bijective (i.hom.c.app (op U)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hE : Function.Bijective E.hom := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hι (t) : limit.π L (op (SingleObj.star H)) (E.hom t) =
      (colimit.ι F (SingleObj.star H)).c.app (op V) t :=
    congr($(PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit_hom_π F V (SingleObj.star H)) t)
  have hcomp (t) : (colimit.ι F (SingleObj.star H) ≫ i.hom).c.app (op U) t =
      (colimit.ι F (SingleObj.star H)).c.app (op V) (i.hom.c.app (op U) t) :=
    congr($(PresheafedSpace.comp_c_app (colimit.ι F (SingleObj.star H)) i.hom (op U)) t)
  refine ⟨fun t₁ t₂ ht ↦ ?_, fun s hs ↦ ?_⟩
  · refine hi.injective (hE.injective (Concrete.limit_ext L _ _ fun j ↦ ?_))
    exact (hι _).trans ((hcomp t₁).symm.trans (ht.trans ((hcomp t₂).trans (hι _).symm)))
  · -- an invariant section is a compatible family on the diagram of sections over `U`
    have hinv (g : H) : L.map (Quiver.Hom.op (X := SingleObj.star H) (Y := SingleObj.star H) g) s =
        s :=
      congr($((PresheafedSpace.Hom.appLE_def (σ g).asIso.hom _ _
        (PresheafedSpace.map_base_obj_le_of_comp_eq
          ((Category.id_comp _).trans (h.asIso_hom_comp g).symm) U)).symm) s).trans (hs g _)
    have hL := isLimitOfPreserves (forget CommRingCat) (limit.isLimit L)
    obtain ⟨t, ht⟩ := hi.surjective
      (E.inv ((Types.isLimitEquivSections hL).symm ⟨fun _ ↦ s, fun g ↦ hinv g.unop⟩))
    refine ⟨t, (hcomp t).trans <| (congrArg _ ht).trans <| (hι _).symm.trans <|
      (congrArg _ congr($(E.inv_hom_id) _)).trans ?_⟩
    exact Types.isLimitEquivSections_symm_apply hL _ (op (SingleObj.star H))

variable {ρ : G →* Aut X} {q : X ⟶ Y}

/-- **The geometric quotients of locally ringed spaces are the categorical quotients.** -/
theorem isGeometricQuotient_iff_isCategoricalQuotient :
    IsGeometricQuotient ρ q ↔ IsCategoricalQuotient ρ q := by
  refine ⟨IsGeometricQuotient.isCategoricalQuotient, fun h ↦ ?_⟩
  -- Replace `G` by its image in `Aut X`, which lies in the universe of `X`.
  have hsurj := ρ.rangeRestrict_surjective
  have hρ : ρ.range.subtype.comp ρ.rangeRestrict = ρ := ρ.subtype_comp_rangeRestrict
  rw [← hρ, IsGeometricQuotient.comp_iff_of_surjective hsurj]
  rw [← hρ, IsCategoricalQuotient.comp_iff_of_surjective hsurj] at h
  have : PreservesColimitsOfSize.{u, 0} forgetToSheafedSpace.{u} :=
    preservesColimitsOfSize_shrink.{0, u, u, u} _
  have hP := h.map (forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace)
  have hT := isQuotientMap_and_exists_of_isCategoricalQuotient
    (hP.map (PresheafedSpace.forget CommRingCat.{u}))
  have hS := injective_and_exists_of_isCategoricalQuotient hP
  exact ⟨h.asIso_hom_comp, hT.1, hT.2 _ _, fun U ↦ (hS U).1, fun U ↦ (hS U).2⟩

/-- **Quotients of locally ringed spaces by groups exist**: for every action of a group on a locally
ringed space `X`, the orbit space with the sheaf of invariant sections is a locally ringed space,
and a geometric quotient of `X`. -/
theorem exists_isGeometricQuotient (ρ : G →* Aut X) :
    ∃ (Y : LocallyRingedSpace.{u}) (q : X ⟶ Y), IsGeometricQuotient ρ q := by
  have : HasColimitsOfSize.{u, 0} LocallyRingedSpace.{u} := hasColimitsOfSizeShrink.{u, 0, u, u} _
  obtain ⟨Y, q, h⟩ := exists_isCategoricalQuotient ρ.range.subtype
  refine ⟨Y, q, isGeometricQuotient_iff_isCategoricalQuotient.2 ?_⟩
  rw [← ρ.subtype_comp_rangeRestrict]
  exact (IsCategoricalQuotient.comp_iff_of_surjective ρ.rangeRestrict_surjective).2 h

end Existence

end AlgebraicGeometry.LocallyRingedSpace
