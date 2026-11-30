/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Base change and geometric fibres of finite étale schemes

Finite étale morphisms are stable under base change, so pulling back along `f : T ⟶ S`
restricts Mathlib's `Over.pullback f` to a functor `FiniteEtaleScheme.pullback f` from finite
étale `S`-schemes to finite étale `T`-schemes (`pullback_obj_left`, `pullback_hom_ext`). Base
change along identities and composites is identified with the identity and with composites of base
changes by `pullbackId` and `pullbackComp`, whose components are those of `Over.pullbackId` and
`Over.pullbackComp`. These identifications are coherent: `pullbackComp x (𝟙 S)` is the base
change of `pullbackId` (`pullbackComp_id_inv_app_comp_eqToHom`), and the two identifications of
base change along a triple composite agree (`pullbackComp_comp_inv_app_comp_eqToHom`), up to the
equalities `x ≫ 𝟙 S = x` and `x ≫ f ≫ g = (x ≫ f) ≫ g`. In particular, base change along a
scheme isomorphism is an equivalence of categories (`pullbackIsoEquiv`).

More generally, `pullbackCongr` identifies base change along equal morphisms `f₁ = f₂`, and
`pullbackCompIsoOfEq` identifies `pullback g ⋙ pullback f ≅ pullback fg` along any factorization
`f ≫ g = fg`. Using these, `pullbackTransport` and `pullbackTransportIso` move morphisms and
isomorphisms between pullbacks along commuting triangles `m ≫ g₁ = a₁` and `m ≫ g₂ = a₂`,
equipped with `Limits.pullback` projection rules, identity/composition and mixed composition rules,
and gluing compatibility (`pullbackCompIsoOfEq_inv_map_comp_eq_of_fst_eq`), used for the gluing
and limit-descent arguments in `TauCeti.AlgebraicGeometry.FiniteEtale.Spreading`.

For a geometric point `x : Spec Ω ⟶ S`, with `Ω` a separably closed field, the
*geometric fibre functor* `FiniteEtaleScheme.fiber x` sends a finite étale `S`-scheme `X` to the
finite set attached to `X ×_S Spec Ω` by the classification of finite étale schemes over a
separably closed field. Its automorphism group is the étale fundamental group `π₁(S, x)`
(`FiniteEtaleScheme.EtaleFundamentalGroup x`), and an étale path from `x` to a geometric point
`y : Spec Ω' ⟶ S` (`FiniteEtaleScheme.EtalePath x y`) is a natural isomorphism
`fiber x ≅ fiber y`. Paths are not required to stay in a connected component and no base points
are chosen, so the paths between all geometric points of `S` form a groupoid whose identity,
inverse and composition are `Iso.refl`, `Iso.symm` and `Iso.trans`.

Further structure on these is developed elsewhere. `TauCeti.CategoryTheory.Aut.Torsor` makes
`π₁(S, y)` act simply transitively on the paths from `x` to `y` by postcomposition, and
`π₁(S, x)ᵐᵒᵖ` by precomposition; a path `γ` from `x` to `y` identifies `π₁(S, x)` with
`π₁(S, y)` by conjugation, `Iso.conjAut γ`, which is a homeomorphism for the profinite topologies
(`CategoryTheory.Iso.continuousConjAut`, in `TauCeti.CategoryTheory.Galois.Topology`). Over a
connected base any two geometric points are joined by a path
(`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso`, in
`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category`), so the paths from `x` to `y` form a
torsor under `π₁(S, y)`; over a disconnected base,
`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Component` describes which geometric points are
joined by paths.

The fibre functor is corepresented by the geometric point itself:
`FiniteEtaleScheme.fiberCompInclIso` identifies `fiber x` with the set of lifts of `x` to
`X`, that is, with morphisms `Over.mk x ⟶ X` in `Over S`. Its proof combines the adjunction
`Over.map x ⊣ Over.pullback x` with `equivOfIsSepClosedFunctorCompInclIso`, which identifies
the finite set attached to a finite étale `Spec Ω`-scheme with its set of sections; the lift
attached to a point is that section composed with the projection `X ×_S Spec Ω ⟶ X`
(`fiberCompInclIso_hom_app_left`).
Changing the geometric point along a morphism of bases is `pullbackCompFiberIso`, compatibly with
identities and composites (`pullbackCompFiberIso_id_hom_app`, `pullbackCompFiberIso_comp_hom_app`).
On lifts, `pullbackCompFiberIso` composes a lift to `X ×_S T` with the projection to `X`
(`fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left`).
These compatibilities make the étale fundamental group functorial in the scheme.

## Main definitions

* `TauCeti.FiniteEtaleScheme.pullback`: base change of finite étale schemes.
* `TauCeti.FiniteEtaleScheme.pullbackCongr`: identification of base change along equal morphisms.
* `TauCeti.FiniteEtaleScheme.pullbackCompIsoOfEq`: identification of iterated base change along
  a factorization `f ≫ g = fg`.
* `TauCeti.FiniteEtaleScheme.pullbackTransport` and
  `TauCeti.FiniteEtaleScheme.pullbackTransportIso`: transport of morphisms and isomorphisms
  between pullbacks along factorizations.
* `TauCeti.FiniteEtaleScheme.fiber`: the geometric fibre functor at a geometric point.
* `TauCeti.FiniteEtaleScheme.EtaleFundamentalGroup x`: the étale fundamental group `π₁(S, x)`.
* `TauCeti.FiniteEtaleScheme.EtalePath x y`: étale paths from `x` to `y`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* H. W. Lenstra, *Galois theory for schemes*, Section 5.
* The Stacks Project, Section 58.5 (*Finite étale covers of schemes*) and Section 58.6
  (tag 0BND, *Fundamental groups of schemes*).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T U V : Scheme.{u}}

/-- Base change of finite étale schemes along `f : T ⟶ S`, sending `X` to `X ×_S T` over `T`.
On underlying objects over the bases it is Mathlib's `Over.pullback f`. -/
@[expose] noncomputable def pullback (f : T ⟶ S) : FiniteEtaleScheme S ⥤ FiniteEtaleScheme T :=
  (finiteEtaleSchemeProperty T).lift ((finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f)
    fun X ↦ (finiteEtaleSchemeProperty_iff _).mpr
      ⟨inferInstanceAs (IsFinite (Limits.pullback.snd X.obj.hom f)),
        inferInstanceAs (Etale (Limits.pullback.snd X.obj.hom f))⟩

/-- Forgetting finiteness and étaleness, base change is `Over.pullback`. -/
@[simp]
theorem pullback_comp_ι (f : T ⟶ S) :
    pullback f ⋙ (finiteEtaleSchemeProperty T).ι =
      (finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f :=
  (rfl)

/-- The scheme over `T` underlying a base change is `Over.pullback f` of the original. -/
@[simp]
theorem pullback_obj_obj (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    ((pullback f).obj X).obj = (Over.pullback f).obj X.obj :=
  (rfl)

/-- The underlying scheme of `(pullback f).obj X` is `Limits.pullback X.obj.hom f`. -/
theorem pullback_obj_left (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    ((pullback f).obj X).obj.left = Limits.pullback X.obj.hom f :=
  (rfl)

/-- On morphisms, base change is `Over.pullback f`. -/
@[simp]
theorem pullback_map_hom (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (g : X ⟶ Y) :
    ((pullback f).map g).hom = (Over.pullback f).map g.hom :=
  (rfl)

/-- First projection of `((pullback f).map g).hom.left`. -/
@[reassoc]
theorem pullback_map_left_fst (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (g : X ⟶ Y) :
    ((pullback f).map g).hom.left ≫ Limits.pullback.fst Y.obj.hom f =
      Limits.pullback.fst X.obj.hom f ≫ g.hom.left :=
  Over.pullback_map_left_fst f g.hom

/-- Two morphisms into `(pullback f).obj Y` are equal if their compositions with
`Limits.pullback.fst Y.obj.hom f` agree. -/
theorem pullback_hom_ext {f : T ⟶ S} {X : FiniteEtaleScheme T} {Y : FiniteEtaleScheme S}
    {v₁ v₂ : X ⟶ (pullback f).obj Y}
    (h : v₁.hom.left ≫ Limits.pullback.fst Y.obj.hom f =
      v₂.hom.left ≫ Limits.pullback.fst Y.obj.hom f) :
    v₁ = v₂ :=
  ObjectProperty.hom_ext _ <| Over.pullback_hom_ext h

/-- Base change along the identity is the identity, with components those of
`Over.pullbackId`. -/
noncomputable def pullbackId : pullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Over.pullbackId.app X.obj))
    fun f ↦ ObjectProperty.hom_ext _ (Over.pullbackId.hom.naturality f.hom)

/-- The components of `pullbackId.hom` are those of `Over.pullbackId.hom`. -/
@[simp]
theorem pullbackId_hom_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.hom.app X).hom = Over.pullbackId.hom.app X.obj :=
  (rfl)

/-- The components of `pullbackId.inv` are those of `Over.pullbackId.inv`. -/
@[simp]
theorem pullbackId_inv_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.inv.app X).hom = Over.pullbackId.inv.app X.obj :=
  (rfl)

/-- Base change along a composite is the composite of the base changes, with components those
of `Over.pullbackComp`. -/
noncomputable def pullbackComp (f : T ⟶ S) (g : S ⟶ U) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ ((Over.pullbackComp f g).app X.obj))
    fun h ↦ ObjectProperty.hom_ext _ ((Over.pullbackComp f g).hom.naturality h.hom)

/-- The components of `(pullbackComp f g).hom` are those of `Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_hom_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).hom.app X).hom = (Over.pullbackComp f g).hom.app X.obj :=
  (rfl)

/-- The components of `(pullbackComp f g).inv` are those of `Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).inv.app X).hom = (Over.pullbackComp f g).inv.app X.obj :=
  (rfl)

/-- Base change along `x : T ⟶ S` of the identification `pullbackId` of base change along the
identity is the composition isomorphism `pullbackComp x (𝟙 S)`, up to the equality
`x ≫ 𝟙 S = x`. -/
@[reassoc]
theorem pullbackComp_id_inv_app_comp_eqToHom (x : T ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackComp x (𝟙 S)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.comp_id x)) =
      (pullback x).map (pullbackId.hom.app X) :=
  -- Morphisms of finite étale schemes, and `eqToHom` between them, are those of `Over T`.
  ObjectProperty.hom_ext _ (Over.pullbackComp_id_inv_app_comp_eqToHom x X.obj)

/-- The two ways of identifying base change along `x ≫ f ≫ g` with the composite of the base
changes along `g`, `f` and `x` agree, up to the equality `x ≫ f ≫ g = (x ≫ f) ≫ g`. -/
@[reassoc]
theorem pullbackComp_comp_inv_app_comp_eqToHom (x : V ⟶ T) (f : T ⟶ S) (g : S ⟶ U)
    (X : FiniteEtaleScheme U) :
    (pullbackComp x (f ≫ g)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.assoc x f g).symm) =
      (pullback x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackComp x f).inv.app ((pullback g).obj X) ≫ (pullbackComp (x ≫ f) g).inv.app X :=
  -- As above, the identity is checked in `Over V`. The component lemmas reduce it to the coherence
  -- of `Over.pullbackCompIsoOfEq`, whose objects agree with these by `pullback_obj_obj`.
  ObjectProperty.hom_ext _ (by
    have h := Over.pullbackCompIsoOfEq_hom_app_eq (a := f) (b := g) (x := x)
      rfl rfl rfl (Category.assoc x f g).symm X.obj
    simp only [Over.pullbackCompIsoOfEq_hom_app, Over.pullbackCompIsoOfEq_rfl, Iso.symm_hom,
      Iso.symm_inv] at h
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
      pullbackComp_inv_app_hom, pullbackComp_hom_app_hom, pullback_map_hom]
    exact h)

section Congr

/-- Pullback functors along equal base morphisms are naturally isomorphic. -/
noncomputable def pullbackCongr {f₁ f₂ : T ⟶ S} (h : f₁ = f₂) : pullback f₁ ≅ pullback f₂ :=
  eqToIso (congrArg pullback h)

/-- Along `rfl`, `pullbackCongr` is the identity natural isomorphism. -/
@[simp] theorem pullbackCongr_refl (f : T ⟶ S) :
    pullbackCongr (rfl : f = f) = Iso.refl (pullback f) := (rfl)

variable {f₁ f₂ : T ⟶ S}

/-- `pullbackCongr` reverses along `Eq.symm`. -/
@[simp] theorem pullbackCongr_symm (h : f₁ = f₂) :
    (pullbackCongr h).symm = pullbackCongr h.symm := by subst h; rfl

private lemma eqToIso_congrArg_pullback_hom_app_hom {f g : T ⟶ S} (h : f = g)
    (X : FiniteEtaleScheme S) :
    ((eqToIso (congrArg pullback h)).hom.app X).hom =
      eqToHom (congrArg (fun k ↦ (Over.pullback k).obj X.obj) h) := by
  subst h; rfl

/-- The components of `(pullbackCongr h).hom` are `eqToHom` along `h`. -/
theorem pullbackCongr_hom_app (h : f₁ = f₂) (X : FiniteEtaleScheme S) :
    (pullbackCongr h).hom.app X = eqToHom (congrArg (fun f ↦ (pullback f).obj X) h) := by
  subst h; rfl

/-- The components of `(pullbackCongr h).inv` are `eqToHom` along `h.symm`. -/
theorem pullbackCongr_inv_app (h : f₁ = f₂) (X : FiniteEtaleScheme S) :
    (pullbackCongr h).inv.app X = eqToHom (congrArg (fun f ↦ (pullback f).obj X) h.symm) := by
  subst h; rfl

/-- The components of `(pullbackCongr h).hom` are those of `Over.pullbackCongr`. -/
theorem pullbackCongr_hom_app_hom (h : f₁ = f₂) (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).hom.app X).hom = (Over.pullbackCongr h).hom.app X.obj :=
  (eqToIso_congrArg_pullback_hom_app_hom h X).trans (Over.pullbackCongr_hom_app h X.obj).symm

/-- The components of `(pullbackCongr h).inv` are those of `Over.pullbackCongr`. -/
theorem pullbackCongr_inv_app_hom (h : f₁ = f₂) (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).inv.app X).hom = (Over.pullbackCongr h).inv.app X.obj := by
  rw [← Iso.symm_hom, ← Iso.symm_hom, pullbackCongr_symm, Over.pullbackCongr_symm]
  exact pullbackCongr_hom_app_hom h.symm X

/-- First projection of `(pullbackCongr h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_hom_app_hom_left_fst (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).hom.app X).hom.left ≫ Limits.pullback.fst X.obj.hom f₂ =
      Limits.pullback.fst X.obj.hom f₁ := by
  rw [pullbackCongr_hom_app_hom]; exact Over.pullbackCongr_hom_app_left_fst h X.obj

/-- Reassociated first projection of `(pullbackCongr h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_hom_app_hom_left_fst_assoc (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : X.obj.left ⟶ Z) :
    ((pullbackCongr h).hom.app X).hom.left ≫ Limits.pullback.fst X.obj.hom f₂ ≫ k =
      Limits.pullback.fst X.obj.hom f₁ ≫ k := by
  rw [pullbackCongr_hom_app_hom]; exact Over.pullbackCongr_hom_app_left_fst_assoc h X.obj k

/-- Second projection of `(pullbackCongr h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_hom_app_hom_left_snd (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).hom.app X).hom.left ≫ Limits.pullback.snd X.obj.hom f₂ =
      Limits.pullback.snd X.obj.hom f₁ := by
  rw [pullbackCongr_hom_app_hom]; exact Over.pullbackCongr_hom_app_left_snd h X.obj

/-- Reassociated second projection of `(pullbackCongr h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_hom_app_hom_left_snd_assoc (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : T ⟶ Z) :
    ((pullbackCongr h).hom.app X).hom.left ≫ Limits.pullback.snd X.obj.hom f₂ ≫ k =
      Limits.pullback.snd X.obj.hom f₁ ≫ k := by
  rw [pullbackCongr_hom_app_hom]; exact Over.pullbackCongr_hom_app_left_snd_assoc h X.obj k

/-- First projection of `(pullbackCongr h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_inv_app_hom_left_fst (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).inv.app X).hom.left ≫ Limits.pullback.fst X.obj.hom f₁ =
      Limits.pullback.fst X.obj.hom f₂ := by
  rw [pullbackCongr_inv_app_hom]; exact Over.pullbackCongr_inv_app_left_fst h X.obj

/-- Reassociated first projection of `(pullbackCongr h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_inv_app_hom_left_fst_assoc (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : X.obj.left ⟶ Z) :
    ((pullbackCongr h).inv.app X).hom.left ≫ Limits.pullback.fst X.obj.hom f₁ ≫ k =
      Limits.pullback.fst X.obj.hom f₂ ≫ k := by
  rw [pullbackCongr_inv_app_hom]; exact Over.pullbackCongr_inv_app_left_fst_assoc h X.obj k

/-- Second projection of `(pullbackCongr h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_inv_app_hom_left_snd (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) :
    ((pullbackCongr h).inv.app X).hom.left ≫ Limits.pullback.snd X.obj.hom f₁ =
      Limits.pullback.snd X.obj.hom f₂ := by
  rw [pullbackCongr_inv_app_hom]; exact Over.pullbackCongr_inv_app_left_snd h X.obj

/-- Reassociated second projection of `(pullbackCongr h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCongr_inv_app_hom_left_snd_assoc (h : f₁ = f₂)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : T ⟶ Z) :
    ((pullbackCongr h).inv.app X).hom.left ≫ Limits.pullback.snd X.obj.hom f₁ ≫ k =
      Limits.pullback.snd X.obj.hom f₂ ≫ k := by
  rw [pullbackCongr_inv_app_hom]; exact Over.pullbackCongr_inv_app_left_snd_assoc h X.obj k

end Congr

section CompIsoOfEq

/-- Natural isomorphism `pullback g ⋙ pullback f ≅ pullback fg` from `f ≫ g = fg`. -/
noncomputable def pullbackCompIsoOfEq (f : U ⟶ T) (g : T ⟶ S) (fg : U ⟶ S) (h : f ≫ g = fg) :
    pullback g ⋙ pullback f ≅ pullback fg := (pullbackComp f g).symm ≪≫ pullbackCongr h

variable {f : U ⟶ T} {g : T ⟶ S} {fg : U ⟶ S}

/-- Forward component of `pullbackCompIsoOfEq` at `X`. -/
theorem pullbackCompIsoOfEq_hom_app (h : f ≫ g = fg) (X : FiniteEtaleScheme S) :
    (pullbackCompIsoOfEq f g fg h).hom.app X =
      (pullbackComp f g).inv.app X ≫ (pullbackCongr h).hom.app X := (rfl)

/-- Inverse component of `pullbackCompIsoOfEq` at `X`. -/
theorem pullbackCompIsoOfEq_inv_app (h : f ≫ g = fg) (X : FiniteEtaleScheme S) :
    (pullbackCompIsoOfEq f g fg h).inv.app X =
      (pullbackCongr h).inv.app X ≫ (pullbackComp f g).hom.app X := (rfl)

/-- Underlying morphism of `(pullbackCompIsoOfEq f g fg h).hom.app X`. -/
theorem pullbackCompIsoOfEq_hom_app_hom (h : f ≫ g = fg) (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).hom.app X).hom =
      (Over.pullbackCompIsoOfEq h).hom.app X.obj := by
  rw [pullbackCompIsoOfEq_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    pullbackComp_inv_app_hom, pullbackCongr_hom_app_hom, Over.pullbackCongr_hom_app,
    Over.pullbackCompIsoOfEq_hom_app]; rfl

/-- Underlying morphism of `(pullbackCompIsoOfEq f g fg h).inv.app X`. -/
theorem pullbackCompIsoOfEq_inv_app_hom (h : f ≫ g = fg) (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).inv.app X).hom =
      (Over.pullbackCompIsoOfEq h).inv.app X.obj := by
  rw [pullbackCompIsoOfEq_inv_app, ObjectProperty.FullSubcategory.comp_hom,
    pullbackCongr_inv_app_hom, pullbackComp_hom_app_hom, Over.pullbackCongr_inv_app,
    Over.pullbackCompIsoOfEq_inv_app]; rfl

/-- First projection of `(pullbackCompIsoOfEq f g fg h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCompIsoOfEq_hom_app_hom_left_fst (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).hom.app X).hom.left ≫ Limits.pullback.fst X.obj.hom fg =
      Limits.pullback.fst (Limits.pullback.snd X.obj.hom g) f ≫
        Limits.pullback.fst X.obj.hom g := by
  rw [pullbackCompIsoOfEq_hom_app_hom]; exact Over.pullbackCompIsoOfEq_hom_app_left_fst h X.obj

/-- Reassociated first projection of `(pullbackCompIsoOfEq f g fg h).hom.app X` on underlying
schemes. -/
@[simp] theorem pullbackCompIsoOfEq_hom_app_hom_left_fst_assoc (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : X.obj.left ⟶ Z) :
    ((pullbackCompIsoOfEq f g fg h).hom.app X).hom.left ≫ Limits.pullback.fst X.obj.hom fg ≫ k =
      Limits.pullback.fst (Limits.pullback.snd X.obj.hom g) f ≫
        Limits.pullback.fst X.obj.hom g ≫ k := by
  rw [pullbackCompIsoOfEq_hom_app_hom]
  exact Over.pullbackCompIsoOfEq_hom_app_left_fst_assoc h X.obj k

/-- Second projection of `(pullbackCompIsoOfEq f g fg h).hom.app X` on underlying schemes. -/
@[simp] theorem pullbackCompIsoOfEq_hom_app_hom_left_snd (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).hom.app X).hom.left ≫ Limits.pullback.snd X.obj.hom fg =
      Limits.pullback.snd (Limits.pullback.snd X.obj.hom g) f := by
  rw [pullbackCompIsoOfEq_hom_app_hom]; exact Over.pullbackCompIsoOfEq_hom_app_left_snd h X.obj

/-- Reassociated second projection of `(pullbackCompIsoOfEq f g fg h).hom.app X` on underlying
schemes. -/
@[simp] theorem pullbackCompIsoOfEq_hom_app_hom_left_snd_assoc (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : U ⟶ Z) :
    ((pullbackCompIsoOfEq f g fg h).hom.app X).hom.left ≫ Limits.pullback.snd X.obj.hom fg ≫ k =
      Limits.pullback.snd (Limits.pullback.snd X.obj.hom g) f ≫ k := by
  rw [pullbackCompIsoOfEq_hom_app_hom]
  exact Over.pullbackCompIsoOfEq_hom_app_left_snd_assoc h X.obj k

/-- First projection of `(pullbackCompIsoOfEq f g fg h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCompIsoOfEq_inv_app_hom_left_fst (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).inv.app X).hom.left ≫
        Limits.pullback.fst (Limits.pullback.snd X.obj.hom g) f =
      Limits.pullback.map X.obj.hom fg X.obj.hom g (𝟙 _) f (𝟙 _) (by simp) (by simp [h]) := by
  rw [pullbackCompIsoOfEq_inv_app_hom]; exact Over.pullbackCompIsoOfEq_inv_app_left_fst h X.obj

/-- Reassociated first projection of `(pullbackCompIsoOfEq f g fg h).inv.app X` on underlying
schemes. -/
@[simp] theorem pullbackCompIsoOfEq_inv_app_hom_left_fst_assoc (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : Limits.pullback X.obj.hom g ⟶ Z) :
    ((pullbackCompIsoOfEq f g fg h).inv.app X).hom.left ≫
        Limits.pullback.fst (Limits.pullback.snd X.obj.hom g) f ≫ k =
      Limits.pullback.map X.obj.hom fg X.obj.hom g (𝟙 _) f (𝟙 _) (by simp) (by simp [h]) ≫ k := by
  rw [pullbackCompIsoOfEq_inv_app_hom]
  exact Over.pullbackCompIsoOfEq_inv_app_left_fst_assoc h X.obj k

/-- Second projection of `(pullbackCompIsoOfEq f g fg h).inv.app X` on underlying schemes. -/
@[simp] theorem pullbackCompIsoOfEq_inv_app_hom_left_snd (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) :
    ((pullbackCompIsoOfEq f g fg h).inv.app X).hom.left ≫
        Limits.pullback.snd (Limits.pullback.snd X.obj.hom g) f =
      Limits.pullback.snd X.obj.hom fg := by
  rw [pullbackCompIsoOfEq_inv_app_hom]; exact Over.pullbackCompIsoOfEq_inv_app_left_snd h X.obj

/-- Reassociated second projection of `(pullbackCompIsoOfEq f g fg h).inv.app X` on underlying
schemes. -/
@[simp] theorem pullbackCompIsoOfEq_inv_app_hom_left_snd_assoc (h : f ≫ g = fg)
    (X : FiniteEtaleScheme S) {Z : Scheme.{u}} (k : U ⟶ Z) :
    ((pullbackCompIsoOfEq f g fg h).inv.app X).hom.left ≫
        Limits.pullback.snd (Limits.pullback.snd X.obj.hom g) f ≫ k =
      Limits.pullback.snd X.obj.hom fg ≫ k := by
  rw [pullbackCompIsoOfEq_inv_app_hom]
  exact Over.pullbackCompIsoOfEq_inv_app_left_snd_assoc h X.obj k

/-- Associativity of `pullbackCompIsoOfEq.inv`: decomposing `pullback fgh` via `fg ≫ h = fgh`
and `f ≫ g = fg` agrees with decomposing via `f ≫ gh = fgh` and `g ≫ h = gh`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_comp_inv_app {W : Scheme.{u}} {f : W ⟶ U} {g : U ⟶ T} {h : T ⟶ S}
    {fg : W ⟶ T} {gh : U ⟶ S} {fgh : W ⟶ S}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : f ≫ gh = fgh) (hfgh₂ : fg ≫ h = fgh)
    (X : FiniteEtaleScheme S) :
    (pullbackCompIsoOfEq fg h fgh hfgh₂).inv.app X ≫
        (pullbackCompIsoOfEq f g fg hfg).inv.app ((pullback h).obj X) =
      (pullbackCompIsoOfEq f gh fgh hfgh₁).inv.app X ≫
        (pullback f).map ((pullbackCompIsoOfEq g h gh hgh).inv.app X) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackCompIsoOfEq_inv_app_hom,
    pullback_map_hom]
  exact Over.pullbackCompIsoOfEq_comp_inv_app hfg hgh hfgh₁ hfgh₂ X.obj

/-- Associativity of `pullbackCompIsoOfEq.hom`: composing `pullbackCompIsoOfEq f g fg` and
`pullbackCompIsoOfEq fg h fgh` agrees with `pullbackCompIsoOfEq g h gh` and
`pullbackCompIsoOfEq f gh fgh`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_comp_hom_app {W : Scheme.{u}} {f : W ⟶ U} {g : U ⟶ T} {h : T ⟶ S}
    {fg : W ⟶ T} {gh : U ⟶ S} {fgh : W ⟶ S}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : f ≫ gh = fgh) (hfgh₂ : fg ≫ h = fgh)
    (X : FiniteEtaleScheme S) :
    (pullbackCompIsoOfEq f g fg hfg).hom.app ((pullback h).obj X) ≫
        (pullbackCompIsoOfEq fg h fgh hfgh₂).hom.app X =
      (pullback f).map ((pullbackCompIsoOfEq g h gh hgh).hom.app X) ≫
        (pullbackCompIsoOfEq f gh fgh hfgh₁).hom.app X := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackCompIsoOfEq_hom_app_hom,
    pullback_map_hom]
  exact Over.pullbackCompIsoOfEq_comp_hom_app hfg hgh hfgh₁ hfgh₂ X.obj

/-- Transport a morphism between pullbacks of finite étale schemes along `m : A ⟶ B` using
identifications `h₁ : m ≫ g₁ = a₁` and `h₂ : m ≫ g₂ = a₂`. -/
noncomputable def pullbackTransport {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂) :
    (pullback a₁).obj Y₁ ⟶ (pullback a₂).obj Y₂ :=
  (pullbackCompIsoOfEq m g₁ a₁ h₁).inv.app Y₁ ≫ (pullback m).map φ ≫
    (pullbackCompIsoOfEq m g₂ a₂ h₂).hom.app Y₂

/-- Transport an isomorphism between pullbacks of finite étale schemes along `m : A ⟶ B` using
identifications `h₁ : m ≫ g₁ = a₁` and `h₂ : m ≫ g₂ = a₂`. -/
noncomputable def pullbackTransportIso {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (e : (pullback g₁).obj Y₁ ≅ (pullback g₂).obj Y₂) :
    (pullback a₁).obj Y₁ ≅ (pullback a₂).obj Y₂ :=
  ((pullbackCompIsoOfEq m g₁ a₁ h₁).app Y₁).symm ≪≫ (pullback m).mapIso e ≪≫
    (pullbackCompIsoOfEq m g₂ a₂ h₂).app Y₂

/-- Underlying `Over` morphism of `pullbackTransport h₁ h₂ φ`. -/
@[simp] theorem pullbackTransport_hom {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂) :
    (pullbackTransport h₁ h₂ φ).hom = Over.pullbackTransport h₁ h₂ φ.hom := by
  simp only [pullbackTransport, ObjectProperty.FullSubcategory.comp_hom,
    pullbackCompIsoOfEq_inv_app_hom, pullbackCompIsoOfEq_hom_app_hom, pullback_map_hom]
  exact (Over.pullbackTransport_def h₁ h₂ φ.hom).symm

/-- Unfolding equation for `pullbackTransport`. -/
theorem pullbackTransport_def {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂) :
    pullbackTransport h₁ h₂ φ =
      (pullbackCompIsoOfEq m g₁ a₁ h₁).inv.app Y₁ ≫ (pullback m).map φ ≫
        (pullbackCompIsoOfEq m g₂ a₂ h₂).hom.app Y₂ :=
  (rfl)

/-- The forward morphism of `pullbackTransportIso h₁ h₂ e` is `pullbackTransport h₁ h₂ e.hom`. -/
@[simp] theorem pullbackTransportIso_hom {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (e : (pullback g₁).obj Y₁ ≅ (pullback g₂).obj Y₂) :
    (pullbackTransportIso h₁ h₂ e).hom = pullbackTransport h₁ h₂ e.hom :=
  (rfl)

/-- The inverse morphism of `pullbackTransportIso h₁ h₂ e` is `pullbackTransport h₂ h₁ e.inv`. -/
@[simp] theorem pullbackTransportIso_inv {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (e : (pullback g₁).obj Y₁ ≅ (pullback g₂).obj Y₂) :
    (pullbackTransportIso h₁ h₂ e).inv = pullbackTransport h₂ h₁ e.inv := by
  simp [pullbackTransportIso, pullbackTransport]

/-- Transporting the identity morphism recovers the identity morphism. -/
@[simp] theorem pullbackTransport_id {A B S : Scheme.{u}} {m : A ⟶ B} {g : B ⟶ S} {a : A ⟶ S}
    (h : m ≫ g = a) (Y : FiniteEtaleScheme S) :
    pullbackTransport h h (𝟙 ((pullback g).obj Y)) = 𝟙 ((pullback a).obj Y) := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom, ObjectProperty.FullSubcategory.id_hom]
  exact Over.pullbackTransport_id h Y.obj

/-- Transporting a composite of morphisms equals the composite of their transports. -/
theorem pullbackTransport_comp_hom {A B S₁ S₂ S₃ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {g₃ : B ⟶ S₃} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂} {a₃ : A ⟶ S₃}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂) (h₃ : m ≫ g₃ = a₃)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂} {Y₃ : FiniteEtaleScheme S₃}
    (φ₁ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂)
    (φ₂ : (pullback g₂).obj Y₂ ⟶ (pullback g₃).obj Y₃) :
    pullbackTransport h₁ h₃ (φ₁ ≫ φ₂) =
      pullbackTransport h₁ h₂ φ₁ ≫ pullbackTransport h₂ h₃ φ₂ := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom, ObjectProperty.FullSubcategory.comp_hom]
  exact Over.pullbackTransport_comp_hom h₁ h₂ h₃ φ₁.hom φ₂.hom

/-- Transporting the identity isomorphism gives `Iso.refl`. -/
@[simp] theorem pullbackTransportIso_refl {A B S : Scheme.{u}} {m : A ⟶ B} {g : B ⟶ S}
    {a : A ⟶ S} (h : m ≫ g = a) (Y : FiniteEtaleScheme S) :
    pullbackTransportIso h h (Iso.refl ((pullback g).obj Y)) = Iso.refl ((pullback a).obj Y) := by
  ext1; simp

/-- Symmetry of `pullbackTransportIso` swaps the two transport equations and inverts the
isomorphism. -/
@[simp] theorem pullbackTransportIso_symm {A B S₁ S₂ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (e : (pullback g₁).obj Y₁ ≅ (pullback g₂).obj Y₂) :
    (pullbackTransportIso h₁ h₂ e).symm = pullbackTransportIso h₂ h₁ e.symm := by
  ext1; simp

/-- Transporting a composition of isomorphisms equals the composition of their transports. -/
theorem pullbackTransportIso_trans {A B S₁ S₂ S₃ : Scheme.{u}} {m : A ⟶ B}
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} {g₃ : B ⟶ S₃} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂} {a₃ : A ⟶ S₃}
    (h₁ : m ≫ g₁ = a₁) (h₂ : m ≫ g₂ = a₂) (h₃ : m ≫ g₃ = a₃)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂} {Y₃ : FiniteEtaleScheme S₃}
    (e₁ : (pullback g₁).obj Y₁ ≅ (pullback g₂).obj Y₂)
    (e₂ : (pullback g₂).obj Y₂ ≅ (pullback g₃).obj Y₃) :
    pullbackTransportIso h₁ h₃ (e₁ ≪≫ e₂) =
      pullbackTransportIso h₁ h₂ e₁ ≪≫ pullbackTransportIso h₂ h₃ e₂ := by
  ext1; exact pullbackTransport_comp_hom h₁ h₂ h₃ e₁.hom e₂.hom

/-- Transporting a morphism between pullbacks of finite étale schemes along `m₂` and then along
`m₁` agrees with transporting along `m = m₁ ≫ m₂`. -/
theorem pullbackTransport_comp {A B D S₁ S₂ : Scheme.{u}}
    {m₁ : A ⟶ B} {m₂ : B ⟶ D} {m : A ⟶ D}
    {g₁ : D ⟶ S₁} {g₂ : D ⟶ S₂} {b₁ : B ⟶ S₁} {b₂ : B ⟶ S₂} {a₁ : A ⟶ S₁} {a₂ : A ⟶ S₂}
    (hm : m₁ ≫ m₂ = m) (hm₂₁ : m₂ ≫ g₁ = b₁) (hm₂₂ : m₂ ≫ g₂ = b₂)
    (hm₁₁ : m₁ ≫ b₁ = a₁) (hm₁₂ : m₁ ≫ b₂ = a₂) (ha₁ : m ≫ g₁ = a₁) (ha₂ : m ≫ g₂ = a₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂) :
    pullbackTransport hm₁₁ hm₁₂ (pullbackTransport hm₂₁ hm₂₂ φ) =
      pullbackTransport ha₁ ha₂ φ := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom]
  exact Over.pullbackTransport_comp hm hm₂₁ hm₂₂ hm₁₁ hm₁₂ ha₁ ha₂ φ.hom

/-- Transporting a morphism between pullbacks of finite étale schemes along a morphism equal to
the identity recovers the morphism. -/
theorem pullbackTransport_of_eq_id {B S₁ S₂ : Scheme.{u}} {m : B ⟶ B} (hm : m = 𝟙 B)
    {g₁ : B ⟶ S₁} {g₂ : B ⟶ S₂} (h₁ : m ≫ g₁ = g₁) (h₂ : m ≫ g₂ = g₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback g₁).obj Y₁ ⟶ (pullback g₂).obj Y₂) :
    pullbackTransport h₁ h₂ φ = φ := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom]
  exact Over.pullbackTransport_of_eq_id hm h₁ h₂ φ.hom

/-- Mixed composition rule: transporting a `pullbackCompIsoOfEq`-conjugate along `a : A ⟶ B`
commutes `pullbackTransport` inside `pullbackCompIsoOfEq`. -/
theorem pullbackTransport_pullbackCompIsoOfEq_conj {A B C S₁ S₂ : Scheme.{u}}
    {a : A ⟶ B} {b : B ⟶ C} {ab : A ⟶ C} (hab : a ≫ b = ab)
    {f₁ : C ⟶ S₁} {f₂ : C ⟶ S₂} {bf₁ : B ⟶ S₁} {bf₂ : B ⟶ S₂} {abf₁ : A ⟶ S₁} {abf₂ : A ⟶ S₂}
    (hbf₁ : b ≫ f₁ = bf₁) (hbf₂ : b ≫ f₂ = bf₂) (habf₁ : a ≫ bf₁ = abf₁) (habf₂ : a ≫ bf₂ = abf₂)
    (hflat₁ : ab ≫ f₁ = abf₁) (hflat₂ : ab ≫ f₂ = abf₂)
    {Y₁ : FiniteEtaleScheme S₁} {Y₂ : FiniteEtaleScheme S₂}
    (φ : (pullback b).obj ((pullback f₁).obj Y₁) ⟶ (pullback b).obj ((pullback f₂).obj Y₂)) :
    pullbackTransport habf₁ habf₂
        ((pullbackCompIsoOfEq b f₁ bf₁ hbf₁).inv.app Y₁ ≫ φ ≫
          (pullbackCompIsoOfEq b f₂ bf₂ hbf₂).hom.app Y₂) =
      (pullbackCompIsoOfEq ab f₁ abf₁ hflat₁).inv.app Y₁ ≫
        pullbackTransport hab hab φ ≫
        (pullbackCompIsoOfEq ab f₂ abf₂ hflat₂).hom.app Y₂ := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullbackCompIsoOfEq_inv_app_hom, pullbackCompIsoOfEq_hom_app_hom]
  exact
    Over.pullbackTransport_pullbackCompIsoOfEq_conj hab hbf₁ hbf₂ habf₁ habf₂ hflat₁ hflat₂ φ.hom

/-- Mixed composition rule: precomposing `pullbackTransport hmi h₂ φ` with a mapped morphism `e`
commutes with `pullbackTransport hmij h₂`. -/
theorem pullbackTransport_comp_map_inv {A B C D S₂ : Scheme.{u}}
    {m : A ⟶ B} {i₁ : B ⟶ C} {g₁ : A ⟶ C} {j₁ : C ⟶ D} {ij₁ : B ⟶ D} {gj₁ : A ⟶ D}
    {g₂ : B ⟶ S₂} {a₂ : A ⟶ S₂}
    (hmi : m ≫ i₁ = g₁) (hij : i₁ ≫ j₁ = ij₁) (hmij : m ≫ ij₁ = gj₁) (hgj : g₁ ≫ j₁ = gj₁)
    (h₂ : m ≫ g₂ = a₂) {Y₁ : FiniteEtaleScheme D} {Y₂ : FiniteEtaleScheme S₂}
    {V : FiniteEtaleScheme C} (e : (pullback j₁).obj Y₁ ⟶ V)
    (φ : (pullback i₁).obj V ⟶ (pullback g₂).obj Y₂) :
    (pullbackCompIsoOfEq g₁ j₁ gj₁ hgj).inv.app Y₁ ≫ (pullback g₁).map e ≫
        pullbackTransport hmi h₂ φ =
      pullbackTransport hmij h₂
        ((pullbackCompIsoOfEq i₁ j₁ ij₁ hij).inv.app Y₁ ≫ (pullback i₁).map e ≫ φ) := by
  apply ObjectProperty.hom_ext
  simp only [pullbackTransport_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullbackCompIsoOfEq_inv_app_hom, pullback_map_hom]
  exact Over.pullbackTransport_comp_map_inv hmi hij hmij hgj h₂ e.hom φ.hom

/-- Projection cancellation for an isomorphism `e : (pullback j).obj V' ≅ V` of finite étale
schemes transported along `pullbackCompIsoOfEq f j ij h`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_map_hom_fst_inv_fst
    {Inf U UW : Scheme.{u}} {f : Inf ⟶ U} {j : U ⟶ UW} {ij : Inf ⟶ UW}
    (h : f ≫ j = ij) {V' : FiniteEtaleScheme UW} {V : FiniteEtaleScheme U}
    (e : (pullback j).obj V' ≅ V) :
    ((pullbackCompIsoOfEq f j ij h).inv.app V' ≫ (pullback f).map e.hom).hom.left ≫
        Limits.pullback.fst V.obj.hom f ≫ e.inv.hom.left ≫ Limits.pullback.fst V'.obj.hom j =
      Limits.pullback.fst V'.obj.hom ij := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackCompIsoOfEq_inv_app_hom,
    pullback_map_hom]
  exact
    Over.pullbackCompIsoOfEq_inv_map_hom_fst_inv_fst h ((finiteEtaleSchemeProperty U).ι.mapIso e)

/-- Gluing compatibility along `pullbackCompIsoOfEq` for finite étale schemes: if chart
isomorphisms `e₁ : j₁^* Y ≅ Y₁` and `e₂ : j₂^* Y ≅ Y₂` satisfy underlying projection
compatibility with `e : i₁^* Y₁ ⟶ i₂^* Y₂` on a commuting square `i₁ ≫ j₁ = ij = i₂ ≫ j₂`, then
the transported compatibility equation holds in `FiniteEtaleScheme Inf`. -/
theorem pullbackCompIsoOfEq_inv_map_comp_eq_of_fst_eq
    {Inf W₁ W₂ S : Scheme.{u}} {i₁ : Inf ⟶ W₁} {i₂ : Inf ⟶ W₂} {j₁ : W₁ ⟶ S} {j₂ : W₂ ⟶ S}
    {ij : Inf ⟶ S} (h₁ : i₁ ≫ j₁ = ij) (h₂ : i₂ ≫ j₂ = ij)
    {Y : FiniteEtaleScheme S} {Y₁ : FiniteEtaleScheme W₁} {Y₂ : FiniteEtaleScheme W₂}
    [Mono (Limits.pullback.fst Y.obj.hom j₂)]
    (e₁ : (pullback j₁).obj Y ≅ Y₁) (e₂ : (pullback j₂).obj Y ≅ Y₂)
    (e : (pullback i₁).obj Y₁ ⟶ (pullback i₂).obj Y₂)
    (hcompat :
      Limits.pullback.fst Y₁.obj.hom i₁ ≫ e₁.inv.hom.left ≫ Limits.pullback.fst Y.obj.hom j₁ =
        e.hom.left ≫ Limits.pullback.fst Y₂.obj.hom i₂ ≫ e₂.inv.hom.left ≫
          Limits.pullback.fst Y.obj.hom j₂) :
    (pullbackCompIsoOfEq i₁ j₁ ij h₁).inv.app Y ≫ (pullback i₁).map e₁.hom ≫ e =
      (pullbackCompIsoOfEq i₂ j₂ ij h₂).inv.app Y ≫ (pullback i₂).map e₂.hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackCompIsoOfEq_inv_app_hom,
    pullback_map_hom]
  exact Over.pullbackCompIsoOfEq_inv_map_comp_eq_of_fst_eq (Y := Y.obj) (Y₁ := Y₁.obj)
    (Y₂ := Y₂.obj) h₁ h₂ ((finiteEtaleSchemeProperty W₁).ι.mapIso e₁)
    ((finiteEtaleSchemeProperty W₂).ι.mapIso e₂) e.hom hcompat

end CompIsoOfEq

/-- Base change of finite étale schemes along a scheme isomorphism is an equivalence, with unit and
counit given directly by `pullbackId` and `pullbackComp`. -/
noncomputable def pullbackIsoEquiv (e : T ≅ S) :
    FiniteEtaleScheme S ≌ FiniteEtaleScheme T where
  functor := pullback e.hom
  inverse := pullback e.inv
  unitIso := pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
    pullbackComp e.inv e.hom
  counitIso := (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
    pullbackId
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom, pullbackId_inv_app_hom,
      pullbackId_hom_app_hom, pullbackComp_hom_app_hom, pullbackComp_inv_app_hom,
      ObjectProperty.FullSubcategory.id_hom]
    rw [eqToIso_congrArg_pullback_hom_app_hom e.inv_hom_id.symm,
      eqToIso_congrArg_pullback_hom_app_hom e.hom_inv_id]
    exact Over.pullback_iso_triangle e X.obj

/-- The forward functor of `pullbackIsoEquiv e` is base change along `e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_functor (e : T ≅ S) :
    (pullbackIsoEquiv e).functor = pullback e.hom :=
  (rfl)

/-- The inverse functor of `pullbackIsoEquiv e` is base change along `e.inv`. -/
@[simp]
theorem pullbackIsoEquiv_inverse (e : T ≅ S) :
    (pullbackIsoEquiv e).inverse = pullback e.inv :=
  (rfl)

/-- The unit of `pullbackIsoEquiv e` is built from `pullbackId` and `pullbackComp e.inv e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_unitIso (e : T ≅ S) :
    (pullbackIsoEquiv e).unitIso ≪≫ eqToIso (by
      rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) =
      pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
        pullbackComp e.inv e.hom := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.comp_id _

/-- The counit of `pullbackIsoEquiv e` is built from `pullbackComp e.hom e.inv` and `pullbackId`. -/
@[simp]
theorem pullbackIsoEquiv_counitIso (e : T ≅ S) :
    eqToIso (by rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) ≪≫
      (pullbackIsoEquiv e).counitIso =
      (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
        pullbackId := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.id_comp _

/-- Base change of finite étale schemes along an isomorphism is an equivalence of categories. -/
instance isEquivalence_pullback (f : T ⟶ S) [IsIso f] : (pullback f).IsEquivalence := by
  rw [← asIso_hom f, ← pullbackIsoEquiv_functor]
  exact (pullbackIsoEquiv (asIso f)).isEquivalence_functor

/-- Faithfulness of `FiniteEtaleScheme.pullback` composes along any factorization `h ≫ f = g` of
base morphisms. -/
theorem faithful_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Faithful] [(pullback f).Faithful] : (pullback g).Faithful :=
  Functor.Faithful.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

/-- Fullness of `FiniteEtaleScheme.pullback` composes along any factorization `h ≫ f = g` of base
morphisms. -/
theorem full_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Full] [(pullback f).Full] : (pullback g).Full :=
  Functor.Full.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The geometric fibre functor at a geometric point `x : Spec Ω ⟶ S`, for `Ω` separably
closed: a finite étale `S`-scheme `X` goes to the finite set classifying `X ×_S Spec Ω`. -/
@[expose] noncomputable def fiber (x : Spec (.of Ω) ⟶ S) : FiniteEtaleScheme S ⥤ FintypeCat.{u} :=
  pullback x ⋙ (equivOfIsSepClosed Ω).functor

/-- The geometric fibre functor is base change to the geometric point followed by the
classification of finite étale schemes over a separably closed field. -/
theorem fiber_def (x : Spec (.of Ω) ⟶ S) :
    fiber x = pullback x ⋙ (equivOfIsSepClosed Ω).functor :=
  (rfl)

/-- The **étale fundamental group** `π₁(S, x)` of a scheme `S` at a geometric point
`x : Spec Ω ⟶ S`: the group of automorphisms of the geometric fibre functor at `x` on finite
étale `S`-schemes. Its profinite topology is Mathlib's topology on automorphism groups of
functors to finite sets, available by importing `Mathlib.CategoryTheory.Galois.Topology`. -/
abbrev EtaleFundamentalGroup (x : Spec (.of Ω) ⟶ S) :=
  Aut (fiber x)

/-- The **étale paths** from a geometric point `x` to a geometric point `y` of a scheme `S`: the
natural isomorphisms between their geometric fibre functors on finite étale `S`-schemes. -/
abbrev EtalePath (x : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ S) :=
  fiber x ≅ fiber y

/-- The geometric fibre functor at `x` is corepresented by `x`: the fibre of `X` is naturally
the set of lifts of `x` to `X`, that is, of morphisms `Over.mk x ⟶ X` over `S`. -/
noncomputable def fiberCompInclIso (x : Spec (.of Ω) ⟶ S) :
    fiber x ⋙ FintypeCat.incl ≅
      (finiteEtaleSchemeProperty S).ι ⋙ coyoneda.obj (op (Over.mk x)) :=
  Iso.symm <| Functor.isoWhiskerLeft _
      (coyoneda.mapIso (Over.isoMk (Iso.refl _) :
          (Over.map x).obj (Over.mk (𝟙 _)) ≅ Over.mk x).op ≪≫
        (Over.mapPullbackAdj x).compCoyonedaIso.app (op (Over.mk (𝟙 _)))) ≪≫
    Functor.isoWhiskerLeft (pullback x) (equivOfIsSepClosedFunctorCompInclIso Ω).symm

/-- A lift `g : Over.mk x ⟶ X` of the geometric point `x` gives the point of the fibre
corresponding, under `equivOfIsSepClosedFunctorCompInclIso`, to the section of `X ×_S Spec Ω`
adjoint to `g` under `Over.map x ⊣ Over.pullback x`. -/
theorem fiberCompInclIso_inv_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (g : Over.mk x ⟶ X.obj) :
    (fiberCompInclIso x).inv.app X g =
      (equivOfIsSepClosedFunctorCompInclIso Ω).inv.app ((pullback x).obj X)
        ((Over.mapPullbackAdj x).homEquiv _ _ (Over.homMk (𝟙 _) ≫ g)) :=
  (rfl)

/-- A point `y` of the fibre gives the lift of `x` adjoint, under `Over.map x ⊣ Over.pullback x`,
to the section of `X ×_S Spec Ω` corresponding to `y` under
`equivOfIsSepClosedFunctorCompInclIso`. -/
theorem fiberCompInclIso_hom_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    (fiberCompInclIso x).hom.app X y =
      Over.homMk (𝟙 _) ≫ ((Over.mapPullbackAdj x).homEquiv _ _).symm
        ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y) :=
  (rfl)

/-- The lift of `x` given by a point `y` of the fibre is the section of `X ×_S Spec Ω`
corresponding to `y` under `equivOfIsSepClosedFunctorCompInclIso`, composed with the projection
`X ×_S Spec Ω ⟶ X`. -/
theorem fiberCompInclIso_hom_app_left (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    ((fiberCompInclIso x).hom.app X y).left =
      ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y).left ≫
        Limits.pullback.fst _ _ := by
  rw [fiberCompInclIso_hom_app_apply]
  simp only [Over.comp_left, Over.homMk_left, Category.id_comp]
  -- `Over.mapPullbackAdj` has no projection lemma for its hom-equivalence; this is the
  -- computation rule in its definition.
  rfl

variable (Ω) in
/-- The geometric fibre functor of `Spec Ω` at its identity point is the classification of
finite étale schemes over the separably closed field `Ω` by finite sets. -/
noncomputable def fiberIdIso : fiber (𝟙 (Spec (.of Ω))) ≅ (equivOfIsSepClosed Ω).functor :=
  Functor.isoWhiskerRight pullbackId _ ≪≫ Functor.leftUnitor _

variable (Ω) in
/-- The components of `fiberIdIso` are the images of those of `pullbackId`. -/
@[simp]
theorem fiberIdIso_hom_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).hom.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.hom.app X) :=
  (rfl)

variable (Ω) in
/-- The components of `(fiberIdIso Ω).inv` are the images of those of `pullbackId.inv`. -/
@[simp]
theorem fiberIdIso_inv_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).inv.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.inv.app X) :=
  (rfl)

/-- Base change along `f : T ⟶ S` followed by the geometric fibre at `x : Spec Ω ⟶ T` is the
geometric fibre at the composite geometric point `x ≫ f`. -/
noncomputable def pullbackCompFiberIso (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T) :
    pullback f ⋙ fiber x ≅ fiber (x ≫ f) :=
  Functor.isoWhiskerRight (pullbackComp x f).symm _

/-- The components of `pullbackCompFiberIso` are the images of those of `pullbackComp`. -/
@[simp]
theorem pullbackCompFiberIso_hom_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).hom.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).inv.app X) :=
  (rfl)

/-- The components of `(pullbackCompFiberIso f x).inv` are the images of those of
`pullbackComp`. -/
@[simp]
theorem pullbackCompFiberIso_inv_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).inv.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).hom.app X) :=
  (rfl)

/-- Changing the geometric point along the identity: `pullbackCompFiberIso (𝟙 S) x` is the
geometric fibre of `pullbackId`, up to the equality `x ≫ 𝟙 S = x`. -/
@[reassoc]
theorem pullbackCompFiberIso_id_hom_app (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso (𝟙 S) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.comp_id x)) =
      (fiber x).map (pullbackId.hom.app X) := by
  -- The geometric fibre is base change followed by `(equivOfIsSepClosed Ω).functor`
  -- (`fiber_def`), so this is the image of `pullbackComp_id_inv_app_comp_eqToHom` under it.
  have := congrArg (equivOfIsSepClosed Ω).functor.map (pullbackComp_id_inv_app_comp_eqToHom x X)
  rw [Functor.map_comp, eqToHom_map] at this
  exact this

/-- Changing the geometric point along a composite `f ≫ g` is changing it along `f` and then
along `g`, up to the equality `x ≫ f ≫ g = (x ≫ f) ≫ g`. -/
@[reassoc]
theorem pullbackCompFiberIso_comp_hom_app (f : T ⟶ S) (g : S ⟶ U) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme U) :
    (pullbackCompFiberIso (f ≫ g) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.assoc x f g).symm) =
      (fiber x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackCompFiberIso f x).hom.app ((pullback g).obj X) ≫
          (pullbackCompFiberIso g (x ≫ f)).hom.app X := by
  -- As above, this is the image of `pullbackComp_comp_inv_app_comp_eqToHom` under
  -- `(equivOfIsSepClosed Ω).functor`.
  have := congrArg (equivOfIsSepClosed Ω).functor.map
    (pullbackComp_comp_inv_app_comp_eqToHom x f g X)
  rw [Functor.map_comp, eqToHom_map, Functor.map_comp, Functor.map_comp] at this
  exact this

/-- A point of the geometric fibre at `x` of the base change `X ×_S T` is a lift of `x` to
`X ×_S T`. Its image under `pullbackCompFiberIso`, a point of the geometric fibre of `X` at
`x ≫ f`, is the lift of `x ≫ f` obtained by composing with the projection `X ×_S T ⟶ X`. -/
theorem fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left (f : T ⟶ S)
    (x : Spec (.of Ω) ⟶ T) (X : FiniteEtaleScheme S) (z : (fiber x).obj ((pullback f).obj X)) :
    ((fiberCompInclIso (x ≫ f)).hom.app X ((pullbackCompFiberIso f x).hom.app X z)).left =
      ((fiberCompInclIso x).hom.app ((pullback f).obj X) z).left ≫
        Limits.pullback.fst _ _ := by
  have h := NatTrans.naturality_apply (equivOfIsSepClosedFunctorCompInclIso Ω).hom
    ((pullbackComp x f).inv.app X) z
  have key
      (s : Over.mk (𝟙 (Spec (.of Ω))) ⟶ (Over.pullback x).obj ((Over.pullback f).obj X.obj)) :
      (s ≫ (Over.pullbackComp x f).inv.app X.obj).left ≫ Limits.pullback.fst X.obj.hom (x ≫ f) =
        (s.left ≫ Limits.pullback.fst _ x) ≫ Limits.pullback.fst X.obj.hom f := by
    simp [Over.pullbackComp]
  rw [fiberCompInclIso_hom_app_left, fiberCompInclIso_hom_app_left, pullbackCompFiberIso_hom_app]
  -- `erw`: the naturality square is stated for the composite `equivOfIsSepClosed Ω ⋙ incl`.
  erw [h]
  -- The coyoneda functor acts on a section by postcomposition, and the components of
  -- `pullbackComp` are those of `Over.pullbackComp` (`pullbackComp_inv_app_hom`).
  exact key _

end TauCeti.FiniteEtaleScheme
