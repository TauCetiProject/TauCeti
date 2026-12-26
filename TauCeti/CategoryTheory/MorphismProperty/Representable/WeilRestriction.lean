/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Representable.HomOver

/-!
# Relative morphisms and Weil restriction along a representable morphism

Let `f : Z ⟶ B` be a representable morphism of presheaves on a category `C`.

* For `x : X ⟶ B`, the presheaf of relative morphisms `Mor_B(Z, X)` has as `T`-points the pairs
  `(a, b)` of a point `a` of `B(T)` and a morphism `b : T ×_B Z ⟶ X` over `B`.
* For `z : X ⟶ Z`, the Weil restriction `Res_{Z/B}(X)` has as `T`-points the pairs `(a, b)` of a
  point `a` of `B(T)` and a morphism `b : T ×_B Z ⟶ X` over `Z`, that is, a section over the
  fiber `T ×_B Z`.

Both are cases of `CategoryTheory.Functor.relativelyRepresentable.homOver`, so restriction,
evaluation of points, functoriality in `X` and the Yoneda evaluation formula are available from
there. This file states the universal properties in the usual form, proves that both constructions
commute with base change on `B`, and shows that `Res_{Z/B}(X)` is the fiber of
`Mor_B(Z, X) ⟶ Mor_B(Z, Z)` over the identity section of `Z`. For schemes, or fppf sheaves on
them, this square gives algebraicity of `Res_{Z/B}(X)` once `B`, `Mor_B(Z, X)` and `Mor_B(Z, Z)`
are algebraic spaces, since these are closed under fiber products.

## Main declarations

All declarations are in the namespace `CategoryTheory.Functor.relativelyRepresentable`.

* `relativeHom`, `relativeHomEquiv`: the presheaf `Mor_B(Z, X)`, and the bijection between
  morphisms `V ⟶ Mor_B(Z, X)` over `B` and morphisms `V ×_B Z ⟶ X` over `B`.
* `weilRestriction`, `weilRestrictionEquiv`: the presheaf `Res_{Z/B}(X)`, and the bijection
  between morphisms `V ⟶ Res_{Z/B}(X)` over `B` and morphisms `V ×_B Z ⟶ X` over `Z`.
* `relativeHomMap`, `weilRestrictionMap`: functoriality of the two constructions in `X`.
* `weilRestrictionAdjunction`: `Res_{Z/B}` is right adjoint to base change along `f`.
* `isPullback_relativeHom`, `isPullback_weilRestriction`: compatibility with base change.
* `weilRestrictionToRelativeHom`, `relativeHomIdentity`, `isPullback_weilRestrictionToRelativeHom`:
  the cartesian square relating the two constructions.
* `weilRestrictionToRelativeHom_transfer`, `relativeHomIdentity_transfer`: the maps of that square
  commute with base change.
* `weilRestrictionIdIso`: `Res_{B/B}(X)` is `X`.

## References

* [Stacks, Lemma 97.10.1, 05Y3](https://stacks.math.columbia.edu/tag/05Y3) (relative morphisms)
* [Stacks, Section 97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8) (restriction of scalars)
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Functor.relativelyRepresentable

variable {C : Type u} [Category.{v} C] {Z B X V P Z' B' X' : Cᵒᵖ ⥤ Type v} {f : Z ⟶ B}
  (hf : yoneda.relativelyRepresentable f) {q₁ : P ⟶ Z} {q₂ : P ⟶ V} {b : V ⟶ B}

section RelativeHom

variable (x : X ⟶ B)

/-- The presheaf `Mor_B(Z, X)` of relative morphisms, for a representable morphism `f : Z ⟶ B` and
`x : X ⟶ B`. Its `T`-points are the pairs of a point `a` of `B(T)` and a morphism
`T ×_B Z ⟶ X` over `B`. -/
noncomputable abbrev relativeHom : Cᵒᵖ ⥤ Type v := hf.homOver f x

/-- The projection `Mor_B(Z, X) ⟶ B`, sending `(a, b)` to `a`. -/
noncomputable abbrev relativeHomπ : hf.relativeHom x ⟶ B := hf.homOverπ f x

/-- Postcomposition with a morphism `m : X ⟶ X'` over `B`, as a morphism
`Mor_B(Z, X) ⟶ Mor_B(Z, X')` sending `(a, b)` to `(a, b ≫ m)`. -/
noncomputable abbrev relativeHomMap {x' : X' ⟶ B} (m : X ⟶ X') (hm : m ≫ x' = x) :
    hf.relativeHom x ⟶ hf.relativeHom x' :=
  hf.homOverMap f m hm

variable {x}

/-- The morphism `b : T ×_B Z ⟶ X` of a point `(a, b)` of `Mor_B(Z, X)` lies over `B`, where
`T ×_B Z` maps to `B` through `a`. -/
theorem app_hom_relativeHom {T : C} (Q : hf.HomOverPoint f x T) :
    x.app _ Q.hom = B.map (hf.fiberSnd Q.base).op Q.base :=
  Q.app_hom.trans (hf.app_fiberFst _)

/-- **The universal property of relative morphisms.** For a pullback `P = V ×_B Z`, morphisms
`V ⟶ Mor_B(Z, X)` over `B` correspond to morphisms `V ×_B Z ⟶ X` over `B`. -/
noncomputable def relativeHomEquiv (H : IsPullback q₁ q₂ f b) :
    {u : V ⟶ hf.relativeHom x // u ≫ hf.relativeHomπ x = b} ≃
      {c : P ⟶ X // c ≫ x = q₂ ≫ b} :=
  (hf.homOverEquiv H).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [H.w])

@[simp]
theorem relativeHomEquiv_apply_coe (H : IsPullback q₁ q₂ f b)
    (u : {u : V ⟶ hf.relativeHom x // u ≫ hf.relativeHomπ x = b}) :
    (hf.relativeHomEquiv H u : P ⟶ X) = hf.homOverUncurry H.w u.val u.property :=
  hf.homOverEquiv_apply_coe H ⟨u.val, u.property⟩

@[simp]
theorem relativeHomEquiv_symm_apply_coe (H : IsPullback q₁ q₂ f b)
    (c : {c : P ⟶ X // c ≫ x = q₂ ≫ b}) :
    ((hf.relativeHomEquiv H).symm c : V ⟶ hf.relativeHom x) =
      hf.homOverCurry H c.val (c.property.trans H.w.symm) :=
  hf.homOverEquiv_symm_apply_coe H ⟨c.val, _⟩

/-- **Base change of relative morphisms.** If `Z' = B' ×_B Z` and `X' = B' ×_B X`, then
`Mor_{B'}(Z', X') = B' ×_B Mor_B(Z, X)`. -/
theorem isPullback_relativeHom {f' : Z' ⟶ B'} (hf' : yoneda.relativelyRepresentable f')
    {g : Z' ⟶ Z} {β : B' ⟶ B} (H : IsPullback g f' f β) {x' : X' ⟶ B'} {r : X' ⟶ X}
    (HX : IsPullback r x' x β) :
    IsPullback (hf.homOverTransfer hf' H H.w.symm HX.w) (hf'.relativeHomπ x')
      (hf.relativeHomπ x) β :=
  hf.isPullback_homOverTransfer hf' H _ HX

end RelativeHom

section WeilRestriction

variable (z : X ⟶ Z)

/-- The Weil restriction `Res_{Z/B}(X)` of `z : X ⟶ Z` along a representable morphism
`f : Z ⟶ B`. Its `T`-points are the pairs of a point `a` of `B(T)` and a morphism
`T ×_B Z ⟶ X` over `Z`. -/
noncomputable abbrev weilRestriction : Cᵒᵖ ⥤ Type v := hf.homOver (𝟙 Z) z

/-- The projection `Res_{Z/B}(X) ⟶ B`, sending `(a, b)` to `a`. -/
noncomputable abbrev weilRestrictionπ : hf.weilRestriction z ⟶ B := hf.homOverπ (𝟙 Z) z

/-- Postcomposition with a morphism `m : X ⟶ X'` over `Z`, as a morphism
`Res_{Z/B}(X) ⟶ Res_{Z/B}(X')` sending `(a, b)` to `(a, b ≫ m)`. -/
noncomputable abbrev weilRestrictionMap {z' : X' ⟶ Z} (m : X ⟶ X') (hm : m ≫ z' = z) :
    hf.weilRestriction z ⟶ hf.weilRestriction z' :=
  hf.homOverMap (𝟙 Z) m hm

variable {z}

/-- The morphism `b : T ×_B Z ⟶ X` of a point `(a, b)` of `Res_{Z/B}(X)` is a section over
`T ×_B Z`: its composite with `z` is the projection to `Z`. -/
theorem app_hom_weilRestriction {T : C} (Q : hf.HomOverPoint (𝟙 Z) z T) :
    z.app _ Q.hom = hf.fiberFst Q.base := by
  simpa using Q.app_hom

/-- **The universal property of Weil restriction.** For a pullback `P = V ×_B Z`, morphisms
`V ⟶ Res_{Z/B}(X)` over `B` correspond to morphisms `V ×_B Z ⟶ X` over `Z`. -/
noncomputable def weilRestrictionEquiv (H : IsPullback q₁ q₂ f b) :
    {u : V ⟶ hf.weilRestriction z // u ≫ hf.weilRestrictionπ z = b} ≃
      {c : P ⟶ X // c ≫ z = q₁} :=
  (hf.homOverEquiv H).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [Category.comp_id])

@[simp]
theorem weilRestrictionEquiv_apply_coe (H : IsPullback q₁ q₂ f b)
    (u : {u : V ⟶ hf.weilRestriction z // u ≫ hf.weilRestrictionπ z = b}) :
    (hf.weilRestrictionEquiv H u : P ⟶ X) = hf.homOverUncurry H.w u.val u.property :=
  hf.homOverEquiv_apply_coe H ⟨u.val, u.property⟩

@[simp]
theorem weilRestrictionEquiv_symm_apply_coe (H : IsPullback q₁ q₂ f b)
    (c : {c : P ⟶ X // c ≫ z = q₁}) :
    ((hf.weilRestrictionEquiv H).symm c : V ⟶ hf.weilRestriction z) =
      hf.homOverCurry H c.val (c.property.trans (Category.comp_id _).symm) :=
  hf.homOverEquiv_symm_apply_coe H ⟨c.val, _⟩

/-- Weil restriction along a representable morphism `f : Z ⟶ B`, as a functor from presheaves over
`Z` to presheaves over `B`, is right adjoint to base change along `f`. -/
noncomputable def weilRestrictionAdjunction : Over.pullback f ⊣ hf.homOverFunctor (𝟙 Z) :=
  (hf.homOverAdjunction (𝟙 Z)).ofNatIsoLeft
    (Functor.isoWhiskerLeft (Over.pullback f) (Over.mapId Z) ≪≫ Functor.rightUnitor _)

/-- The adjunction sends a morphism out of `V ×_B Z` over `Z` to its curried form. -/
theorem weilRestrictionAdjunction_homEquiv_apply_left (V : Over B) (X : Over Z)
    (c : (Over.pullback f).obj V ⟶ X) :
    (hf.weilRestrictionAdjunction.homEquiv V X c).left =
      hf.homOverCurry (IsPullback.of_hasPullback V.hom f).flip c.left
        ((Over.w c).trans (Category.comp_id _).symm) := by
  rw [weilRestrictionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_apply]
  refine (hf.homOverAdjunction_homEquiv_apply_left (𝟙 Z) V X _).trans ?_
  -- The left isomorphism of the adjunction is the identity on underlying presheaves.
  have h : (((Over.pullback f).isoWhiskerLeft (Over.mapId Z) ≪≫
      (Over.pullback f).rightUnitor).hom.app V ≫ c).left = c.left := by
    simp only [Over.comp_left, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Over.mapId_hom_app_left, Over.id_left]
    exact (congrArg (· ≫ c.left) (Category.comp_id _)).trans (Category.id_comp _)
  simp only [h]
  rfl

/-- The inverse of the adjunction sends a morphism into `Res_{Z/B}(X)` to its uncurried form. -/
theorem weilRestrictionAdjunction_homEquiv_symm_apply_left (V : Over B) (X : Over Z)
    (u : V ⟶ (hf.homOverFunctor (𝟙 Z)).obj X) :
    ((hf.weilRestrictionAdjunction.homEquiv V X).symm u).left =
      hf.homOverUncurry (IsPullback.of_hasPullback V.hom f).flip.w u.left (Over.w u) := by
  rw [weilRestrictionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Over.comp_left,
    hf.homOverAdjunction_homEquiv_symm_apply_left (𝟙 Z)]
  -- The left isomorphism of the adjunction is the identity on underlying presheaves.
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Over.comp_left,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Over.mapId_inv_app_left, Over.id_left]
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)

/-- **Base change of Weil restriction.** If `Z' = B' ×_B Z` and `X' = Z' ×_Z X`, then
`Res_{Z'/B'}(X') = B' ×_B Res_{Z/B}(X)`. -/
theorem isPullback_weilRestriction {f' : Z' ⟶ B'} (hf' : yoneda.relativelyRepresentable f')
    {g : Z' ⟶ Z} {β : B' ⟶ B} (H : IsPullback g f' f β) {z' : X' ⟶ Z'} {r : X' ⟶ X}
    (HX : IsPullback r z' z g) :
    IsPullback (hf.homOverTransfer hf' H (by simp) HX.w) (hf'.weilRestrictionπ z')
      (hf.weilRestrictionπ z) β :=
  hf.isPullback_homOverTransfer hf' H _ HX

/-- Along the identity of `B`, Weil restriction does nothing: `Res_{B/B}(X)` is `X`. -/
noncomputable def weilRestrictionIdIso (h : yoneda.relativelyRepresentable (𝟙 B)) (x : X ⟶ B) :
    h.weilRestriction x ≅ X :=
  haveI := (h.isPullback_homOver_id (𝟙 B) x).isIso_fst_of_isIso
  asIso (h.homOverUncurry (IsPullback.id_vert (h.weilRestrictionπ x)).w (𝟙 _) (Category.id_comp _))

/-- The isomorphism `Res_{B/B}(X) ≅ X` is evaluation: it uncurries the identity of
`Res_{B/B}(X)`. -/
theorem weilRestrictionIdIso_hom (h : yoneda.relativelyRepresentable (𝟙 B)) (x : X ⟶ B) :
    (h.weilRestrictionIdIso x).hom =
      h.homOverUncurry (IsPullback.id_vert (h.weilRestrictionπ x)).w (𝟙 _)
        (Category.id_comp _) := (rfl)

/-- The isomorphism `Res_{B/B}(X) ≅ X` lies over `B`. -/
@[reassoc (attr := simp)]
theorem weilRestrictionIdIso_hom_comp (h : yoneda.relativelyRepresentable (𝟙 B)) (x : X ⟶ B) :
    (h.weilRestrictionIdIso x).hom ≫ x = h.weilRestrictionπ x :=
  (homOverUncurry_comp ..).trans (Category.comp_id _)

end WeilRestriction

section Cartesian

variable (z : X ⟶ Z)

/-- The inclusion `Res_{Z/B}(X) ⟶ Mor_B(Z, X)`, regarding a section over the fiber `T ×_B Z` as a
morphism over `B`. -/
noncomputable def weilRestrictionToRelativeHom :
    hf.weilRestriction z ⟶ hf.relativeHom (z ≫ f) :=
  hf.homOverTransfer hf (β := 𝟙 B) (q := f) (r := 𝟙 X) (IsPullback.id_horiz f) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem weilRestrictionToRelativeHom_π :
    hf.weilRestrictionToRelativeHom z ≫ hf.relativeHomπ (z ≫ f) = hf.weilRestrictionπ z :=
  (homOverTransfer_π ..).trans (Category.comp_id _)

/-- The inclusion `Res_{Z/B}(X) ⟶ Mor_B(Z, X)` does not change the base point. -/
@[simp]
theorem weilRestrictionToRelativeHom_app_base {T : Cᵒᵖ} (Q : hf.HomOverPoint (𝟙 Z) z T.unop) :
    HomOverPoint.base ((hf.weilRestrictionToRelativeHom z).app T Q) = Q.base := by
  rw [← hf.homOverπ_app_apply, ← hf.homOverπ_app_apply]
  exact congr($(hf.weilRestrictionToRelativeHom_π z).app T Q)

/-- The inclusion `Res_{Z/B}(X) ⟶ Mor_B(Z, X)` does not change the values of a point. -/
@[simp]
theorem weilRestrictionToRelativeHom_app_eval {T S : C} (Q : hf.HomOverPoint (𝟙 Z) z T)
    (g : S ⟶ T) (y : Z.obj (op S))
    (h : f.app _ y =
      B.map g.op (HomOverPoint.base ((hf.weilRestrictionToRelativeHom z).app (op T) Q))) :
    HomOverPoint.eval ((hf.weilRestrictionToRelativeHom z).app (op T) Q) g y h =
      Q.eval g y (by simpa using h) := by
  have e := hf.homOverTransfer_app_eval hf (β := 𝟙 B) (q := f) (p := f) (x := z ≫ f) (p' := 𝟙 Z)
    (x' := z) (r := 𝟙 X) (IsPullback.id_horiz f) (by simp) (by simp) Q g y (by simpa using h) h
  simpa [weilRestrictionToRelativeHom] using e

/-- The inclusion `Res_{Z/B}(X) ⟶ Mor_B(Z, X)` does not change the corresponding morphism
`V ×_B Z ⟶ X`. -/
theorem homOverUncurry_weilRestrictionToRelativeHom (w : q₁ ≫ f = q₂ ≫ b)
    (u : V ⟶ hf.weilRestriction z) (hu : u ≫ hf.weilRestrictionπ z = b) :
    hf.homOverUncurry w (u ≫ hf.weilRestrictionToRelativeHom z)
      (by rw [Category.assoc, weilRestrictionToRelativeHom_π, hu]) = hf.homOverUncurry w u hu := by
  simpa [weilRestrictionToRelativeHom] using hf.homOverUncurry_transfer hf
    (IsPullback.id_horiz f) (β := 𝟙 B) (q := f) (r := 𝟙 X) (by simp) (by simp) w u hu

/-- The section `B ⟶ Mor_B(Z, Z)` given by the identity of `Z`, sending a point `a` of `B(T)` to
the projection `T ×_B Z ⟶ Z`. -/
noncomputable def relativeHomIdentity : B ⟶ hf.relativeHom f :=
  hf.homOverCurry (IsPullback.id_vert f).flip (𝟙 Z) rfl

@[reassoc (attr := simp)]
theorem relativeHomIdentity_π : hf.relativeHomIdentity ≫ hf.relativeHomπ f = 𝟙 B :=
  homOverCurry_π ..

/-- The identity section sends a point `a` of `B(T)` to a point over `a`. -/
@[simp]
theorem relativeHomIdentity_app_base {T : Cᵒᵖ} (a : B.obj T) :
    HomOverPoint.base (hf.relativeHomIdentity.app T a) = a := by
  rw [← hf.homOverπ_app_apply]
  exact congr($(hf.relativeHomIdentity_π).app T a)

/-- The value of the identity section at `(g, y)` is `y`. -/
@[simp]
theorem relativeHomIdentity_app_eval {T S : C} (a : B.obj (op T)) (g : S ⟶ T) (y : Z.obj (op S))
    (h : f.app _ y = B.map g.op (HomOverPoint.base (hf.relativeHomIdentity.app (op T) a))) :
    HomOverPoint.eval (hf.relativeHomIdentity.app (op T) a) g y h = y := by
  have H := (IsPullback.id_vert f).flip
  have e : hf.relativeHomIdentity.app (op T) a = hf.homOverPointOfHom H (𝟙 Z) rfl a :=
    hf.homOverCurry_app_apply _ _ _ _
  refine (HomOverPoint.eval_congr e rfl rfl h).trans ?_
  exact hf.homOverPointOfHom_eval H (𝟙 Z) rfl a g y _ y (by simp) (by simpa using h)

/-- The identity section of `Mor_B(Z, Z)`, restricted along `b : V ⟶ B`, corresponds to the
projection `V ×_B Z ⟶ Z`. -/
theorem homOverUncurry_relativeHomIdentity (w : q₁ ≫ f = q₂ ≫ b) :
    hf.homOverUncurry w (b ≫ hf.relativeHomIdentity) (by simp) = q₁ := by
  rw [hf.homOverUncurry_precomp (IsPullback.id_vert f).flip.w w b q₁ (by simp) w _
    hf.relativeHomIdentity_π]
  exact (congrArg (q₁ ≫ ·) (hf.homOverUncurry_curry _ _ _)).trans (Category.comp_id _)

/-- The Weil restriction is the fiber of `Mor_B(Z, X) ⟶ Mor_B(Z, Z)`, postcomposition with
`z : X ⟶ Z`, over the identity section of `Z`. -/
theorem isPullback_weilRestrictionToRelativeHom :
    IsPullback (hf.weilRestrictionToRelativeHom z) (hf.weilRestrictionπ z)
      (hf.relativeHomMap (z ≫ f) z rfl) hf.relativeHomIdentity := by
  have base {V : Cᵒᵖ ⥤ Type v} {s : V ⟶ hf.relativeHom (z ≫ f)} {t : V ⟶ B}
      (h : s ≫ hf.homOverMap f z rfl = t ≫ hf.relativeHomIdentity) :
      s ≫ hf.relativeHomπ (z ≫ f) = t := by
    simpa using h =≫ hf.relativeHomπ f
  have H {V : Cᵒᵖ ⥤ Type v} (t : V ⟶ B) := (IsPullback.of_hasPullback t f).flip
  have sec {V : Cᵒᵖ ⥤ Type v} {s : V ⟶ hf.relativeHom (z ≫ f)} {t : V ⟶ B}
      (h : s ≫ hf.homOverMap f z rfl = t ≫ hf.relativeHomIdentity) :
      hf.homOverUncurry (H t).w s (base h) ≫ z = pullback.snd t f ≫ 𝟙 Z := by
    refine (hf.homOverUncurry_postcomp (H t).w s (base h) z rfl).symm.trans ?_
    simp only [h, homOverUncurry_relativeHomIdentity, Category.comp_id]
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ hf.homOverCurry (H s.snd) _ (sec s.condition)) (fun s ↦ ?_)
    (fun s ↦ homOverCurry_π ..) fun s l h₁ h₂ ↦ ?_⟩⟩
  · refine hf.homOverUncurry_injective (H (hf.weilRestrictionπ z)) (by simp) (by simp) ?_
    rw [homOverUncurry_relativeHomIdentity, hf.homOverUncurry_postcomp _ _ (by simp)]
    have e := hf.homOverUncurry_weilRestrictionToRelativeHom z (H (hf.weilRestrictionπ z)).w (𝟙 _)
      (Category.id_comp _)
    simp only [Category.id_comp] at e
    rw [e, homOverUncurry_comp, Category.comp_id]
  · refine hf.homOverUncurry_injective (H s.snd) (by simp) (base s.condition) ?_
    rw [homOverUncurry_weilRestrictionToRelativeHom _ _ _ _ (homOverCurry_π ..),
      homOverUncurry_curry]
  · refine hf.homOverUncurry_injective (H s.snd) h₂ (homOverCurry_π ..) ?_
    rw [homOverUncurry_curry, ← homOverUncurry_weilRestrictionToRelativeHom]
    simp only [h₁]

section BaseChange

variable {f' : Z' ⟶ B'} (hf' : yoneda.relativelyRepresentable f') {g : Z' ⟶ Z} {β : B' ⟶ B}
  (H : IsPullback g f' f β) {z' : X' ⟶ Z'} {r : X' ⟶ X}

/-- The inclusion `Res_{Z/B}(X) ⟶ Mor_B(Z, X)` commutes with base change. -/
@[reassoc]
theorem weilRestrictionToRelativeHom_transfer (hr : r ≫ z = z' ≫ g) :
    hf'.weilRestrictionToRelativeHom z' ≫
        hf.homOverTransfer hf' H (p := f) (x := z ≫ f) (p' := f') (x' := z' ≫ f') (q := β) (r := r)
          H.w.symm (by rw [reassoc_of% hr, H.w, Category.assoc]) =
      hf.homOverTransfer hf' H (p := 𝟙 Z) (x := z) (p' := 𝟙 Z') (x' := z') (q := g) (r := r)
          (by simp) hr ≫
        hf.weilRestrictionToRelativeHom z := by
  simp only [weilRestrictionToRelativeHom, homOverTransfer_comp]
  -- The two composite base changes differ only by identities and the commutativity of `H`.
  convert rfl using 2 <;> simp [H.w]

/-- The identity section of `Mor_B(Z, Z)` commutes with base change. -/
@[reassoc]
theorem relativeHomIdentity_transfer :
    hf'.relativeHomIdentity ≫
        hf.homOverTransfer hf' H (p := f) (x := f) (p' := f') (x' := f') (q := β) (r := g)
          H.w.symm H.w =
      β ≫ hf.relativeHomIdentity := by
  refine hf.homOverUncurry_injective H (by simp) (by simp) ?_
  have e := hf.homOverUncurry_transfer hf' H (p := f) (x := f) (p' := f') (x' := f') (q := β)
    (r := g) H.w.symm H.w (IsPullback.id_vert f').flip.w hf'.relativeHomIdentity (by simp)
  have e' := hf'.homOverUncurry_relativeHomIdentity (IsPullback.id_vert f').flip.w
  simp only [Category.id_comp] at e e'
  rw [e, e', Category.id_comp, homOverUncurry_relativeHomIdentity]

end BaseChange

end Cartesian

end CategoryTheory.Functor.relativelyRepresentable
