/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Opens

import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Recognising pushouts of schemes

Consider a commutative square of schemes

```
W ──i──▶ X
│        │
j        f
▼        ▼
Y ──g──▶ Z
```

Suppose that its underlying square of topological spaces is a pushout, and that for every open
`U` of `Z` the square of section rings

```
Γ(Z, U) ──────▶ Γ(X, f⁻¹ U)
   │                 │
   ▼                 ▼
Γ(Y, g⁻¹ U) ──▶ Γ(W, i⁻¹ f⁻¹ U)
```

is a pullback of commutative rings. Then the square is a pushout in the category of schemes
(`CategoryTheory.CommSq.isPushout_of_isPushout_base`): `Z` is glued from `X` and `Y` along `W`
both as a space and as a ringed space, and the gluing is automatically compatible with
locality of stalks.

This is the criterion by which a ring fibre product along a surjection gives a pushout of
affine schemes, which is the affine case of Ferrand's pinching construction.

## Implementation notes

Given `a : X ⟶ T` and `b : Y ⟶ T` with `i ≫ a = j ≫ b`, the continuous map
`Z → T` comes from the topological pushout and the section map `Γ(T, V) → Γ(Z, U)` is the
pullback lift of the section maps of `a` and `b`. Every point of `Z` comes from `X` or `Y`,
so the stalk maps are local because those of `a` and `b` are.

## References

* [D. Ferrand, *Conducteur, descente et pincement*][ferrand], Théorème 5.1 and its proof.

[ferrand]: https://www.numdam.org/articles/10.24033/bsmf.2455/
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace CategoryTheory.CommSq

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (h : CommSq i j f g) (hbase : IsPushout i.base j.base f.base g.base)
  (hsec : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
    (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
  {T : Scheme.{u}} {a : X ⟶ T} {b : Y ⟶ T} (hab : i ≫ a = j ≫ b)

include hab in
private theorem base_comp_eq : i.base ≫ a.base = j.base ≫ b.base := by
  rw [← Scheme.Hom.comp_base, hab, Scheme.Hom.comp_base]

/-- The continuous map `Z → T` induced by the topological pushout. -/
private abbrev descBase : Z.carrier ⟶ T.carrier :=
  hbase.desc a.base b.base (base_comp_eq hab)

private theorem preimage_descBase_left (V : T.Opens) :
    f ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V = a ⁻¹ᵁ V :=
  congrArg (fun k ↦ (Opens.map k).obj V) (hbase.inl_desc _ _ _)

private theorem preimage_descBase_right (V : T.Opens) :
    g ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V = b ⁻¹ᵁ V :=
  congrArg (fun k ↦ (Opens.map k).obj V) (hbase.inr_desc _ _ _)

/-- The section map `Γ(T, V) ⟶ Γ(Z, U)`, for `U` the inverse image of `V`, as the pullback lift
of the section maps of `a` and `b`. -/
private def descApp (V : T.Opens) : Γ(T, V) ⟶ Γ(Z, (Opens.map (descBase hbase hab)).obj V) :=
  (hsec _).lift (a.appLE V _ (preimage_descBase_left hbase hab V).le)
    (b.appLE V _ (preimage_descBase_right hbase hab V).le) (by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact Scheme.Hom.congr_appLE _ hab _ _ _ _)

private theorem descApp_app_left (V : T.Opens) :
    descApp h hbase hsec hab V ≫ f.app _ =
      a.appLE V _ (preimage_descBase_left hbase hab V).le :=
  (hsec _).lift_fst _ _ _

private theorem descApp_app_right (V : T.Opens) :
    descApp h hbase hsec hab V ≫ g.app _ =
      b.appLE V _ (preimage_descBase_right hbase hab V).le :=
  (hsec _).lift_snd _ _ _

private theorem descApp_naturality {V V' : T.Opens} (k : V' ⟶ V) :
    T.presheaf.map k.op ≫ descApp h hbase hsec hab V' =
      descApp h hbase hsec hab V ≫
        Z.presheaf.map ((Opens.map (descBase hbase hab)).map k).op := by
  refine (hsec _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, descApp_app_left, Scheme.Hom.naturality,
      reassoc_of% descApp_app_left, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · rw [Category.assoc, Category.assoc, descApp_app_right, Scheme.Hom.naturality,
      reassoc_of% descApp_app_right, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The section maps `descApp` as a morphism of presheaves on `T`. -/
private def descC : T.presheaf ⟶ (descBase hbase hab) _* Z.presheaf where
  app V := descApp h hbase hsec hab V.unop
  naturality _ _ k := descApp_naturality h hbase hsec hab k.unop

/-- A point of `Z` on which the section `descApp t` is invertible maps into the locus on which
`t` is invertible, because the same holds for `a` and `b` and every point of `Z` comes from `X`
or `Y`. -/
private theorem descBase_mem_basicOpen {V : T.Opens} (t : Γ(T, V)) {z : Z}
    (hz : z ∈ Z.basicOpen (descApp h hbase hsec hab V t)) :
    descBase hbase hab z ∈ T.basicOpen t := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout (hbase.map (forget TopCat)) z
  · -- Membership in an inverse-image open is membership of the image point.
    have hx : x ∈ f ⁻¹ᵁ Z.basicOpen (descApp h hbase hsec hab V t) := hz
    rw [Scheme.preimage_basicOpen, ← CommRingCat.comp_apply, descApp_app_left,
      Scheme.basicOpen_appLE] at hx
    -- The image of `x` under `f.base ≫ descBase` is `descBase (f x)`.
    exact (congrArg (· ∈ T.basicOpen t)
      (ConcreteCategory.congr_hom (hbase.inl_desc _ _ _) x)).mpr hx.2
  · -- Membership in an inverse-image open is membership of the image point.
    have hy : y ∈ g ⁻¹ᵁ Z.basicOpen (descApp h hbase hsec hab V t) := hz
    rw [Scheme.preimage_basicOpen, ← CommRingCat.comp_apply, descApp_app_right,
      Scheme.basicOpen_appLE] at hy
    -- The image of `y` under `g.base ≫ descBase` is `descBase (g y)`.
    exact (congrArg (· ∈ T.basicOpen t)
      (ConcreteCategory.congr_hom (hbase.inr_desc _ _ _) y)).mpr hy.2

private theorem isLocalHom_stalkMap (z : Z) :
    IsLocalHom ((PresheafedSpace.Hom.mk (descBase hbase hab)
      (descC h hbase hsec hab)).stalkMap z).hom := by
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨V, hz, t, rfl⟩ := T.presheaf.exists_germ_eq s
  rw [PresheafedSpace.stalkMap_germ_apply] at hs
  exact (T.mem_basicOpen t _ hz).1
    (descBase_mem_basicOpen h hbase hsec hab t ((Z.mem_basicOpen _ z _).2 hs))

/-- The morphism of schemes `Z ⟶ T` induced by `a` and `b`. -/
private def desc : Z ⟶ T :=
  ⟨⟨⟨descBase hbase hab, descC h hbase hsec hab⟩, isLocalHom_stalkMap h hbase hsec hab⟩⟩

private theorem desc_app (V : T.Opens) :
    (desc h hbase hsec hab).app V = descApp h hbase hsec hab V :=
  rfl

private theorem comp_desc_left : f ≫ desc h hbase hsec hab = a := by
  refine Scheme.Hom.ext ((Scheme.Hom.comp_base _ _).trans (hbase.inl_desc _ _ _)) fun V ↦ ?_
  calc _ = a.appLE V _ (preimage_descBase_left hbase hab V).le ≫ X.presheaf.map _ :=
        congrArg (· ≫ _) (descApp_app_left h hbase hsec hab V)
    _ = a.app V := (Scheme.Hom.appLE_map _ _ _).trans (Scheme.Hom.appLE_eq_app _)

private theorem comp_desc_right : g ≫ desc h hbase hsec hab = b := by
  refine Scheme.Hom.ext ((Scheme.Hom.comp_base _ _).trans (hbase.inr_desc _ _ _)) fun V ↦ ?_
  calc _ = b.appLE V _ (preimage_descBase_right hbase hab V).le ≫ Y.presheaf.map _ :=
        congrArg (· ≫ _) (descApp_app_right h hbase hsec hab V)
    _ = b.app V := (Scheme.Hom.appLE_map _ _ _).trans (Scheme.Hom.appLE_eq_app _)

private theorem eq_desc {m : Z ⟶ T} (hm₁ : f ≫ m = a) (hm₂ : g ≫ m = b) :
    m = desc h hbase hsec hab := by
  have hm : m.base = descBase hbase hab := hbase.hom_ext
    (by rw [← Scheme.Hom.comp_base, hm₁, hbase.inl_desc])
    (by rw [← Scheme.Hom.comp_base, hm₂, hbase.inr_desc])
  refine Scheme.Hom.ext hm fun V ↦ (hsec _).hom_ext ?_ ?_
  · refine Eq.trans ?_ (descApp_app_left h hbase hsec hab V).symm
    rw [Category.assoc, Scheme.Hom.naturality,
      ← Scheme.Hom.congr_appLE _ hm₁ V _ (by rw [Scheme.Hom.comp_preimage, hm]) _,
      Scheme.Hom.comp_appLE]
    -- `appLE` is `app` followed by a restriction; restrictions between two given opens agree.
    rfl
  · refine Eq.trans ?_ (descApp_app_right h hbase hsec hab V).symm
    rw [Category.assoc, Scheme.Hom.naturality,
      ← Scheme.Hom.congr_appLE _ hm₂ V _ (by rw [Scheme.Hom.comp_preimage, hm]) _,
      Scheme.Hom.comp_appLE]
    -- `appLE` is `app` followed by a restriction; restrictions between two given opens agree.
    rfl

omit hab in
include hbase hsec in
/-- **Recognising pushouts of schemes.** A commutative square of schemes is a pushout if its
underlying square of topological spaces is a pushout and its section rings over every open of
the bottom-right corner form a pullback square. -/
theorem isPushout_of_isPushout_base : IsPushout i j f g :=
  .of_isColimit' h <| PushoutCocone.IsColimit.mk _
    (fun s ↦ desc h hbase hsec s.condition) (fun s ↦ comp_desc_left h hbase hsec s.condition)
    (fun s ↦ comp_desc_right h hbase hsec s.condition)
    (fun s _ hm₁ hm₂ ↦ eq_desc h hbase hsec s.condition hm₁ hm₂)

end CategoryTheory.CommSq
