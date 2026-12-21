/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Opens

import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Algebra.Category.Ring.Pullback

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

For any scheme pushout, the global section rings form a pullback in `CommRingCat`.
Compatible sections and units glue uniquely, and the map on global units identifies
`Γ(Z, ⊤)ˣ` with the pairs of units on `X` and `Y` that agree on `W`.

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

/-- The continuous map `Z → T` induced by the topological pushout. -/
private abbrev descBase : Z.carrier ⟶ T.carrier :=
  hbase.desc a.base b.base (Scheme.Hom.base_comp_base_eq_base_comp_base hab)

/-- If `φ.base ≫ e = c.base`, then the inverse image along `φ` of the inverse image along `e` of
an open is its inverse image along `c`. -/
private theorem preimage_eq_of_base_comp {X' : Scheme.{u}} {φ : X' ⟶ Z} {c : X' ⟶ T}
    {e : Z.carrier ⟶ T.carrier} (hφ : φ.base ≫ e = c.base) (V : T.Opens) :
    φ ⁻¹ᵁ (Opens.map e).obj V = c ⁻¹ᵁ V :=
  congrArg (fun k ↦ (Opens.map k).obj V) hφ

/-- The section map `Γ(T, V) ⟶ Γ(Z, U)`, for `U` the inverse image of `V`, as the pullback lift
of the section maps of `a` and `b`. -/
private def descApp (V : T.Opens) : Γ(T, V) ⟶ Γ(Z, (Opens.map (descBase hbase hab)).obj V) :=
  (hsec _).lift (a.appLE V _ (preimage_eq_of_base_comp (hbase.inl_desc _ _ _) V).le)
    (b.appLE V _ (preimage_eq_of_base_comp (hbase.inr_desc _ _ _) V).le) (by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact Scheme.Hom.congr_appLE _ hab _ _ _ _)

private theorem descApp_app_left (V : T.Opens) :
    descApp h hbase hsec hab V ≫ f.app _ =
      a.appLE V _ (preimage_eq_of_base_comp (hbase.inl_desc _ _ _) V).le :=
  (hsec _).lift_fst _ _ _

private theorem descApp_app_right (V : T.Opens) :
    descApp h hbase hsec hab V ≫ g.app _ =
      b.appLE V _ (preimage_eq_of_base_comp (hbase.inr_desc _ _ _) V).le :=
  (hsec _).lift_snd _ _ _

/-! The lemmas below concern one side `φ : X' ⟶ Z` of the square (`f` or `g`), together with the
morphism `c : X' ⟶ T` (`a` or `b`) that it should compose with the glued morphism to. Each is
stated once and applied to both sides. -/

private theorem descApp_naturality_comp_app {X' : Scheme.{u}} {φ : X' ⟶ Z} {c : X' ⟶ T}
    (hφ : φ.base ≫ descBase hbase hab = c.base)
    (hs : ∀ V, descApp h hbase hsec hab V ≫ φ.app ((Opens.map (descBase hbase hab)).obj V) =
      c.appLE V (φ ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V)
        (preimage_eq_of_base_comp hφ V).le)
    {V V' : T.Opens} (k : V' ⟶ V) :
    (T.presheaf.map k.op ≫ descApp h hbase hsec hab V') ≫ φ.app _ =
      (descApp h hbase hsec hab V ≫
        Z.presheaf.map ((Opens.map (descBase hbase hab)).map k).op) ≫ φ.app _ := by
  rw [Category.assoc, Category.assoc, hs, Scheme.Hom.naturality, reassoc_of% hs,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- A point of `X'` whose image in `Z` lies where the section `descApp t` is invertible is mapped
into the locus on which `t` is invertible. -/
private theorem descBase_mem_basicOpen_of_side {X' : Scheme.{u}} {φ : X' ⟶ Z} {c : X' ⟶ T}
    (hφ : φ.base ≫ descBase hbase hab = c.base)
    (hs : ∀ V, descApp h hbase hsec hab V ≫ φ.app ((Opens.map (descBase hbase hab)).obj V) =
      c.appLE V (φ ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V)
        (preimage_eq_of_base_comp hφ V).le)
    {V : T.Opens} (t : Γ(T, V)) (x : X')
    (hx : φ.base x ∈ Z.basicOpen (descApp h hbase hsec hab V t)) :
    descBase hbase hab (φ.base x) ∈ T.basicOpen t := by
  -- Membership in an inverse-image open is membership of the image point.
  replace hx : x ∈ φ ⁻¹ᵁ Z.basicOpen (descApp h hbase hsec hab V t) := hx
  rw [Scheme.preimage_basicOpen, ← CommRingCat.comp_apply, hs, Scheme.basicOpen_appLE] at hx
  -- The image of `x` under `φ.base ≫ descBase` is `descBase (φ x)`.
  exact (congrArg (· ∈ T.basicOpen t) (ConcreteCategory.congr_hom hφ x)).mpr hx.2

private theorem descApp_naturality {V V' : T.Opens} (k : V' ⟶ V) :
    T.presheaf.map k.op ≫ descApp h hbase hsec hab V' =
      descApp h hbase hsec hab V ≫
        Z.presheaf.map ((Opens.map (descBase hbase hab)).map k).op :=
  (hsec _).hom_ext
    (descApp_naturality_comp_app h hbase hsec hab (hbase.inl_desc _ _ _)
      (descApp_app_left h hbase hsec hab) k)
    (descApp_naturality_comp_app h hbase hsec hab (hbase.inr_desc _ _ _)
      (descApp_app_right h hbase hsec hab) k)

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
  exacts [descBase_mem_basicOpen_of_side h hbase hsec hab (hbase.inl_desc _ _ _)
      (descApp_app_left h hbase hsec hab) t x hz,
    descBase_mem_basicOpen_of_side h hbase hsec hab (hbase.inr_desc _ _ _)
      (descApp_app_right h hbase hsec hab) t y hz]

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

private theorem comp_desc_of_side {X' : Scheme.{u}} {φ : X' ⟶ Z} {c : X' ⟶ T}
    (hφ : φ.base ≫ descBase hbase hab = c.base)
    (hs : ∀ V, descApp h hbase hsec hab V ≫ φ.app ((Opens.map (descBase hbase hab)).obj V) =
      c.appLE V (φ ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V)
        (preimage_eq_of_base_comp hφ V).le) :
    φ ≫ desc h hbase hsec hab = c := by
  refine Scheme.Hom.ext ((Scheme.Hom.comp_base _ _).trans hφ) fun V ↦ ?_
  calc _ = c.appLE V _ (preimage_eq_of_base_comp hφ V).le ≫ X'.presheaf.map _ :=
        congrArg (· ≫ _) (hs V)
    _ = c.app V := (Scheme.Hom.appLE_map _ _ _).trans (Scheme.Hom.appLE_eq_app _)

/-- A morphism `m : Z ⟶ T` with `φ ≫ m = c` has, after restriction, the same section maps
along `φ` as the glued morphism. -/
private theorem app_map_app_of_side {X' : Scheme.{u}} {φ : X' ⟶ Z} {c : X' ⟶ T}
    (hφ : φ.base ≫ descBase hbase hab = c.base)
    (hs : ∀ V, descApp h hbase hsec hab V ≫ φ.app ((Opens.map (descBase hbase hab)).obj V) =
      c.appLE V (φ ⁻¹ᵁ (Opens.map (descBase hbase hab)).obj V)
        (preimage_eq_of_base_comp hφ V).le)
    {m : Z ⟶ T} (hm : φ ≫ m = c) (V : T.Opens)
    (k : Opposite.op (m ⁻¹ᵁ V) ⟶ Opposite.op ((Opens.map (descBase hbase hab)).obj V)) :
    (m.app V ≫ Z.presheaf.map k) ≫ φ.app _ = descApp h hbase hsec hab V ≫ φ.app _ := by
  rw [hs, Category.assoc, Scheme.Hom.naturality, ← Scheme.Hom.appLE_eq_app φ,
    Scheme.Hom.appLE_map]
  exact (Scheme.Hom.comp_appLE _ _ _ _ _).symm.trans (Scheme.Hom.congr_appLE _ hm _ _ _ _)

private theorem eq_desc {m : Z ⟶ T} (hm₁ : f ≫ m = a) (hm₂ : g ≫ m = b) :
    m = desc h hbase hsec hab := by
  have hm : m.base = descBase hbase hab := hbase.hom_ext
    (by rw [← Scheme.Hom.comp_base, hm₁, hbase.inl_desc])
    (by rw [← Scheme.Hom.comp_base, hm₂, hbase.inr_desc])
  exact Scheme.Hom.ext hm fun V ↦ (hsec _).hom_ext
    (app_map_app_of_side h hbase hsec hab (hbase.inl_desc _ _ _)
      (descApp_app_left h hbase hsec hab) hm₁ V _)
    (app_map_app_of_side h hbase hsec hab (hbase.inr_desc _ _ _)
      (descApp_app_right h hbase hsec hab) hm₂ V _)

omit hab in
include hbase hsec in
/-- **Recognising pushouts of schemes.** A commutative square of schemes is a pushout if its
underlying square of topological spaces is a pushout and its section rings over every open of
the bottom-right corner form a pullback square. -/
theorem isPushout_of_isPushout_base : IsPushout i j f g :=
  .of_isColimit' h <| PushoutCocone.IsColimit.mk _
    (fun s ↦ desc h hbase hsec s.condition)
    (fun s ↦ comp_desc_of_side h hbase hsec s.condition (hbase.inl_desc _ _ _)
      (descApp_app_left h hbase hsec _))
    (fun s ↦ comp_desc_of_side h hbase hsec s.condition (hbase.inr_desc _ _ _)
      (descApp_app_right h hbase hsec _))
    (fun s _ hm₁ hm₂ ↦ eq_desc h hbase hsec s.condition hm₁ hm₂)

end CategoryTheory.CommSq

section SectionsAndUnits

open AlgebraicGeometry CategoryTheory

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

namespace AlgebraicGeometry.Scheme.Hom

/-- The map `u ↦ (f^* u, g^* u)` on global units. -/
def unitsPullbackProdHom (f : X ⟶ Z) (g : Y ⟶ Z) : Γ(Z, ⊤)ˣ →* Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ :=
  MonoidHom.prod (Units.map f.appTop.hom.toMonoidHom) (Units.map g.appTop.hom.toMonoidHom)

/-- The difference map `(uX, uY) ↦ i^* uX * (j^* uY)⁻¹` on global units. -/
def unitsDiffHom (i : W ⟶ X) (j : W ⟶ Y) : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ →* Γ(W, ⊤)ˣ :=
  (Units.map i.appTop.hom.toMonoidHom).coprod (Units.map j.appTop.hom.toMonoidHom)⁻¹

@[simp]
theorem unitsPullbackProdHom_apply (f : X ⟶ Z) (g : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    unitsPullbackProdHom f g u =
      (Units.map f.appTop.hom.toMonoidHom u, Units.map g.appTop.hom.toMonoidHom u) := (rfl)

@[simp]
theorem unitsDiffHom_apply (i : W ⟶ X) (j : W ⟶ Y) (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    unitsDiffHom i j p =
      Units.map i.appTop.hom.toMonoidHom p.1 * (Units.map j.appTop.hom.toMonoidHom p.2)⁻¹ := (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPushout

open AlgebraicGeometry.Scheme.Hom

/-- The global sections of a pushout form a pullback square of commutative rings. -/
theorem isPullback_appTop (h : IsPushout i j f g) :
    IsPullback f.appTop g.appTop i.appTop j.appTop :=
  (Scheme.Γ.map_isPullback h.op).flip

/-- Two global sections on `Z` with equal pullbacks to `X` and `Y` are equal. -/
theorem appTop_ext (h : IsPushout i j f g) {r₁ r₂ : Γ(Z, ⊤)}
    (hX : f.appTop r₁ = f.appTop r₂) (hY : g.appTop r₁ = g.appTop r₂) : r₁ = r₂ :=
  Types.ext_of_isPullback ((forget CommRingCat).map_isPullback h.isPullback_appTop) hX hY

/-- Compatible global sections on `X` and `Y` glue uniquely to a global section on `Z`. -/
theorem existsUnique_section_top (h : IsPushout i j f g) (x : Γ(X, ⊤)) (y : Γ(Y, ⊤))
    (hxy : i.appTop x = j.appTop y) :
    ∃! r : Γ(Z, ⊤), f.appTop r = x ∧ g.appTop r = y :=
  h.isPullback_appTop.existsUnique_of_isPullback_commRingCat x y hxy

/-- Compatible global units on `X` and `Y` glue uniquely to a global unit on `Z`. -/
theorem existsUnique_unit_top (h : IsPushout i j f g) (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ)
    (hxy : i.appTop x.val = j.appTop y.val) :
    ∃! r : Γ(Z, ⊤)ˣ, f.appTop r.val = x.val ∧ g.appTop r.val = y.val :=
  h.isPullback_appTop.existsUnique_unit_of_isPullback_commRingCat x y hxy

/-- The pullback map `Γ(Z, ⊤)ˣ → Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ` is injective. -/
theorem unitsPullbackProdHom_injective (h : IsPushout i j f g) :
    Function.Injective (unitsPullbackProdHom f g) := fun _ _ hu ↦
  Units.ext (h.appTop_ext (congrArg (fun p ↦ p.1.val) hu) (congrArg (fun p ↦ p.2.val) hu))

/-- A pair of global units on `X` and `Y` descends to `Z` if and only if they agree on `W`. -/
theorem mem_range_unitsPullbackProdHom_iff (h : IsPushout i j f g)
    (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    p ∈ Set.range (unitsPullbackProdHom f g) ↔ unitsDiffHom i j p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp only [unitsPullbackProdHom_apply, unitsDiffHom_apply, mul_inv_eq_one]
    apply Units.ext
    exact ConcreteCategory.congr_hom h.isPullback_appTop.w u.val
  · intro hp
    rw [unitsDiffHom_apply, mul_inv_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ := h.existsUnique_unit_top p.1 p.2 (congrArg Units.val hp)
    exact ⟨u, Prod.ext (Units.ext huX) (Units.ext huY)⟩

end CategoryTheory.IsPushout

end SectionsAndUnits
