/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1

/-!
# Gluing sections and additive cocycles of a presheaf of rings

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. This file states the existence part of the sheaf condition of `R` for `f`, and the
vanishing of additive cocycles along `f`, in terms of elements of the rings `R(X i)`.

Additive cocycles are the `1`-cocycles of Mathlib's `CategoryTheory.PresheafOfGroups.OneCocycle`,
for the additive group of `R` on the objects over `S`. Such a cocycle assigns to a pair of morphisms
`u : Y ⟶ X i`, `v : Y ⟶ X j` with the same composite to `S` an element `y u v` of `R(Y)`, naturally
in `Y`, such that `y u w = y u v + y v w`. It is a coboundary if `y u v = v^* z j - u^* z i` for a
family of elements `z i ∈ R(X i)`.

## Main definitions

* `TauCeti.HasScalarGluing`: compatible sections of `R` along `f` lift to `R(S)`.
* `TauCeti.additivePresheaf`: the additive group of `R` on the objects over `S`.
* `TauCeti.SplitsCocycles`: every `1`-cocycle along `f` with values in it is a coboundary.

## Main statements

* `TauCeti.splitsCocycles_iff`, `TauCeti.SplitsCocycles.exists_eq_sub`: splitting of cocycles in
  terms of elements of the rings `R(Y)`.

## References

* `TauCeti.SplitsCocycles` is adapted from the W2 drafts in
  `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/Cocycle.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Opposite

universe u v w t

variable {C : Type w} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {ι : Type t} {S : C}
  {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The sheaf condition of a presheaf of rings for a family of morphisms, in terms of compatible
sections. -/
theorem CommRingCat.isSheafFor_ofArrows_iff :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) ↔
      ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
        u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
          ∃! a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := by
  rw [Presieve.isSheafFor_arrows_iff]
  exact ⟨fun h c hc ↦ h c fun i j Y u v ↦ hc u v,
    fun h c hc ↦ h c fun Y i j u v ↦ hc i j Y u v⟩

/-- The restriction maps of a presheaf of rings to a family for which it satisfies the sheaf
condition are jointly injective. -/
theorem CategoryTheory.Presieve.IsSheafFor.injective_map
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    Function.Injective (fun a : R.obj (op S) ↦ fun i ↦ (R.map (f i).op).hom a) := fun _ _ hab ↦
  ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible _ _).mp h).1 (Subtype.ext hab)

namespace TauCeti

/-- Compatible sections of the presheaf of rings `R` over the members of the family `f` come from a
section over `S`. This is the existence part of the sheaf condition. -/
def HasScalarGluing (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
    u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
      ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i

/-- Scalar gluing in terms of compatible sections. -/
theorem hasScalarGluing_iff : HasScalarGluing R f ↔
    ∀ c : ∀ i, R.obj (op (X i)), (∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j)) →
        ∃ a : R.obj (op S), ∀ i, (R.map (f i).op).hom a = c i := Iff.rfl

/-- The sheaf condition implies scalar gluing. -/
theorem _root_.CategoryTheory.Presieve.IsSheafFor.hasScalarGluing
    (h : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    HasScalarGluing R f :=
  fun c hc ↦ (CommRingCat.isSheafFor_ofArrows_iff.mp h c hc).exists

/-- The additive group of a presheaf of rings `R` on the objects over `S`, as a presheaf of groups
in multiplicative notation. Use `sectionEquiv` to pass between its sections and those of `R`. -/
def additivePresheaf (R : Cᵒᵖ ⥤ CommRingCat.{u}) (S : C) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  (Over.forget S).op ⋙ R ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
    AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat

/-- The sections of `additivePresheaf R S` over `q : Y ⟶ S` are the elements of `R(Y)`. -/
def sectionEquiv {Y : C} (q : Y ⟶ S) :
    (additivePresheaf R S).obj (op (Over.mk q)) ≃* Multiplicative (R.obj (op Y)) :=
  MulEquiv.refl _

/-- Restriction of sections of `additivePresheaf R S` is restriction in `R`. -/
theorem sectionEquiv_map {Y Z : C} (q : Y ⟶ S) (g : Z ⟶ Y) (q' : Z ⟶ S) (h : g ≫ q = q')
    (a : (additivePresheaf R S).obj (op (Over.mk q))) :
    (sectionEquiv q' ((additivePresheaf R S).map (Over.homMk g h).op a)).toAdd =
      (R.map g.op).hom (sectionEquiv q a).toAdd := (rfl)

/-- Every `1`-cocycle along the family `f` with values in the additive group of `R` is a
coboundary. -/
def SplitsCocycles (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ γ : PresheafOfGroups.OneCocycle (additivePresheaf R S) fun i ↦ Over.mk (f i),
    γ.IsCohomologous 1

/-- Splitting of `1`-cocycles in terms of coboundary equations in the rings `R(Y)`. -/
theorem splitsCocycles_iff : SplitsCocycles R f ↔
    ∀ γ : PresheafOfGroups.OneCocycle (additivePresheaf R S) fun i ↦ Over.mk (f i),
      ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j)
        (hu : u ≫ f i = q) (hv : v ≫ f j = q),
        (sectionEquiv q (γ.ev i j (Over.homMk u hu) (Over.homMk v hv))).toAdd =
          (R.map v.op).hom (z j) - (R.map u.op).hom (z i) := by
  refine forall_congr' fun γ ↦ ⟨fun ⟨α, h⟩ ↦ ⟨fun i ↦ (sectionEquiv (f i) (α i)).toAdd,
    fun Y q i j u v hu hv ↦ ?_⟩, fun ⟨z, h⟩ ↦ ⟨fun i ↦ (sectionEquiv (f i)).symm (.ofAdd (z i)),
      fun i j T a b ↦ ?_⟩⟩
  · have := congrArg (fun x ↦ (sectionEquiv q x).toAdd) (h i j (Over.homMk u hu) (Over.homMk v hv))
    simp only [map_mul, toAdd_mul, sectionEquiv_map] at this
    rw [eq_sub_iff_add_eq', this]
    exact zero_add _
  · refine (sectionEquiv T.hom).injective (Multiplicative.toAdd.injective ?_)
    -- Objects and morphisms of `Over S` are `Over.mk` and `Over.homMk` of their components.
    exact (eq_sub_iff_add_eq'.mp (h T.hom a.left b.left (Over.w a) (Over.w b))).trans
      (zero_add _).symm

/-- If `1`-cocycles split, then so does every family `y` of elements which is natural and additive.
-/
theorem SplitsCocycles.exists_eq_sub (h : SplitsCocycles R f)
    (y : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      R.obj (op Y))
    (hnat : ∀ ⦃Y Z : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) (g : Z ⟶ Y) (q' : Z ⟶ S) (hq : g ≫ q = q'),
      y q' (g ≫ u) (g ≫ v) (by simp [hu, hq]) (by simp [hv, hq]) =
        (R.map g.op).hom (y q u v hu hv))
    (hadd : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) (hw : w ≫ f k = q),
      y q u w hu hw = y q u v hu hv + y q v w hv hw) :
    ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q),
      y q u v hu hv = (R.map v.op).hom (z j) - (R.map u.op).hom (z i) :=
  splitsCocycles_iff.mp h
    { ev _ _ T a b :=
        (sectionEquiv T.hom).symm (.ofAdd (y T.hom a.left b.left (Over.w a) (Over.w b)))
      ev_precomp _ _ T T' φ a b := (sectionEquiv T.hom).injective <| Multiplicative.toAdd.injective
        (hnat T'.hom a.left b.left _ _ φ.left T.hom (Over.w φ)).symm
      ev_trans _ _ _ T a b c := (sectionEquiv T.hom).injective <|
        Multiplicative.toAdd.injective (hadd T.hom a.left b.left c.left _ _ _).symm }

end TauCeti
