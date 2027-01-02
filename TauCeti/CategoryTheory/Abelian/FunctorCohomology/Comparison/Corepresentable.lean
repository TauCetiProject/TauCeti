/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Bijective cohomology comparisons for corepresentable functors

When `Y : C ⥤ Type w` is corepresented by `A : C` via `e : Y.CorepresentableBy A`, the additive
Yoneda lemma (`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`) turns a comparison
`(φ, β)` from `F` to `F'` and a map `u : Y' ⟶ φ ⋙ Y` into an additive homomorphism
`e.extComparisonValueHom φ β u : F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F')`, evaluating on the
generator of `y ∈ Y'(B)` as `β.app B (F.map (e.homEquiv.symm (u.app B y)) x)`.

Because `ℤ[Y]` is projective, its positive-degree `Ext` groups vanish, so the comparison
`Extⁿ(ℤ[Y], F) ⟶ Extⁿ(ℤ[Y'], F')` along `ℤ[u]` is bijective in every degree
(`IsExtComparisonBijective`) if and only if `e.extComparisonValueHom φ β u` is bijective and
`Ext^{n+1}(ℤ[Y'], F')` vanishes for all `n` (`isExtComparisonBijective_iff`). In particular, when
`Y'` is also corepresented by `B : C'`, bijectivity is equivalent to bijectivity of the induced map
`F(A) → F'(B)` (`isExtComparisonBijective_iff_of_corepresentable`), and two comparisons into the
same target `G` are simultaneously bijective whenever a bijection `F₁(A₁) → F₂(A₂)` intertwines
their pointwise evaluation maps (`isExtComparisonBijective_transfer_iff`).

For a functor `φ : C' ⥤ C` and `c : C'`, applying `φ` maps the points of `c` to the points of
`φ.obj c` restricted along `φ` (`CategoryTheory.Functor.pointsComparison`), and the comparison
along it is bijective (`CategoryTheory.Functor.isExtComparisonBijective_pointsComparison`). The
comparison for the points of `φ.obj c` is bijective when `φ` is fully faithful
(`CategoryTheory.Functor.isExtComparisonBijective_coyoneda_obj`), and the comparison for the
points of an object with no map into the image of `φ` and zero coefficient value is bijective
(`CategoryTheory.Functor.isExtComparisonBijective_coyoneda_of_isEmpty`). The points may be taken
through `coyoneda` or `uliftCoyoneda`
(`CategoryTheory.Functor.isExtComparisonBijective_coyoneda_iff_uliftCoyoneda`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean,
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.Comparison.homOfValue`,
  `homOfValue_app`, `isBijective_reprBy_iff`, `isBijective_of_repr`) and
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.Comparison.IsBijective.transfer`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted to Mathlib's `Ext` and `CorepresentableBy`.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor.CorepresentableBy

section Single

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
  {Y : C ⥤ Type w} {Y' : C' ⥤ Type w} {A : C}

/-- For `e : Y.CorepresentableBy A`, a comparison `(φ, β)` from `F` to `F'`, and `u : Y' ⟶ φ ⋙ Y`,
the additive homomorphism `F(A) → (ℤ[Y'] ⟶ F')` sending `x ∈ F(A)` via the additive Yoneda
bijection to `ℤ[u] ≫ φ.whiskerLeft (freeHomAddEquiv⁻¹ x) ≫ β`. -/
def extComparisonValueHom (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    F.obj A →+ (Y' ⋙ AddCommGrpCat.free ⟶ F') :=
  (Preadditive.leftComp _ (freeComparisonMap φ u)).comp <|
    (Preadditive.rightComp _ β).comp <|
      (((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapAddHom).comp
        (e.freeHomAddEquiv F).symm.toAddMonoidHom

/-- Characteristic formula for `e.extComparisonValueHom φ β u` as a composite of natural
transformations. -/
lemma extComparisonValueHom_apply (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) :
    e.extComparisonValueHom φ β u x =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom ≫
        φ.whiskerLeft ((e.freeHomAddEquiv F).symm x) ≫ β := by
  simp [extComparisonValueHom, Preadditive.leftComp, Preadditive.rightComp, Functor.mapAddHom,
    Category.assoc]

/-- Evaluating `e.extComparisonValueHom φ β u x` on the generator of `y ∈ Y'(B)` gives
`β.app B (F.map (e.homEquiv.symm (u.app B y)) x)`. Not a `simp` lemma: its left-hand side is not
in simp normal form, since `simp` rewrites `(Y' ⋙ AddCommGrpCat.free).obj B` through
`Functor.comp_obj` and `AddCommGrpCat.free_obj_coe` (matching
`CorepresentableBy.freeHomAddEquiv_symm_apply_app_of`). -/
lemma extComparisonValueHom_apply_app_of (e : Y.CorepresentableBy A)
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) {B : C'} (y : Y'.obj B) :
    (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y) =
      β.app B (F.map (e.homEquiv.symm (u.app B y)) x) := by
  have happ : (e.extComparisonValueHom φ β u x).app B =
      AddCommGrpCat.free.map (u.app B) ≫
        ((e.freeHomAddEquiv F).symm x).app (φ.obj B) ≫ β.app B := by
    simp [extComparisonValueHom_apply]
  have hu : AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of (u.app B y) := by
    rw [AddCommGrpCat.free_map]
    exact FreeAddCommGroup.map_of_apply y
  calc (e.extComparisonValueHom φ β u x).app B (FreeAddCommGroup.of y)
      = (AddCommGrpCat.free.map (u.app B) ≫ ((e.freeHomAddEquiv F).symm x).app (φ.obj B) ≫
          β.app B) (FreeAddCommGroup.of y) := by rw [happ]
    _ = β.app B (((e.freeHomAddEquiv F).symm x).app (φ.obj B)
          (AddCommGrpCat.free.map (u.app B) (FreeAddCommGroup.of y))) :=
        (ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _)
    _ = β.app B (((e.freeHomAddEquiv F).symm x).app (φ.obj B)
          (FreeAddCommGroup.of (u.app B y))) := by rw [hu]
    _ = β.app B (F.map (e.homEquiv.symm (u.app B y)) x) :=
        congrArg (β.app B) (e.freeHomAddEquiv_symm_apply_app_of F x (u.app B y))

/-- In degree `0`, `extComparison` along `ℤ[u]` intertwines `Ext.mk₀ ∘ (e.freeHomAddEquiv F).symm`
with `Ext.mk₀ ∘ e.extComparisonValueHom φ β u`. -/
lemma extComparison_zero_mk₀_freeHomAddEquiv_symm
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (e : Y.CorepresentableBy A) (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) (x : F.obj A) :
    extComparison.{t, t'} φ β
        (freeComparisonMap φ u) 0
        (Ext.mk₀ ((e.freeHomAddEquiv F).symm x)) =
      Ext.mk₀ (e.extComparisonValueHom φ β u x) := by
  simp [extComparisonValueHom_apply, Category.assoc]

/-- For a corepresentable functor `Y` (via `e : Y.CorepresentableBy A`) and `u : Y' ⟶ φ ⋙ Y`, the
comparison `Extⁿ(ℤ[Y], F) ⟶ Extⁿ(ℤ[Y'], F')` is bijective in all degrees if and only if
`e.extComparisonValueHom φ β u : F(A) → (ℤ[Y'] ⟶ F')` is bijective and `Ext^{n+1}(ℤ[Y'], F')`
vanishes for all `n`. -/
lemma isExtComparisonBijective_iff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (e : Y.CorepresentableBy A) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    IsExtComparisonBijective.{t, t'} φ β
        (freeComparisonMap φ u) ↔
      Function.Bijective (e.extComparisonValueHom φ β u) ∧
        ∀ n : ℕ, Subsingleton (Ext.{t'} (Y' ⋙ AddCommGrpCat.free) F' (n + 1)) := by
  have : Y.IsCorepresentable := e.isCorepresentable
  have hcomp :
      (fun f : Y ⋙ AddCommGrpCat.free ⟶ F ↦
        (freeComparisonMap φ u) ≫ φ.whiskerLeft f ≫ β) ∘
        (e.freeHomAddEquiv F).symm = e.extComparisonValueHom φ β u :=
    funext fun x ↦ by simp [extComparisonValueHom_apply, Category.assoc]
  rw [Functor.isExtComparisonBijective_iff_of_projective,
    ← (e.freeHomAddEquiv F).symm.bijective.of_comp_iff, hcomp]

/-- If `Y` is corepresented by `A` and `Y'` is corepresented by `B`, then the comparison along
`ℤ[u]` is bijective in all degrees if and only if the induced map `F(A) → F'(B)` on values is
bijective. -/
lemma isExtComparisonBijective_iff_of_corepresentable
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (e : Y.CorepresentableBy A) {B : C'} (e' : Y'.CorepresentableBy B) (φ : C' ⥤ C)
    (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) :
    IsExtComparisonBijective.{t, t'} φ β
        (freeComparisonMap φ u) ↔
      Function.Bijective
        (fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x)) := by
  have : Y'.IsCorepresentable := e'.isCorepresentable
  have hcomp :
      ⇑(e'.freeHomAddEquiv F') ∘ e.extComparisonValueHom φ β u =
        fun x : F.obj A ↦ β.app B (F.map (e.homEquiv.symm (u.app B (e'.homEquiv (𝟙 B)))) x) :=
    funext fun x ↦ by
      rw [Function.comp_apply, e'.freeHomAddEquiv_apply, e.extComparisonValueHom_apply_app_of]
  rw [e.isExtComparisonBijective_iff,
    and_iff_left (fun n ↦ Ext.subsingleton_of_projective _ _ n),
    ← (e'.freeHomAddEquiv F').bijective.of_comp_iff', hcomp]

end Single

/-- Transfer of bijectivity between two comparisons into the same target coefficient functor `G`:
given corepresentable functors `Y₁` and `Y₂` with maps `u₁ : Y ⟶ φ₁ ⋙ Y₁` and `u₂ : Y ⟶ φ₂ ⋙ Y₂`
from the same `Y`, if a bijection `γ : F₁(A₁) → F₂(A₂)` intertwines their pointwise evaluation maps
into `G`, then the two comparisons are simultaneously bijective in all degrees. -/
lemma isExtComparisonBijective_transfer_iff
    {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
    {D : Type u''} [Category.{v''} D]
    [HasExt.{t} (C₁ ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C₂ ⥤ AddCommGrpCat.{w})]
    [HasExt.{t''} (D ⥤ AddCommGrpCat.{w})]
    {F₁ : C₁ ⥤ AddCommGrpCat.{w}} {F₂ : C₂ ⥤ AddCommGrpCat.{w}} {G : D ⥤ AddCommGrpCat.{w}}
    {Y₁ : C₁ ⥤ Type w} {Y₂ : C₂ ⥤ Type w} {Y : D ⥤ Type w} {A₁ : C₁} {A₂ : C₂}
    (e₁ : Y₁.CorepresentableBy A₁) (e₂ : Y₂.CorepresentableBy A₂)
    {φ₁ : D ⥤ C₁} {φ₂ : D ⥤ C₂} (β₁ : φ₁ ⋙ F₁ ⟶ G) (β₂ : φ₂ ⋙ F₂ ⟶ G)
    (u₁ : Y ⟶ φ₁ ⋙ Y₁) (u₂ : Y ⟶ φ₂ ⋙ Y₂)
    {γ : F₁.obj A₁ → F₂.obj A₂} (hγ : Function.Bijective γ)
    (hcompat : ∀ (B : D) (y : Y.obj B) (x : F₁.obj A₁),
      β₁.app B (F₁.map (e₁.homEquiv.symm (u₁.app B y)) x) =
        β₂.app B (F₂.map (e₂.homEquiv.symm (u₂.app B y)) (γ x))) :
    IsExtComparisonBijective.{t, t''} φ₁ β₁
        (freeComparisonMap φ₁ u₁) ↔
      IsExtComparisonBijective.{t', t''} φ₂ β₂
        (freeComparisonMap φ₂ u₂) := by
  have hsec :
      ⇑(e₁.extComparisonValueHom φ₁ β₁ u₁) = e₂.extComparisonValueHom φ₂ β₂ u₂ ∘ γ :=
    funext fun x ↦ NatTrans.ext <| funext fun B ↦ AddCommGrpCat.hom_ext <|
      FreeAddCommGroup.lift_ext _ _ fun y ↦
        (e₁.extComparisonValueHom_apply_app_of φ₁ β₁ u₁ x y).trans
          ((hcompat B y x).trans (e₂.extComparisonValueHom_apply_app_of φ₂ β₂ u₂ (γ x) y).symm)
  rw [e₁.isExtComparisonBijective_iff, e₂.isExtComparisonBijective_iff, hsec, hγ.of_comp_iff]

end CategoryTheory.Functor.CorepresentableBy

namespace CategoryTheory.Functor

section PointsComparison

variable {C : Type u} [Category.{w} C] {C' : Type u'} [Category.{w} C'] (φ : C' ⥤ C)

/-- The map from the points of `c` to the points of `φ.obj c` restricted along `φ`, sending
`f : c ⟶ d` to `φ.map f`. -/
def pointsComparison (c : C') :
    coyoneda.obj (Opposite.op c) ⟶ φ ⋙ coyoneda.obj (Opposite.op (φ.obj c)) where
  app _ := TypeCat.ofHom fun f ↦ φ.map f
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ φ.map_comp x f

@[simp]
lemma pointsComparison_app_apply (c d : C') (f : c ⟶ d) :
    ConcreteCategory.hom (X := c ⟶ d) (Y := φ.obj c ⟶ φ.obj d) ((φ.pointsComparison c).app d) f =
      φ.map f :=
  (rfl)

/-- The comparison along `φ` from the points of `φ.obj c` to the points of `c` is bijective in
every degree: both functors are corepresented, so in degree zero the comparison is the identity
of the coefficient value at `φ.obj c`, and both sides vanish in positive degrees. -/
lemma isExtComparisonBijective_pointsComparison [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (F : C ⥤ AddCommGrpCat.{w}) (c : C') :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      (freeComparisonMap φ (φ.pointsComparison c)) := by
  refine (CorepresentableBy.isExtComparisonBijective_iff_of_corepresentable
      (CorepresentableBy.coyoneda (Opposite.op (φ.obj c)))
      (CorepresentableBy.coyoneda (Opposite.op c)) φ (𝟙 (φ ⋙ F)) (φ.pointsComparison c)).2 ?_
  simp only [CorepresentableBy.coyoneda_homEquiv, Equiv.refl_symm, Equiv.refl_apply,
    Functor.comp_obj, Functor.flip_obj_obj, yoneda_obj_obj, pointsComparison_app_apply,
    Functor.map_id, NatTrans.id_app, AddCommGrpCat.id_apply]
  exact Function.bijective_id

/-- If `φ` is fully faithful, the comparison along `φ` for the points of `φ.obj c` is bijective in
every degree. -/
lemma isExtComparisonBijective_coyoneda_obj [φ.Full] [φ.Faithful]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (F : C ⥤ AddCommGrpCat.{w}) (c : C') :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (coyoneda.obj (Opposite.op (φ.obj c)) ⋙ AddCommGrpCat.free))) := by
  -- for fully faithful `φ` the points of `c` are the points of `φ.obj c` restricted along `φ`
  have : IsIso (φ.pointsComparison c) := by
    have (d : C') : IsIso ((φ.pointsComparison c).app d) :=
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨φ.map_injective, φ.map_surjective⟩
    exact NatIso.isIso_of_isIso_app _
  let e := Functor.isoWhiskerRight (asIso (φ.pointsComparison c)) AddCommGrpCat.free ≪≫
    Functor.associator φ _ AddCommGrpCat.free
  refine (isExtComparisonBijective_iff _ _ _).2 <|
    TauCeti.forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦
      (bijectiveUpTo_extComparison_iff_of_iso φ (𝟙 (φ ⋙ F)) (Iso.refl _) e ?_).1
      (TauCeti.forall_bijective_iff_forall_bijectiveUpTo.mp
        (φ.isExtComparisonBijective_pointsComparison F c).bijective r)
  -- `freeComparisonMap` of a map is its whiskering by `free` followed by the associator
  simp only [Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id]
  rfl

/-- If an object `A` has no map to any object in the image of `φ` and the coefficient group at `A`
is zero, the comparison along `φ` for the points of `A` is bijective in every degree. -/
lemma isExtComparisonBijective_coyoneda_of_isEmpty
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    (F : C ⥤ AddCommGrpCat.{w}) (A : C) (h : ∀ c : C', IsEmpty (A ⟶ φ.obj c))
    (hF : Subsingleton (F.obj A)) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free))) := by
  let Y := coyoneda.obj (Opposite.op A)
  have hzero : Limits.IsZero ((φ ⋙ Y) ⋙ AddCommGrpCat.free) := Functor.isZero _ fun c ↦
    have := h c
    @AddCommGrpCat.isZero_of_subsingleton _
      (inferInstanceAs (Subsingleton (FreeAddCommGroup (A ⟶ φ.obj c))))
  have hhom : Subsingleton (((φ ⋙ Y) ⋙ AddCommGrpCat.free) ⟶ φ ⋙ F) :=
    ⟨fun f g ↦ hzero.eq_of_src f g⟩
  rw [← freeComparisonMap_id]
  exact ((CorepresentableBy.coyoneda (Opposite.op A)).isExtComparisonBijective_iff
    φ (𝟙 (φ ⋙ F)) (𝟙 (φ ⋙ Y))).2
    ⟨Function.bijective_of_subsingleton' _,
      fun n ↦ TauCeti.subsingleton_ext_of_isZero_left hzero _ (n + 1)⟩

/-- The comparison along `φ` for the points of `A` is bijective exactly when it is bijective for
the points of `A` taken through `uliftCoyoneda`. -/
lemma isExtComparisonBijective_coyoneda_iff_uliftCoyoneda
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ F ⟶ F') (A : C) :
    IsExtComparisonBijective.{t, t'} φ β
        (𝟙 (φ ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free))) ↔
      IsExtComparisonBijective.{t, t'} φ β
        (freeComparisonMap φ (𝟙 (φ ⋙ uliftCoyoneda.{w}.obj (Opposite.op A)))) := by
  let e : coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free ≅
      uliftCoyoneda.{w}.obj (Opposite.op A) ⋙ AddCommGrpCat.free :=
    isoWhiskerRight (NatIso.ofComponents fun _ ↦ Equiv.ulift.symm.toIso) _
  simp only [isExtComparisonBijective_iff, TauCeti.forall_bijective_iff_forall_bijectiveUpTo]
  exact forall_congr' fun r ↦ bijectiveUpTo_extComparison_iff_of_iso φ β e
    (isoWhiskerLeft φ e ≪≫ (Functor.associator _ _ _).symm)
    (by rw [freeComparisonMap_id]; ext; rfl)

end PointsComparison

end CategoryTheory.Functor
