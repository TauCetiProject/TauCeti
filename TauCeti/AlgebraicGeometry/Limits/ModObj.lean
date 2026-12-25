/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
public import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact.Over
public import TauCeti.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Grp.OfMap
public import TauCeti.CategoryTheory.Monoidal.Mod.OfMap
public import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Spreading out actions and torsors along cofiltered limits

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of quasi-compact quasi-separated schemes with
affine transition maps, let `M` be a monoid scheme over a member `Dᵢ`, and let `X` be a scheme of
finite presentation over `Dᵢ`. This file shows that an action of `M ×_{Dᵢ} S` on `X ×_{Dᵢ} S` over
`S` is the base change of an action of `M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` over some member `Dⱼ`, and
that for a group scheme `G` flat and of finite presentation over `Dᵢ` a `G ×_{Dᵢ} S`-torsor for the
fppf topology spreads out, with its action, to a `G ×_{Dᵢ} Dⱼ`-torsor over some member.

Base change is the monoidal functor `Over.pullback`, and the base change to `S` of an object over
`Dⱼ` is identified with the base change of the original object over `Dᵢ` by
`Over.pullbackCompIsoOfEq`. That the action over `Dⱼ` base changes to the given action is the
equation `(e_M ⊗ e_X) ≫ γ = γ ≫ e_X` for these identifications `e_M` and `e_X`: `e_X` is
equivariant along the isomorphism of monoid schemes `e_M`.

The proof follows the spreading out of group laws in `TauCeti.AlgebraicGeometry.Limits.GrpObj`.
The action morphism, written on the base change of `M ⊗ X`, descends to a morphism over some member
(`CategoryTheory.Limits.IsLimit.exists_overPullback_map_comp_eq`, Stacks 01ZM). Its two action
axioms are equalities of morphisms over that member which hold over `S`
(`CategoryTheory.Functor.map_one_smul`, `CategoryTheory.Functor.map_mul_smul`), so they hold over a
later member (`CategoryTheory.Limits.IsLimit.exists_overPullback_map_eq_map`, Stacks 01ZC), where
the base change of the descended morphism is an action
(`CategoryTheory.Functor.modObjObjOfMap`).

For torsors, `TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul` reduces the torsor condition to
three conditions on the action over a member, each of which spreads out: the morphism
`(g, x) ↦ (g • x, x)` is an isomorphism (`CategoryTheory.Limits.IsLimit.exists_isIso_overPullback`,
Stacks 081E), and the structure morphism is flat
(`CategoryTheory.Limits.IsLimit.exists_flat_pullback_snd`, Stacks 04AI) and surjective
(`CategoryTheory.Limits.IsLimit.exists_surjective_pullback_snd`). All of these are scheme-theoretic
statements, so no reducedness of the bases is needed, and the group scheme need be neither constant
nor finite.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_modObj_overPullback`: **spreading out actions**. An action
  of `M ×_{Dᵢ} S` on `X ×_{Dᵢ} S` is the base change of an action of `M ×_{Dᵢ} Dⱼ` on
  `X ×_{Dᵢ} Dⱼ` for some `Dⱼ`.
* `CategoryTheory.Limits.IsLimit.exists_isTorsor_overPullback`: **spreading out torsors**. For `G`
  flat and of finite presentation over `Dᵢ`, a `G ×_{Dᵢ} S`-torsor structure on `X ×_{Dᵢ} S` is
  the base change of a `G ×_{Dᵢ} Dⱼ`-torsor structure on `X ×_{Dᵢ} Dⱼ` for some `Dⱼ`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8.8 and
  Théorème 8.10.5.
* The Stacks Project, [Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM),
  [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC),
  [Tag 081E](https://stacks.math.columbia.edu/tag/081E) and
  [Tag 04AI](https://stacks.math.columbia.edu/tag/04AI).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj CartesianMonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Obj

namespace CategoryTheory.Limits.IsLimit

/-- The comparison of an iterated base change of a monoid object with its direct base change is a
homomorphism. -/
private theorem isMonHom_pullbackCompIsoOfEq_hom_app {X Y Z : Scheme.{u}} {a : X ⟶ Y}
    {b : Y ⟶ Z} {d : X ⟶ Z} (w : a ≫ b = d) (M : Over Z) [MonObj M] :
    IsMonHom (M := (Over.pullback a).obj ((Over.pullback b).obj M))
      ((Over.pullbackCompIsoOfEq w).hom.app M) :=
  NatTrans.isMonHom_app (F := Over.pullback b ⋙ Over.pullback a) (G := Over.pullback d) (X := M)
    (hF := Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj M))
    (one := η[M]) (mul := μ[M]) _ (by simp) (by simp) (by simp) (by simp)

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {c : Cone D}

variable (c) in
/-- An action of `M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` is compatible with an action of `M ×_{Dᵢ} S` on
`X ×_{Dᵢ} S` over the cone point `S` when the identification of `X ×_{Dᵢ} Dⱼ ×_{Dⱼ} S` with
`X ×_{Dᵢ} S` is equivariant along that of `M ×_{Dᵢ} Dⱼ ×_{Dⱼ} S` with `M ×_{Dᵢ} S`. -/
private def IsCompat {i j : I} (M X : Over (D.obj i)) [MonObj M]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)] (g : j ⟶ i)
    (A : ModObj ((Over.pullback (D.map g)).obj M) ((Over.pullback (D.map g)).obj X)) : Prop :=
  letI := A
  letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M)
    ((Over.pullback (D.map g)).obj X)
  ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
      γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] =
    ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) ≫
      (Over.pullbackCompIsoOfEq (c.w g)).hom.app X

section Descent

variable {i j k : I} (M X : Over (D.obj i)) [MonObj M] (g : j ⟶ i) (h : k ⟶ j)
  (s : (Over.pullback (D.map g)).obj M ⊗ (Over.pullback (D.map g)).obj X ⟶
    (Over.pullback (D.map g)).obj X)
  (e₁ : (Over.pullback (D.map h)).map (η[(Over.pullback (D.map g)).obj M] ▷ _ ≫ s) =
    (Over.pullback (D.map h)).map (λ_ _).hom)
  (e₂ : (Over.pullback (D.map h)).map (μ[(Over.pullback (D.map g)).obj M] ▷ _ ≫ s) =
    (Over.pullback (D.map h)).map ((α_ _ _ _).hom ≫ _ ◁ s ≫ s))

/-- Let `s` be a candidate action morphism of `M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` which satisfies the
action axioms after base change along `h : k ⟶ j`. The resulting action on the iterated base
change (`CategoryTheory.Functor.modObjObjOfMap`), transported to an action of `M ×_{Dᵢ} Dₖ` on
`X ×_{Dᵢ} Dₖ`. -/
private noncomputable abbrev descendedAction :
    ModObj ((Over.pullback (D.map (h ≫ g))).obj M) ((Over.pullback (D.map (h ≫ g))).obj X) :=
  let eM : (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M) ≅
      (Over.pullback (D.map (h ≫ g))).obj M :=
    (Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app M
  let eX : (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj X) ≅
      (Over.pullback (D.map (h ≫ g))).obj X :=
    (Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X
  letI := (Over.pullback (D.map h)).modObjObjOfMap s e₁ e₂
  haveI : IsMonHom eM.hom := isMonHom_pullbackCompIsoOfEq_hom_app _ M
  .ofIso eM eX

/-- The identification of the base change along `h ≫ g` with the iterated one is equivariant from
`CategoryTheory.Limits.IsLimit.descendedAction` to the action on the iterated base change. -/
private theorem tensorHom_inv_comp_smul_descendedAction :
    letI := descendedAction M X g h s e₁ e₂
    letI := (Over.pullback (D.map h)).modObjObjOfMap s e₁ e₂
    (((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app M).inv ⊗ₘ
        ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X).inv) ≫
        ModObj.smul (M := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
          (X := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj X)) =
      γ[(Over.pullback (D.map (h ≫ g))).obj M,(Over.pullback (D.map (h ≫ g))).obj X] ≫
        ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X).inv := by
  have hA : ModObj.smul (self := descendedAction M X g h s e₁ e₂) =
      (((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app M).inv ⊗ₘ
        ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X).inv) ≫
        Functor.LaxMonoidal.μ (Over.pullback (D.map h)) _ _ ≫ (Over.pullback (D.map h)).map s ≫
        ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X).hom := rfl
  simp [hA]

/-- The morphism `(m, x) ↦ (m • x, x)` of `CategoryTheory.Limits.IsLimit.descendedAction` is an
isomorphism as soon as the base change of `(m, x) ↦ (s (m, x), x)` along `h` is one. -/
private theorem isIso_leftSMul_descendedAction
    (hs : IsIso ((Over.pullback (D.map h)).map (CartesianMonoidalCategory.lift s (snd _ _)))) :
    letI := descendedAction M X g h s e₁ e₂
    IsIso (ModObj.leftSMul ((Over.pullback (D.map (h ≫ g))).obj M)
      ((Over.pullback (D.map (h ≫ g))).obj X)) := by
  let := descendedAction M X g h s e₁ e₂
  let := (Over.pullback (D.map h)).modObjObjOfMap s e₁ e₂
  rw [Functor.map_lift_snd, isIso_comp_left_iff, isIso_comp_right_iff] at hs
  exact (TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul
    (N := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
    (Z := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj X))
    ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app M).symm
    ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app X).symm
    (tensorHom_inv_comp_smul_descendedAction M X g h s e₁ e₂)).mpr hs

/-- If the base change of `s` to the cone point is an action compatible with a given one there,
then so is `CategoryTheory.Limits.IsLimit.descendedAction`. -/
private theorem isCompat_descendedAction
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)]
    [ModObj ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X))]
    (hs : ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) =
      Functor.LaxMonoidal.μ (Over.pullback (c.π.app j)) _ _ ≫ (Over.pullback (c.π.app j)).map s)
    (hT : ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ
        (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
        γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] =
      ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) ≫
        (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) :
    IsCompat c M X (h ≫ g) (descendedAction M X g h s e₁ e₂) := by
  let := descendedAction M X g h s e₁ e₂
  let := (Over.pullback (D.map h)).modObjObjOfMap s e₁ e₂
  let B := (Over.pullback (c.π.app k)).modObjObj
    ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
    ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj X))
  -- Equivariance of the comparisons along `h ≫ g` with the iterated base change, after base
  -- change to the cone point, and of the comparisons along `h` to the cone point.
  have E₁ := (Over.pullback (c.π.app k)).tensorHom_map_comp_smul
    (N := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
    (Y := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj X))
    (tensorHom_inv_comp_smul_descendedAction M X g h s e₁ e₂)
  have E₂ := NatTrans.tensorHom_app_comp_smul (Over.pullbackCompIsoOfEq (c.w h)).hom
    (F := Over.pullback (D.map h) ⋙ Over.pullback (c.π.app k)) (G := Over.pullback (c.π.app j))
    (M := (Over.pullback (D.map g)).obj M) (X := (Over.pullback (D.map g)).obj X) (smul := s)
    (hFM := Functor.monObjObj (F := Over.pullback (c.π.app k))
      ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M)))
    (hFX := B) (by simp [B, Functor.LaxMonoidal.comp_μ]) hs
  -- Decompose the comparisons along `h ≫ g` to the cone point through those along `h` and `g`.
  have hd (Y : Over (D.obj i)) : (Over.pullbackCompIsoOfEq (c.w (h ≫ g))).hom.app Y =
      (Over.pullback (c.π.app k)).map
        (Iso.inv (X := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj Y))
          (Y := (Over.pullback (D.map (h ≫ g))).obj Y)
          ((Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app Y)) ≫
        Iso.hom (X := (Over.pullback (c.π.app k)).obj
            ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj Y)))
          (Y := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj Y))
          ((Over.pullbackCompIsoOfEq (c.w h)).app _) ≫
        (Over.pullbackCompIsoOfEq (c.w g)).hom.app Y :=
    Over.pullbackCompIsoOfEq_hom_app_eq (c.w h) (D.map_comp h g).symm (c.w g) (c.w (h ≫ g)) Y
  unfold IsCompat
  rw [hd M, hd X]
  -- The composite is stated on the direct base changes, on which the transported actions live.
  let := (Over.pullback (c.π.app k)).modObjObj ((Over.pullback (D.map (h ≫ g))).obj M)
    ((Over.pullback (D.map (h ≫ g))).obj X)
  exact ModObj.tensorHom_comp_comp_smul
    (M₁ := (Over.pullback (c.π.app k)).obj ((Over.pullback (D.map (h ≫ g))).obj M))
    (X₁ := (Over.pullback (c.π.app k)).obj ((Over.pullback (D.map (h ≫ g))).obj X)) E₁
    (ModObj.tensorHom_comp_comp_smul E₂ hT)

end Descent

/-- A compatible action of `M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` stays compatible after base change along
`h : k ⟶ j`, and its morphism `(m, x) ↦ (m • x, x)` stays an isomorphism if its base change along
`h` is one. -/
private theorem exists_isCompat_precomp {i j k : I} (M X : Over (D.obj i)) [MonObj M]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)]
    (g : j ⟶ i) (A : ModObj ((Over.pullback (D.map g)).obj M) ((Over.pullback (D.map g)).obj X))
    (hA : IsCompat c M X g A) (h : k ⟶ j) :
    ∃ A', IsCompat c M X (h ≫ g) A' ∧
      (IsIso ((Over.pullback (D.map h)).map (ModObj.leftSMul ((Over.pullback (D.map g)).obj M)
        ((Over.pullback (D.map g)).obj X))) →
        letI := A'
        IsIso (ModObj.leftSMul ((Over.pullback (D.map (h ≫ g))).obj M)
          ((Over.pullback (D.map (h ≫ g))).obj X))) := by
  let := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M)
    ((Over.pullback (D.map g)).obj X)
  have e₁ : (Over.pullback (D.map h)).map (η[(Over.pullback (D.map g)).obj M] ▷ _ ≫
      γ[(Over.pullback (D.map g)).obj M,(Over.pullback (D.map g)).obj X]) =
      (Over.pullback (D.map h)).map (λ_ _).hom := by
    rw [ModObj.one_smul_self]
  have e₂ : (Over.pullback (D.map h)).map (μ[(Over.pullback (D.map g)).obj M] ▷ _ ≫
      γ[(Over.pullback (D.map g)).obj M,(Over.pullback (D.map g)).obj X]) =
      (Over.pullback (D.map h)).map ((α_ _ _ _).hom ≫
        _ ◁ γ[(Over.pullback (D.map g)).obj M,(Over.pullback (D.map g)).obj X] ≫
        γ[(Over.pullback (D.map g)).obj M,(Over.pullback (D.map g)).obj X]) := by
    rw [ModObj.mul_smul_self]
  exact ⟨_, isCompat_descendedAction M X g h _ e₁ e₂ (Functor.modObjObj_smul _ _ _) hA,
    isIso_leftSMul_descendedAction M X g h _ e₁ e₂⟩

/-- A property of morphisms stable under base change which holds for the base change of `X` to a
member holds for its base change to every later member. -/
private theorem pullback_obj_hom_precomp (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {i : I} (X : Over (D.obj i)) {k l : I} {g : k ⟶ i} (h : l ⟶ k)
    (hP : P ((Over.pullback (D.map g)).obj X).hom) :
    P ((Over.pullback (D.map (h ≫ g))).obj X).hom := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  simp only [Over.pullback_obj_hom] at hP ⊢
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ (P.pullback_snd _ _ hP)

section Spreading

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (hc : IsLimit c)
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

include hc in
/-- The action morphism over the cone point, written on the base change of `M ⊗ X`, descends to a
morphism `s` of the base changes to some member `Dⱼ`: up to the identifications of the iterated
base changes with the direct ones, the base change of `s` to the cone point is the action. -/
private theorem exists_smul_descends {i : I} (M X : Over (D.obj i)) [MonObj M]
    [QuasiCompact M.hom] [QuasiSeparated M.hom] [LocallyOfFinitePresentation X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)] :
    ∃ (j : I) (g : j ⟶ i)
      (s : (Over.pullback (D.map g)).obj M ⊗ (Over.pullback (D.map g)).obj X ⟶
        (Over.pullback (D.map g)).obj X),
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
          γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] =
        Functor.LaxMonoidal.μ (Over.pullback (c.π.app j)) _ _ ≫
          (Over.pullback (c.π.app j)).map s ≫ (Over.pullbackCompIsoOfEq (c.w g)).hom.app X := by
  obtain ⟨j, g, hg⟩ := hc.exists_overPullback_map_comp_eq (A := M ⊗ X) (B := X)
    (δ (Over.pullback (c.π.app i)) M X ≫
      γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X])
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff _ _).mp hg
  refine ⟨j, g, Functor.LaxMonoidal.μ (Over.pullback (D.map g)) M X ≫ v, ?_⟩
  have ht := NatTrans.IsMonoidal.tensor (τ := (Over.pullbackCompIsoOfEq (c.w g)).hom) M X
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at ht
  rw [Functor.map_comp, Category.assoc, hv, reassoc_of% ht]
  simp

include hc in
/-- An action over the cone point is compatible with an action of `M ×_{Dᵢ} Dⱼ` on
`X ×_{Dᵢ} Dⱼ` for some `j`. -/
private theorem exists_isCompat {i : I} (M X : Over (D.obj i)) [MonObj M]
    [QuasiCompact M.hom] [QuasiSeparated M.hom] [LocallyOfFinitePresentation X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)] :
    ∃ (j : I) (g : j ⟶ i) (A : _), IsCompat c M X g A := by
  obtain ⟨j, g, s, hs⟩ := hc.exists_smul_descends M X
  let eM : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M) ≅
      (Over.pullback (c.π.app i)).obj M := (Over.pullbackCompIsoOfEq (c.w g)).app M
  let eX : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X) ≅
      (Over.pullback (c.π.app i)).obj X := (Over.pullbackCompIsoOfEq (c.w g)).app X
  have : IsMonHom eM.hom := isMonHom_pullbackCompIsoOfEq_hom_app (c.w g) M
  have : IsMonHom eM.symm.hom := inferInstanceAs (IsMonHom eM.inv)
  -- The given action, transported to the base change of `X ×_{Dᵢ} Dⱼ` to the cone point.
  let T : ModObj ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) := .ofIso eM.symm eX.symm
  have hsT : γ[(Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M),
      (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)] =
      Functor.LaxMonoidal.μ (Over.pullback (c.π.app j)) _ _ ≫
        (Over.pullback (c.π.app j)).map s := by
    have hγT : γ[(Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M),
        (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)] =
        ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
          γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] ≫
          (Over.pullbackCompIsoOfEq (c.w g)).inv.app X := rfl
    rw [hγT, reassoc_of% hs]
    simp
  have h_smul : (Over.pullback (c.π.app j)).map s = δ (Over.pullback (c.π.app j)) _ _ ≫
      γ[(Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M),
        (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)] := by
    rw [hsT, Functor.Monoidal.δ_μ_assoc]
  -- The two action axioms hold after base change to some member; combine them.
  obtain ⟨k, h, e₁, e₂⟩ := IsCofiltered.exists_and_of_stable
    (R₁ := fun h ↦ (Over.pullback (D.map h)).map
      (η[(Over.pullback (D.map g)).obj M] ▷ _ ≫ s) = (Over.pullback (D.map h)).map (λ_ _).hom)
    (R₂ := fun h ↦ (Over.pullback (D.map h)).map (μ[(Over.pullback (D.map g)).obj M] ▷ _ ≫ s) =
      (Over.pullback (D.map h)).map ((α_ _ _ _).hom ≫ _ ◁ s ≫ s))
    (fun h e ↦ Over.pullback_map_eq_map_of_comp_eq (D.map_comp h _).symm e)
    (fun h e ↦ Over.pullback_map_eq_map_of_comp_eq (D.map_comp h _).symm e)
    (hc.exists_overPullback_map_eq_map _ _ ((Over.pullback (c.π.app j)).map_one_smul h_smul))
    (hc.exists_overPullback_map_eq_map _ _ ((Over.pullback (c.π.app j)).map_mul_smul h_smul))
  exact ⟨k, h ≫ g, _, isCompat_descendedAction M X g h s e₁ e₂ hsT
    (by rw [hsT, Category.assoc]; exact hs)⟩

include hc in
/-- **Spreading out actions.** Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps, let `M` be a monoid scheme over a member `Dᵢ`,
quasi-compact and quasi-separated over `Dᵢ`, and let `X` be a scheme of finite presentation,
quasi-compact and quasi-separated over `Dᵢ`. An action of `M ×_{Dᵢ} S` on `X ×_{Dᵢ} S` over `S` is
the base change of an action of `M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` over some `Dⱼ`: the identification
`(X ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S ≅ X ×_{Dᵢ} S` is equivariant along the identification
`(M ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S ≅ M ×_{Dᵢ} S`, which is an isomorphism of monoid schemes. -/
theorem exists_modObj_overPullback {i : I} (M X : Over (D.obj i)) [MonObj M]
    [QuasiCompact M.hom] [QuasiSeparated M.hom] [LocallyOfFinitePresentation X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)] :
    ∃ (j : I) (g : j ⟶ i)
      (_ : ModObj ((Over.pullback (D.map g)).obj M) ((Over.pullback (D.map g)).obj X)),
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M)
        ((Over.pullback (D.map g)).obj X)
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
          γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
          (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) ≫
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X :=
  hc.exists_isCompat M X

include hc in
/-- Let `M` and `X` be finitely presented, quasi-compact and quasi-separated over `Dⱼ`, with an
action of `M` on `X`. If the base change to the cone point of `(m, x) ↦ (m • x, x)` is an
isomorphism, then so is its base change to some member. -/
private theorem exists_isIso_map_leftSMul {j : I} (M X : Over (D.obj j)) [MonObj M] [ModObj M X]
    [QuasiCompact M.hom] [LocallyOfFinitePresentation M.hom] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [LocallyOfFinitePresentation X.hom]
    [IsIso ((Over.pullback (c.π.app j)).map (ModObj.leftSMul M X))] :
    ∃ (k : I) (h : k ⟶ j), IsIso ((Over.pullback (D.map h)).map (ModObj.leftSMul M X)) := by
  have : LocallyOfFinitePresentation (M ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : LocallyOfFiniteType (X ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (M ⊗ X).hom
  have := QuasiCompact.compactSpace_of_compactSpace (X ⊗ X).hom
  have := quasiSeparatedSpace_of_quasiSeparated (X ⊗ X).hom
  have := locallyOfFinitePresentation_of_comp (ModObj.leftSMul M X).left (X ⊗ X).hom
    (hfg := by rw [Over.w]; infer_instance)
  have : IsIso ((Over.forget _).map ((Over.pullback (c.π.app j)).map (ModObj.leftSMul M X))) :=
    inferInstance
  obtain ⟨k, h, hh⟩ := hc.exists_isIso_overPullback (ModObj.leftSMul M X)
  have : IsIso ((Over.forget _).map ((Over.pullback (D.map h)).map (ModObj.leftSMul M X))) := hh
  exact ⟨k, h, isIso_of_reflects_iso _ (Over.forget _)⟩

include hc in
/-- If an action over the cone point has `(m, x) ↦ (m • x, x)` an isomorphism, then over some
member there is a compatible action with the same property. -/
private theorem exists_isCompat_isIso_leftSMul {i : I} (M X : Over (D.obj i)) [MonObj M]
    [QuasiCompact M.hom] [QuasiSeparated M.hom] [LocallyOfFinitePresentation M.hom]
    [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i)).obj M) ((Over.pullback (c.π.app i)).obj X)]
    (hiso : IsIso (ModObj.leftSMul ((Over.pullback (c.π.app i)).obj M)
      ((Over.pullback (c.π.app i)).obj X))) :
    ∃ (k : I) (g : k ⟶ i), ∃ A, IsCompat c M X g A ∧
      letI := A
      IsIso (ModObj.leftSMul ((Over.pullback (D.map g)).obj M)
        ((Over.pullback (D.map g)).obj X)) := by
  obtain ⟨j, g, A, hA⟩ := hc.exists_isCompat M X
  let := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M)
    ((Over.pullback (D.map g)).obj X)
  let eM : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M) ≅
      (Over.pullback (c.π.app i)).obj M := (Over.pullbackCompIsoOfEq (c.w g)).app M
  let eX : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X) ≅
      (Over.pullback (c.π.app i)).obj X := (Over.pullbackCompIsoOfEq (c.w g)).app X
  -- Over the cone point, `(m, x) ↦ (m • x, x)` is an isomorphism, as it is for the given action.
  have : IsIso ((Over.pullback (c.π.app j)).map (ModObj.leftSMul
      ((Over.pullback (D.map g)).obj M) ((Over.pullback (D.map g)).obj X))) := by
    rw [ModObj.leftSMul, Functor.map_lift_snd, isIso_comp_left_iff, isIso_comp_right_iff,
      ← Functor.modObjObj_smul]
    exact (TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul eM eX hA).mpr hiso
  obtain ⟨k, h, hh⟩ := hc.exists_isIso_map_leftSMul
    ((Over.pullback (D.map g)).obj M) ((Over.pullback (D.map g)).obj X)
  obtain ⟨A', hA', hiso'⟩ := exists_isCompat_precomp M X g A hA h
  exact ⟨k, h ≫ g, A', hA', hiso' hh⟩

include hc in
/-- **Spreading out torsors.** Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps, let `G` be a group scheme over a member `Dᵢ`
which is flat, quasi-compact, quasi-separated and locally of finite presentation, and let `X` be a
scheme of finite presentation, quasi-compact and quasi-separated over `Dᵢ`. If `X ×_{Dᵢ} S`
carries an action of `G ×_{Dᵢ} S` making it a torsor for the fppf topology, then over some `Dⱼ`
the base change `X ×_{Dᵢ} Dⱼ` carries an action of `G ×_{Dᵢ} Dⱼ` making it a torsor, whose base
change to `S` is the given action, as in
`CategoryTheory.Limits.IsLimit.exists_modObj_overPullback`. -/
theorem exists_isTorsor_overPullback {i : I} (G : Grp (Over (D.obj i))) (X : Over (D.obj i))
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [LocallyOfFinitePresentation X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i)).mapGrp.obj G).X ((Over.pullback (c.π.app i)).obj X)]
    (hX : (Scheme.fppfTopology.over c.pt).IsTorsor ((Over.pullback (c.π.app i)).mapGrp.obj G)
      ((Over.pullback (c.π.app i)).obj X)) :
    ∃ (j : I) (g : j ⟶ i)
      (_ : ModObj ((Over.pullback (D.map g)).mapGrp.obj G).X ((Over.pullback (D.map g)).obj X)),
      (Scheme.fppfTopology.over (D.obj j)).IsTorsor ((Over.pullback (D.map g)).mapGrp.obj G)
        ((Over.pullback (D.map g)).obj X) ∧
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).mapGrp.obj G).X
        ((Over.pullback (D.map g)).obj X)
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app G.X ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
          γ[((Over.pullback (c.π.app i)).mapGrp.obj G).X,(Over.pullback (c.π.app i)).obj X] =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj
            ((Over.pullback (D.map g)).mapGrp.obj G).X)
          (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) ≫
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X := by
  let S : ModObj ((Over.pullback (c.π.app i)).obj G.X) ((Over.pullback (c.π.app i)).obj X) := ‹_›
  have : Flat ((Over.pullback (c.π.app i)).mapGrp.obj G).X.hom := by
    simpa only [Functor.mapGrp_obj_X, Over.pullback_obj_hom] using
      (inferInstanceAs (Flat (pullback.snd G.X.hom (c.π.app i))))
  have : Flat (pullback.snd X.hom (c.π.app i)) := by
    simpa only [Over.pullback_obj_hom] using TauCeti.GroupScheme.flat_of_isTorsor hX
  have : Surjective (pullback.snd X.hom (c.π.app i)) := by
    simpa only [Over.pullback_obj_hom] using TauCeti.GroupScheme.surjective_of_isTorsor hX
  -- The structure morphism is flat and surjective at some member.
  have h₂ : ∃ (k : I) (g : k ⟶ i), Flat ((Over.pullback (D.map g)).obj X).hom ∧
      Surjective ((Over.pullback (D.map g)).obj X).hom := by
    refine IsCofiltered.exists_and_of_stable (pullback_obj_hom_precomp @Flat X)
      (pullback_obj_hom_precomp @Surjective X) ?_ ?_
    · obtain ⟨j, a, ha⟩ := hc.exists_flat_pullback_snd X.hom
      exact ⟨j, a, by simpa only [Over.pullback_obj_hom] using ha⟩
    · obtain ⟨j, a, ha⟩ := hc.exists_surjective_pullback_snd X.hom
      exact ⟨j, a, by simpa only [Over.pullback_obj_hom] using ha⟩
  -- A compatible action whose morphism `(g, x) ↦ (g • x, x)` is an isomorphism, at a common member.
  obtain ⟨k, g, ⟨A, hA, hAiso⟩, hfl, hsu⟩ := IsCofiltered.exists_and_of_stable
    (R₁ := fun g ↦ ∃ A, IsCompat c G.X X g A ∧
      letI := A
      IsIso (ModObj.leftSMul ((Over.pullback (D.map g)).obj G.X)
        ((Over.pullback (D.map g)).obj X)))
    (R₂ := fun g ↦ Flat ((Over.pullback (D.map g)).obj X).hom ∧
      Surjective ((Over.pullback (D.map g)).obj X).hom)
    (fun h ⟨A, hA, hAiso⟩ ↦ by
      obtain ⟨A', hA', hiso'⟩ := exists_isCompat_precomp G.X X _ A hA h
      let := A
      exact ⟨A', hA', hiso' inferInstance⟩)
    (fun h ⟨h₁, h₂⟩ ↦ ⟨pullback_obj_hom_precomp @Flat X h h₁,
      pullback_obj_hom_precomp @Surjective X h h₂⟩)
    (hc.exists_isCompat_isIso_leftSMul G.X X hX.isIso_leftSMul) h₂
  let A' : ModObj ((Over.pullback (D.map g)).mapGrp.obj G).X ((Over.pullback (D.map g)).obj X) := A
  exact ⟨k, g, A', TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul hAiso, hA⟩

end Spreading

end CategoryTheory.Limits.IsLimit
