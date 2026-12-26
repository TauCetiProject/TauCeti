/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
public import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact.Over
public import TauCeti.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.OfMap
public import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Spreading out actions and torsors along cofiltered limits

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of quasi-compact quasi-separated schemes with
affine transition maps, let `M` be a monoid scheme over a member `Dᵢ`, quasi-compact and
quasi-separated over `Dᵢ`, and let `X` be a scheme of finite presentation over `Dᵢ`. This file shows
that an action of `M ×_{Dᵢ} S` on `X ×_{Dᵢ} S` over `S` is the base change of an action of
`M ×_{Dᵢ} Dⱼ` on `X ×_{Dᵢ} Dⱼ` over some member `Dⱼ`, and that for a group scheme `G` flat and of
finite presentation over `Dᵢ` a `G ×_{Dᵢ} S`-torsor structure (for the fppf topology) on
`X ×_{Dᵢ} S` spreads out, with its action, to a `G ×_{Dᵢ} Dⱼ`-torsor structure on `X ×_{Dᵢ} Dⱼ`
for some member `Dⱼ`.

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

The scheme need not be given over a member. A scheme `X` of finite presentation over `S` is the base
change of a scheme `Y` of finite presentation over some `Dⱼ`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`, Stacks 01ZM), so an
action of `M ×_{Dᵢ} S` on `X` transports to `Y ×_{Dⱼ} S` and spreads out as above; the
identifications of the iterated base changes then make `Y ×_{Dⱼ} S ≅ X` equivariant. A
`G ×_{Dᵢ} S`-torsor over `S` is of finite presentation, quasi-compact and quasi-separated over `S`
when `G` is so over `Dᵢ` (`TauCeti.GroupScheme.locallyOfFinitePresentation_of_isTorsor`,
`TauCeti.GroupScheme.quasiCompact_of_isTorsor`, `TauCeti.GroupScheme.quasiSeparated_of_isTorsor`),
so every such torsor spreads out. For these two results only the member `Dᵢ` need be quasi-compact
and quasi-separated: the members over `Dᵢ` are so, as the transition maps are affine, and the
diagram restricted to them has the same limit
(`CategoryTheory.Functor.Initial.isLimitWhiskerEquiv`).

## Main results

* `CategoryTheory.Limits.IsLimit.exists_modObj_overPullback`: **spreading out actions**. An action
  of `M ×_{Dᵢ} S` on `X ×_{Dᵢ} S` is the base change of an action of `M ×_{Dᵢ} Dⱼ` on
  `X ×_{Dᵢ} Dⱼ` for some `Dⱼ`.
* `CategoryTheory.Limits.IsLimit.exists_isTorsor_overPullback`: **spreading out torsors**. For `G`
  flat and of finite presentation over `Dᵢ`, a `G ×_{Dᵢ} S`-torsor structure on `X ×_{Dᵢ} S` is
  the base change of a `G ×_{Dᵢ} Dⱼ`-torsor structure on `X ×_{Dᵢ} Dⱼ` for some `Dⱼ`.
* `CategoryTheory.Limits.IsLimit.exists_modObj_pullback_iso`: a scheme of finite presentation over
  `S` with an action of `M ×_{Dᵢ} S` is the base change of a scheme of finite presentation over
  some `Dⱼ` with an action of `M ×_{Dᵢ} Dⱼ`.
* `CategoryTheory.Limits.IsLimit.exists_isTorsor_pullback_iso`: **spreading out torsors given over
  the limit**. For `G` flat and of finite presentation over `Dᵢ`, every `G ×_{Dᵢ} S`-torsor over
  `S` is the base change of a `G ×_{Dᵢ} Dⱼ`-torsor over some `Dⱼ`.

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
  simp [ModObj.ofIso_smul]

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

/-- Let `Y` be an object over `Dⱼ` with an identification `e₀ : Y ×_{Dⱼ} S ≅ X` over the cone point,
equivariant along `(M ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S ≅ M ×_{Dᵢ} S` for an action on `Y ×_{Dⱼ} S`, and let an
action of `(M ×_{Dᵢ} Dⱼ) ×_{Dⱼ} Dₖ` on `Y ×_{Dⱼ} Dₖ` be compatible with that action. Then
`Y ×_{Dⱼ} Dₖ` carries an action of `M ×_{Dᵢ} Dₖ` for which the identification
`(Y ×_{Dⱼ} Dₖ) ×_{Dₖ} S ≅ X` is equivariant, and whose morphism `(m, y) ↦ (m • y, y)` is an
isomorphism if that of the first action is. -/
private theorem exists_modObj_comp_iso {i j k : I} (M : Over (D.obj i)) [MonObj M] {X : Over c.pt}
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M) X] (g : j ⟶ i)
    (h : k ⟶ j) {Y : Over (D.obj j)} (e₀ : (Over.pullback (c.π.app j)).obj Y ≅ X)
    [ModObj ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      ((Over.pullback (c.π.app j)).obj Y)]
    (hT : ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ e₀.hom) ≫
        γ[(Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M,X] =
      ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (c.π.app j)).obj Y) ≫ e₀.hom)
    [ModObj ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
      ((Over.pullback (D.map h)).obj Y)]
    (hA :
      letI := (Over.pullback (c.π.app k)).modObjObj
        ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
        ((Over.pullback (D.map h)).obj Y)
      ((Over.pullbackCompIsoOfEq (c.w h)).hom.app ((Over.pullback (D.map g)).obj M) ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w h)).hom.app Y) ≫
          ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
            (X := (Over.pullback (c.π.app j)).obj Y) =
        ModObj.smul (M := (Over.pullback (c.π.app k)).obj
            ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M)))
          (X := (Over.pullback (c.π.app k)).obj ((Over.pullback (D.map h)).obj Y)) ≫
          (Over.pullbackCompIsoOfEq (c.w h)).hom.app Y) :
    ∃ _ : ModObj ((Over.pullback (D.map (h ≫ g))).obj M) ((Over.pullback (D.map h)).obj Y),
      (IsIso (ModObj.leftSMul ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
          ((Over.pullback (D.map h)).obj Y)) →
        IsIso (ModObj.leftSMul ((Over.pullback (D.map (h ≫ g))).obj M)
          ((Over.pullback (D.map h)).obj Y))) ∧
      letI := (Over.pullback (c.π.app k)).modObjObj ((Over.pullback (D.map (h ≫ g))).obj M)
        ((Over.pullback (D.map h)).obj Y)
      ((Over.pullbackCompIsoOfEq (c.w (h ≫ g))).hom.app M ⊗ₘ
          ((Over.pullbackCompIsoOfEq (c.w h)).app Y ≪≫ e₀).hom) ≫
          γ[(Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M,X] =
        ModObj.smul (M := (Over.pullback (c.π.app k)).obj ((Over.pullback (D.map (h ≫ g))).obj M))
          (X := (Over.pullback (c.π.app k)).obj ((Over.pullback (D.map h)).obj Y)) ≫
          ((Over.pullbackCompIsoOfEq (c.w h)).app Y ≪≫ e₀).hom := by
  let eM : (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M) ≅
      (Over.pullback (D.map (h ≫ g))).obj M :=
    (Over.pullbackCompIsoOfEq (D.map_comp h g).symm).app M
  let A : ModObj ((Over.pullback (D.map (h ≫ g))).obj M) ((Over.pullback (D.map h)).obj Y) :=
    .ofIso eM (Iso.refl _)
  have hA₁ : (eM.hom ⊗ₘ (Iso.refl ((Over.pullback (D.map h)).obj Y)).hom) ≫
      γ[(Over.pullback (D.map (h ≫ g))).obj M,(Over.pullback (D.map h)).obj Y] =
      ModObj.smul (M := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (D.map h)).obj Y) ≫ (Iso.refl _).hom := by
    simp [A, ModObj.ofIso_smul]
  refine ⟨A, (TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul eM (Iso.refl _) hA₁).mp, ?_⟩
  -- The change of group at `Dₖ`, after base change to the cone point, followed by the
  -- compatibility `hA` along `h` and the equivariance `hT` of `e₀`.
  have hA₂ : (eM.inv ⊗ₘ 𝟙 ((Over.pullback (D.map h)).obj Y)) ≫
      ModObj.smul (M := (Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (D.map h)).obj Y) =
      γ[(Over.pullback (D.map (h ≫ g))).obj M,(Over.pullback (D.map h)).obj Y] ≫ 𝟙 _ := by
    simp [A, ModObj.ofIso_smul]
  let _ := (Over.pullback (c.π.app k)).modObjObj
    ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj M))
    ((Over.pullback (D.map h)).obj Y)
  let _ := (Over.pullback (c.π.app k)).modObjObj ((Over.pullback (D.map (h ≫ g))).obj M)
    ((Over.pullback (D.map h)).obj Y)
  have E := ModObj.tensorHom_comp_comp_smul
    ((Over.pullback (c.π.app k)).tensorHom_map_comp_smul hA₂)
    (ModObj.tensorHom_comp_comp_smul hA hT)
  rw [Over.pullbackCompIsoOfEq_hom_app_eq (c.w h) (D.map_comp h g).symm (c.w g) (c.w (h ≫ g)) M]
  simpa only [Functor.map_id, Category.id_comp, Iso.trans_hom, Iso.app_hom, Iso.app_inv, eM]
    using E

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
  have : IsMonHom eM.symm.hom := inferInstanceAs (IsMonHom eM.inv)
  -- The given action, transported to the base change of `X ×_{Dᵢ} Dⱼ` to the cone point.
  let T : ModObj ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) := .ofIso eM.symm eX.symm
  have hsT : ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
    (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) =
      Functor.LaxMonoidal.μ (Over.pullback (c.π.app j)) _ _ ≫
        (Over.pullback (c.π.app j)).map s := by
    have hγT : ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
      (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) =
        ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ
          (Over.pullbackCompIsoOfEq (c.w g)).hom.app X) ≫
          γ[(Over.pullback (c.π.app i)).obj M,(Over.pullback (c.π.app i)).obj X] ≫
          (Over.pullbackCompIsoOfEq (c.w g)).inv.app X := by
      simp [T, eM, eX, ModObj.ofIso_smul]
    rw [hγT, reassoc_of% hs]
    simp
  have h_smul : (Over.pullback (c.π.app j)).map s = δ (Over.pullback (c.π.app j)) _ _ ≫
      ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
        (X := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj X)) := by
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
  obtain ⟨k, h, hh⟩ := hc.exists_isIso_overPullback (ModObj.leftSMul M X)
  rw [← Over.forget_map] at hh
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
    rw [ModObj.leftSMul, Functor.map_lift_smul_snd, isIso_comp_left_iff, isIso_comp_right_iff]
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
  -- The given action, as an instance on `(Over.pullback _).obj G.X`, the form in which
  -- `exists_isCompat_isIso_leftSMul` and the torsor lemmas look it up; this is the same object as
  -- `((Over.pullback _).mapGrp.obj G).X` by `Functor.mapGrp_obj_X`.
  let _ : ModObj ((Over.pullback (c.π.app i)).obj G.X) ((Over.pullback (c.π.app i)).obj X) := ‹_›
  have : Flat (pullback.snd X.hom (c.π.app i)) := by
    simpa only [Over.pullback_obj_hom] using TauCeti.GroupScheme.flat_of_isTorsor hX
  have : Surjective (pullback.snd X.hom (c.π.app i)) := by
    simpa only [Over.pullback_obj_hom] using TauCeti.GroupScheme.surjective_of_isTorsor hX
  -- A property of the structure morphism stable under base change persists along `h`.
  have hbc (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {j k : I} {g : j ⟶ i}
      (h : k ⟶ j) (hP : P ((Over.pullback (D.map g)).obj X).hom) :
      P ((Over.pullback (D.map (h ≫ g))).obj X).hom := by
    simp only [Over.pullback_obj_hom] at hP ⊢
    rw [D.map_comp]
    exact MorphismProperty.pullback_snd_comp _ _ _ hP
  -- The structure morphism is flat and surjective at some member.
  have h₂ : ∃ (k : I) (g : k ⟶ i), Flat ((Over.pullback (D.map g)).obj X).hom ∧
      Surjective ((Over.pullback (D.map g)).obj X).hom := by
    refine IsCofiltered.exists_and_of_stable (hbc @Flat) (hbc @Surjective) ?_ ?_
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
    (fun h ⟨h₁, h₂⟩ ↦ ⟨hbc @Flat h h₁, hbc @Surjective h h₂⟩)
    (hc.exists_isCompat_isIso_leftSMul G.X X hX.isIso_leftSMul) h₂
  -- The action found, restated on `((Over.pullback _).mapGrp.obj G).X` (the same object by
  -- `Functor.mapGrp_obj_X`), on which `isTorsor_of_isIso_leftSMul` and the statement expect it.
  let A' : ModObj ((Over.pullback (D.map g)).mapGrp.obj G).X ((Over.pullback (D.map g)).obj X) := A
  exact ⟨k, g, A', TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul hAiso, hA⟩

include hc in
/-- A scheme `X` of finite presentation, quasi-compact and quasi-separated over the cone point,
with an action of `M ×_{Dᵢ} S`, is the base change of a scheme `Y` of finite presentation,
quasi-compact and quasi-separated over some `Dⱼ`, and the action transports to an action of
`(M ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S` on `Y ×_{Dⱼ} S` for which the identification `Y ×_{Dⱼ} S ≅ X` is
equivariant. -/
private theorem exists_modObj_pullback_iso_of_cone {i : I} (M : Over (D.obj i)) [MonObj M]
    (X : Over c.pt) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M) X] :
    ∃ (j : I) (g : j ⟶ i) (Y : Over (D.obj j))
      (_ : ModObj ((Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
        ((Over.pullback (c.π.app j)).obj Y))
      (e₀ : (Over.pullback (c.π.app j)).obj Y ≅ X),
      LocallyOfFinitePresentation Y.hom ∧ QuasiCompact Y.hom ∧ QuasiSeparated Y.hom ∧
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ e₀.hom) ≫
          γ[(Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M,X] =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
          (X := (Over.pullback (c.π.app j)).obj Y) ≫ e₀.hom := by
  obtain ⟨j, g, Y, p, _, _, _, a, hpb⟩ := hc.exists_isPullback_of_finitePresentation i X.hom
  let e₀ : (Over.pullback (c.π.app j)).obj (Over.mk p) ≅ X := Over.isoMk hpb.isoPullback.symm
  let eM : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M) ≅
      (Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M :=
    (Over.pullbackCompIsoOfEq (c.w g)).app M
  have : IsMonHom eM.symm.hom := inferInstanceAs (IsMonHom eM.inv)
  exact ⟨j, g, Over.mk p, .ofIso eM.symm e₀.symm, e₀, ‹_›, ‹_›, ‹_›,
    by simp [eM, ModObj.ofIso_smul]⟩

include hc in
/-- `CategoryTheory.Limits.IsLimit.exists_modObj_pullback_iso` when every member of the diagram
is quasi-compact and quasi-separated. -/
private theorem exists_modObj_pullback_iso_allStages {i : I} (M : Over (D.obj i)) [MonObj M]
    [QuasiCompact M.hom] [QuasiSeparated M.hom] (X : Over c.pt)
    [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M) X] :
    ∃ (j : I) (g : j ⟶ i) (Y : Over (D.obj j)) (_ : ModObj ((Over.pullback (D.map g)).obj M) Y)
      (e : (Over.pullback (c.π.app j)).obj Y ≅ X),
      LocallyOfFinitePresentation Y.hom ∧ QuasiCompact Y.hom ∧ QuasiSeparated Y.hom ∧
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M) Y
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ e.hom) ≫
          γ[(Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M,X] =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
          (X := (Over.pullback (c.π.app j)).obj Y) ≫ e.hom := by
  obtain ⟨j, g, Y, _, e₀, _, _, _, hT⟩ := hc.exists_modObj_pullback_iso_of_cone M X
  have : QuasiCompact ((Over.pullback (D.map g)).obj M).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd M.hom (D.map g)))
  have : QuasiSeparated ((Over.pullback (D.map g)).obj M).hom :=
    inferInstanceAs (QuasiSeparated (pullback.snd M.hom (D.map g)))
  obtain ⟨k, h, _, hA⟩ := hc.exists_modObj_overPullback ((Over.pullback (D.map g)).obj M) Y
  obtain ⟨A, -, hA'⟩ := exists_modObj_comp_iso M g h e₀ hT hA
  exact ⟨k, h ≫ g, _, A, _, inferInstanceAs (LocallyOfFinitePresentation (pullback.snd Y.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd Y.hom _)),
    inferInstanceAs (QuasiSeparated (pullback.snd Y.hom _)), hA'⟩

include hc in
/-- `CategoryTheory.Limits.IsLimit.exists_isTorsor_pullback_iso` when every member of the diagram
is quasi-compact and quasi-separated. -/
private theorem exists_isTorsor_pullback_iso_allStages {i : I} (G : Grp (Over (D.obj i)))
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X : Over c.pt)
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G).X X]
    (hX : (Scheme.fppfTopology.over c.pt).IsTorsor
      ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G) X) :
    ∃ (j : I) (g : j ⟶ i) (Y : Over (D.obj j))
      (_ : ModObj ((Over.pullback (D.map g)).mapGrp.obj G).X Y)
      (e : (Over.pullback (c.π.app j)).obj Y ≅ X),
      (Scheme.fppfTopology.over (D.obj j)).IsTorsor ((Over.pullback (D.map g)).mapGrp.obj G) Y ∧
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).mapGrp.obj G).X Y
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app G.X ⊗ₘ e.hom) ≫
          ModObj.smul (M := ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj
            G).X) (X := X) =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).mapGrp.obj
          G).X) (X := (Over.pullback (c.π.app j)).obj Y) ≫ e.hom := by
  -- The given action, as an action of the base change of `G.X`, the form taken by
  -- `exists_modObj_pullback_iso_of_cone`; it is the same object by `Functor.mapGrp_obj_X`.
  let _ : ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj G.X) X := ‹_›
  -- The torsor `X` inherits finite presentation, flatness and surjectivity from `G`.
  have hbc (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (hP : P G.X.hom) :
      P ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G).X.hom :=
    P.pullback_snd _ _ hP
  have := hbc @QuasiCompact ‹_›
  have := hbc @QuasiSeparated ‹_›
  have := hbc @Flat ‹_›
  have := hbc @LocallyOfFinitePresentation ‹_›
  have := TauCeti.GroupScheme.quasiCompact_of_isTorsor hX
  have := TauCeti.GroupScheme.quasiSeparated_of_isTorsor hX
  have := TauCeti.GroupScheme.locallyOfFinitePresentation_of_isTorsor hX
  have := TauCeti.GroupScheme.flat_of_isTorsor hX
  have := TauCeti.GroupScheme.surjective_of_isTorsor hX
  obtain ⟨j, g, Y, T, e₀, _, _, _, hT⟩ := hc.exists_modObj_pullback_iso_of_cone G.X X
  -- The transported action makes `Y ×_{Dⱼ} S` a torsor, as `e₀` is equivariant.
  let G' := (Over.pullback (D.map g)).mapGrp.obj G
  -- `T`, retyped as an action of the base change of the group `G'`, by `Functor.mapGrp_obj_X`.
  let _ : ModObj ((Over.pullback (c.π.app j)).mapGrp.obj G').X
      ((Over.pullback (c.π.app j)).obj Y) := T
  have hY : (Scheme.fppfTopology.over c.pt).IsTorsor ((Over.pullback (c.π.app j)).mapGrp.obj G')
      ((Over.pullback (c.π.app j)).obj Y) := by
    have : Flat ((Over.pullback (c.π.app j)).obj Y).hom := by
      rw [← Over.w e₀.hom]; infer_instance
    have : Surjective ((Over.pullback (c.π.app j)).obj Y).hom := by
      rw [← Over.w e₀.hom]; infer_instance
    have : LocallyOfFinitePresentation ((Over.pullback (c.π.app j)).obj Y).hom := by
      rw [← Over.w e₀.hom]; infer_instance
    let eG : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj G.X) ≅
        (Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj G.X :=
      (Over.pullbackCompIsoOfEq (c.w g)).app G.X
    exact TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul
      ((TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul eG e₀ hT).mpr hX.isIso_leftSMul)
  have : QuasiCompact G'.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))
  have : QuasiSeparated G'.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd G.X.hom _))
  -- Spread the torsor `Y ×_{Dⱼ} S` out to `Y ×_{Dⱼ} Dₖ`, then change the group to `G ×_{Dᵢ} Dₖ`.
  obtain ⟨k, h, B, htors, hA⟩ := hc.exists_isTorsor_overPullback G' Y hY
  -- `B`, and below `A`, are retyped between `mapGrp` and its underlying object (`mapGrp_obj_X`).
  let _ : ModObj ((Over.pullback (D.map h)).obj ((Over.pullback (D.map g)).obj G.X))
      ((Over.pullback (D.map h)).obj Y) := B
  obtain ⟨A, hiso, hA'⟩ := exists_modObj_comp_iso G.X g h e₀ hT hA
  let A' : ModObj ((Over.pullback (D.map (h ≫ g))).mapGrp.obj G).X
      ((Over.pullback (D.map h)).obj Y) := A
  have := TauCeti.GroupScheme.flat_of_isTorsor htors
  have := TauCeti.GroupScheme.surjective_of_isTorsor htors
  have := TauCeti.GroupScheme.locallyOfFinitePresentation_of_isTorsor htors
  exact ⟨k, h ≫ g, _, A', _,
    TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul (hiso htors.isIso_leftSMul), hA'⟩

end Spreading

section SpreadingMember

variable [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

/-! The members of `D` over a quasi-compact quasi-separated member `Dᵢ` form the diagram
`Over.forget i ⋙ D`, which again has affine transition maps and whose members are all
quasi-compact and quasi-separated. -/

local instance {i : I} {j k : Over i} (f : j ⟶ k) : IsAffineHom ((Over.forget i ⋙ D).map f) :=
  inferInstanceAs (IsAffineHom (D.map f.left))

local instance {i : I} [CompactSpace (D.obj i)] (j : Over i) :
    CompactSpace ((Over.forget i ⋙ D).obj j) :=
  QuasiCompact.compactSpace_of_compactSpace (D.map j.hom)

local instance {i : I} [QuasiSeparatedSpace (D.obj i)] (j : Over i) :
    QuasiSeparatedSpace ((Over.forget i ⋙ D).obj j) :=
  quasiSeparatedSpace_of_quasiSeparated (D.map j.hom)

variable [IsCofiltered I] (hc : IsLimit c)

include hc in
/-- **Spreading out schemes with an action.** Let `S = lim Dⱼ` be a cofiltered limit of schemes
with affine transition maps, let `Dᵢ` be a quasi-compact quasi-separated member, and let `M` be a
monoid scheme over `Dᵢ`, quasi-compact and quasi-separated over `Dᵢ`. A scheme `X` of finite
presentation, quasi-compact and quasi-separated over `S`, with an action of `M ×_{Dᵢ} S`, is the
base change of a scheme `Y` of finite presentation over some `Dⱼ` with an action of
`M ×_{Dᵢ} Dⱼ`: the identification `e : Y ×_{Dⱼ} S ≅ X` is equivariant along the identification
`(M ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S ≅ M ×_{Dᵢ} S` of monoid schemes. Unlike
`CategoryTheory.Limits.IsLimit.exists_modObj_overPullback`, the scheme `X` is given over `S`
only. -/
theorem exists_modObj_pullback_iso {i : I} [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    (M : Over (D.obj i)) [MonObj M] [QuasiCompact M.hom] [QuasiSeparated M.hom] (X : Over c.pt)
    [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M) X] :
    ∃ (j : I) (g : j ⟶ i) (Y : Over (D.obj j)) (_ : ModObj ((Over.pullback (D.map g)).obj M) Y)
      (e : (Over.pullback (c.π.app j)).obj Y ≅ X),
      LocallyOfFinitePresentation Y.hom ∧ QuasiCompact Y.hom ∧ QuasiSeparated Y.hom ∧
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).obj M) Y
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app M ⊗ₘ e.hom) ≫
          γ[(Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).obj M,X] =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).obj M))
          (X := (Over.pullback (c.π.app j)).obj Y) ≫ e.hom := by
  -- The members `Dⱼ` over `Dᵢ` form the diagram `Over.forget i ⋙ D`, whose members are
  -- quasi-compact and quasi-separated by the local instances above, with the same limit `c.pt`.
  have hc' : IsLimit (c.whisker (Over.forget i)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  -- The leg of the whiskered cone at `Over.mk (𝟙 i)` is `c.π.app i` by definition, so the given
  -- action is retyped without change.
  let _ : ModObj ((Over.pullback ((c.whisker (Over.forget i)).π.app (Over.mk (𝟙 i))) :
      Over (D.obj i) ⥤ Over c.pt).obj M) X := ‹_›
  obtain ⟨j, g, Y, A, e, h₁, h₂, h₃, hA⟩ :=
    exists_modObj_pullback_iso_allStages hc' (i := Over.mk (𝟙 i)) M X
  -- `(Over.forget i ⋙ D).map g` is `D.map g.left` and the leg at `j` is `c.π.app j.left`, both by
  -- definition, so the data over `Over.forget i ⋙ D` is literally data over `D`.
  exact ⟨j.left, g.left, Y, A, e, h₁, h₂, h₃, hA⟩

include hc in
/-- **Spreading out torsors given over the limit.** Let `S = lim Dⱼ` be a cofiltered limit of
schemes with affine transition maps, let `Dᵢ` be a quasi-compact quasi-separated member, and let
`G` be a group scheme over `Dᵢ` which is flat, quasi-compact, quasi-separated and locally of finite
presentation. Every `G ×_{Dᵢ} S`-torsor `X` over `S`, for the fppf topology, is the base change of
a `G ×_{Dᵢ} Dⱼ`-torsor `Y` over some `Dⱼ`: the identification `e : Y ×_{Dⱼ} S ≅ X` is equivariant
along the identification `(G ×_{Dᵢ} Dⱼ) ×_{Dⱼ} S ≅ G ×_{Dᵢ} S` of group schemes. Unlike
`CategoryTheory.Limits.IsLimit.exists_isTorsor_overPullback`, the torsor `X` is given over `S`
only. -/
theorem exists_isTorsor_pullback_iso {i : I} [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] (G : Grp (Over (D.obj i)))
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (X : Over c.pt)
    [ModObj ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G).X X]
    (hX : (Scheme.fppfTopology.over c.pt).IsTorsor
      ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G) X) :
    ∃ (j : I) (g : j ⟶ i) (Y : Over (D.obj j))
      (_ : ModObj ((Over.pullback (D.map g)).mapGrp.obj G).X Y)
      (e : (Over.pullback (c.π.app j)).obj Y ≅ X),
      (Scheme.fppfTopology.over (D.obj j)).IsTorsor ((Over.pullback (D.map g)).mapGrp.obj G) Y ∧
      letI := (Over.pullback (c.π.app j)).modObjObj ((Over.pullback (D.map g)).mapGrp.obj G).X Y
      ((Over.pullbackCompIsoOfEq (c.w g)).hom.app G.X ⊗ₘ e.hom) ≫
          ModObj.smul (M := ((Over.pullback (c.π.app i) : Over (D.obj i) ⥤ Over c.pt).mapGrp.obj
            G).X) (X := X) =
        ModObj.smul (M := (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map g)).mapGrp.obj
          G).X) (X := (Over.pullback (c.π.app j)).obj Y) ≫ e.hom := by
  -- The members `Dⱼ` over `Dᵢ` form the diagram `Over.forget i ⋙ D`, whose members are
  -- quasi-compact and quasi-separated by the local instances above, with the same limit `c.pt`.
  have hc' : IsLimit (c.whisker (Over.forget i)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  -- The leg of the whiskered cone at `Over.mk (𝟙 i)` is `c.π.app i` by definition, so the given
  -- action is retyped without change.
  let _ : ModObj ((Over.pullback ((c.whisker (Over.forget i)).π.app (Over.mk (𝟙 i))) :
      Over (D.obj i) ⥤ Over c.pt).mapGrp.obj G).X X := ‹_›
  obtain ⟨j, g, Y, A, e, hY, hA⟩ :=
    exists_isTorsor_pullback_iso_allStages hc' (i := Over.mk (𝟙 i)) G X hX
  -- As in `exists_modObj_pullback_iso`, the data over `Over.forget i ⋙ D` is data over `D`.
  exact ⟨j.left, g.left, Y, A, e, hY, hA⟩

end SpreadingMember

end CategoryTheory.Limits.IsLimit
