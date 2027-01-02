/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange.Composition
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc

/-!
# Morphisms of covers act on derived étale cohomology

Let `p : Y ⟶ X` and `p' : Y' ⟶ X'` be morphisms of schemes and `g : X' ⟶ X`, `h : Y' ⟶ Y`
morphisms with `h ≫ p = p' ≫ g`, and let `Λ` be a ring. For a complex `M` in the derived category
`D(X_ét, Λ)` of sheaves of `Λ`-modules on the small étale site of `X`, the square induces a map on
hypercohomology

`h^♯ : Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`,

the derived pullback along `h` followed by the coefficient identification
`h⁻¹ p⁻¹ ≅ (h ≫ p)⁻¹ = (p' ≫ g)⁻¹ ≅ p'⁻¹ g⁻¹` of
`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso` and the identification
`(g⁻¹ ⋙ p'⁻¹)' ≅ p'⁻¹' ∘ g⁻¹'` of derived functors (de Jong–van der Put, §3.6). This is
`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap`, the instance on small étale sites of the
general construction `CategoryTheory.Functor.derivedCoverMap`, and the analogue for complexes of
`Λ`-modules of `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`, which acts on the cohomology of
abelian sheaves. No fibre product is assumed. Equivalently, `h^♯` is the pullback `h^*` of
`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback` followed by the derived square
comparison `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedPullbackSquareIso`.

The map is natural in `M` for all shifted morphisms `M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, in particular it
commutes with the connecting morphisms of distinguished triangles, and it is `Λ`-linear when `Λ` is
commutative; for any ring `Λ` it commutes with right multiplication by `Λ` on the constant
sheaves. For endomorphisms `a` of `Y` over `X` and `a'` of `Y'` over `X'` with `h ∘ a' = a ∘ h`,
it intertwines the actions of `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction`:
`a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap`).

For `g = 𝟙 X` and an endomorphism `a` of `Y` over `X`, the map `a^♯` is `a^♮`, up to the
identification `(𝟙 X)⁻¹ M ≅ M`; in particular the identity square acts by the identity. Pasting
squares composes the maps, `(h ∘ h')^♯ = h'^♯ ∘ h^♯`, up to `g'⁻¹ g⁻¹ M ≅ (g ∘ g')⁻¹ M`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap`: the map `h^♯`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_apply`: `h^♯` is the pullback `h^*`,
  followed by the derived square comparison `h⁻¹ p⁻¹ M ≅ p'⁻¹ g⁻¹ M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap`: `h^♯` is the
  general map `CategoryTheory.Functor.derivedCoverMap`, followed by the identification
  `(g⁻¹ ⋙ p'⁻¹)' M ≅ p'⁻¹' (g⁻¹' M)`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_naturality`: naturality in `M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_singleFunctor_map_comp`: compatibility
  with right multiplication by `Λ` on the constant sheaves, for any ring `Λ`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_eq_map_smallEtaleDerivedCoverAction`,
  `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_id`: for `g = 𝟙 X`, the map `a^♯` is
  `a^♮`, and `(𝟙 Y)^♯` is the identity.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_comp`: `(h ∘ h')^♯ = h'^♯ ∘ h^♯`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_smul`: `Λ`-linearity.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap`:
  `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w₁ w₂ w₃ w₄ w₅ w₆ u

open CategoryTheory Limits DerivedCategory

/-- The constant sheaf `Λ` on the small étale site of `X`, in degree `0`. -/
local notation "constΛ[" Λ ", " X "]" =>
  Functor.obj
    (singleFunctor (Sheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ)) 0)
    (Functor.obj (constantSheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ))
      (ModuleCat.of Λ Λ))

/-- The derived category `D(X, Λ)`. -/
local notation "D[" X ", " Λ "]" =>
  DerivedCategory (Sheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ))

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g) (Λ : Type u)

noncomputable section

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- **Morphisms of covers act on derived étale cohomology.** For a commutative square
`h ≫ p = p' ≫ g` of schemes and a complex `M` in `D(X_ét, Λ)`, the map
`h^♯ : Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`: the derived pullback along `h`, followed by the
identification `h⁻¹ p⁻¹ M ≅ p'⁻¹ g⁻¹ M` induced by `smallEtalePullbackSquareIso` (de Jong–van der
Put, §3.6). The constant sheaves `Λ` are identified through `smallEtalePullbackConstantSheafIso`. -/
def smallEtaleDerivedCoverMap (M : D[X, Λ]) (n : ℤ) :
    ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n →+
      ShiftedHom constΛ[Λ, Y']
        ((p'.smallEtaleDerivedPullback Λ).obj ((g.smallEtaleDerivedPullback Λ).obj M)) n where
  toFun x :=
    (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverMap
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
        (g.smallEtalePullback (ModuleCat.{u} Λ) ⋙ p'.smallEtalePullback (ModuleCat.{u} Λ))
        ((p'.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
          (p'.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
            (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm)
        (h.smallEtalePullback (ModuleCat.{u} Λ))
        (g.smallEtalePullbackSquareIso p h p' (ModuleCat.{u} Λ) w) M n x ≫
      ((Functor.mapDerivedCategoryCompIso (g.smallEtalePullback (ModuleCat.{u} Λ))
        (p'.smallEtalePullback (ModuleCat.{u} Λ))).inv.app M)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp

/-- `h^♯` unfolds to the general map `CategoryTheory.Functor.derivedCoverMap` of the square of
inverse images with comparison `smallEtalePullbackSquareIso`, followed by the identification
`(g⁻¹ ⋙ p'⁻¹)' M ≅ p'⁻¹' (g⁻¹' M)` of `mapDerivedCategoryCompIso`. -/
lemma smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n x =
      (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverMap
          (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
          (g.smallEtalePullback (ModuleCat.{u} Λ) ⋙ p'.smallEtalePullback (ModuleCat.{u} Λ))
          ((p'.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
            (p'.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
              (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm)
          (h.smallEtalePullback (ModuleCat.{u} Λ))
          (g.smallEtalePullbackSquareIso p h p' (ModuleCat.{u} Λ) w) M n x ≫
        ((Functor.mapDerivedCategoryCompIso (g.smallEtalePullback (ModuleCat.{u} Λ))
          (p'.smallEtalePullback (ModuleCat.{u} Λ))).inv.app M)⟦n⟧' :=
  (rfl)

/-- **The map of a square is a pullback.** `h^♯` is the pullback `h^*` of
`smallEtaleDerivedCohomologyPullback`, followed by the derived square comparison
`h⁻¹ p⁻¹ M ≅ p'⁻¹ g⁻¹ M` of `smallEtaleDerivedPullbackSquareIso`. -/
theorem smallEtaleDerivedCoverMap_apply (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n x =
      h.smallEtaleDerivedCohomologyPullback Λ _ n x ≫
        ((g.smallEtaleDerivedPullbackSquareIso (Λ := Λ) p h p' w).hom.app M)⟦n⟧' := by
  -- The comparison of constant sheaves transported from the square is that of `h`.
  have hκ : ((p'.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
      (p'.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
        (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm).hom ≫
      (g.smallEtalePullbackSquareIso p h p' (ModuleCat.{u} Λ) w).inv.app _ ≫
      (h.smallEtalePullback (ModuleCat.{u} Λ)).map
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm.inv =
      (h.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv := by
    rw [← cancel_mono (h.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ)
      (ModuleCat.of Λ Λ)).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.symm_inv, Category.assoc,
      smallEtalePullbackSquareIso_inv_app_constantSheaf, Iso.inv_hom_id]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  rw [smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap, Functor.derivedCoverMap_apply, hκ,
    smallEtaleDerivedCohomologyPullback_apply, Category.assoc, ← Functor.map_comp,
    smallEtaleDerivedPullbackSquareIso_hom, TwoSquare.mapDerivedCategory_def]
  simp only [NatTrans.comp_app, Category.assoc]

/-- **Naturality in the coefficient complex.** `h^♯` commutes with composition by the inverse
images of any shifted morphism `f : M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, for instance a connecting
morphism of a distinguished triangle. -/
theorem smallEtaleDerivedCoverMap_naturality {M M' : D[X, Λ]} {n m n' : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n)
    (f : ShiftedHom M M' m) (hn : m + n = n') :
    smallEtaleDerivedCoverMap p p' g h w Λ M' n'
        (x.comp (f.map (p.smallEtaleDerivedPullback Λ)) hn) =
      (smallEtaleDerivedCoverMap p p' g h w Λ M n x).comp
        ((f.map (g.smallEtaleDerivedPullback Λ)).map (p'.smallEtaleDerivedPullback Λ)) hn := by
  rw [smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    Functor.derivedCoverMap_naturality, ← ShiftedHom.comp_mk₀ _ 0 rfl,
    ← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.comp_assoc _ _ _ hn (zero_add m) (by omega),
    ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega)]
  congr 1
  rw [ShiftedHom.map_naturality, ShiftedHom.comp_map]

/-- **Compatibility with the coefficient ring.** For any ring `Λ`, `h^♯` commutes with
precomposition by the endomorphisms of the constant sheaves `Λ_Y` and `Λ_{Y'}` induced by an
endomorphism `r` of `Λ` as a left module over itself, placed in degree `0`. Such an `r` is right
multiplication by `r 1`; for commutative `Λ`, see also `smallEtaleDerivedCoverMap_smul`. -/
theorem smallEtaleDerivedCoverMap_singleFunctor_map_comp (M : D[X, Λ])
    (r : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n ((singleFunctor _ 0).map
        ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).map r) ≫ x) =
      (singleFunctor _ 0).map ((constantSheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ)).map r) ≫
        smallEtaleDerivedCoverMap p p' g h w Λ M n x := by
  rw [smallEtaleDerivedCoverMap_apply, smallEtaleDerivedCoverMap_apply,
    smallEtaleDerivedCohomologyPullback_apply, smallEtaleDerivedCohomologyPullback_apply,
    Functor.mapShiftedHomSingle_singleFunctor_map_comp _ _ _ _ _
      (Functor.sheafPullbackConstantSheafIso_inv_naturality (f := r) ..).symm, Category.assoc]

end Ring

section Id

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- **For `g = 𝟙 X`, the map of a cover endomorphism is `a^♮`.** For `a : Y ⟶ Y` over `X`, the
map `a^♯ : Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y, p⁻¹ (𝟙 X)⁻¹ M)` of the square `a ≫ p = p ≫ 𝟙 X` is `a^♮`,
followed by the identification `M ≅ (𝟙 X)⁻¹ M` of `smallEtaleDerivedPullbackId` on
coefficients. -/
theorem smallEtaleDerivedCoverMap_eq_map_smallEtaleDerivedCoverAction (a : Y ⟶ Y)
    (ha : a ≫ p = p) (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p (𝟙 X) a (ha.trans (Category.comp_id p).symm) Λ M n x =
      p.smallEtaleDerivedCoverAction Λ a ha M n x ≫
        ((p.smallEtaleDerivedPullback Λ).map
          ((X.smallEtaleDerivedPullbackId (Λ := Λ)).inv.app M))⟦n⟧' := by
  let P := p.smallEtalePullback (ModuleCat.{u} Λ)
  let ι := smallEtalePullbackId X (ModuleCat.{u} Λ)
  let ψ : P ≅ smallEtalePullback (𝟙 X) (ModuleCat.{u} Λ) ⋙ P :=
    (Functor.leftUnitor P).symm ≪≫ Functor.isoWhiskerRight ι.symm P
  have he : smallEtalePullbackSquareIso (𝟙 X) p a p (ModuleCat.{u} Λ)
      (ha.trans (Category.comp_id p).symm) = p.smallEtalePullbackOverIso a ha _ ≪≫ ψ := by
    have h := smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId p a ha
      (ModuleCat.{u} Λ)
    rw [← Iso.trans_assoc, ← h, Iso.trans_assoc, ← Functor.isoWhiskerRight_trans,
      Iso.self_symm_id, Functor.isoWhiskerRight_refl, Iso.trans_refl]
  have hε : (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
      P.mapIso (smallEtalePullbackConstantSheafIso (𝟙 X) (ModuleCat.{u} Λ)
        (ModuleCat.of Λ Λ)).symm =
      (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
        ψ.app _ := by
    rw [smallEtalePullbackConstantSheafIso_id]
    ext1
    simp only [ψ, ι, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app, Iso.app_inv, Category.id_comp]
  have hM : (NatTrans.mapDerivedCategory ψ.hom).app M ≫
      (Functor.mapDerivedCategoryCompIso _ P).inv.app M =
        P.mapDerivedCategory.map ((X.smallEtaleDerivedPullbackId (Λ := Λ)).inv.app M) := by
    have h := NatTrans.congr_app (Functor.mapDerivedCategoryCompIso_left_unitality ι.hom ψ.inv
      (by ext; simp [ψ])) M
    have hψ : (NatTrans.mapDerivedCategory ψ.inv).app M ≫
        (NatTrans.mapDerivedCategory ψ.hom).app M = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.mapDerivedCategory_comp, Iso.inv_hom_id,
        NatTrans.mapDerivedCategory_id, NatTrans.id_app]
    rw [← smallEtaleDerivedPullbackId_hom] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
    dsimp only [Functor.comp_obj, Functor.id_obj] at h
    rw [Category.comp_id] at h
    rw [← cancel_epi (P.mapDerivedCategory.map
      ((X.smallEtaleDerivedPullbackId (Λ := Λ)).hom.app M)), ← Functor.map_comp,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, ← h, Category.assoc, reassoc_of% hψ,
      Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
  rw [smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap, he, hε,
    Functor.derivedCoverMap_congr_target, ← Functor.derivedCoverAction_eq_derivedCoverMap,
    ← smallEtaleDerivedCoverAction_eq_derivedCoverAction, Category.assoc, ← Functor.map_comp, hM]

/-- **The identity square acts by the identity**, up to the identification `(𝟙 X)⁻¹ M ≅ M` of
`smallEtaleDerivedPullbackId`: for `g = 𝟙 X`, `h = 𝟙 Y` and `p' = p`, the map
`Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y, p⁻¹ (𝟙 X)⁻¹ M)` is induced by `M ≅ (𝟙 X)⁻¹ M` on coefficients. -/
theorem smallEtaleDerivedCoverMap_id (w : 𝟙 Y ≫ p = p ≫ 𝟙 X) (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p (𝟙 X) (𝟙 Y) w Λ M n x =
      x ≫ ((p.smallEtaleDerivedPullback Λ).map
        ((X.smallEtaleDerivedPullbackId (Λ := Λ)).inv.app M))⟦n⟧' := by
  rw [smallEtaleDerivedCoverMap_eq_map_smallEtaleDerivedCoverAction p Λ (𝟙 Y)
    (Category.id_comp p), smallEtaleDerivedCoverAction_id, AddMonoidHom.id_apply]

end Id

section Comp

variable {X'' Y'' : Scheme.{u}} (p'' : Y'' ⟶ X'') (g' : X'' ⟶ X') (h' : Y'' ⟶ Y')
  (w' : h' ≫ p' = p'' ≫ g') (w'' : (h' ≫ h) ≫ p = p'' ≫ (g' ≫ g))
  [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology X'') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₆} (Sheaf (smallEtaleTopology Y'') (ModuleCat.{u} Λ))]

/-- **Composition law for morphisms of covers**: for squares `h ≫ p = p' ≫ g` and
`h' ≫ p' = p'' ≫ g'`, the map of the pasted square `(h' ≫ h) ≫ p = p'' ≫ (g' ≫ g)` is
`(h ∘ h')^♯ = h'^♯ ∘ h^♯`, followed by the identification `g'⁻¹ g⁻¹ M ≅ (g ∘ g')⁻¹ M` of
`smallEtaleDerivedPullbackComp` on coefficients (de Jong–van der Put, §3.6). -/
theorem smallEtaleDerivedCoverMap_comp (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p'' (g' ≫ g) (h' ≫ h) w'' Λ M n x =
      smallEtaleDerivedCoverMap p' p'' g' h' w' Λ ((g.smallEtaleDerivedPullback Λ).obj M) n
          (smallEtaleDerivedCoverMap p p' g h w Λ M n x) ≫
        ((p''.smallEtaleDerivedPullback Λ).map
          ((g'.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv.app M))⟦n⟧' := by
  -- The derived comparison of the pasted square is the paste of the two comparisons.
  have hS := NatTrans.congr_app (smallEtaleDerivedPullbackSquareIso_hom_comp (Λ := Λ) g' g h' h
    p'' p' p w' w) M
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app] at hS
  rw [smallEtaleDerivedCoverMap_apply, smallEtaleDerivedCoverMap_apply,
    smallEtaleDerivedCoverMap_apply, hS,
    ← ShiftedHom.comp_mk₀ (h.smallEtaleDerivedCohomologyPullback Λ _ n x) 0 rfl,
    smallEtaleDerivedCohomologyPullback_naturality, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀,
    ← smallEtaleDerivedCohomologyPullback_comp_apply]
  simp only [Category.assoc, Functor.map_comp]

end Comp

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- For a commutative ring `Λ`, `h^♯` is `Λ`-linear. -/
@[simp]
theorem smallEtaleDerivedCoverMap_smul (M : D[X, Λ]) {n : ℤ} (r : Λ)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n (r • x) =
      r • smallEtaleDerivedCoverMap p p' g h w Λ M n x := by
  rw [smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    Functor.derivedCoverMap_smul, Linear.smul_comp]

end CommRing

section Intertwine

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- **Morphisms of covers intertwine the actions on derived étale cohomology**: for a square
`h ≫ p = p' ≫ g` and endomorphisms `a` of `Y` over `X` and `a'` of `Y'` over `X'` with
`h ∘ a' = a ∘ h`, `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` on `Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`
(de Jong–van der Put, §3.6). -/
theorem smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap (a : Y ⟶ Y) (ha : a ≫ p = p)
    (a' : Y' ⟶ Y') (ha' : a' ≫ p' = p') (hh : a' ≫ h = h ≫ a) (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    p'.smallEtaleDerivedCoverAction Λ a' ha' ((g.smallEtaleDerivedPullback Λ).obj M) n
        (smallEtaleDerivedCoverMap p p' g h w Λ M n x) =
      smallEtaleDerivedCoverMap p p' g h w Λ M n (p.smallEtaleDerivedCoverAction Λ a ha M n x) := by
  rw [smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    smallEtaleDerivedCoverMap_apply_eq_derivedCoverMap,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    Functor.derivedCoverAction_comp_mapDerivedCategoryCompIso_inv _ _
      (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm]
  refine congrArg (· ≫ _) (Functor.derivedCoverAction_derivedCoverMap
    (φ := h.smallEtalePullbackSquareIso a h a' (ModuleCat.{u} Λ) hh.symm) (hφ := fun F ↦ ?_) ..)
  simpa using map_smallEtalePullbackOverIso_comp_smallEtalePullbackSquareIso p p' g h w a ha a' ha'
    hh (ModuleCat.{u} Λ) F

end Intertwine

end

end AlgebraicGeometry.Scheme.Hom
