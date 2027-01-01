/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.MapShiftedHomSingle
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange

/-!
# Pullback on derived étale cohomology

Let `Λ` be a ring and `X` a scheme. For a complex `M` in the unbounded derived category `D(X, Λ)` of
étale sheaves of `Λ`-modules, the hypercohomology `Hⁿ(X, M)` is the group of shifted morphisms
`Λ_X ⟶ M⟦n⟧`, where `Λ_X` is the constant sheaf in degree `0`. For a morphism of schemes
`f : X ⟶ Y`, this file defines the pullback `f^* : Hⁿ(Y, M) → Hⁿ(X, f⁻¹ M)`. It is natural in `M`,
functorial in `f`, and `Λ`-linear if `Λ` is commutative.

For a morphism `p : Y ⟶ X`, an endomorphism `a` of `Y` over `X` acts on `Hⁿ(Y, p⁻¹ M)` by `a^♮`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction`). This is the pullback `a^*` followed
by the identification `a⁻¹ p⁻¹ M ≅ p⁻¹ M`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback`: the pullback `f^*`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback_naturality`: naturality in `M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback_id`,
  `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback_comp_apply`: `(𝟙 X)^* = id` and
  `(f ≫ g)^* = f^* ∘ g^*`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback_smul`: `Λ`-linearity, for a
  commutative ring `Λ`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_apply`: `a^♮` in terms of `a^*`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6, for the action of automorphisms of a cover.
-/

public section

noncomputable section

universe w₁ w₂ w₃ u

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

variable {X Y : Scheme.{u}} (Λ : Type u)

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- **The pullback on derived étale cohomology**, `f^* : Hⁿ(Y, M) → Hⁿ(X, f⁻¹ M)`: the pullback of
shifted morphisms along the exact functor `f⁻¹`, with `Λ_X` identified with `f⁻¹ Λ_Y` by
`smallEtalePullbackConstantSheafIso`. For commutative `Λ` it is `Λ`-linear
(`smallEtaleDerivedCohomologyPullback_smul`). -/
def smallEtaleDerivedCohomologyPullback (f : X ⟶ Y) (M : D[Y, Λ]) (n : ℤ) :
    ShiftedHom constΛ[Λ, Y] M n →+
      ShiftedHom constΛ[Λ, X] ((f.smallEtaleDerivedPullback Λ).obj M) n :=
  (f.smallEtalePullback (ModuleCat.{u} Λ)).mapShiftedHomSingle
    (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv M n

/-- The pullback on derived étale cohomology is the general pullback
`CategoryTheory.Functor.mapShiftedHomSingle`. -/
lemma smallEtaleDerivedCohomologyPullback_apply (f : X ⟶ Y) {M : D[Y, Λ]} {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] M n) :
    f.smallEtaleDerivedCohomologyPullback Λ M n x =
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapShiftedHomSingle
        (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv M n x :=
  (rfl)

/-- **Naturality in the coefficient complex.** The pullback commutes with composition by any shifted
morphism `g : M ⟶ M'⟦m⟧` of `D(Y, Λ)` and its inverse image. -/
theorem smallEtaleDerivedCohomologyPullback_naturality (f : X ⟶ Y) {M M' : D[Y, Λ]} {n m n' : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] M n) (g : ShiftedHom M M' m) (h : m + n = n') :
    f.smallEtaleDerivedCohomologyPullback Λ M' n' (x.comp g h) =
      (f.smallEtaleDerivedCohomologyPullback Λ M n x).comp
        (g.map (f.smallEtaleDerivedPullback Λ)) h := by
  rw [smallEtaleDerivedCohomologyPullback_apply, smallEtaleDerivedCohomologyPullback_apply,
    Functor.mapShiftedHomSingle_naturality]

omit [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))] in
/-- **Pullback along the identity**: `(𝟙 X)^* = id`, through the identification `(𝟙 X)⁻¹ M ≅ M` of
`smallEtaleDerivedPullbackId`. -/
theorem smallEtaleDerivedCohomologyPullback_id {M : D[X, Λ]} {n : ℤ}
    (x : ShiftedHom constΛ[Λ, X] M n) :
    (𝟙 X : X ⟶ X).smallEtaleDerivedCohomologyPullback Λ M n x ≫
      ((X.smallEtaleDerivedPullbackId (Λ := Λ)).hom.app M)⟦n⟧' = x := by
  have hκ : (smallEtalePullbackConstantSheafIso (𝟙 X) (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv ≫
      (smallEtalePullbackId X (ModuleCat.{u} Λ)).hom.app _ = 𝟙 _ := by
    rw [smallEtalePullbackId_hom_app_constantSheaf, Iso.inv_hom_id]
  have h := Functor.mapShiftedHomSingle_congr _
    (smallEtalePullbackConstantSheafIso (𝟙 X) (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv
    (smallEtalePullbackId X (ModuleCat.{u} Λ)) M x
  rw [hκ] at h
  have h' := (Functor.mapShiftedHomSingle_id M x).symm.trans h
  rw [smallEtaleDerivedCohomologyPullback_apply, smallEtaleDerivedPullbackId_hom, NatTrans.comp_app,
    Functor.map_comp, ← NatIso.mapDerivedCategory_hom, ← reassoc_of% h', ← Functor.map_comp,
    Iso.inv_hom_id_app]
  simp

/-- **Pullback along a composite**: `(f ≫ g)^* = f^* ∘ g^*`, through the identification
`(f ≫ g)⁻¹ M ≅ f⁻¹ g⁻¹ M` of `smallEtaleDerivedPullbackComp`. -/
theorem smallEtaleDerivedCohomologyPullback_comp_apply {Z : Scheme.{u}}
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    (f : X ⟶ Y) (g : Y ⟶ Z) {M : D[Z, Λ]} {n : ℤ} (x : ShiftedHom constΛ[Λ, Z] M n) :
    (f ≫ g).smallEtaleDerivedCohomologyPullback Λ M n x ≫
        ((f.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom.app M)⟦n⟧' =
      f.smallEtaleDerivedCohomologyPullback Λ _ n
        (g.smallEtaleDerivedCohomologyPullback Λ M n x) := by
  have hκ : ((f ≫ g).smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv ≫
      (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).hom.app _ =
      (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv ≫
        (f.smallEtalePullback (ModuleCat.{u} Λ)).map
          (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv := by
    rw [smallEtalePullbackConstantSheafIso_comp]
    simp
  have h := Functor.mapShiftedHomSingle_congr _
    ((f ≫ g).smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv
    (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)) M x
  rw [hκ, Functor.mapShiftedHomSingle_comp_apply] at h
  simp only [smallEtaleDerivedCohomologyPullback_apply, smallEtaleDerivedPullbackComp_hom,
    NatTrans.comp_app, Functor.map_comp]
  rw [← NatIso.mapDerivedCategory_hom, ← reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

/-- **The action of an endomorphism of a cover is a pullback.** For `p : Y ⟶ X` and an endomorphism
`a` of `Y` over `X`, the action `a^♮` on `Hⁿ(Y, p⁻¹ M)` is the pullback `a^*`, followed by the
derived identification `a⁻¹ p⁻¹ M ≅ p⁻¹ M` induced by `smallEtalePullbackOverIso`. -/
theorem smallEtaleDerivedCoverAction_apply (p : Y ⟶ X) (a : Y ⟶ Y) (ha : a ≫ p = p)
    {M : D[X, Λ]} {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    p.smallEtaleDerivedCoverAction Λ a ha M n x =
      a.smallEtaleDerivedCohomologyPullback Λ _ n x ≫
        ((Functor.mapDerivedCategoryCompIso _ _).hom.app M ≫ (NatTrans.mapDerivedCategory
          (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).hom).app M)⟦n⟧' := by
  have hκ : (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv ≫
      (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).inv.app _ ≫
      (a.smallEtalePullback (ModuleCat.{u} Λ)).map
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).hom =
      (a.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv := by
    have h := Functor.sheafPullbackComp'_hom_app_constantSheaf
      (smallEtaleBaseChangeComp a p p ha.symm).symm (ModuleCat.{u} Λ) (smallEtaleTopology X)
      (smallEtaleTopology Y) (smallEtaleTopology Y) (ModuleCat.of Λ Λ)
    -- `constantSheaf` is by definition the sheafification of the constant presheaf.
    change (Functor.sheafPullbackComp' _ _ _ _ _).hom.app
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj _) ≫ _ = _ at h
    simp only [← Functor.sheafPullbackConstantSheafIso_hom] at h
    rw [smallEtalePullbackOverIso_eq_sheafPullbackComp', Iso.inv_comp_eq, Iso.eq_comp_inv,
      Category.assoc, ← h, Iso.inv_hom_id_app_assoc]
  rw [smallEtaleDerivedCoverAction_eq_derivedCoverAction, Functor.derivedCoverAction_apply,
    smallEtaleDerivedCohomologyPullback_apply, Iso.symm_hom, Iso.symm_inv, hκ]

end Ring

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- For a commutative ring `Λ`, the pullback on derived étale cohomology is `Λ`-linear. -/
@[simp]
theorem smallEtaleDerivedCohomologyPullback_smul (f : X ⟶ Y) {M : D[Y, Λ]} {n : ℤ} (r : Λ)
    (x : ShiftedHom constΛ[Λ, Y] M n) :
    f.smallEtaleDerivedCohomologyPullback Λ M n (r • x) =
      r • f.smallEtaleDerivedCohomologyPullback Λ M n x := by
  rw [smallEtaleDerivedCohomologyPullback_apply, smallEtaleDerivedCohomologyPullback_apply,
    Functor.mapShiftedHomSingle_smul]

end CommRing

end AlgebraicGeometry.Scheme.Hom
