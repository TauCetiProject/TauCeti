/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf

/-!
# Automorphisms of a cover acting on derived étale cohomology

Let `p : Y ⟶ X` be a morphism of schemes and `Λ` a ring. For a complex `M` in the derived
category `D(X_ét, Λ)` of sheaves of `Λ`-modules on the small étale site of `X`, the hypercohomology
`Hⁿ(Y, p⁻¹ M)` is the group of shifted morphisms `Λ_Y ⟶ (p⁻¹ M)⟦n⟧` in `D(Y_ét, Λ)`, where `Λ_Y`
is the constant sheaf, placed in degree `0`. An endomorphism `a` of `Y` with `a ≫ p = p` acts on
it by `a^♮ = p.smallEtaleDerivedCoverAction Λ a ha M n`, the derived pullback along `a` followed
by the identification `a⁻¹ p⁻¹ ≅ p⁻¹` of `smallEtalePullbackOverIso` (de Jong–van der Put, §3.6).
It is the general `CategoryTheory.Functor.derivedCoverAction` for `P = p⁻¹` and `A = a⁻¹`, and the
analogue for complexes of `Λ`-modules of `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction`,
which acts on the cohomology of abelian sheaves.

The action reverses composition, `(a ≫ b)^♮ = a^♮ ∘ b^♮`, and the identity acts trivially, so the
automorphisms of `Y` over `X` act through the opposite group
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverActionHom`), for any ring `Λ`. The action
also commutes with precomposition by the right multiplications of `Λ` on the constant sheaf `Λ_Y`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_singleFunctor_map_comp`). For a
commutative ring `Λ`, they act by `Λ`-linear maps
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverActionLinearHom`). The action commutes with
the image under `p⁻¹` of every shifted morphism `M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, in particular with
the connecting morphisms of distinguished triangles.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction`: the map `a^♮` on `Hⁿ(Y, p⁻¹ M)`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_apply`: `a^♮` is the pullback `a^*` of
  `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback`, followed by the identification
  `a⁻¹ p⁻¹ M ≅ p⁻¹ M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_comp`,
  `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_id`: `(a ≫ b)^♮ = a^♮ ∘ b^♮` and
  `(𝟙 Y)^♮ = id`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_naturality`: naturality in `M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_singleFunctor_map_comp`:
  compatibility with right multiplication by `Λ` on `Λ_Y`, for any ring `Λ`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverActionHom`: the action of the automorphisms
  of `Y` over `X`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverActionLinearHom`: for commutative `Λ`, the
  same action by `Λ`-linear maps.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w₁ w₂ u

open CategoryTheory Limits DerivedCategory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (Λ : Type u)

noncomputable section

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- **Automorphisms of a cover act on derived étale cohomology.** For a morphism of schemes
`p : Y ⟶ X`, a complex `M` in `D(X_ét, Λ)` and an endomorphism `a` of `Y` over `X`, the map
`a^♮` on `Hⁿ(Y, p⁻¹ M) = ShiftedHom Λ_Y (p⁻¹ M) n`: the derived pullback along `a`, followed by
the identification `a⁻¹ p⁻¹ ≅ p⁻¹` of `smallEtalePullbackOverIso` (de Jong–van der Put, §3.6).
The constant sheaf `Λ_Y` is identified with `p⁻¹ Λ_X` through
`smallEtalePullbackConstantSheafIso`. -/
def smallEtaleDerivedCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (M : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) (n : ℤ) :
    ShiftedHom ((singleFunctor _ 0).obj
        ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
        ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n →+
      ShiftedHom ((singleFunctor _ 0).obj
        ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
        ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n :=
  (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverAction
    (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
    (a.smallEtalePullback (ModuleCat.{u} Λ)) (p.smallEtalePullbackOverIso a ha _) M n

/-- `a^♮` is the general action `CategoryTheory.Functor.derivedCoverAction` of the pair
`(a⁻¹, smallEtalePullbackOverIso p a ha)`. -/
lemma smallEtaleDerivedCoverAction_eq_derivedCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (M : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) (n : ℤ) :
    p.smallEtaleDerivedCoverAction Λ a ha M n =
      (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverAction
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
        (a.smallEtalePullback (ModuleCat.{u} Λ)) (p.smallEtalePullbackOverIso a ha _) M n :=
  (rfl)

variable (M : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

/-- **The action of an endomorphism of a cover is a pullback.** For `p : Y ⟶ X` and an endomorphism
`a` of `Y` over `X`, the action `a^♮` on `Hⁿ(Y, p⁻¹ M)` is the pullback `a^*`, followed by the
derived identification `a⁻¹ p⁻¹ M ≅ p⁻¹ M` induced by `smallEtalePullbackOverIso`. -/
theorem smallEtaleDerivedCoverAction_apply (a : Y ⟶ Y) (ha : a ≫ p = p) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtaleDerivedPullback Λ).obj M) n) :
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

/-- **The action reverses composition**: `(a ≫ b)^♮ = a^♮ ∘ b^♮`. Pulling back along `a ≫ b`
first pulls back along `b`, then along `a`. -/
theorem smallEtaleDerivedCoverAction_comp (a b : Y ⟶ Y) (ha : a ≫ p = p) (hb : b ≫ p = p)
    (n : ℤ) :
    p.smallEtaleDerivedCoverAction Λ (a ≫ b) (by rw [Category.assoc, hb, ha]) M n =
      (p.smallEtaleDerivedCoverAction Λ a ha M n).comp
        (p.smallEtaleDerivedCoverAction Λ b hb M n) := by
  ext x
  rw [AddMonoidHom.comp_apply, smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction, ← Functor.derivedCoverAction_comp_apply,
    smallEtalePullbackOverIso_comp, Functor.derivedCoverAction_congr]

/-- The identity of `Y` acts by the identity. -/
@[simp]
theorem smallEtaleDerivedCoverAction_id (n : ℤ) :
    p.smallEtaleDerivedCoverAction Λ (𝟙 Y) (Category.id_comp p) M n = AddMonoidHom.id _ := by
  rw [smallEtaleDerivedCoverAction_eq_derivedCoverAction, smallEtalePullbackOverIso_id,
    Functor.derivedCoverAction_congr, Functor.derivedCoverAction_id]

/-- `(a ≫ b)^♮ x = a^♮ (b^♮ x)`. -/
theorem smallEtaleDerivedCoverAction_comp_apply (a b : Y ⟶ Y) (ha : a ≫ p = p)
    (hb : b ≫ p = p) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    p.smallEtaleDerivedCoverAction Λ (a ≫ b) (by rw [Category.assoc, hb, ha]) M n x =
      p.smallEtaleDerivedCoverAction Λ a ha M n (p.smallEtaleDerivedCoverAction Λ b hb M n x) := by
  rw [smallEtaleDerivedCoverAction_comp, AddMonoidHom.comp_apply]

/-- **Naturality in the coefficient complex.** The action commutes with composition by the
inverse image of any shifted morphism `f : M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, for instance a connecting
morphism of a distinguished triangle. -/
theorem smallEtaleDerivedCoverAction_naturality (a : Y ⟶ Y) (ha : a ≫ p = p)
    {M' : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    p.smallEtaleDerivedCoverAction Λ a ha M' n'
        (x.comp (f.map (p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory) h) =
      (p.smallEtaleDerivedCoverAction Λ a ha M n x).comp
        (f.map (p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory) h :=
  Functor.derivedCoverAction_naturality _ _ _ _ x f h

/-- **Compatibility with the coefficient ring.** For any ring `Λ`, the action commutes with
precomposition by the endomorphism of the constant sheaf `Λ_Y` induced by an endomorphism `g` of
`Λ` as a left module over itself, placed in degree `0`. Such a `g` is right multiplication by
`g 1`, so this is the compatibility of `a^♮` with the action of `Λ` on `Hⁿ(Y, p⁻¹ M)` through
right multiplication on `Λ_Y`; for commutative `Λ`, see also `smallEtaleDerivedCoverAction_smul`. -/
theorem smallEtaleDerivedCoverAction_singleFunctor_map_comp (a : Y ⟶ Y) (ha : a ≫ p = p)
    (g : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    p.smallEtaleDerivedCoverAction Λ a ha M n ((singleFunctor _ 0).map
        ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).map g) ≫ x) =
      (singleFunctor _ 0).map ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).map g) ≫
        p.smallEtaleDerivedCoverAction Λ a ha M n x := by
  have hg : (constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).map g =
      (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm.hom ≫
        (p.smallEtalePullback (ModuleCat.{u} Λ)).map
          ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).map g) ≫
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm.inv := by
    rw [Iso.symm_hom, Iso.symm_inv, ← Functor.sheafPullbackConstantSheafIso_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [hg]
  exact Functor.derivedCoverAction_singleFunctor_map_comp _ _ _ _ _ _ M x

/-- **The automorphisms of `Y` over `X` act on `Hⁿ(Y, p⁻¹ M)`**, through the opposite group,
since `(a ≫ b)^♮ = a^♮ ∘ b^♮`. The automorphism `g` acts by `g.asIso.hom.left^♮`. -/
def smallEtaleDerivedCoverActionHom (n : ℤ) :
    (Aut (Over.mk p))ᵐᵒᵖ →* AddMonoid.End (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) where
  toFun g := p.smallEtaleDerivedCoverAction Λ g.unop.asIso.hom.left (Over.w g.unop.asIso.hom) M n
  map_one' := by
    simp only [MulOpposite.unop_one, Aut.one_asIso, Iso.refl_hom, Over.id_left]
    exact smallEtaleDerivedCoverAction_id p Λ M n
  map_mul' g h := by
    simp only [MulOpposite.unop_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]
    exact smallEtaleDerivedCoverAction_comp p Λ M _ _ _ _ n

/-- An automorphism `g` of `Y` over `X` acts by `g.asIso.hom.left^♮`. -/
@[simp]
theorem smallEtaleDerivedCoverActionHom_apply (n : ℤ) (g : (Aut (Over.mk p))ᵐᵒᵖ)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    p.smallEtaleDerivedCoverActionHom Λ M n g x =
      p.smallEtaleDerivedCoverAction Λ g.unop.asIso.hom.left (Over.w g.unop.asIso.hom) M n x :=
  (rfl)

end Ring

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  (M : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

/-- For a commutative ring `Λ`, the action is `Λ`-linear. -/
@[simp]
theorem smallEtaleDerivedCoverAction_smul (a : Y ⟶ Y) (ha : a ≫ p = p) {n : ℤ} (r : Λ)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    p.smallEtaleDerivedCoverAction Λ a ha M n (r • x) =
      r • p.smallEtaleDerivedCoverAction Λ a ha M n x :=
  Functor.derivedCoverAction_smul _ _ _ _ M r x

/-- For a commutative ring `Λ`, the automorphisms of `Y` over `X` act `Λ`-linearly on
`Hⁿ(Y, p⁻¹ M)`: the action `smallEtaleDerivedCoverActionHom` with values in `Λ`-linear maps. -/
def smallEtaleDerivedCoverActionLinearHom (n : ℤ) :
    (Aut (Over.mk p))ᵐᵒᵖ →* Module.End Λ (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) where
  toFun g :=
    { toAddHom := (p.smallEtaleDerivedCoverActionHom Λ M n g).toAddHom
      map_smul' := smallEtaleDerivedCoverAction_smul p Λ M _ _ }
  map_one' := by
    ext x
    exact congr($(map_one (p.smallEtaleDerivedCoverActionHom Λ M n)) x)
  map_mul' g h := by
    ext x
    exact congr($(map_mul (p.smallEtaleDerivedCoverActionHom Λ M n) g h) x)

/-- An automorphism `g` of `Y` over `X` acts `Λ`-linearly by `g.asIso.hom.left^♮`. -/
@[simp]
theorem smallEtaleDerivedCoverActionLinearHom_apply (n : ℤ) (g : (Aut (Over.mk p))ᵐᵒᵖ)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      ((p.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    p.smallEtaleDerivedCoverActionLinearHom Λ M n g x =
      p.smallEtaleDerivedCoverAction Λ g.unop.asIso.hom.left (Over.w g.unop.asIso.hom) M n x :=
  (rfl)

end CommRing

end

end AlgebraicGeometry.Scheme.Hom
