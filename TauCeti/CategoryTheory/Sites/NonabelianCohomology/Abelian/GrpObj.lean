/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# Products of torsor classes under a commutative group object

Let `(C, J)` be a subcanonical site, where `C` is cartesian monoidal, and let `G` be a commutative
group object of `C`, for instance a commutative group scheme over `S` in `Over S` with the fppf
topology. The sheaf of points `h_G` is then a sheaf of commutative groups, so the classes of
`h_G`-torsors form a commutative monoid under the contracted product
(`CategoryTheory.Sheaf.NonabelianH1.mk_mul_mk`).

For torsors `X`, `Y` and `Z` of `C` under `G`, this file computes the product of the classes of
`X` and `Y` by morphisms in `C`: it is the class of `Z` exactly when there is a morphism
`m : X ⊗ Y ⟶ Z` which is `G`-equivariant in each variable,
`m (g • x, y) = g • m (x, y) = m (x, g • y)`. Such an `m` induces a morphism of torsors from the
contracted product `X ∧ Y` to `Z`, hence an isomorphism. Conversely, a morphism of torsors
`X ∧ Y ⟶ Z` is determined by its composite with `X × Y ⟶ X ∧ Y`, a bi-equivariant morphism of
sheaves, which by the Yoneda lemma is represented by a morphism `X ⊗ Y ⟶ Z`. For instance, the
tensor product of line bundles `Picᵈ ×_S Picᵉ ⟶ Picᵈ⁺ᵉ` is such a morphism between components of
a Picard scheme.

## Main declarations

* `CategoryTheory.GrothendieckTopology.isMulCommutative_uliftYonedaGrp_obj_obj`: the groups of
  sections of `J.uliftYonedaGrp.obj G` are commutative for a commutative group object `G`;
* `CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_mul_mk_toTorsor_iff`: the product of
  the classes of `X` and `Y` is the class of `Z` if and only if there is a bi-equivariant morphism
  `X ⊗ Y ⟶ Z`;
* `CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_mul_mk_toTorsor`: a bi-equivariant
  morphism `X ⊗ Y ⟶ Z` identifies the product of the classes of `X` and `Y` with the class of `Z`.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3, for the contracted product of
  torsors under a commutative group.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe w v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : GrothendieckTopology C} [J.Subcanonical] {G : Grp C} [IsCommMonObj G.X]

/-- The groups of sections of the sheaf of points of a commutative group object are commutative. -/
instance isMulCommutative_uliftYonedaGrp_obj_obj (T : Cᵒᵖ) :
    IsMulCommutative ((J.uliftYonedaGrp.{w}.obj G).obj.obj T) :=
  ⟨⟨fun a b ↦ (uliftYonedaGrpObjEquiv G T).injective (by
    rw [map_mul, map_mul]
    exact mul_comm _ _)⟩⟩

namespace IsTorsor

variable [HasWeakSheafify J (Type (max v w))] [J.WEqualsLocallyBijective (Type (max v w))]
  {X Y Z : C} [ModObj G.X X] [ModObj G.X Y] [ModObj G.X Z]
  (hX : J.IsTorsor G X) (hY : J.IsTorsor G Y) (hZ : J.IsTorsor G Z)

omit [BraidedCategory C] [IsCommMonObj G.X] [HasWeakSheafify J (Type (max v w))]
  [J.WEqualsLocallyBijective (Type (max v w))] in
/-- The morphism of sheaves of points `(x, y) ↦ m (x, y)` induced by `m : X ⊗ Y ⟶ Z`. -/
private noncomputable def sheafLift (m : X ⊗ Y ⟶ Z) :
    (toTorsor.{w} hX).sheaf ⊗ (toTorsor.{w} hY).sheaf ⟶ (toTorsor.{w} hZ).sheaf :=
  ObjectProperty.homMk
    { app T := ↾fun x : (toTorsor.{w} hX).sheaf.obj.obj T × (toTorsor.{w} hY).sheaf.obj.obj T ↦
        (hZ.toTorsorSectionEquiv T).symm
          (lift (hX.toTorsorSectionEquiv T x.1) (hY.toTorsorSectionEquiv T x.2) ≫ m)
      naturality T T' f := by
        ext x
        apply (hZ.toTorsorSectionEquiv T').injective
        simp only [ObjectProperty.tensorObj_obj, Monoidal.tensorObj_obj, Monoidal.tensorObj_map,
          comp_apply, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Equiv.apply_symm_apply, toTorsorSectionEquiv_map, comp_lift_assoc]
        -- The components of `(F ⊗ G).map f x` are `F.map f x.1` and `G.map f x.2` in `Type`.
        exact congrArg (· ≫ m) (congrArg₂ lift (hX.toTorsorSectionEquiv_map f x.1)
          (hY.toTorsorSectionEquiv_map f x.2)) }

omit [BraidedCategory C] [IsCommMonObj G.X] [HasWeakSheafify J (Type (max v w))]
  [J.WEqualsLocallyBijective (Type (max v w))] in
/-- The morphism of sheaves induced by `m : X ⊗ Y ⟶ Z` sends `(x, y)` to `m (x, y)`. -/
private lemma toTorsorSectionEquiv_sheafLift_hom_app (m : X ⊗ Y ⟶ Z) {T : Cᵒᵖ}
    (x : (toTorsor.{w} hX).sheaf.obj.obj T) (y : (toTorsor.{w} hY).sheaf.obj.obj T) :
    hZ.toTorsorSectionEquiv T ((sheafLift hX hY hZ m).hom.app T (x, y)) =
      lift (hX.toTorsorSectionEquiv T x) (hY.toTorsorSectionEquiv T y) ≫ m :=
  Equiv.apply_symm_apply _ _

/-- A morphism of torsors `X ∧ Y ⟶ Z` from the contracted product is given on classes `[x, y]` of
points `x : T ⟶ X` and `y : T ⟶ Y` by `lift x y ≫ m` for the morphism `m : X ⊗ Y ⟶ Z` it assigns
to the universal pair of points `(fst, snd)`. -/
private lemma lift_comp_eq_toTorsorSectionEquiv_hom_app
    (F : (toTorsor.{w} hX).mul (toTorsor.{w} hY) ⟶ toTorsor.{w} hZ) {T : C} (x : T ⟶ X)
    (y : T ⟶ Y) :
    lift x y ≫ hZ.toTorsorSectionEquiv (op (X ⊗ Y)) (F.hom.hom.app (op (X ⊗ Y))
        (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm (fst X Y))
          ((hY.toTorsorSectionEquiv _).symm (snd X Y)))) =
      hZ.toTorsorSectionEquiv (op T) (F.hom.hom.app (op T)
        (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm x)
          ((hY.toTorsorSectionEquiv _).symm y))) := by
  have hx : (toTorsor.{w} hX).sheaf.obj.map (lift x y).op
      ((hX.toTorsorSectionEquiv _).symm (fst X Y)) = (hX.toTorsorSectionEquiv _).symm x :=
    (hX.toTorsorSectionEquiv _).injective (by
      rw [toTorsorSectionEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Quiver.Hom.unop_op, lift_fst])
  have hy : (toTorsor.{w} hY).sheaf.obj.map (lift x y).op
      ((hY.toTorsorSectionEquiv _).symm (snd X Y)) = (hY.toTorsorSectionEquiv _).symm y :=
    (hY.toTorsorSectionEquiv _).injective (by
      rw [toTorsorSectionEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Quiver.Hom.unop_op, lift_snd])
  rw [← Quiver.Hom.unop_op (lift x y), ← toTorsorSectionEquiv_map,
    ← NatTrans.naturality_apply F.hom.hom, Sheaf.Torsor.map_mulMk, hx, hy]

/-- **Products of torsor classes under a commutative group object.** For torsors `X`, `Y` and `Z`
under a commutative group object `G`, the product of the classes of `X` and `Y` under the
contracted product is the class of `Z` if and only if there is a morphism `m : X ⊗ Y ⟶ Z` which is
`G`-equivariant in each variable. -/
theorem mk_toTorsor_mul_mk_toTorsor_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} hX) * Sheaf.NonabelianH1.mk (toTorsor.{w} hY) =
        Sheaf.NonabelianH1.mk (toTorsor.{w} hZ) ↔
      ∃ m : X ⊗ Y ⟶ Z, ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
        lift (g • x) y ≫ m = g • (lift x y ≫ m) ∧ lift x (g • y) ≫ m = g • (lift x y ≫ m) := by
  rw [Sheaf.NonabelianH1.mk_mul_mk, Sheaf.NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨e⟩
    -- The morphism `m` is the value of `e` on the class of the universal pair `(fst, snd)`.
    refine ⟨hZ.toTorsorSectionEquiv _ (e.hom.hom.hom.app (op (X ⊗ Y))
      (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm (fst X Y))
        ((hY.toTorsorSectionEquiv _).symm (snd X Y)))), fun T g x y ↦ ?_⟩
    have hs {W : C} [ModObj G.X W] (hW : J.IsTorsor G W) (w : T ⟶ W) :
        (hW.toTorsorSectionEquiv (op T)).symm (g • w) =
          (uliftYonedaGrpObjEquiv G (op T)).symm g • (hW.toTorsorSectionEquiv (op T)).symm w :=
      (hW.toTorsorSectionEquiv _).injective (by
        rw [toTorsorSectionEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          MulEquiv.apply_symm_apply])
    rw [lift_comp_eq_toTorsorSectionEquiv_hom_app, lift_comp_eq_toTorsorSectionEquiv_hom_app,
      lift_comp_eq_toTorsorSectionEquiv_hom_app, hs hX, hs hY, Sheaf.Torsor.mulMk_smul_left,
      Sheaf.Torsor.mulMk_smul_right, e.hom.map_smul, toTorsorSectionEquiv_smul,
      MulEquiv.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · rintro ⟨m, hm⟩
    refine ⟨asIso (Sheaf.Torsor.mulLift (sheafLift hX hY hZ m) (fun U a p q ↦ ?_)
      (fun U a p q ↦ ?_))⟩ <;>
    · apply (hZ.toTorsorSectionEquiv U).injective
      rw [toTorsorSectionEquiv_sheafLift_hom_app, toTorsorSectionEquiv_smul,
        toTorsorSectionEquiv_smul, toTorsorSectionEquiv_sheafLift_hom_app]
      first
        | exact (hm _ _ _ _).1
        | exact (hm _ _ _ _).2

/-- A morphism `m : X ⊗ Y ⟶ Z` which is `G`-equivariant in each variable identifies the product of
the classes of the torsors `X` and `Y` under a commutative group object `G` with the class of `Z`.
-/
theorem mk_toTorsor_mul_mk_toTorsor (m : X ⊗ Y ⟶ Z)
    (hl : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
      lift (g • x) y ≫ m = g • (lift x y ≫ m))
    (hr : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
      lift x (g • y) ≫ m = g • (lift x y ≫ m)) :
    Sheaf.NonabelianH1.mk (toTorsor.{w} hX) * Sheaf.NonabelianH1.mk (toTorsor.{w} hY) =
      Sheaf.NonabelianH1.mk (toTorsor.{w} hZ) :=
  (mk_toTorsor_mul_mk_toTorsor_iff hX hY hZ).2 ⟨m, fun T g x y ↦ ⟨hl T g x y, hr T g x y⟩⟩

end IsTorsor

end CategoryTheory.GrothendieckTopology
