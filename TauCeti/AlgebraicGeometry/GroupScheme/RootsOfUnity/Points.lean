/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Sections of the group scheme of roots of unity

Over an affine scheme `Spec R`, evaluating the character of `ℤ/Nℤ` at one identifies
sections of `μ_N` with `rootsOfUnity N R` for positive `N` (`muPointsMulEquiv`).
Under this identification `muPow` acts by the corresponding power
(`muPointsMulEquiv_muPow`), even when the level is not invertible.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable (R : Type u) [CommRing R] (N : ℕ) [NeZero N]

/-- Sections of `μ_N` over `Spec R` are the `N`-th roots of unity in `R`. -/
noncomputable def muPointsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) ≃* rootsOfUnity N R :=
  let e : (mu (Spec (.of R)) N).X ≅
      (DiagonalizableGroup.groupScheme R
        (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))).X :=
    (Grp.forget _).mapIso (diagonalizableSpecIso (ULift.{u} (ZMod N)) R)
  have : IsMonHom e.hom := by
    dsimp only [e]
    rw [Functor.mapIso_hom, Grp.forget_map]
    infer_instance
  (specSectionsMulEquiv R _).trans <|
    (Hom.mulEquivCongrRight e _).trans <|
    (DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))).trans <|
    (AddEquiv.toMultiplicative AddEquiv.ulift).monoidHomCongrLeft.trans <|
    RootsOfUnityGroup.characterMulEquivRootsOfUnity N

/-- The root is the value of the corresponding character on the lifted generator. -/
theorem muPointsMulEquiv_apply
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    (muPointsMulEquiv R N x : Rˣ) =
      DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
        (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))
        (CartesianMonoidalCategory.toUnit _ ≫ x ≫
          (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom)
        (Multiplicative.ofAdd (ULift.up 1)) := by
  apply Units.ext
  unfold muPointsMulEquiv
  extract_lets e he
  have post (y : (Spec (.of R)).asOver (Spec (.of R)) ⟶ (mu (Spec (.of R)) N).X) :
      Hom.mulEquivCongrRight e _ y = y ≫ e.hom := by
    exact (Hom.mulEquivCongrRight_apply e _ y).trans
      ((DFunLike.congr_fun (MonCat.hom_ofHom (IsMonHom.monoidHom e.hom _)) y).trans
        (IsMonHom.monoidHom_apply e.hom _ y))
  have gen : (AddEquiv.toMultiplicative AddEquiv.ulift).symm (RootsOfUnityGroup.generator N) =
      Multiplicative.ofAdd (ULift.up.{u} 1) := by
    simp only [AddEquiv.toMultiplicative_apply_symm_apply, RootsOfUnityGroup.generator,
      toAdd_ofAdd, ← AddEquiv.coe_toEquiv_symm, ← AddEquiv.toEquiv_eq_coe, AddEquiv.ulift,
      Equiv.ulift_symm_apply]
  have eval (χ : FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))) →* Rˣ) :
      (AddEquiv.toMultiplicative AddEquiv.ulift).monoidHomCongrLeft χ
        (RootsOfUnityGroup.generator N) = χ (Multiplicative.ofAdd (ULift.up 1)) := by
    rw [MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass]
    exact congrArg χ gen
  simp only [MulEquiv.trans_apply, specSectionsMulEquiv_apply, post, e, Functor.mapIso_hom,
    Grp.forget_map, Category.assoc, RootsOfUnityGroup.characterMulEquivRootsOfUnity_apply, eval]

/-- The character of the section associated to a root takes the lifted generator to that root. -/
theorem muPointsMulEquiv_symm_apply_generator (ζ : rootsOfUnity N R) :
    DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))
      (CartesianMonoidalCategory.toUnit _ ≫ (muPointsMulEquiv R N).symm ζ ≫
        (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom)
      (Multiplicative.ofAdd (ULift.up 1)) = (ζ : Rˣ) := by
  rw [← muPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The power map on `μ_N` raises the corresponding root to the least residue. -/
@[simp]
theorem muPointsMulEquiv_muPow (a : ZMod N)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muPointsMulEquiv R N (x ≫ (muPow (Spec (.of R)) N a).hom.hom) =
      muPointsMulEquiv R N x ^ a.val := by
  apply Subtype.ext
  let χ (y : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
      Multiplicative (ULift.{u} (ZMod N)) →* Rˣ :=
    DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))
      (CartesianMonoidalCategory.toUnit _ ≫ y ≫
        (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom)
  have natural : χ (x ≫ (muPow (Spec (.of R)) N a).hom.hom) =
      (χ x).comp (AddMonoidHom.mulLeft (ULift.up a)).toMultiplicative := by
    have h := congrArg (fun f ↦ f.hom.hom)
      (diagonalizableSpecIso_hom_naturality R (AddMonoidHom.mulLeft (ULift.up.{u} a)))
    simp only [Grp.comp_hom_hom] at h
    simp only [χ, muPow_def, Category.assoc, h]
    rw [← Category.assoc, ← Category.assoc,
      DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, Category.assoc,
      FGCommGrpCat.hom_hom_ofHom]
  rw [Subgroup.coe_pow, muPointsMulEquiv_apply, muPointsMulEquiv_apply]
  have hn := DFunLike.congr_fun natural (Multiplicative.ofAdd (ULift.up 1))
  have ha : (ULift.up.{u} a) * ULift.up 1 = ULift.up a := by
    apply ULift.ext
    simp only [ULift.mul_down, mul_one]
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, AddMonoidHom.coe_mulLeft, ha] at hn
  have hgen : Multiplicative.ofAdd (ULift.up.{u} (1 : ZMod N)) ^ a.val =
      Multiplicative.ofAdd (ULift.up a) := by
    rw [← ofAdd_nsmul]
    apply congrArg Multiplicative.ofAdd
    apply ULift.ext
    simpa only [ULift.smul_down, toAdd_pow, RootsOfUnityGroup.generator, toAdd_ofAdd] using
      congrArg Multiplicative.toAdd (RootsOfUnityGroup.generator_pow_val N (Multiplicative.ofAdd a))
  exact hn.trans ((congrArg (χ x) hgen.symm).trans (map_pow _ _ _))

/-- Raising a root to a power corresponds to composing its section with the power map. -/
theorem muPointsMulEquiv_symm_pow (a : ZMod N) (ζ : rootsOfUnity N R) :
    (muPointsMulEquiv R N).symm (ζ ^ a.val) =
      (muPointsMulEquiv R N).symm ζ ≫ (muPow (Spec (.of R)) N a).hom.hom := by
  apply (muPointsMulEquiv R N).injective
  simp

end TauCeti.GroupScheme
