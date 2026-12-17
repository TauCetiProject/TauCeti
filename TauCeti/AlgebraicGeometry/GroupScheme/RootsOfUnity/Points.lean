/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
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

-- Transport affine points to the group scheme built directly from the group algebra.
private noncomputable def muSpecPointsMulEquiv :
    ((Spec (.of R)).asOver (Spec (.of R)) ⟶ (mu (Spec (.of R)) N).X) ≃*
      ((Spec (.of R)).asOver (Spec (.of R)) ⟶ (DiagonalizableGroup.groupScheme R
        (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))).X) :=
  let e : (mu (Spec (.of R)) N).X ≅ (DiagonalizableGroup.groupScheme R
      (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))).X :=
    (Grp.forget _).mapIso (diagonalizableSpecIso (ULift.{u} (ZMod N)) R)
  have : IsMonHom e.hom := by
    dsimp only [e]
    rw [Functor.mapIso_hom, Grp.forget_map]
    infer_instance
  Hom.mulEquivCongrRight e _

private theorem muSpecPointsMulEquiv_apply
    (x : (Spec (.of R)).asOver (Spec (.of R)) ⟶ (mu (Spec (.of R)) N).X) :
    muSpecPointsMulEquiv R N x =
      x ≫ (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom := by
  -- The forgetful functor presents μ_N as the underlying object of a diagonalizable group.
  erw [muSpecPointsMulEquiv, Hom.mulEquivCongrRight_apply, MonCat.hom_ofHom,
    IsMonHom.monoidHom_apply, Functor.mapIso_hom, Grp.forget_map]

/-- Sections of `μ_N` over `Spec R` are the `N`-th roots of unity in `R`. -/
noncomputable def muPointsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) ≃* rootsOfUnity N R :=
  (specSectionsMulEquiv R _).trans
    ((muSpecPointsMulEquiv R N).trans
      -- ULift (Multiplicative (ZMod N)) and Multiplicative (ULift (ZMod N))
      -- give definitionally equal character groups.
      (RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := R) N))

/-- The root is the value of the corresponding character on the lifted generator. -/
@[simp]
theorem muPointsMulEquiv_apply
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    (muPointsMulEquiv R N x : Rˣ) =
      DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
        (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))
        (CartesianMonoidalCategory.toUnit _ ≫ x ≫
          (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom)
        (Multiplicative.ofAdd (ULift.up 1)) := by
  apply Units.ext
  erw [muPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    specSectionsMulEquiv_apply, muSpecPointsMulEquiv_apply, Category.assoc,
    RootsOfUnityGroup.schemePointsMulEquiv_apply_coe,
    DiagonalizableGroup.schemePointsMulEquiv_apply_coe]
  -- Both presentations of the lifted generator reduce to the lift of one.
  rfl

/-- The character of the section associated to a root takes the lifted generator to that root. -/
@[simp↓]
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
  have ha : (ULift.up.{u} a) * ULift.up 1 = ULift.up a := ULift.ext (mul_one a)
  rw [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, AddMonoidHom.coe_mulLeft, ha] at hn
  -- Lifting the generator equation also lifts its power, by the definition of powers on ULift.
  have hgen : Multiplicative.ofAdd (ULift.up.{u} (1 : ZMod N)) ^ a.val =
      Multiplicative.ofAdd (ULift.up a) :=
    congrArg ULift.up.{u}
      (RootsOfUnityGroup.generator_pow_val N (Multiplicative.ofAdd a))
  exact hn.trans ((congrArg (χ x) hgen.symm).trans (map_pow _ _ _))

/-- Raising a root to a power corresponds to composing its section with the power map. -/
theorem muPointsMulEquiv_symm_pow (a : ZMod N) (ζ : rootsOfUnity N R) :
    (muPointsMulEquiv R N).symm (ζ ^ a.val) =
      (muPointsMulEquiv R N).symm ζ ≫ (muPow (Spec (.of R)) N a).hom.hom := by
  apply (muPointsMulEquiv R N).injective
  simp

end TauCeti.GroupScheme
