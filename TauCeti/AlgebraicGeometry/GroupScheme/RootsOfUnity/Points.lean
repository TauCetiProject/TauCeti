/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
import TauCeti.Algebra.Group.ULift
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Sections of the group scheme of roots of unity

For positive `N`, a section of `μ_N` over `Spec R` gives a character of the lifted cyclic
group `ℤ/Nℤ` with values in `Rˣ` (`muSectionCharacterMulEquiv`). The power map acts by
precomposition with multiplication on the cyclic group (`muSectionCharacterMulEquiv_muPow`).
Evaluation at the lift of one identifies sections with `rootsOfUnity N R` (`muPointsMulEquiv`).
Under this identification `muPow` acts by the corresponding power
(`muPointsMulEquiv_muPow`), even when the level is not invertible.

For the affine presentation of `μ_n` as the spectrum of the group algebra `R[ℤ/n]`, with `n = 0`
allowed, sections are identified with `rootsOfUnity n R` by
`TauCeti.RootsOfUnityGroup.sectionsMulEquiv`.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable (R : Type u) [CommRing R] (N : ℕ) [NeZero N]

/-- Sections of `μ_N` correspond to characters of the lifted cyclic group with values in `Rˣ`. -/
noncomputable def muSectionCharacterMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) ≃*
      (Multiplicative (ULift.{u} (ZMod N)) →* Rˣ) :=
  let e := diagonalizableSpecIso (ULift.{u} (ZMod N)) R
  (specSectionsMulEquiv R _).trans <|
    (Hom.mulEquivCongrRight (asIso e.hom.hom.hom) _).trans <|
    DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))

/-- The character of a section is obtained by evaluating it on the identity algebra
and using the affine presentation of the diagonalizable group. -/
theorem muSectionCharacterMulEquiv_apply
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muSectionCharacterMulEquiv R N x =
      DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R)
        (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))
        (CartesianMonoidalCategory.toUnit _ ≫ x ≫
          (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom) := by
  apply congrArg (DiagonalizableGroup.schemePointsMulEquiv (R := R) (A := R) _)
  simp only [MulEquiv.toFun_eq_coe, specSectionsMulEquiv_apply]
  let e := asIso (diagonalizableSpecIso (ULift.{u} (ZMod N)) R).hom.hom.hom
  -- The generated equation evaluates on the carrier of the Yoneda monoid.
  calc
    _ = (MonCat.ofHom (IsMonHom.monoidHom e.hom _)).hom
        (CartesianMonoidalCategory.toUnit _ ≫ x) := Hom.mulEquivCongrRight_apply e _ _
    _ = _ := by
      simp only [MonCat.hom_ofHom, IsMonHom.monoidHom_apply, Category.assoc, e, asIso_hom]

/-- The morphism `μ_d ⟶ μ_N` induced by a homomorphism `φ : ℤ/Nℤ → ℤ/dℤ` acts on section characters
by precomposition with `φ`. -/
theorem muSectionCharacterMulEquiv_diagonalizableMap {d : ℕ} [NeZero d]
    (φ : ULift.{u} (ZMod N) →+ ULift.{u} (ZMod d))
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) d).X) :
    muSectionCharacterMulEquiv R N (x ≫ (diagonalizableMap (Spec (.of R)) φ).hom.hom) =
      (muSectionCharacterMulEquiv R d x).comp φ.toMultiplicative := by
  have h := congrArg (fun f ↦ f.hom.hom) (diagonalizableSpecIso_hom_naturality R φ)
  simp only [Grp.comp_hom_hom] at h
  simp only [muSectionCharacterMulEquiv_apply, Category.assoc, h]
  rw [← Category.assoc, ← Category.assoc,
    DiagonalizableGroup.schemePointsMulEquiv_groupSchemeMap, Category.assoc,
    FGCommGrpCat.hom_hom_ofHom]

/-- The power map acts on section characters by precomposition with multiplication by `a`. -/
@[simp]
theorem muSectionCharacterMulEquiv_muPow (a : ZMod N)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muSectionCharacterMulEquiv R N (x ≫ (muPow (Spec (.of R)) N a).hom.hom) =
      (muSectionCharacterMulEquiv R N x).comp
        (AddMonoidHom.mulLeft (ULift.up a)).toMultiplicative := by
  rw [muPow_def, muSectionCharacterMulEquiv_diagonalizableMap]

/-- The inclusion `μ_d ⟶ μ_N` acts on section characters by precomposition with the reduction
`ℤ/Nℤ → ℤ/dℤ`. -/
@[simp]
theorem muSectionCharacterMulEquiv_muInclusion {d : ℕ} [NeZero d] (h : d ∣ N)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) d).X) :
    muSectionCharacterMulEquiv R N (x ≫ (muInclusion (Spec (.of R)) h).hom.hom) =
      (muSectionCharacterMulEquiv R d x).comp (AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp
          AddEquiv.ulift.toAddMonoidHom)).toMultiplicative := by
  rw [muInclusion_def, muSectionCharacterMulEquiv_diagonalizableMap]

/-- Sections of `μ_N` over `Spec R` are the `N`-th roots of unity in `R`. -/
noncomputable def muPointsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) ≃* rootsOfUnity N R :=
  (muSectionCharacterMulEquiv R N).trans <|
    (AddEquiv.toMultiplicative AddEquiv.ulift).monoidHomCongrLeft.trans <|
    RootsOfUnityGroup.characterMulEquivRootsOfUnity N

/-- The root is the value of the corresponding character on the lifted generator. -/
theorem muPointsMulEquiv_apply
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    (muPointsMulEquiv R N x : Rˣ) =
      muSectionCharacterMulEquiv R N x (Multiplicative.ofAdd (ULift.up 1)) := by
  apply Units.ext
  refine (RootsOfUnityGroup.characterMulEquivRootsOfUnity_apply N _).trans ?_
  simp only [MulEquiv.toFun_eq_coe, MulEquiv.monoidHomCongrLeft_apply,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    AddEquiv.toMultiplicative_apply_symm_apply, RootsOfUnityGroup.generator, toAdd_ofAdd,
    AddEquiv.ulift_symm_apply]

/-- The character of the section associated to a root takes the lifted generator to that root. -/
@[simp]
theorem muPointsMulEquiv_symm_apply_generator (ζ : rootsOfUnity N R) :
    muSectionCharacterMulEquiv R N ((muPointsMulEquiv R N).symm ζ)
      (Multiplicative.ofAdd (ULift.up 1)) = (ζ : Rˣ) := by
  rw [← muPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The inclusion `μ_d ⟶ μ_N` does not change the corresponding root of unity. -/
@[simp]
theorem coe_muPointsMulEquiv_muInclusion {d : ℕ} [NeZero d] (h : d ∣ N)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) d).X) :
    (muPointsMulEquiv R N (x ≫ (muInclusion (Spec (.of R)) h).hom.hom) : Rˣ) =
      muPointsMulEquiv R d x := by
  simp [muPointsMulEquiv_apply, ZMod.cast_one h]

/-- If a `d`-th root of unity `ξ` is the power `ζ ^ m` of an `N`-th root of unity `ζ`, for `d ∣ N`,
then the same holds for the corresponding sections of `μ_d` and `μ_N`. -/
theorem muPointsMulEquiv_symm_comp_muInclusion_eq_pow {d : ℕ} [NeZero d] (h : d ∣ N) {m : ℕ}
    {ξ : rootsOfUnity d R} {ζ : rootsOfUnity N R} (hξ : (ξ : Rˣ) = (ζ : Rˣ) ^ m) :
    (muPointsMulEquiv R d).symm ξ ≫ (muInclusion (Spec (.of R)) h).hom.hom =
      (muPointsMulEquiv R N).symm ζ ^ m := by
  rw [← map_pow, MulEquiv.eq_symm_apply]
  ext1
  rw [coe_muPointsMulEquiv_muInclusion, MulEquiv.apply_symm_apply, hξ, SubgroupClass.coe_pow]

/-- The power map on `μ_N` raises the corresponding root to the least residue. -/
@[simp]
theorem muPointsMulEquiv_muPow (a : ZMod N)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muPointsMulEquiv R N (x ≫ (muPow (Spec (.of R)) N a).hom.hom) =
      muPointsMulEquiv R N x ^ a.val := by
  rw [comp_muPow, map_pow]

/-- Raising a root to a power corresponds to composing its section with the power map. -/
theorem muPointsMulEquiv_symm_pow (a : ZMod N) (ζ : rootsOfUnity N R) :
    (muPointsMulEquiv R N).symm (ζ ^ a.val) =
      (muPointsMulEquiv R N).symm ζ ≫ (muPow (Spec (.of R)) N a).hom.hom := by
  apply (muPointsMulEquiv R N).injective
  simp

end TauCeti.GroupScheme

namespace TauCeti.RootsOfUnityGroup

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Sections over `Spec R` of the spectrum of the group algebra `R[ℤ/n]`, which represents the
`n`-th roots of unity, are the `n`-th roots of unity in `R`. -/
noncomputable def sectionsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶
        (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod n))))).asOver (Spec (.of R))) ≃*
      rootsOfUnity n R :=
  (specSectionsMulEquiv R _).trans (Spec.mapMulEquiv.symm.trans (pointsMulEquiv (R := R) n))

/-- The root of unity of a section is the value of the corresponding homomorphism `R[ℤ/n] → R` at
the standard generator. -/
@[simp]
theorem sectionsMulEquiv_apply_coe
    (x : 𝟙_ (Over (Spec (.of R))) ⟶
      (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod n))))).asOver (Spec (.of R))) :
    ((sectionsMulEquiv R n x : Rˣ) : R) =
      (Spec.mapMulEquiv.symm (CartesianMonoidalCategory.toUnit _ ≫ x)).ofConv
        (MonoidAlgebra.single (generator n) 1) := by
  rw [sectionsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, specSectionsMulEquiv_apply,
    pointsMulEquiv_apply]

end TauCeti.RootsOfUnityGroup
