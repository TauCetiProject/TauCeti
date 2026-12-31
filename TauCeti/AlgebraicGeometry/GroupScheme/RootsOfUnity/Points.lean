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
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points

/-!
# Sections of the group scheme of roots of unity

For positive `N`, a section of `μ_N` over `Spec R` gives a character of the lifted cyclic
group `ℤ/Nℤ` with values in `Rˣ` (`muSectionCharacterMulEquiv`). The power map acts by
precomposition with multiplication on the cyclic group (`muSectionCharacterMulEquiv_muPow`).
Evaluation at the lift of one identifies sections with `rootsOfUnity N R` (`muPointsMulEquiv`).
Under this identification `muPow` acts by the corresponding power
(`muPointsMulEquiv_muPow`), even when the level is not invertible. Base change of sections along
a ring homomorphism `φ` applies `φ` to the character and to the root of unity
(`muSectionCharacterMulEquiv_muSectionPullback`, `muPointsMulEquiv_muSectionPullback`).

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

/-! ### Base change along a ring homomorphism -/

section BaseChange

variable {R N} {S : Type u} [CommRing S] (φ : R →+* S)

/-- A section of `μ_N` over `Spec R` is given by a homomorphism `a : R[ℤ/N] → R` whose values on
the group elements are those of its character. Its projection to `μ_N` over `Spec ℤ` is `Spec` of
the composite `ℤ[ℤ/N] → R[ℤ/N] → R`. -/
private theorem exists_left_diagonalizableFst_eq
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    ∃ a : MonoidAlgebra R (Multiplicative (ULift.{u} (ZMod N))) →ₐ[R] R,
      (∀ g, a (.single g 1) = muSectionCharacterMulEquiv R N x g) ∧
      x.left ≫ diagonalizableFst (Spec (.of R)) (ULift.{u} (ZMod N)) =
        Spec.map (CommRingCat.ofHom ((a : _ →+* R).comp (MonoidAlgebra.mapRingHom _
          ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom : ULift.{u} ℤ →+* R)))) ≫
        eqToHom (DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (FGCommGrpCat.of (Multiplicative (ULift.{u} (ZMod N))))).symm := by
  let e := diagonalizableSpecIso (ULift.{u} (ZMod N)) R
  let p := CartesianMonoidalCategory.toUnit ((Spec (.of R)).asOver (Spec (.of R))) ≫ x ≫
    e.hom.hom.hom
  let a := DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := R) _ p
  refine ⟨a.ofConv, fun g ↦ ?_, ?_⟩
  · rw [muSectionCharacterMulEquiv_apply]
    exact (DiagonalizableGroup.schemePointsMulEquiv_apply_coe _ p g).symm
  -- the underlying schemes of `p`, `x` and `e` agree by definition with those which occur in the
  -- lemmas on composites, but `rw` does not see it
  have hp : p.left = x.left ≫ e.hom.hom.hom.left :=
    (congrArg (· ≫ _) (Over.toUnit_left.trans (Spec.map_id _))).trans (Category.id_comp _)
  have hx : x.left = p.left ≫ e.inv.hom.hom.left := by
    rw [hp]
    exact ((Category.assoc _ _ _).trans ((congrArg _ (Over.hom_left_inv_left
      ((Grp.forget _).mapIso e))).trans (Category.comp_id _))).symm
  have ha : p.left = Spec.map (CommRingCat.ofHom (a.ofConv : _ →+* R)) ≫
      eqToHom (DiagonalizableGroup.groupScheme_X_left R _).symm := by
    have h := DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp (R := R) (A := R) _ p
    rw [CommHopfAlgCat.mapMulEquiv_left] at h
    exact (comp_eqToHom_iff _ _ _).mp h
  rw [hx]
  refine (Category.assoc _ _ _).trans ?_
  rw [diagonalizableSpecIso_inv_left_fst, ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- **The character of a base change**: base change along `φ : R → S` applies `φ` to the values of
the character of a section. -/
@[simp]
theorem muSectionCharacterMulEquiv_muSectionPullback
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muSectionCharacterMulEquiv S N (muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) x) =
      (Units.map (φ : R →* S)).comp (muSectionCharacterMulEquiv R N x) := by
  obtain ⟨a, ha, hx⟩ := exists_left_diagonalizableFst_eq x
  obtain ⟨b, hb, hy⟩ := exists_left_diagonalizableFst_eq
    (muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) x)
  rw [← diagonalizableBaseChangeMap_diagonalizableFst _ (Spec.map (CommRingCat.ofHom φ)),
    muSectionPullback_left_comp_assoc, hx, ← Category.assoc, cancel_mono, ← Spec.map_comp,
    Spec.map_inj, ← CommRingCat.ofHom_comp] at hy
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  have := congr($(congrArg CommRingCat.Hom.hom hy) (.single g 1))
  simpa [← ha, ← hb] using this.symm

/-- **The root of unity of a base change**: base change along `φ : R → S` applies `φ` to the root of
unity of a section. -/
@[simp]
theorem muPointsMulEquiv_muSectionPullback
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) :
    muPointsMulEquiv S N (muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) x) =
      restrictRootsOfUnity φ N (muPointsMulEquiv R N x) :=
  Subtype.ext <| Units.ext <| by simp [muPointsMulEquiv_apply]

/-- The section of a root of unity `ζ` becomes the one of `φ ζ` by base change along `φ`. -/
@[simp]
theorem muSectionPullback_muPointsMulEquiv_symm (ζ : rootsOfUnity N R) :
    muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) ((muPointsMulEquiv R N).symm ζ) =
      (muPointsMulEquiv S N).symm (restrictRootsOfUnity φ N ζ) := by
  rw [MulEquiv.eq_symm_apply, muPointsMulEquiv_muSectionPullback, MulEquiv.apply_symm_apply]

end BaseChange

end TauCeti.GroupScheme

namespace TauCeti.RootsOfUnityGroup

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Sections over `Spec R` of the spectrum of the group algebra `R[ℤ/n]`, which represents the
`n`-th roots of unity, are the `n`-th roots of unity in `R`. -/
noncomputable def sectionsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶
        (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod n))))).asOver (Spec (.of R))) ≃*
      rootsOfUnity n R :=
  WithConv.groupSectionMulEquiv.symm.trans (pointsMulEquiv (R := R) n)

/-- The root of unity of a section is the value of the corresponding homomorphism `R[ℤ/n] → R` at
the standard generator. -/
@[simp]
theorem sectionsMulEquiv_apply_coe
    (x : 𝟙_ (Over (Spec (.of R))) ⟶
      (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod n))))).asOver (Spec (.of R))) :
    ((sectionsMulEquiv R n x : Rˣ) : R) =
      (Spec.mapMulEquiv.symm (CartesianMonoidalCategory.toUnit _ ≫ x)).ofConv
        (MonoidAlgebra.single (generator n) 1) := by
  have h := WithConv.toUnit_comp_toGroupSection_eq_mapMulEquiv
    (WithConv.groupSectionMulEquiv.symm x)
  rw [WithConv.toGroupSection_groupSectionMulEquiv_symm] at h
  rw [sectionsMulEquiv, MulEquiv.trans_apply, pointsMulEquiv_apply, h,
    MulEquiv.symm_apply_apply]

end TauCeti.RootsOfUnityGroup
