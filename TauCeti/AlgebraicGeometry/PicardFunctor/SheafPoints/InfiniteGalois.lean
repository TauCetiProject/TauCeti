/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.Galois
public import TauCeti.AlgebraicGeometry.LineBundle.Limit.FieldExtension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure

/-!
# Points of the relative Picard sheaf as invariant classes over an infinite Galois extension

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a field
`k`, whose fibre `Spec k ×_S X` is geometrically integral, universally closed and quasi-separated
over `k`, and let `K / k` be a Galois extension, possibly infinite, such as a separable closure
`k^s` of `k`. The group `Gal(K/k)` acts on the fibre `X_K = Spec K ×_S X` over `X`, hence on
`Pic(X_K)`.

**If `X` has a rational point over a finite subextension of `K / k`, then the sections over `g` of
the relative Picard sheaf are the `Gal(K/k)`-invariant line-bundle classes on `X_K`**
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois`). A
section is sent to the class on `X_K` representing its restriction to `Spec K`. For
`p : Y ⟶ Spec k` and `g = 𝟙`, these are the `k`-points `Pic_{Y/k}(k)`, the `k`-rational divisor
classes: `Pic_{Y/k}(k) ≅ Pic(Y_K)^{Gal(K/k)}`
(`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`). A smooth proper
geometrically integral curve always has a rational point over a finite subextension of a separable
closure `K` of `k` (`AlgebraicGeometry.Scheme.Hom.exists_finiteDimensional_section_of_isSepClosed`),
so for such a curve `Pic_{Y/k}(k) = Pic(Y_{k^s})^{Gal(k^s/k)}` holds without any hypothesis on
rational points
(`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure`), although `Y`
need not have a `k`-rational point.

For a finite Galois extension this is
`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivGaloisInvariants`, and the infinite
case is reduced to it. The restriction to `Spec K` factors through every finite Galois stage `L`
over which `X` has a rational point, as pullback along the morphism of fibres `X_K ⟶ X_L`
(`TauCeti.AlgebraicGeometry.fiberTowerMap`), and this pullback is injective because `X_L` is
integral, universally closed and quasi-separated over `L`
(`TauCeti.AlgebraicGeometry.pullback_fiberTowerMap_injective`). So the restriction is injective,
and its image is invariant because each element of `Gal(K/k)` restricts to `Gal(L/k)`. For
surjectivity, every line-bundle class on `X_K` comes from one on some `X_F` with `F` finite
(`TauCeti.AlgebraicGeometry.exists_pullback_fiberTowerMap_eq`); pulled back to the normal closure
`L` of `F`, it is `Gal(L/k)`-invariant, since every element of `Gal(L/k)` extends to `K` and
pullback to `X_K` is injective, and so it comes from a section over `g` by the finite case.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois`: the
  sections over `g` of the relative Picard sheaf form the group `Pic(X_K)^{Gal(K/k)}`;
* `TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`: the `k`-points
  `Pic_{Y/k}(k)` form the group `Pic(Y_K)^{Gal(K/k)}`;
* `TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure`: for a
  smooth proper geometrically integral curve and a separable closure `K` of `k`, the same without
  a rational point hypothesis.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)

/-! The fibre of `f` over `a ≫ g`, for `a : T ⟶ Spec k`, is the base change along `a` of the fibre
`pullback.fst g f` of `f` over `g`, so it inherits every property of the fibre over `g` that is
stable under base change (`CategoryTheory.MorphismProperty.pullback_fst_comp`). The following local
instances make this available to instance search for the hypotheses on the fibre over `g`, at the
fibres over the finite stages `Spec F ⟶ Spec k ⟶ S`. -/

/-- The fibre over `a ≫ g` is universally closed when the fibre over `g` is. -/
local instance universallyClosed_pullback_fst_comp {T : Scheme.{u}} (a : T ⟶ Spec (.of k))
    [UniversallyClosed (pullback.fst g f)] : UniversallyClosed (pullback.fst (a ≫ g) f) :=
  MorphismProperty.pullback_fst_comp (P := @UniversallyClosed) f g a ‹_›

/-- The fibre over `a ≫ g` is quasi-separated when the fibre over `g` is. -/
local instance quasiSeparated_pullback_fst_comp {T : Scheme.{u}} (a : T ⟶ Spec (.of k))
    [QuasiSeparated (pullback.fst g f)] : QuasiSeparated (pullback.fst (a ≫ g) f) :=
  MorphismProperty.pullback_fst_comp (P := @QuasiSeparated) f g a ‹_›

/-- The fibre over a field-valued point `a ≫ g` is integral when the fibre over `g` is
geometrically integral, since it is geometrically integral over `Spec F`. -/
local instance isIntegral_pullback_comp {F : Type u} [Field F] (a : Spec (.of F) ⟶ Spec (.of k))
    [GeometricallyIntegral (pullback.fst g f)] : IsIntegral (pullback (a ≫ g) f) :=
  haveI := MorphismProperty.pullback_fst_comp (P := @GeometricallyIntegral) f g a ‹_›
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst (a ≫ g) f)

section Tower

variable (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- The Galois actions on `Spec K` and `Spec L` commute with `Spec K ⟶ Spec L`, for `σ` on `K`
extending `τ` on `L`. -/
@[reassoc]
lemma specComapOverHom_comp_specTowerOverHom (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (h : ∀ x : L, σ (algebraMap L K x) = algebraMap L K (τ x)) :
    Scheme.specComapOverHom g σ ≫ specTowerOverHom g L K =
      specTowerOverHom g L K ≫ Scheme.specComapOverHom g τ := by
  ext
  simp only [Over.comp_left, specTowerOverHom_left, Scheme.specComapOverHom_left,
    TauCeti.AffineInvariantQuotient.specComap_def, ← Spec.map_comp]
  congr 1
  ext x
  simpa using h x

/-- Pulling back along `X_K ⟶ X_L` intertwines the actions of `σ ∈ Gal(K/k)` on `Pic(X_K)` and of
`τ ∈ Gal(L/k)` on `Pic(X_L)`, when `σ` extends `τ`. -/
lemma pullback_specComapOverHom_pullback_fiberTowerMap (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (h : ∀ x : L, σ (algebraMap L K x) = algebraMap L K (τ x))
    (a : LineBundleClass (pullback (Spec.algebraMap k L ≫ g) f)) :
    LineBundleClass.pullback ((Over.pullback f).map (Scheme.specComapOverHom g σ)).left
        (LineBundleClass.pullback (fiberTowerMap f g L K) a) =
      LineBundleClass.pullback (fiberTowerMap f g L K)
        (LineBundleClass.pullback ((Over.pullback f).map (Scheme.specComapOverHom g τ)).left
          a) := by
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    ← pullback_map_specTowerOverHom_left, ← Over.comp_left, ← Over.comp_left, ← Functor.map_comp,
    ← Functor.map_comp, specComapOverHom_comp_specTowerOverHom g L K σ τ h]

variable [GeometricallyIntegral (pullback.fst g f)] [UniversallyClosed (pullback.fst g f)]
  [QuasiSeparated (pullback.fst g f)]

/-- Restricting a section of the relative Picard sheaf over `g` to `Spec K` and to `Spec L`, for a
tower `k → L → K` over which `X` has rational points, the line-bundle class on `X_K` representing
the first is the pullback of the one on `X_L` representing the second. -/
private lemma relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback
    (sL : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hsL : sL ≫ pullback.fst _ f = 𝟙 _)
    (sK : Spec (.of K) ⟶ pullback (Spec.algebraMap k K ≫ g) f)
    (hsK : sK ≫ pullback.fst _ f = 𝟙 _)
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    relativePicardFppfSheafObjMulEquivOfSection f (Spec.algebraMap k K ≫ g) sK hsK
        (.ofAdd ((relativePicardFppfSheaf f).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g).op x.toAdd)) =
      LineBundleClass.pullback (fiberTowerMap f g L K)
        (relativePicardFppfSheafObjMulEquivOfSection f (Spec.algebraMap k L ≫ g) sL hsL
          (.ofAdd ((relativePicardFppfSheaf f).obj.map (Over.homMk (Spec.algebraMap k L) :
            Over.mk (Spec.algebraMap k L ≫ g) ⟶ Over.mk g).op x.toAdd))) := by
  have h : (Over.homMk (Spec.algebraMap k K) : Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g) =
      specTowerOverHom g L K ≫
        (Over.homMk (Spec.algebraMap k L) : Over.mk (Spec.algebraMap k L ≫ g) ⟶ Over.mk g) := by
    ext
    simp
  rw [h, op_comp, Functor.map_comp, ← pullback_map_specTowerOverHom_left]
  exact relativePicardFppfSheafObjMulEquivOfSection_map f _ sL hsL sK hsK
    (specTowerOverHom g L K) _

end Tower

section Galois

variable {K : Type u} [Field K] [Algebra k K] {E₀ : IntermediateField k K}
  (s₀ : Spec (.of E₀) ⟶ pullback (Spec.algebraMap k E₀ ≫ g) f)
  (hs₀ : s₀ ≫ pullback.fst (Spec.algebraMap k E₀ ≫ g) f = 𝟙 _)

/-- The `L`-point of `X_L` given by an `E₀`-point, for intermediate fields `E₀ ≤ L`. -/
private def sectionOfLE {L : IntermediateField k K} (h : E₀ ≤ L) :
    Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f :=
  letI : Algebra E₀ L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k E₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  sectionOfTower f g L s₀ hs₀

private lemma sectionOfLE_fst {L : IntermediateField k K} (h : E₀ ≤ L) :
    sectionOfLE f g s₀ hs₀ h ≫ pullback.fst _ f = 𝟙 _ :=
  letI : Algebra E₀ L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k E₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  sectionOfTower_fst f g L s₀ hs₀

variable [GeometricallyIntegral (pullback.fst g f)] [UniversallyClosed (pullback.fst g f)]
  [QuasiSeparated (pullback.fst g f)]

/-- The class on `X_K` representing the restriction of a section of the relative Picard sheaf over
`g` to `Spec K`. -/
private def toLineBundleClass :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) →*
      LineBundleClass (pullback (Spec.algebraMap k K ≫ g) f) :=
  (relativePicardFppfSheafObjMulEquivOfSection f (Spec.algebraMap k K ≫ g)
    (sectionOfTower f g K s₀ hs₀) (sectionOfTower_fst f g K s₀ hs₀)).toMonoidHom.comp
    (AddMonoidHom.toMultiplicative ((relativePicardFppfSheaf f).obj.map
      (Over.homMk (Spec.algebraMap k K) :
        Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g).op).hom)

private lemma toLineBundleClass_apply
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    toLineBundleClass f g s₀ hs₀ x =
      relativePicardFppfSheafObjMulEquivOfSection f (Spec.algebraMap k K ≫ g)
        (sectionOfTower f g K s₀ hs₀) (sectionOfTower_fst f g K s₀ hs₀)
        (.ofAdd ((relativePicardFppfSheaf f).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g).op x.toAdd)) :=
  (rfl)

private lemma toLineBundleClass_eq (L : IntermediateField k K) [FiniteDimensional k L]
    [IsGalois k L] (h : E₀ ≤ L)
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    toLineBundleClass f g s₀ hs₀ x = LineBundleClass.pullback (fiberTowerMap f g L K)
      (relativePicardFppfSheafObjMulEquivGaloisInvariants f L (L ≃ₐ[k] L) g
        (sectionOfLE f g s₀ hs₀ h) (sectionOfLE_fst f g s₀ hs₀ h) x) := by
  rw [toLineBundleClass_apply, coe_relativePicardFppfSheafObjMulEquivGaloisInvariants_apply]
  exact relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback f g L K _ _ _ _ x

variable [IsGalois k K] [FiniteDimensional k E₀]

private lemma toLineBundleClass_mem
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    toLineBundleClass f g s₀ hs₀ x ∈ lineBundleClassGaloisInvariants f K (K ≃ₐ[k] K) g := by
  let L := IntermediateField.normalClosure k E₀ K
  refine mem_lineBundleClassGaloisInvariants.2 fun σ ↦ ?_
  rw [toLineBundleClass_eq f g s₀ hs₀ L (IntermediateField.le_normalClosure E₀),
    pullback_specComapOverHom_pullback_fiberTowerMap f g L K σ (σ.restrictNormal L)
      (fun y ↦ (AlgEquiv.restrictNormal_commutes σ L y).symm),
    mem_lineBundleClassGaloisInvariants.1
      (relativePicardFppfSheafObjMulEquivGaloisInvariants f L (L ≃ₐ[k] L) g _ _ x).property]

/-- The restriction `Pic_{X/S}(g) → Pic(X_K)^{Gal(K/k)}`, as a homomorphism. -/
private def toGaloisInvariants :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) →*
      lineBundleClassGaloisInvariants f K (K ≃ₐ[k] K) g :=
  (toLineBundleClass f g s₀ hs₀).codRestrict _ (toLineBundleClass_mem f g s₀ hs₀)

private lemma injective_toGaloisInvariants :
    Function.Injective (toGaloisInvariants f g s₀ hs₀) := by
  let L := IntermediateField.normalClosure k E₀ K
  have h := IntermediateField.le_normalClosure E₀
  intro x y hxy
  have hxy' := congrArg Subtype.val hxy
  simp only [toGaloisInvariants, MonoidHom.codRestrict_apply,
    toLineBundleClass_eq f g s₀ hs₀ L h] at hxy'
  exact (relativePicardFppfSheafObjMulEquivGaloisInvariants f L (L ≃ₐ[k] L) g _ _).injective
    (Subtype.ext (pullback_fiberTowerMap_injective f g L K hxy'))

private lemma surjective_toGaloisInvariants :
    Function.Surjective (toGaloisInvariants f g s₀ hs₀) := by
  intro b
  obtain ⟨F, _, c, hc⟩ := exists_pullback_fiberTowerMap_eq f g b.val
  let L := IntermediateField.normalClosure k (F ⊔ E₀ : IntermediateField k K) K
  have hFL : F ≤ L := le_sup_left.trans (IntermediateField.le_normalClosure _)
  have hEL : E₀ ≤ L := le_sup_right.trans (IntermediateField.le_normalClosure _)
  let : Algebra F L := (IntermediateField.inclusion hFL).toRingHom.toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- The class `c` on `X_F`, pulled back to the Galois stage `X_L`, is `Gal(L/k)`-invariant,
  -- because its pullback `b` to `X_K` is `Gal(K/k)`-invariant and every element of `Gal(L/k)`
  -- extends to `K`.
  let cL := LineBundleClass.pullback (fiberTowerMap f g F L) c
  have hcL : LineBundleClass.pullback (fiberTowerMap f g L K) cL = b.val := by
    rw [LineBundleClass.pullback_comp, fiberTowerMap_comp_fiberTowerMap, hc]
  have hmem : cL ∈ lineBundleClassGaloisInvariants f L (L ≃ₐ[k] L) g :=
    mem_lineBundleClassGaloisInvariants.2 fun τ ↦ pullback_fiberTowerMap_injective f g L K (by
      rw [← pullback_specComapOverHom_pullback_fiberTowerMap f g L K (τ.liftNormal K) τ
        (fun y ↦ AlgEquiv.liftNormal_commutes τ K y), hcL]
      exact mem_lineBundleClassGaloisInvariants.1 b.property _)
  let e := relativePicardFppfSheafObjMulEquivGaloisInvariants f L (L ≃ₐ[k] L) g
    (sectionOfLE f g s₀ hs₀ hEL) (sectionOfLE_fst f g s₀ hs₀ hEL)
  refine ⟨e.symm ⟨cL, hmem⟩, Subtype.ext ?_⟩
  simp only [toGaloisInvariants, MonoidHom.codRestrict_apply,
    toLineBundleClass_eq f g s₀ hs₀ L hEL]
  rw [show e (e.symm ⟨cL, hmem⟩) = ⟨cL, hmem⟩ from e.apply_symm_apply _]
  exact hcL

private lemma bijective_toGaloisInvariants : Function.Bijective (toGaloisInvariants f g s₀ hs₀) :=
  ⟨injective_toGaloisInvariants f g s₀ hs₀, surjective_toGaloisInvariants f g s₀ hs₀⟩

/-- **The relative Picard sheaf at a field-valued point as invariant classes over a Galois
extension.** Let `g : Spec k ⟶ S` be a point of `S` with values in a field, such that the fibre
`Spec k ×_S X` of `f : X ⟶ S` is geometrically integral, universally closed and quasi-separated
over `k`, and let `K / k` be a Galois extension, possibly infinite, such as a separable closure of
`k`. If `X` has a rational point over some finite subextension `E₀` of `K / k`, then the sections
of the relative Picard fppf sheaf of `X` over `g`, written multiplicatively, form the group
`Pic(X_K)^{Gal(K/k)}` of `Gal(K/k)`-invariant line-bundle classes on `X_K = Spec K ×_S X`. A
section is sent to the class on `X_K` representing its restriction to `Spec K`
(`coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply`); the equivalence does
not depend on the rational point
(`relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_eq`).

For a finite Galois extension this is `relativePicardFppfSheafObjMulEquivGaloisInvariants`. -/
def relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) ≃*
      lineBundleClassGaloisInvariants f K (K ≃ₐ[k] K) g :=
  MulEquiv.ofBijective (toGaloisInvariants f g s₀ hs₀) (bijective_toGaloisInvariants f g s₀ hs₀)

/-- `relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois` sends a section over `g` to the
line-bundle class on `X_K` representing its restriction to `Spec K`, read through any `K`-rational
point `s` of `X_K`. -/
lemma coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply
    (s : Spec (.of K) ⟶ pullback (Spec.algebraMap k K ≫ g) f) (hs : s ≫ pullback.fst _ f = 𝟙 _)
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    (relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ g) f)) =
      relativePicardFppfSheafObjMulEquivOfSection f (Spec.algebraMap k K ≫ g) s hs
        (.ofAdd ((relativePicardFppfSheaf f).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g).op x.toAdd)) := by
  rw [relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois, MulEquiv.ofBijective_apply,
    toGaloisInvariants, MonoidHom.codRestrict_apply, Subtype.coe_mk, toLineBundleClass_apply,
    relativePicardFppfSheafObjMulEquivOfSection_eq f _ s hs]

/-- `relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois` does not depend on the rational
point over a finite subextension. -/
lemma relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_eq
    {E₁ : IntermediateField k K} [FiniteDimensional k E₁]
    (s₁ : Spec (.of E₁) ⟶ pullback (Spec.algebraMap k E₁ ≫ g) f)
    (hs₁ : s₁ ≫ pullback.fst (Spec.algebraMap k E₁ ≫ g) f = 𝟙 _) :
    relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₀ hs₀ =
      relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₁ hs₁ :=
  MulEquiv.ext fun x ↦ Subtype.ext <| by
    rw [coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply f g s₀ hs₀
        (sectionOfTower f g K s₀ hs₀) (sectionOfTower_fst f g K s₀ hs₀),
      coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply f g s₁ hs₁
        (sectionOfTower f g K s₀ hs₀) (sectionOfTower_fst f g K s₀ hs₀)]

/-- The class `relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois` attaches to a section
over `g` is the pullback along `X_K ⟶ X_L` of the class the finite Galois stage `L` attaches to it,
for every finite Galois extension `L / k` inside `K` over which `X` has a rational point. -/
lemma coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_eq_pullback (L : Type u)
    [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K] [FiniteDimensional k L]
    [IsGalois k L] (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _)
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    (relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ g) f)) =
      LineBundleClass.pullback (fiberTowerMap f g L K)
        (relativePicardFppfSheafObjMulEquivGaloisInvariants f L (L ≃ₐ[k] L) g s hs x) := by
  rw [coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply f g s₀ hs₀
    (sectionOfTower f g K s hs) (sectionOfTower_fst f g K s hs),
    coe_relativePicardFppfSheafObjMulEquivGaloisInvariants_apply]
  exact relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback f g L K _ _ _ _ x

/-- The section over `g` corresponding to a `Gal(K/k)`-invariant line-bundle class `a` on `X_K`
restricts over `Spec K` to the section represented by `a`. -/
@[simp]
lemma map_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_symm_apply
    (a : lineBundleClassGaloisInvariants f K (K ≃ₐ[k] K) g) :
    (relativePicardFppfSheaf f).obj.map
        (Over.homMk (Spec.algebraMap k K) : Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk g).op
        ((relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₀ hs₀).symm a).toAdd =
      (relativePicardToFppfSheaf f).app (op (Over.mk (Spec.algebraMap k K ≫ g)))
        (relativePicardAddPresheafMk f _ a.val) := by
  have h := coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply f g s₀ hs₀
    (sectionOfTower f g K s₀ hs₀) (sectionOfTower_fst f g K s₀ hs₀)
    ((relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois f g s₀ hs₀).symm a)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection,
    toAdd_ofAdd]

end Galois

section GroundField

variable {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) {K : Type u} [Field K] [Algebra k K]
  {E₀ : IntermediateField k K} (s₀ : Spec (.of E₀) ⟶ pullback (Spec.algebraMap k E₀) p)
  (hs₀ : s₀ ≫ pullback.fst (Spec.algebraMap k E₀) p = 𝟙 _)
  [GeometricallyIntegral p] [UniversallyClosed p] [QuasiSeparated p] [IsGalois k K]
  [FiniteDimensional k E₀]

/-- **The `k`-points of the relative Picard sheaf as Galois-invariant classes over a Galois
extension.** Let `p : Y ⟶ Spec k` be geometrically integral, universally closed and
quasi-separated, and let `K / k` be a Galois extension, possibly infinite, such as a separable
closure of `k`. If `Y` has a rational point over some finite subextension `E₀` of `K / k`, then the
`k`-points `picardSheafPoints p = Pic_{Y/k}(k)`, the `k`-rational divisor classes, written
multiplicatively, form the group `Pic(Y_K)^{Gal(K/k)}` of `Gal(K/k)`-invariant line-bundle classes
on `Y_K = Spec K ×_k Y`. A `k`-point is sent to the class on `Y_K` representing its restriction to
`Spec K` (`coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply`).

This is `relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois` at `g = 𝟙 (Spec k)`. For a
finite Galois extension it is `picardSheafPointsMulEquivGaloisInvariants`. -/
def picardSheafPointsMulEquivGaloisInvariantsOfIsGalois :
    Multiplicative (picardSheafPoints p) ≃* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois p (𝟙 _) s₀ hs₀

/-- `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` sends a `k`-point of the relative
Picard sheaf to the line-bundle class on `Y_K` representing its restriction to `Spec K`, read
through any `K`-rational point `s` of `Y_K`. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply
    (s : Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _) s hs
        (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) :=
  coe_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_apply p (𝟙 _) s₀ hs₀ s hs x

/-- `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` does not depend on the rational point
over a finite subextension. -/
lemma picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_eq
    {E₁ : IntermediateField k K} [FiniteDimensional k E₁]
    (s₁ : Spec (.of E₁) ⟶ pullback (Spec.algebraMap k E₁) p)
    (hs₁ : s₁ ≫ pullback.fst (Spec.algebraMap k E₁) p = 𝟙 _) :
    picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ =
      picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₁ hs₁ :=
  relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_eq p (𝟙 _) s₀ hs₀ s₁ hs₁

/-- The class `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` attaches to a `k`-point is the
pullback along `Y_K ⟶ Y_L` of the class the finite Galois stage `L` attaches to it, for every
finite Galois extension `L / k` inside `K` over which `Y` has a rational point. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_eq_pullback (L : Type u) [Field L]
    [Algebra k L] [Algebra L K] [IsScalarTower k L K] [FiniteDimensional k L] [IsGalois k L]
    (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (fiberTowerMap p (𝟙 _) L K)
        (picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p s hs x) := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀
    (sectionOfTower p (𝟙 _) K s hs) (sectionOfTower_fst p (𝟙 _) K s hs),
    coe_picardSheafPointsMulEquivGaloisInvariants_apply]
  exact relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback p (𝟙 _) L K _ _ _ _ x

/-- The `k`-point of the relative Picard sheaf corresponding to a `Gal(K/k)`-invariant
line-bundle class `a` on `Y_K` restricts over `Spec K` to the section represented by `a`. -/
@[simp]
lemma map_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_symm_apply
    (a : lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _)) :
    (relativePicardFppfSheaf p).obj.map
        (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op
        ((picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀).symm a).toAdd =
      (relativePicardToFppfSheaf p).app (op (Over.mk (Spec.algebraMap k K ≫ 𝟙 _)))
        (relativePicardAddPresheafMk p _ a.val) :=
  map_relativePicardFppfSheafObjMulEquivGaloisInvariantsOfIsGalois_symm_apply p (𝟙 _) s₀ hs₀ a

/-- **Line bundles on `Y` go to their pullbacks.** Under
`picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`, the `k`-point given by a line-bundle class
`a` on `Y` corresponds to the pullback of `a` to `Y_K`. So the inclusion `Pic(Y) ⊆ Pic_{Y/k}(k)`
becomes pullback `Pic(Y) → Pic(Y_K)^{Gal(K/k)}`. -/
@[simp]
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_ofLineBundleClass
    (a : LineBundleClass Y) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀
        (.ofAdd (picardSheafPoints.ofLineBundleClass p (.ofMul a))) :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p) a := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀
      (sectionOfTower p (𝟙 _) K s₀ hs₀) (sectionOfTower_fst p (𝟙 _) K s₀ hs₀), toAdd_ofAdd,
    picardSheafPoints.map_ofLineBundleClass, toMul_ofMul,
    ← relativePicardFppfSheafObjMulEquivOfSection_symm_apply p (Spec.algebraMap k K ≫ 𝟙 _)
      (sectionOfTower p (𝟙 _) K s₀ hs₀) (sectionOfTower_fst p (𝟙 _) K s₀ hs₀),
    MulEquiv.apply_symm_apply]
  dsimp only [unop_op, Over.mk_hom]

end GroundField

section SeparableClosure

variable {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
  [IsSepClosure k K] [IsProper p] [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

/-- **The `k`-points of the relative Picard sheaf of a curve as invariant classes over a separable
closure.** For a smooth proper geometrically integral curve `p : Y ⟶ Spec k` and a separable
closure `K` of `k`, the `k`-points `picardSheafPoints p = Pic_{Y/k}(k)`, the `k`-rational divisor
classes, written multiplicatively, form the group `Pic(Y_K)^{Gal(K/k)}` of Galois-invariant
line-bundle classes on `Y_K`, although `Y` need not have a `k`-rational point. This is
`picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` at a rational point of `Y` over a finite
subextension of `K`, which exists by
`AlgebraicGeometry.Scheme.Hom.exists_finiteDimensional_section_of_isSepClosed`, and equals it at
any such point (`picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_eq`), through which the
characteristic lemmas of `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` apply to it. -/
def picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure :
    Multiplicative (picardSheafPoints p) ≃* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  haveI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI : IsSepClosed K := IsSepClosure.sep_closed k
  have h := p.exists_finiteDimensional_section_of_isSepClosed K
  -- The `FiniteDimensional` instance of the chosen subextension.
  have := h.choose_spec.choose
  picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec

/-- `picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure` is
`picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` at any rational point of `Y` over a finite
subextension of `K`. -/
lemma picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_eq {E₀ : IntermediateField k K}
    [FiniteDimensional k E₀] (s₀ : Spec (.of E₀) ⟶ pullback (Spec.algebraMap k E₀) p)
    (hs₀ : s₀ ≫ pullback.fst (Spec.algebraMap k E₀) p = 𝟙 _) :
    picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure p K =
      picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ := by
  -- The definition is `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` at the point chosen
  -- by `exists_finiteDimensional_section_of_isSepClosed`, which does not depend on the point.
  unfold picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsSepClosed K := IsSepClosure.sep_closed k
  -- The `FiniteDimensional` instance of the chosen subextension, for the lemma applied below.
  have := (p.exists_finiteDimensional_section_of_isSepClosed K).choose_spec.choose
  exact picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_eq p _ _ s₀ hs₀

/-- `picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure` sends a `k`-point of the relative
Picard sheaf to the line-bundle class on `Y_K` representing its restriction to `Spec K`, read
through any `K`-rational point `s` of `Y_K`. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_apply
    (s : Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure p K x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _) s hs
        (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) := by
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsSepClosed K := IsSepClosure.sep_closed k
  obtain ⟨E₀, _, s₀, hs₀⟩ := p.exists_finiteDimensional_section_of_isSepClosed K
  rw [picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_eq p K s₀ hs₀]
  exact coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀ s hs x

/-- The `k`-point of the relative Picard sheaf corresponding under
`picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure` to a `Gal(K/k)`-invariant line-bundle
class `a` on `Y_K` restricts over `Spec K` to the section represented by `a`. -/
@[simp]
lemma map_picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_symm_apply
    (a : lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _)) :
    (relativePicardFppfSheaf p).obj.map
        (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op
        ((picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure p K).symm a).toAdd =
      (relativePicardToFppfSheaf p).app (op (Over.mk (Spec.algebraMap k K ≫ 𝟙 _)))
        (relativePicardAddPresheafMk p _ a.val) := by
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsSepClosed K := IsSepClosure.sep_closed k
  obtain ⟨E₀, _, s₀, hs₀⟩ := p.exists_finiteDimensional_section_of_isSepClosed K
  rw [picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_eq p K s₀ hs₀]
  exact map_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_symm_apply p s₀ hs₀ a

/-- **Line bundles on `Y` go to their pullbacks.** Under
`picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure`, the `k`-point given by a line-bundle
class `a` on `Y` corresponds to the pullback of `a` to `Y_K`. -/
@[simp]
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_ofLineBundleClass
    (a : LineBundleClass Y) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure p K
        (.ofAdd (picardSheafPoints.ofLineBundleClass p (.ofMul a))) :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p) a := by
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsSepClosed K := IsSepClosure.sep_closed k
  obtain ⟨E₀, _, s₀, hs₀⟩ := p.exists_finiteDimensional_section_of_isSepClosed K
  rw [picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure_eq p K s₀ hs₀]
  exact coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_ofLineBundleClass p s₀ hs₀ a

end SeparableClosure

end

end TauCeti.AlgebraicGeometry
