/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JMap
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.JLine
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.RingTheory.Finiteness.Comp

/-!
# Coarse moduli schemes are finite over the `j`-line

Let `R` be a ring and let `𝒫` be a relatively representable moduli problem on `Ell/R` with coarse
moduli scheme `M(𝒫)`. The `j`-invariant of an elliptic curve with level structure does not depend on
the level structure, and it defines a morphism `M(𝒫) ⟶ Spec R[X]` to the affine line on which `X` is
the `j`-invariant (`CoarseModuliData.toJLine`). This file proves the theorem of Katz and Mazur that,
for `R` noetherian and `𝒫` finite over `Ell/R`, this morphism is finite
(`CoarseModuliData.isFinite_toJLine`). For arbitrary `R`, if `𝒫` is integral over `Ell/R`, the
morphism is integral (`CoarseModuliData.isIntegralHom_toJLine`). In particular `M(𝒫)` is an affine
scheme.

## The proof

Suppose that there is a second moduli problem `𝒬`, flat, surjective and locally of finite
presentation over `Ell/R`, and represented by an elliptic curve over a scheme `U` which is finite
over the `j`-line. The simultaneous problem `(𝒫, 𝒬)` is represented over a scheme `V`, which is
finite over `U` if `𝒫` is finite, and hence finite over the `j`-line. Fppf locally every level
structure is a pullback of the universal one on `V`, so a morphism from `M(𝒫)` is determined by its
composite with `V ⟶ M(𝒫)`: this classifying morphism is an epimorphism
(`CoarseModuliData.epi_classify`). So the functions on `M(𝒫)` form a subring of the functions on
`V`, and they are integral over `R[X]`. If `R` is noetherian they form a submodule of a finite
`R[X]`-module, which is finite.

Where `3` is invertible, `[Γ(3)]` is such a problem `𝒬`, and where `4` is invertible, `[Γ₁(4)]` is
(`EllObj.isFinite_toJLine_universalLevelThree`, `EllObj.isFinite_toJLine_yOne_four`). These two
open sets cover `Spec R`, and the coarse moduli scheme over `R` is glued from those over them
(`CoarseModuliData.exists_isPullback_of_isOpenImmersion`). Being integral or finite is local on the
`j`-line.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.isIntegralHom_toJLine`: if `𝒫` is integral over
  `Ell/R`, then `M(𝒫)` is integral over the `j`-line.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isFinite_toJLine`: if `𝒫` is finite over `Ell/R` and
  `R` is noetherian, then `M(𝒫)` is finite over the `j`-line.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isFinite_toJLine_of_representableBy`: if `𝒫`
  is finite over `Ell/R`, then its fine moduli scheme, if there is one, is finite over the `j`-line,
  for every ring `R`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.2.2.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

namespace CoarseModuliData

variable {R : Type u} [CommRing R] {P : ModuliProblem (Spec (.of R))} (C : CoarseModuliData P)

-- With a rigidifier `U` over the `j`-line, `C.M` receives an epimorphism from the scheme `V` which
-- represents the simultaneous problem, and `V` inherits the properties of `U` and `P`.
private theorem exists_epi_comp_toJLine_mem {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderComposition] {Q : ModuliProblem (Spec (.of R))} (D : P.RelRepData)
    (E : Q.RelRepData) {U : EllObj (Spec (.of R))} (r : Q.RepresentableBy U) (hD : D.HasProperty W)
    (hU : W (U.curve.toJLine U.structureMap)) (he : E.HasProperty @Etale)
    (hs : E.HasProperty @Surjective) :
    ∃ (V : Scheme.{u}) (q : V ⟶ C.M), Epi q ∧ W (q ≫ C.toJLine) := by
  let V := U.baseChangeFunctor.obj (D.rep U)
  let t := D.tensorRepresentableBy r
  have hf : E.HasProperty @Flat :=
    E.hasProperty_iff.mpr fun X ↦ have := E.hasProperty_iff.mp he X; inferInstance
  have hl : E.HasProperty @LocallyOfFinitePresentation :=
    E.hasProperty_iff.mpr fun X ↦ have := E.hasProperty_iff.mp he X; inferInstance
  refine ⟨V.base, C.classify V (t.homEquiv (𝟙 V)).1,
    C.epi_classify fun _ ↦ E.isFppfLocallyPullback_fst_homEquiv_id t hf hl hs, ?_⟩
  let f := U.baseChangeFunctorHom (D.rep U)
  rw [classify_toJLine, ← f.base_structureMap, ← EllipticCurveGeom.comp_toJLine _ f.isPullback,
    EllObj.baseChangeFunctorHom_base]
  exact W.comp_mem _ _ (D.hasProperty_iff.mp hD U) hU

-- The number `N` is nonzero in the residue fields of `Spec R[1/N]`.
private theorem natCast_residueField_localizationAway_ne_zero (N : ℕ)
    (b : Spec (.of (Localization.Away (N : R)))) :
    (N : (Spec (.of (Localization.Away (N : R)))).residueField b) ≠ 0 :=
  (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp
    ((Scheme.isInvertibleOn_Spec_iff _ _).mpr <| by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : R)) (N : R)) b

-- A property of the `j`-map which is local on the target can be checked over `R[1/3]` and `R[1/4]`.
private theorem toJLine_mem_of_localization {W : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget W] (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom)
    (h : ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ C' : CoarseModuliData (P.restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (N : R)))))),
      IsAffineHom C'.structureMap → W C'.toJLine) : W C.toJLine := by
  let φ (N : ℕ) := algebraMap R (Localization.Away (N : R))
  let j (N : ℕ) := Spec.map (CommRingCat.ofHom (φ N))
  have hopen (N : ℕ) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (mapRingHom (φ N)))) :=
    MorphismProperty.of_isPullback
      (isPullback_SpecMap_polynomial R (Localization.Away (N : R))).flip
      (inferInstanceAs (IsOpenImmersion (j N)))
  -- the images of `Spec R[1/3]` and `Spec R[1/4]` cover `Spec R`, and their preimages in the affine
  -- line over `R` are the affine lines over `R[1/3]` and `R[1/4]`
  have hbase : (j 3).opensRange ⊔ (j 4).opensRange = ⊤ :=
    Spec.opensRange_sup_opensRange_eq_top_of_isCoprime ⟨-1, 1, by push_cast; ring⟩
  have hrange (N : ℕ) := Scheme.preimage_opensRange_of_isPullback
    (isPullback_SpecMap_polynomial R (Localization.Away (N : R))).flip
  have hcover : (Spec.map (CommRingCat.ofHom (mapRingHom (φ 3)))).opensRange ⊔
      (Spec.map (CommRingCat.ofHom (mapRingHom (φ 4)))).opensRange = ⊤ := by
    rw [← hrange, ← hrange, ← Scheme.Hom.preimage_sup, hbase, Scheme.Hom.preimage_top]
  -- glue coarse moduli schemes over `R[1/3]` and `R[1/4]`, and compare the result with `C`
  obtain ⟨C₁, a₁, l₁⟩ := ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero le_rfl
    (natCast_residueField_localizationAway_ne_zero 3) (D.restrict (j 3)) (hD.restrict _)
  obtain ⟨C₂, a₂, l₂⟩ := ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero (by norm_num)
    (natCast_residueField_localizationAway_ne_zero 4) (D.restrict (j 4)) (hD.restrict _)
  obtain ⟨C₀, ι₁, ι₂, e₁, e₂, h₁, h₂⟩ := exists_isPullback_of_isOpenImmersion (j 3) (j 4)
    hbase C₁ C₂ l₁ l₂
  rw [← C.map_toJLine C₀ (𝟙 P), ← Iso.refl_hom, ← mapIso_hom]
  exact (W.cancel_left_of_respectsIso _ _).mpr <|
    (IsZariskiLocalAtTarget.iff_of_isPullback_of_isPullback (C₀.isPullback_toJLine _ C₁ e₁ h₁)
      (C₀.isPullback_toJLine _ C₂ e₂ h₂) hcover).mpr
        ⟨h 3 (.inl rfl) C₁ a₁, h 4 (.inr rfl) C₂ a₂⟩

-- The common argument for integral and for finite morphisms: `desc` is descent of the property `W`
-- from a scheme `V` to an affine scheme `Y` whose functions form a subring of those of `V`.
private theorem toJLine_mem {W : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget W]
    [W.IsStableUnderComposition] (hfin : @IsFinite ≤ W) (haff : W ≤ @IsAffineHom)
    (D : P.RelRepData) (hD : D.HasProperty W)
    (desc : ∀ (N : ℕ) {V Y : Scheme.{u}} (q : V ⟶ Y)
      (g : Y ⟶ Spec (.of (Localization.Away (N : R))[X])), IsAffine Y →
      Function.Injective q.appTop → W (q ≫ g) → W g) : W C.toJLine := by
  refine C.toJLine_mem_of_localization D
    (D.hasProperty_iff.mpr fun X ↦ haff _ (D.hasProperty_iff.mp hD X)) fun N hN C' hC' ↦ ?_
  have hu : IsUnit (N : Localization.Away (N : R)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : R)) (N : R)
  have hres := natCast_residueField_localizationAway_ne_zero (R := R) N
  have key {Q : ModuliProblem (Spec (.of (Localization.Away (N : R))))} {E : Q.RelRepData}
      {U : EllObj (Spec (.of (Localization.Away (N : R))))} (r : Q.RepresentableBy U)
      (he : E.HasProperty @Etale) (hs : E.HasProperty @Surjective)
      (hU : IsFinite (U.curve.toJLine U.structureMap)) : W C'.toJLine := by
    obtain ⟨V, q, _, hq⟩ := C'.exists_epi_comp_toJLine_mem (D.restrict _) E r (hD.restrict _)
      (hfin _ _ _ hU) he hs
    exact desc N q _ (isAffine_of_isAffineHom C'.structureMap) q.appTop_injective_of_epi hq
  obtain rfl | rfl := hN
  · exact key (ModuliProblem.gammaNaiveThreeRepresentableBy _)
      ModuliProblem.hasProperty_etale_gammaNaiveRelRepData
      (ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData hres)
      (EllObj.isFinite_toJLine_universalLevelThree (by exact_mod_cast hu))
  · refine key (ModuliProblem.gammaOneNaiveRepresentableBy le_rfl)
      (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hres)
      (ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData hres)
      (EllObj.isFinite_toJLine_yOne_four ((isUnit_pow_iff two_ne_zero).mp ?_))
    convert hu using 1
    norm_num

/-- **Coarse moduli schemes are integral over the `j`-line.** Let `𝒫` be a relatively representable
moduli problem which is integral over `Ell/R`, for any ring `R`. Then the `j`-map
`M(𝒫) ⟶ Spec R[X]` of its coarse moduli scheme is integral. -/
theorem isIntegralHom_toJLine (D : P.RelRepData) (hD : D.HasProperty @IsIntegralHom) :
    IsIntegralHom C.toJLine :=
  C.toJLine_mem (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ ↦ inferInstance) D hD
    fun _ _ _ q g _ hq _ ↦ .of_comp_of_appTop_injective q g hq

/-- **Coarse moduli schemes are finite over the `j`-line** (Katz–Mazur 8.2.2). Let `R` be a
noetherian ring and let `𝒫` be a relatively representable moduli problem which is finite over
`Ell/R`. Then the `j`-map `M(𝒫) ⟶ Spec R[X]` of its coarse moduli scheme is finite. -/
theorem isFinite_toJLine [IsNoetherianRing R] (D : P.RelRepData) (hD : D.HasProperty @IsFinite) :
    IsFinite C.toJLine := by
  refine C.toJLine_mem le_rfl (fun _ _ _ _ ↦ inferInstance) D hD fun N _ _ q g _ hq h ↦ ?_
  have : IsNoetherianRing (Localization.Away (N : R)) :=
    IsLocalization.isNoetherianRing (.powers (N : R)) _ inferInstance
  have : IsNoetherianRing Γ(Spec (.of (Localization.Away (N : R))[X]), ⊤) :=
    isNoetherianRing_of_ringEquiv _
      (Scheme.ΓSpecIso (.of (Localization.Away (N : R))[X])).symm.commRingCatIsoToRingEquiv
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)] at h ⊢
  refine ⟨inferInstance, .of_comp_finite_of_injective (g := q.appTop.hom) hq ?_⟩
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop]
  exact h.2

end CoarseModuliData

/-- **Fine moduli schemes are finite over the `j`-line.** Let `R` be a ring, not necessarily
noetherian, and let `𝒫` be a relatively representable moduli problem which is finite over `Ell/R`
and represented by an elliptic curve `V`. Then the morphism from the base of `V` to `Spec R[X]`
given by the `j`-invariant is finite. -/
theorem ModuliProblem.isFinite_toJLine_of_representableBy {R : Type u} [CommRing R]
    {P : ModuliProblem (Spec (.of R))} {V : EllObj (Spec (.of R))} (r : P.RepresentableBy V)
    (D : P.RelRepData) (hD : D.HasProperty @IsFinite) :
    IsFinite (V.curve.toJLine V.structureMap) := by
  have : LocallyOfFiniteType V.structureMap := D.locallyOfFiniteType_structureMap
    (D.hasProperty_iff.mpr fun X ↦ have := D.hasProperty_iff.mp hD X; inferInstance) r
  have : IsIntegralHom (V.curve.toJLine V.structureMap) := by
    rw [← CoarseModuliData.ofRepresentableBy_toJLine r]
    exact (CoarseModuliData.ofRepresentableBy r).isIntegralHom_toJLine D <|
      D.hasProperty_iff.mpr fun X ↦ have := D.hasProperty_iff.mp hD X; inferInstance
  exact V.curve.isFinite_toJLine_of_isIntegralHom V.structureMap

end TauCeti.AlgebraicGeometry
