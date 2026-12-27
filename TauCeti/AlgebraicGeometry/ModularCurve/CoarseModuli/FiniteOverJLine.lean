/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.JLine
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal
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

## Main definitions

* `TauCeti.AlgebraicGeometry.CoarseModuliData.toJLine`: the morphism from a coarse moduli scheme
  over `R` to `Spec R[X]` given by the `j`-invariant.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.epi_classify`: a level structure of which every other
  is fppf locally a pullback is classified by an epimorphism.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_toJLine`: the `j`-map is compatible with
  change of the ring `R`, when the coarse moduli scheme is.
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

/-- Suppose that every level structure is fppf locally a pullback of the level structure `s` on `V`.
Then the morphism from the base of `V` to the coarse moduli scheme which classifies `s` is an
epimorphism of schemes. -/
theorem epi_classify {B : Scheme.{u}} {P : ModuliProblem B} (C : CoarseModuliData P) {V : EllObj B}
    {s : P.obj (op V)}
    (cover : ∀ (X : EllObj B) (a : P.obj (op X)), ModuliProblem.IsFppfLocallyPullback s a) :
    Epi (C.classify V s) where
  left_cancellation φ ψ h := C.hom_ext fun X a ↦ congrFun₂
    (ModuliProblem.invariant_ext_of_isFppfLocallyPullback cover
      (t := fun X a ↦ C.classify X a ≫ φ) (u := fun X a ↦ C.classify X a ≫ ψ)
      (by simp) (by simp) h) X a

variable {R : Type u} [CommRing R] {P : ModuliProblem (Spec (.of R))} (C : CoarseModuliData P)

/-! ### The morphism to the `j`-line -/

private theorem base_comp_toJLine {X Y : EllObj (Spec (.of R))} (f : X ⟶ Y) :
    f.base ≫ Y.curve.toJLine Y.structureMap = X.curve.toJLine X.structureMap := by
  rw [EllipticCurveGeom.comp_toJLine _ f.isPullback, f.base_structureMap]

/-- **The `j`-map of a coarse moduli scheme** over a ring `R`: the morphism to the affine line
`Spec R[X]` over `R` which sends the point classifying a level structure on an elliptic curve to the
`j`-invariant of the curve. -/
noncomputable def toJLine : C.M ⟶ Spec (.of R[X]) :=
  C.desc (fun X _ ↦ X.curve.toJLine X.structureMap) fun f _ ↦ (base_comp_toJLine f).symm

/-- The defining property of `toJLine`: on the base of an elliptic curve with level structure it is
the `j`-invariant of the curve. -/
@[reassoc (attr := simp)]
theorem classify_toJLine (X : EllObj (Spec (.of R))) (α : P.obj (op X)) :
    C.classify X α ≫ C.toJLine = X.curve.toJLine X.structureMap :=
  C.classify_desc _ (fun f _ ↦ (base_comp_toJLine f).symm) X α

/-- The `j`-map is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem toJLine_comp_SpecMap_C :
    C.toJLine ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) = C.structureMap :=
  C.hom_ext fun X α ↦ by simp

/-- The morphisms of coarse moduli schemes induced by morphisms of moduli problems are morphisms
over the `j`-line. -/
@[reassoc (attr := simp)]
theorem map_toJLine {P' : ModuliProblem (Spec (.of R))} (C' : CoarseModuliData P') (φ : P ⟶ P') :
    C.map C' φ ≫ C'.toJLine = C.toJLine :=
  C.hom_ext fun X α ↦ by simp

/-- The `j`-map of a fine moduli scheme is the `j`-map of its universal elliptic curve. -/
theorem ofRepresentableBy_toJLine {V : EllObj (Spec (.of R))} (r : P.RepresentableBy V) :
    (ofRepresentableBy r).toJLine = V.curve.toJLine V.structureMap := by
  have h := (ofRepresentableBy r).classify_toJLine V (r.homEquiv (𝟙 V))
  rw [ofRepresentableBy_classify_homEquiv_id] at h
  exact (Category.id_comp _).symm.trans h

/-- **The `j`-map commutes with change of the base ring.** Let `φ : R →+* R'` be a ring homomorphism
such that a coarse moduli scheme `C'` for the restriction of `P` to `Ell/R'` is the base change of
`C`, compatibly with the classifying morphisms. Then the `j`-map of `C'` is the base change of the
`j`-map of `C` along `Spec R'[X] ⟶ Spec R[X]`. -/
theorem isPullback_toJLine {R' : Type u} [CommRing R'] (φ : R →+* R')
    (C' : CoarseModuliData (P.restrict (Spec.map (CommRingCat.ofHom φ)))) {ι : C'.M ⟶ C.M}
    (h : IsPullback ι C'.structureMap C.structureMap (Spec.map (CommRingCat.ofHom φ)))
    (hι : ∀ X α, C'.classify X α ≫ ι = C.classify ((EllObj.map _).obj X) α) :
    IsPullback ι C'.toJLine C.toJLine (Spec.map (CommRingCat.ofHom (mapRingHom φ))) := by
  algebraize [φ]
  refine .of_bot (by simpa using h) (C'.hom_ext fun X α ↦ ?_) (isPullback_SpecMap_polynomial R R')
  rw [reassoc_of% hι]
  refine (C.classify_toJLine ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X) α).trans ?_
  rw [classify_toJLine_assoc, EllipticCurveGeom.toJLine_comp_SpecMap_mapRingHom]
  -- `(EllObj.map p).obj X` is by definition `X` with its structure morphism composed with `p`
  rfl

/-! ### Finiteness over the `j`-line -/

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
  rw [classify_toJLine, ← base_comp_toJLine (U.baseChangeFunctorHom (D.rep U)),
    EllObj.baseChangeFunctorHom_base]
  exact W.comp_mem _ _ (D.hasProperty_iff.mp hD U) hU

-- The spectra of `R[1/3]` and `R[1/4]` cover `Spec R`.
private theorem opensRange_sup_opensRange_eq_top :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ((3 : ℕ) : R))))).opensRange ⊔
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ((4 : ℕ) : R))))).opensRange =
        ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_contra h
  rw [TopologicalSpace.Opens.mem_sup, not_or] at h
  have hx (r : R) (hr : x ∉ (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away r)))).opensRange) : r ∈ x.asIdeal := by
    by_contra hx
    exact hr ((PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hx)
  refine x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  convert x.asIdeal.sub_mem (hx _ h.2) (hx _ h.1) using 1
  push_cast
  ring

-- The preimage in the affine line over `R` of the image of `Spec R'` is the affine line over `R'`.
private theorem opensRange_SpecMap_mapRingHom (R' : Type u) [CommRing R'] [Algebra R R']
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R R')))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R R'))))] :
    (Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R R')))).opensRange =
      Spec.map (CommRingCat.ofHom (algebraMap R R[X])) ⁻¹ᵁ
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))).opensRange := by
  have h := isPullback_SpecMap_polynomial R R'
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, ← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    h.isoPullback.hom.surjective.range_comp]
  exact Scheme.Pullback.range_fst _ _

-- A property of the `j`-map which is local on the target can be checked over `R[1/3]` and `R[1/4]`.
private theorem toJLine_mem_of_localization {W : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget W] (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom)
    (h : ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ C' : CoarseModuliData (P.restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (N : R)))))),
      IsAffineHom C'.structureMap → W C'.toJLine) : W C.toJLine := by
  let φ (N : ℕ) := algebraMap R (Localization.Away (N : R))
  let j (N : ℕ) := Spec.map (CommRingCat.ofHom (φ N))
  have hN (N : ℕ) : ∀ b : Spec (.of (Localization.Away (N : R))),
      (N : (Spec (.of (Localization.Away (N : R)))).residueField b) ≠ 0 :=
    (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp
      ((Scheme.isInvertibleOn_Spec_iff _ _).mpr <| by
        simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : R)) (N : R))
  have hopen (N : ℕ) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (mapRingHom (φ N)))) :=
    MorphismProperty.of_isPullback
      (isPullback_SpecMap_polynomial R (Localization.Away (N : R))).flip
      (inferInstanceAs (IsOpenImmersion (j N)))
  have hcover : (Spec.map (CommRingCat.ofHom (mapRingHom (φ 3)))).opensRange ⊔
      (Spec.map (CommRingCat.ofHom (mapRingHom (φ 4)))).opensRange = ⊤ := by
    rw [opensRange_SpecMap_mapRingHom, opensRange_SpecMap_mapRingHom, ← Scheme.Hom.preimage_sup,
      opensRange_sup_opensRange_eq_top, Scheme.Hom.preimage_top]
  -- glue coarse moduli schemes over `R[1/3]` and `R[1/4]`, and compare the result with `C`
  obtain ⟨C₁, a₁, l₁⟩ := ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero le_rfl (hN 3)
    (D.restrict (j 3)) (hD.restrict _)
  obtain ⟨C₂, a₂, l₂⟩ := ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero (by norm_num)
    (hN 4) (D.restrict (j 4)) (hD.restrict _)
  obtain ⟨C₀, ι₁, ι₂, e₁, e₂, h₁, h₂⟩ := exists_isPullback_of_isOpenImmersion (j 3) (j 4)
    opensRange_sup_opensRange_eq_top C₁ C₂ l₁ l₂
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
  have hres := (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp
    ((Scheme.isInvertibleOn_Spec_iff N (.of (Localization.Away (N : R)))).mpr hu)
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
