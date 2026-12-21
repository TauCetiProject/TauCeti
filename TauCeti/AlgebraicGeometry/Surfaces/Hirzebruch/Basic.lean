/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Hirzebruch surfaces as projective bundles over the projective line

For a commutative ring `R` and a natural number `n`, the **Hirzebruch surface** `F_n` over `R` is
the projective bundle

`F_n = ℙ(𝒪_{ℙ¹} ⊕ 𝒪_{ℙ¹}(n)) ⟶ ℙ¹_R`

in the quotient convention of `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`.
This file constructs `hirzebruchSurface R n` and establishes its basic structural properties:

* `hirzebruchSurface.projection R n : F_n ⟶ ℙ¹_R` is proper and smooth of relative dimension one.
* `F_n` is projective and smooth of relative dimension two over `Spec R`.
* `hirzebruchSurface.twistingSheaf R n m` is the relative twisting sheaf `𝒪(m)` on `F_n`.
  Its degree-one member is relatively ample over `ℙ¹_R`.
* `hirzebruchSurface.fiberClass R n` is the pullback `f = π^* [𝒪_{ℙ¹}(1)]` of the fibre class,
  and `hirzebruchSurface.negativeSectionClass R n` is `s = [𝒪(1)] - n f`.
* `hirzebruchSurface.zeroSection R n` and `hirzebruchSurface.infinitySection R n` are the two
  canonical sections of the projection. Both are closed immersions given by the coordinate
  projections `𝒪 ⊕ 𝒪(n) ↠ 𝒪` and `𝒪 ⊕ 𝒪(n) ↠ 𝒪(n)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 2.
* C. Liedtke, *Algebraic surfaces in positive characteristic*, §4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.hirzebruchSurface

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "ℒ" => fun m : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 m) inferInstance :
    InvertibleSheaf (projectiveLine R))

/-- The rank-two vector bundle `𝒪(0) ⊕ 𝒪(n)` on `ℙ¹_R` whose projective bundle is the
Hirzebruch surface `F_n`. -/
def bundle : FiniteLocallyFreeSheaf.FixedRank (projectiveLine R) 2 :=
  ((InvertibleSheaf.toFixedRankOne _).obj (ℒ 0)).biprod
    ((InvertibleSheaf.toFixedRankOne _).obj (ℒ (n : ℤ)))

/-- The Hirzebruch bundle is the direct sum of the two indicated twisting sheaves. -/
theorem bundle_def :
    bundle R n = ((InvertibleSheaf.toFixedRankOne _).obj (ℒ 0)).biprod
      ((InvertibleSheaf.toFixedRankOne _).obj (ℒ (n : ℤ))) :=
  (rfl)

/-- The isomorphism identifying the underlying sheaf of `bundle R n` with the direct sum
`𝒪(0) ⊞ 𝒪(n)` on `ℙ¹_R`. -/
def bundleObjIso :
    (bundle R n).obj.obj ≅ Proj.twistingSheaf 𝒜 0 ⊞ Proj.twistingSheaf 𝒜 (n : ℤ) :=
  FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _ ≪≫
    biprod.mapIso (eqToIso (by simp)) (eqToIso (by simp))

private abbrev bundleQC : QuasicoherentSheaf (projectiveLine R) :=
  ⟨(bundle R n).obj.obj, inferInstance⟩

end TauCeti.AlgebraicGeometry.hirzebruchSurface

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The **Hirzebruch surface** `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a commutative ring `R`, defined as the
projective bundle of `hirzebruchSurface.bundle R n` over `ℙ¹_R` in the quotient convention. -/
abbrev hirzebruchSurface : Scheme.{u} :=
  projectiveBundle (projectiveLine R) (hirzebruchSurface.bundle R n).obj.obj

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.hirzebruchSurface

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "ℒ" => fun m : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 m) inferInstance :
    InvertibleSheaf (projectiveLine R))

/-- The ruling projection `π : F_n ⟶ ℙ¹_R` of the Hirzebruch surface. -/
def projection : hirzebruchSurface R n ⟶ projectiveLine R :=
  projectiveBundle.projection (projectiveLine R) (bundle R n).obj.obj

/-- Unfolding lemma for `projection`. -/
theorem projection_def :
    projection R n =
      projectiveBundle.projection (projectiveLine R) (bundle R n).obj.obj :=
  (rfl)

/-- The structure morphism of `F_n` over `Spec R`, given by the ruling projection followed by
`ℙ¹_R ⟶ Spec R`. -/
instance instOver : (hirzebruchSurface R n).Over (Spec (.of R)) :=
  ⟨projection R n ≫ (projectiveLine R ↘ Spec (.of R))⟩

/-- The structure morphism of `F_n` over `Spec R` factors through `projection`. -/
theorem over_eq :
    hirzebruchSurface R n ↘ Spec (.of R) =
      projection R n ≫ (projectiveLine R ↘ Spec (.of R)) :=
  (rfl)

/-- The ruling projection `F_n ⟶ ℙ¹_R` is a morphism over `Spec R`. -/
instance isOver_projection : (projection R n).IsOver (Spec (.of R)) :=
  ⟨(rfl)⟩

/-- The ruling projection `F_n ⟶ ℙ¹_R` is proper. -/
instance isProper_projection : IsProper (projection R n) := by
  rw [projection_def]
  exact projectiveBundle.isProper_projection (bundle R n).obj.obj

/-- The ruling projection `F_n ⟶ ℙ¹_R` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_projection :
    SmoothOfRelativeDimension 1 (projection R n) := by
  rw [projection_def]
  exact projectiveBundle.smoothOfRelativeDimension_projection (d := 1) (bundle R n)

/-- The Hirzebruch surface `F_n` is smooth of relative dimension two over `Spec R`. -/
instance smoothOfRelativeDimension :
    SmoothOfRelativeDimension 2 (hirzebruchSurface R n ↘ Spec (.of R)) := by
  rw [over_eq]
  exact inferInstanceAs
    (SmoothOfRelativeDimension (1 + 1)
      (projection R n ≫ (projectiveLine R ↘ Spec (.of R))))

/-- The relative twisting sheaf `𝒪(m)` on the Hirzebruch surface `F_n`. -/
def twistingSheaf (m : ℤ) : InvertibleSheaf (hirzebruchSurface R n) :=
  projectiveBundle.twistingSheaf (projectiveLine R) (bundle R n).obj.obj m

/-- Unfolding lemma for `twistingSheaf`. -/
theorem twistingSheaf_def (m : ℤ) :
    twistingSheaf R n m =
      projectiveBundle.twistingSheaf (projectiveLine R) (bundle R n).obj.obj m :=
  (rfl)

/-- The degree-one twisting sheaf of the Hirzebruch surface is ample relative to the ruling. -/
theorem isRelativelyAmple_twistingSheaf_one :
    (LineBundleClass.mk (twistingSheaf R n 1)).IsRelativelyAmple (projection R n) := by
  rw [twistingSheaf_def, projection_def]
  exact projectiveBundle.isRelativelyAmple_twistingSheaf _ _ zero_lt_one

/-- The Hirzebruch surface `F_n` is projective over `Spec R`. -/
instance isProjectiveOver : (hirzebruchSurface R n).IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isRelativelyAmple R (projection R n)
    (isRelativelyAmple_twistingSheaf_one R n)

/-- The fibre class `f = π^* [𝒪_{ℙ¹}(1)]` in `Pic(F_n)`. -/
def fiberClass : LineBundleClass (hirzebruchSurface R n) :=
  LineBundleClass.pullback (projection R n) (projectiveLine.twistingSheafClass R 1)

/-- Unfolding lemma for `fiberClass`. -/
theorem fiberClass_def :
    fiberClass R n =
      LineBundleClass.pullback (projection R n)
        (projectiveLine.twistingSheafClass R 1) :=
  (rfl)

/-- The negative section class `s = [𝒪(1)] · f⁻¹ ^ n` in `Pic(F_n)` (written additively,
`s = [𝒪(1)] - n f`), whose pullback along the zero section is `𝒪(-n)`. -/
def negativeSectionClass : LineBundleClass (hirzebruchSurface R n) :=
  LineBundleClass.mk (twistingSheaf R n 1) * (fiberClass R n)⁻¹ ^ n

/-- Unfolding lemma for `negativeSectionClass`. -/
theorem negativeSectionClass_def :
    negativeSectionClass R n =
      LineBundleClass.mk (twistingSheaf R n 1) * (fiberClass R n)⁻¹ ^ n :=
  (rfl)

/-- The first projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(0)` on `ℙ¹_R`, defining the negative section `σ₀`. -/
def zeroQuotient :
    (bundle R n).obj.obj ⟶ (ℒ 0).obj :=
  (bundleObjIso R n).hom ≫ biprod.fst

/-- The second projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)` on `ℙ¹_R`, defining the positive section `σ_∞`. -/
def infinityQuotient :
    (bundle R n).obj.obj ⟶ (ℒ (n : ℤ)).obj :=
  (bundleObjIso R n).hom ≫ biprod.snd

/-- In direct sum coordinates, the zero section quotient is the first projection. -/
theorem zeroQuotient_def : zeroQuotient R n = (bundleObjIso R n).hom ≫ biprod.fst := (rfl)

/-- In direct sum coordinates, the infinity section quotient is the second projection. -/
theorem infinityQuotient_def : infinityQuotient R n = (bundleObjIso R n).hom ≫ biprod.snd := (rfl)

instance epi_zeroQuotient : Epi (zeroQuotient R n) := by
  rw [zeroQuotient_def]
  exact epi_comp _ _

instance epi_infinityQuotient : Epi (infinityQuotient R n) := by
  rw [infinityQuotient_def]
  exact epi_comp _ _

/-- The canonical section `σ₀ : ℙ¹_R ⟶ F_n` induced by the projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(0)`. -/
def zeroSection : projectiveLine R ⟶ hirzebruchSurface R n :=
  @projectiveBundle.sectionOfQuotient (projectiveLine R) (bundleQC R n)
    (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)

/-- The canonical section `σ_∞ : ℙ¹_R ⟶ F_n` induced by the projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)`. -/
def infinitySection : projectiveLine R ⟶ hirzebruchSurface R n :=
  @projectiveBundle.sectionOfQuotient (projectiveLine R) (bundleQC R n)
    (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)

/-- The zero section is the projective bundle section of `zeroQuotient`. -/
theorem zeroSection_def : zeroSection R n =
    @projectiveBundle.sectionOfQuotient (projectiveLine R) ⟨(bundle R n).obj.obj, inferInstance⟩
      (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n) :=
  (rfl)

/-- The infinity section is the projective bundle section of `infinityQuotient`. -/
theorem infinitySection_def : infinitySection R n =
    @projectiveBundle.sectionOfQuotient (projectiveLine R) ⟨(bundle R n).obj.obj, inferInstance⟩
      (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n) :=
  (rfl)

/-- The zero section `σ₀` is a section of the ruling projection. -/
@[reassoc (attr := simp)]
theorem zeroSection_projection :
    zeroSection R n ≫ projection R n = 𝟙 (projectiveLine R) := by
  rw [zeroSection_def, projection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R) (bundleQC R n)
    (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)

/-- The infinity section `σ_∞` is a section of the ruling projection. -/
@[reassoc (attr := simp)]
theorem infinitySection_projection :
    infinitySection R n ≫ projection R n = 𝟙 (projectiveLine R) := by
  rw [infinitySection_def, projection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R) (bundleQC R n)
    (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)

/-- The zero section `σ₀` is a closed immersion. -/
instance isClosedImmersion_zeroSection :
    IsClosedImmersion (zeroSection R n) :=
  (zeroSection R n).isClosedImmersion_of_comp_eq_id
    (zeroSection_projection R n)

/-- The infinity section `σ_∞` is a closed immersion. -/
instance isClosedImmersion_infinitySection :
    IsClosedImmersion (infinitySection R n) :=
  (infinitySection R n).isClosedImmersion_of_comp_eq_id
    (infinitySection_projection R n)

/-- Pulling back `𝒪(1)` along `σ₀` gives `𝒪_{ℙ¹}(0)`. -/
@[simp]
theorem pullback_zeroSection_twistingSheaf_one :
    LineBundleClass.mk ((InvertibleSheaf.pullback (zeroSection R n)).obj
        (twistingSheaf R n 1)) =
      projectiveLine.twistingSheafClass R 0 := by
  rw [zeroSection, twistingSheaf_def,
    projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R) (bundleQC R n)
      (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)⟩

/-- Pulling back `𝒪(1)` along `σ_∞` gives `𝒪_{ℙ¹}(n)`. -/
@[simp]
theorem pullback_infinitySection_twistingSheaf_one :
    LineBundleClass.mk ((InvertibleSheaf.pullback (infinitySection R n)).obj
        (twistingSheaf R n 1)) =
      projectiveLine.twistingSheafClass R (n : ℤ) := by
  rw [infinitySection, twistingSheaf_def,
    projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R) (bundleQC R n)
      (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)⟩

/-- Pulling back `f` along `σ₀` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_zeroSection_fiberClass :
    LineBundleClass.pullback (zeroSection R n) (fiberClass R n) =
      projectiveLine.twistingSheafClass R 1 := by
  rw [fiberClass_def]
  exact LineBundleClass.pullback_pullback_of_comp_eq_id (zeroSection_projection R n) _

/-- Pulling back `f` along `σ_∞` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_infinitySection_fiberClass :
    LineBundleClass.pullback (infinitySection R n) (fiberClass R n) =
      projectiveLine.twistingSheafClass R 1 := by
  rw [fiberClass_def]
  exact LineBundleClass.pullback_pullback_of_comp_eq_id (infinitySection_projection R n) _

/-- Pulling back `s = [𝒪(1)] - n f` along `σ₀` gives `𝒪_{ℙ¹}(-n)`. -/
@[simp]
theorem pullback_zeroSection_negativeSectionClass :
    LineBundleClass.pullback (zeroSection R n) (negativeSectionClass R n) =
      projectiveLine.twistingSheafClass R (-(n : ℤ)) := by
  simp only [negativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_mk, pullback_zeroSection_twistingSheaf_one,
    pullback_zeroSection_fiberClass, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (-(n : ℤ)), zpow_zero, one_mul, inv_pow]
  rw [← zpow_natCast, zpow_neg]

/-- Pulling back `s = [𝒪(1)] - n f` along `σ_∞` gives the trivial class `𝒪_{ℙ¹}(0)`. -/
@[simp]
theorem pullback_infinitySection_negativeSectionClass :
    LineBundleClass.pullback (infinitySection R n) (negativeSectionClass R n) =
      projectiveLine.twistingSheafClass R 0 := by
  simp only [negativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_mk, pullback_infinitySection_twistingSheaf_one,
    pullback_infinitySection_fiberClass, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (n : ℤ),
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0, zpow_zero, inv_pow]
  rw [← zpow_natCast, mul_inv_cancel]

end TauCeti.AlgebraicGeometry.hirzebruchSurface
