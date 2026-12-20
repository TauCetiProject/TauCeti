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

* `hirzebruchProjection R n : F_n ⟶ ℙ¹_R` is proper and smooth of relative dimension one;
* `F_n` is projective and smooth of relative dimension two over `Spec R`;
* `hirzebruchTwistingSheaf R n m` is the relative twisting sheaf `𝒪(m)` on `F_n`, with `𝒪(1)`
  relatively ample over `ℙ¹_R`;
* `hirzebruchFibreClass R n` is the pullback `f = π^* [𝒪_{ℙ¹}(1)]` of the fibre class, and
  `hirzebruchNegativeSectionClass R n` is `s = [𝒪(1)] - n f`;
* `hirzebruchSectionZero R n` and `hirzebruchSectionInf R n` are the two canonical sections
  `ℙ¹_R ⟶ F_n` given by the two coordinate projections `𝒪 ⊕ 𝒪(n) ↠ 𝒪` and `𝒪 ⊕ 𝒪(n) ↠ 𝒪(n)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 2.
* C. Liedtke, *Algebraic surfaces in positive characteristic*, §4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "ℒ" => fun m : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 m) inferInstance :
    InvertibleSheaf (projectiveLine R))

/-- The rank-two vector bundle `𝒪(0) ⊕ 𝒪(n)` on `ℙ¹_R` whose projective bundle is the
Hirzebruch surface `F_n`. -/
def hirzebruchBundle : FiniteLocallyFreeSheaf.FixedRank (projectiveLine R) 2 :=
  ((InvertibleSheaf.toFixedRankOne _).obj (ℒ 0)).biprod
    ((InvertibleSheaf.toFixedRankOne _).obj (ℒ (n : ℤ)))

/-- The isomorphism identifying the underlying sheaf of `hirzebruchBundle R n` with the direct sum
`𝒪(0) ⊞ 𝒪(n)` on `ℙ¹_R`. -/
def hirzebruchBundleObjIso :
    (hirzebruchBundle R n).obj.obj ≅ Proj.twistingSheaf 𝒜 0 ⊞ Proj.twistingSheaf 𝒜 (n : ℤ) :=
  FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _ ≪≫
    biprod.mapIso (eqToIso (by simp)) (eqToIso (by simp))

private abbrev hirzebruchQC : QuasicoherentSheaf (projectiveLine R) :=
  ⟨(hirzebruchBundle R n).obj.obj, inferInstance⟩

/-- The **Hirzebruch surface** `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a commutative ring `R`, defined as the
projective bundle of `hirzebruchBundle R n` over `ℙ¹_R` in the quotient convention. -/
abbrev hirzebruchSurface : Scheme.{u} :=
  projectiveBundle (projectiveLine R) (hirzebruchBundle R n).obj.obj

/-- Unfolding lemma for `hirzebruchSurface`. -/
theorem hirzebruchSurface_def :
    hirzebruchSurface R n = projectiveBundle (projectiveLine R) (hirzebruchBundle R n).obj.obj :=
  (rfl)

/-- The ruling projection `π : F_n ⟶ ℙ¹_R` of the Hirzebruch surface. -/
@[expose]
def hirzebruchProjection : hirzebruchSurface R n ⟶ projectiveLine R :=
  projectiveBundle.projection (projectiveLine R) (hirzebruchBundle R n).obj.obj

/-- Unfolding lemma for `hirzebruchProjection`. -/
theorem hirzebruchProjection_def :
    hirzebruchProjection R n =
      projectiveBundle.projection (projectiveLine R) (hirzebruchBundle R n).obj.obj :=
  (rfl)

/-- The structure morphism of `F_n` over `Spec R`, given by the ruling projection followed by
`ℙ¹_R ⟶ Spec R`. -/
instance hirzebruchSurfaceOver : (hirzebruchSurface R n).Over (Spec (.of R)) :=
  ⟨hirzebruchProjection R n ≫ (projectiveLine R ↘ Spec (.of R))⟩

/-- The structure morphism of `F_n` over `Spec R` factors through `hirzebruchProjection`. -/
theorem hirzebruchSurface_over :
    hirzebruchSurface R n ↘ Spec (.of R) =
      hirzebruchProjection R n ≫ (projectiveLine R ↘ Spec (.of R)) :=
  (rfl)

/-- The ruling projection `F_n ⟶ ℙ¹_R` is a morphism over `Spec R`. -/
instance isOver_hirzebruchProjection : (hirzebruchProjection R n).IsOver (Spec (.of R)) :=
  ⟨(rfl)⟩

/-- The ruling projection `F_n ⟶ ℙ¹_R` is proper. -/
instance isProper_hirzebruchProjection : IsProper (hirzebruchProjection R n) := by
  rw [hirzebruchProjection_def]
  exact projectiveBundle.isProper_projection (hirzebruchBundle R n).obj.obj

/-- The ruling projection `F_n ⟶ ℙ¹_R` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_hirzebruchProjection :
    SmoothOfRelativeDimension 1 (hirzebruchProjection R n) := by
  rw [hirzebruchProjection_def]
  exact projectiveBundle.smoothOfRelativeDimension_projection (d := 1) (hirzebruchBundle R n)

/-- The Hirzebruch surface `F_n` is smooth of relative dimension two over `Spec R`. -/
instance smoothOfRelativeDimension_hirzebruchSurface :
    SmoothOfRelativeDimension 2 (hirzebruchSurface R n ↘ Spec (.of R)) := by
  rw [hirzebruchSurface_over]
  exact inferInstanceAs
    (SmoothOfRelativeDimension (1 + 1)
      (hirzebruchProjection R n ≫ (projectiveLine R ↘ Spec (.of R))))

/-- The Hirzebruch surface `F_n` is projective over `Spec R`. -/
instance isProjectiveOver_hirzebruchSurface : (hirzebruchSurface R n).IsProjectiveOver R := by
  have hrel : (LineBundleClass.mk
      (projectiveBundle.twistingSheaf (projectiveLine R) (hirzebruchBundle R n).obj.obj 1))
      |>.IsRelativelyAmple (hirzebruchProjection R n) := by
    rw [hirzebruchProjection_def]
    exact projectiveBundle.isRelativelyAmple_twistingSheaf _ _ zero_lt_one
  exact Scheme.IsProjectiveOver.of_isRelativelyAmple R (hirzebruchProjection R n) hrel

/-- The relative twisting sheaf `𝒪(m)` on the Hirzebruch surface `F_n`. -/
def hirzebruchTwistingSheaf (m : ℤ) : InvertibleSheaf (hirzebruchSurface R n) :=
  projectiveBundle.twistingSheaf (projectiveLine R) (hirzebruchBundle R n).obj.obj m

/-- Unfolding lemma for `hirzebruchTwistingSheaf`. -/
theorem hirzebruchTwistingSheaf_def (m : ℤ) :
    hirzebruchTwistingSheaf R n m =
      projectiveBundle.twistingSheaf (projectiveLine R) (hirzebruchBundle R n).obj.obj m :=
  (rfl)

/-- In `Pic(F_n)`, the class of `𝒪(m)` is the `m`-th power of the class of `𝒪(1)`. -/
theorem mk_hirzebruchTwistingSheaf (m : ℤ) :
    LineBundleClass.mk (hirzebruchTwistingSheaf R n m) =
      LineBundleClass.mk (hirzebruchTwistingSheaf R n 1) ^ m := by
  rw [hirzebruchTwistingSheaf_def, hirzebruchTwistingSheaf_def]
  exact projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow _ _ m

/-- The fibre class `f = π^* [𝒪_{ℙ¹}(1)]` in `Pic(F_n)`. -/
def hirzebruchFibreClass : LineBundleClass (hirzebruchSurface R n) :=
  LineBundleClass.pullback (hirzebruchProjection R n) (projectiveLine.twistingSheafClass R 1)

/-- Unfolding lemma for `hirzebruchFibreClass`. -/
theorem hirzebruchFibreClass_def :
    hirzebruchFibreClass R n =
      LineBundleClass.pullback (hirzebruchProjection R n)
        (projectiveLine.twistingSheafClass R 1) :=
  (rfl)

/-- The negative section class `s = [𝒪(1)] · f⁻¹ ^ n` in `Pic(F_n)` (written additively,
`s = [𝒪(1)] - n f`), whose pullback along the zero section is `𝒪(-n)`. -/
def hirzebruchNegativeSectionClass : LineBundleClass (hirzebruchSurface R n) :=
  LineBundleClass.mk (hirzebruchTwistingSheaf R n 1) * (hirzebruchFibreClass R n)⁻¹ ^ n

/-- Unfolding lemma for `hirzebruchNegativeSectionClass`. -/
theorem hirzebruchNegativeSectionClass_def :
    hirzebruchNegativeSectionClass R n =
      LineBundleClass.mk (hirzebruchTwistingSheaf R n 1) * (hirzebruchFibreClass R n)⁻¹ ^ n :=
  (rfl)

/-- The first projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(0)` on `ℙ¹_R`, defining the negative section `σ₀`. -/
def hirzebruchQuotientZero :
    (hirzebruchBundle R n).obj.obj ⟶ (ℒ 0).obj :=
  (hirzebruchBundleObjIso R n).hom ≫ biprod.fst

/-- The second projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)` on `ℙ¹_R`, defining the positive section `σ_∞`. -/
def hirzebruchQuotientInf :
    (hirzebruchBundle R n).obj.obj ⟶ (ℒ (n : ℤ)).obj :=
  (hirzebruchBundleObjIso R n).hom ≫ biprod.snd

instance epi_hirzebruchQuotientZero : Epi (hirzebruchQuotientZero R n) := by
  unfold hirzebruchQuotientZero
  have : SplitEpi (biprod.fst : Proj.twistingSheaf 𝒜 0 ⊞ Proj.twistingSheaf 𝒜 (n : ℤ) ⟶ _) :=
    SplitEpi.mk biprod.inl biprod.inl_fst
  exact epi_comp _ _

instance epi_hirzebruchQuotientInf : Epi (hirzebruchQuotientInf R n) := by
  unfold hirzebruchQuotientInf
  have : SplitEpi (biprod.snd : Proj.twistingSheaf 𝒜 0 ⊞ Proj.twistingSheaf 𝒜 (n : ℤ) ⟶ _) :=
    SplitEpi.mk biprod.inr biprod.inr_snd
  exact epi_comp _ _

/-- The canonical section `σ₀ : ℙ¹_R ⟶ F_n` induced by the projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(0)`. -/
def hirzebruchSectionZero : projectiveLine R ⟶ hirzebruchSurface R n :=
  @projectiveBundle.sectionOfQuotient (projectiveLine R) (hirzebruchQC R n)
    (ℒ 0) (hirzebruchQuotientZero R n) (epi_hirzebruchQuotientZero R n)

/-- The canonical section `σ_∞ : ℙ¹_R ⟶ F_n` induced by the projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)`. -/
def hirzebruchSectionInf : projectiveLine R ⟶ hirzebruchSurface R n :=
  @projectiveBundle.sectionOfQuotient (projectiveLine R) (hirzebruchQC R n)
    (ℒ (n : ℤ)) (hirzebruchQuotientInf R n) (epi_hirzebruchQuotientInf R n)

@[reassoc (attr := simp)]
theorem hirzebruchSectionZero_projection :
    hirzebruchSectionZero R n ≫ hirzebruchProjection R n = 𝟙 (projectiveLine R) := by
  rw [hirzebruchSectionZero, hirzebruchProjection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R) (hirzebruchQC R n)
    (ℒ 0) (hirzebruchQuotientZero R n) (epi_hirzebruchQuotientZero R n)

@[reassoc (attr := simp)]
theorem hirzebruchSectionInf_projection :
    hirzebruchSectionInf R n ≫ hirzebruchProjection R n = 𝟙 (projectiveLine R) := by
  rw [hirzebruchSectionInf, hirzebruchProjection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R) (hirzebruchQC R n)
    (ℒ (n : ℤ)) (hirzebruchQuotientInf R n) (epi_hirzebruchQuotientInf R n)

instance isClosedImmersion_hirzebruchSectionZero :
    IsClosedImmersion (hirzebruchSectionZero R n) := by
  have h := @projectiveBundle.sectionOfQuotient_def (projectiveLine R) (hirzebruchQC R n)
    (ℒ 0) (hirzebruchQuotientZero R n) (epi_hirzebruchQuotientZero R n)
  rw [hirzebruchSectionZero, h]
  have := @projectiveBundle.isClosedImmersion_mapOfEpi (projectiveLine R) (hirzebruchQC R n)
    ⟨(ℒ 0).obj, inferInstance⟩ (hirzebruchQuotientZero R n) (epi_hirzebruchQuotientZero R n)
  infer_instance

instance isClosedImmersion_hirzebruchSectionInf :
    IsClosedImmersion (hirzebruchSectionInf R n) := by
  have h := @projectiveBundle.sectionOfQuotient_def (projectiveLine R) (hirzebruchQC R n)
    (ℒ (n : ℤ)) (hirzebruchQuotientInf R n) (epi_hirzebruchQuotientInf R n)
  rw [hirzebruchSectionInf, h]
  have := @projectiveBundle.isClosedImmersion_mapOfEpi (projectiveLine R) (hirzebruchQC R n)
    ⟨(ℒ (n : ℤ)).obj, inferInstance⟩ (hirzebruchQuotientInf R n) (epi_hirzebruchQuotientInf R n)
  infer_instance

/-- Pulling back `𝒪(1)` along `σ₀` gives `𝒪_{ℙ¹}(0)`. -/
theorem pullback_hirzebruchSectionZero_twistingSheaf_one :
    LineBundleClass.pullback (hirzebruchSectionZero R n)
        (LineBundleClass.mk (hirzebruchTwistingSheaf R n 1)) =
      projectiveLine.twistingSheafClass R 0 := by
  rw [hirzebruchSectionZero, hirzebruchTwistingSheaf_def, LineBundleClass.pullback_mk,
    projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R) (hirzebruchQC R n)
      (ℒ 0) (hirzebruchQuotientZero R n) (epi_hirzebruchQuotientZero R n)⟩

/-- Pulling back `𝒪(1)` along `σ_∞` gives `𝒪_{ℙ¹}(n)`. -/
theorem pullback_hirzebruchSectionInf_twistingSheaf_one :
    LineBundleClass.pullback (hirzebruchSectionInf R n)
        (LineBundleClass.mk (hirzebruchTwistingSheaf R n 1)) =
      projectiveLine.twistingSheafClass R (n : ℤ) := by
  rw [hirzebruchSectionInf, hirzebruchTwistingSheaf_def, LineBundleClass.pullback_mk,
    projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R) (hirzebruchQC R n)
      (ℒ (n : ℤ)) (hirzebruchQuotientInf R n) (epi_hirzebruchQuotientInf R n)⟩

/-- Pulling back `f` along `σ₀` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_hirzebruchSectionZero_fibreClass :
    LineBundleClass.pullback (hirzebruchSectionZero R n) (hirzebruchFibreClass R n) =
      projectiveLine.twistingSheafClass R 1 := by
  rw [hirzebruchFibreClass_def]
  exact LineBundleClass.pullback_pullback_of_comp_eq_id (hirzebruchSectionZero_projection R n) _

/-- Pulling back `f` along `σ_∞` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_hirzebruchSectionInf_fibreClass :
    LineBundleClass.pullback (hirzebruchSectionInf R n) (hirzebruchFibreClass R n) =
      projectiveLine.twistingSheafClass R 1 := by
  rw [hirzebruchFibreClass_def]
  exact LineBundleClass.pullback_pullback_of_comp_eq_id (hirzebruchSectionInf_projection R n) _

/-- Pulling back `s = [𝒪(1)] - n f` along `σ₀` gives `𝒪_{ℙ¹}(-n)`. -/
@[simp]
theorem pullback_hirzebruchSectionZero_negativeSectionClass :
    LineBundleClass.pullback (hirzebruchSectionZero R n) (hirzebruchNegativeSectionClass R n) =
      projectiveLine.twistingSheafClass R (-(n : ℤ)) := by
  rw [hirzebruchNegativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    pullback_hirzebruchSectionZero_twistingSheaf_one, pullback_hirzebruchSectionZero_fibreClass,
    projectiveLine.twistingSheafClass_eq_mk, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (-(n : ℤ)),
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 1, zpow_zero, one_mul, zpow_one,
    inv_pow, ← zpow_natCast, ← zpow_neg]

/-- Pulling back `s = [𝒪(1)] - n f` along `σ_∞` gives the trivial class `𝒪_{ℙ¹}(0)`. -/
@[simp]
theorem pullback_hirzebruchSectionInf_negativeSectionClass :
    LineBundleClass.pullback (hirzebruchSectionInf R n) (hirzebruchNegativeSectionClass R n) =
      projectiveLine.twistingSheafClass R 0 := by
  rw [hirzebruchNegativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    pullback_hirzebruchSectionInf_twistingSheaf_one, pullback_hirzebruchSectionInf_fibreClass,
    projectiveLine.twistingSheafClass_eq_mk, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (n : ℤ),
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 1, zpow_zero, zpow_one,
    inv_pow, ← zpow_natCast, mul_inv_cancel]

end TauCeti.AlgebraicGeometry
