/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectiveLine.Split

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
/-- The rank-two vector bundle `𝒪(0) ⊕ 𝒪(n)` on `ℙ¹_R` whose projective bundle is the
Hirzebruch surface `F_n`. -/
def bundle : FiniteLocallyFreeSheaf.FixedRank (projectiveLine R) 2 :=
  projectiveLine.split R 0 n

/-- The Hirzebruch bundle is the direct sum of the two indicated twisting sheaves. -/
theorem bundle_def :
    bundle R n = projectiveLine.split R 0 n :=
  (rfl)

/-- The isomorphism identifying the underlying sheaf of `bundle R n` with the direct sum
`𝒪(0) ⊞ 𝒪(n)` on `ℙ¹_R`. -/
def bundleObjIso :
    (bundle R n).obj.obj ≅ Proj.twistingSheaf 𝒜 0 ⊞ Proj.twistingSheaf 𝒜 (n : ℤ) :=
  projectiveLine.splitObjIso R 0 n

/-- The coordinate comparison specializes the split comparison to twists zero and `n`. -/
theorem bundleObjIso_eq :
    bundleObjIso R n =
      eqToIso (congrArg (fun E : FiniteLocallyFreeSheaf.FixedRank (projectiveLine R) 2 ↦
        E.obj.obj) (bundle_def R n)) ≪≫ projectiveLine.splitObjIso R 0 n := by
  exact (Iso.refl_trans (projectiveLine.splitObjIso R 0 n)).symm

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

/-- The class `s = [𝒪(1)] - n f` in additive notation, whose restriction to the zero section
is `𝒪(-n)`. Over a field the zero section has self-intersection `-n`, so for `n > 0` it
is called the negative section. -/
def negativeSectionClass : LineBundleClass (hirzebruchSurface R n) :=
  LineBundleClass.mk (twistingSheaf R n 1) * (fiberClass R n)⁻¹ ^ n

/-- Unfolding lemma for `negativeSectionClass`. -/
theorem negativeSectionClass_def :
    negativeSectionClass R n =
      LineBundleClass.mk (twistingSheaf R n 1) * (fiberClass R n)⁻¹ ^ n :=
  (rfl)

/-- The first projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(0)` on `ℙ¹_R`, defining the zero section `σ₀`. -/
def zeroQuotient :
    (bundle R n).obj.obj ⟶ (ℒ 0).obj :=
  (bundleObjIso R n).hom ≫ biprod.fst

/-- The second projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)` on `ℙ¹_R`, defining the infinity section `σ_∞`. -/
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
  @projectiveBundle.sectionOfQuotient (projectiveLine R)
    ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
    (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)

/-- The canonical section `σ_∞ : ℙ¹_R ⟶ F_n` induced by the projection `𝒪(0) ⊕ 𝒪(n) ↠ 𝒪(n)`. -/
def infinitySection : projectiveLine R ⟶ hirzebruchSurface R n :=
  @projectiveBundle.sectionOfQuotient (projectiveLine R)
    ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
    (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)

/-- The zero section is the projective bundle section of `zeroQuotient`. -/
theorem zeroSection_def : zeroSection R n =
    @projectiveBundle.sectionOfQuotient (projectiveLine R)
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
      (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n) :=
  (rfl)

/-- The infinity section is the projective bundle section of `infinityQuotient`. -/
theorem infinitySection_def : infinitySection R n =
    @projectiveBundle.sectionOfQuotient (projectiveLine R)
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
      (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n) :=
  (rfl)

/-- The zero section `σ₀` is a section of the ruling projection. -/
@[reassoc (attr := simp)]
theorem zeroSection_projection :
    zeroSection R n ≫ projection R n = 𝟙 (projectiveLine R) := by
  rw [zeroSection_def, projection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R)
    ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
    (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)

/-- The infinity section `σ_∞` is a section of the ruling projection. -/
@[reassoc (attr := simp)]
theorem infinitySection_projection :
    infinitySection R n ≫ projection R n = 𝟙 (projectiveLine R) := by
  rw [infinitySection_def, projection_def]
  exact @projectiveBundle.sectionOfQuotient_projection (projectiveLine R)
    ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
    (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)

/-- The zero section is a morphism over the base ring spectrum. -/
instance isOver_zeroSection : (zeroSection R n).IsOver (Spec (.of R)) :=
  ⟨by rw [over_eq, zeroSection_projection_assoc]⟩

/-- The infinity section is a morphism over the base ring spectrum. -/
instance isOver_infinitySection : (infinitySection R n).IsOver (Spec (.of R)) :=
  ⟨by rw [over_eq, infinitySection_projection_assoc]⟩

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

/-- The comparison of the pullback of `𝒪(1)` along `σ₀` with the corresponding twist
on the projective line. -/
def zeroSectionTwistingSheafOneIso :
    ((InvertibleSheaf.pullback (zeroSection R n)).obj (twistingSheaf R n 1)).obj ≅
      (ℒ 0).obj :=
  eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R)
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
      (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n)

/-- The zero comparison is induced by its coordinate quotient. -/
theorem zeroSectionTwistingSheafOneIso_def :
    zeroSectionTwistingSheafOneIso R n =
      eqToIso (by
        rw [InvertibleSheaf.pullback_obj_obj, zeroSection_def, twistingSheaf_def]
        rfl) ≪≫
        @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R)
          ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
          (ℒ 0) (zeroQuotient R n) (epi_zeroQuotient R n) :=
  (rfl)

/-- Pulling back `𝒪(1)` along `σ₀` gives the twist defining its quotient. -/
theorem pullback_zeroSection_twistingSheaf_one :
    LineBundleClass.mk ((InvertibleSheaf.pullback (zeroSection R n)).obj
        (twistingSheaf R n 1)) = projectiveLine.twistingSheafClass R 0 := by
  rw [projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨zeroSectionTwistingSheafOneIso R n⟩

/-- The comparison of the pullback of `𝒪(1)` along `σ_∞` with the corresponding twist
on the projective line. -/
def infinitySectionTwistingSheafOneIso :
    ((InvertibleSheaf.pullback (infinitySection R n)).obj (twistingSheaf R n 1)).obj ≅
      (ℒ (n : ℤ)).obj :=
  eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R)
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
      (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n)

/-- The infinity comparison is induced by its coordinate quotient. -/
theorem infinitySectionTwistingSheafOneIso_def :
    infinitySectionTwistingSheafOneIso R n =
      eqToIso (by
        rw [InvertibleSheaf.pullback_obj_obj, infinitySection_def, twistingSheaf_def]
        rfl) ≪≫
        @projectiveBundle.sectionOfQuotientTwistIso (projectiveLine R)
          ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (bundle R n).obj)
          (ℒ (n : ℤ)) (infinityQuotient R n) (epi_infinityQuotient R n) :=
  (rfl)

/-- Pulling back `𝒪(1)` along `σ_∞` gives the twist defining its quotient. -/
theorem pullback_infinitySection_twistingSheaf_one :
    LineBundleClass.mk ((InvertibleSheaf.pullback (infinitySection R n)).obj
        (twistingSheaf R n 1)) = projectiveLine.twistingSheafClass R (n : ℤ) := by
  rw [projectiveLine.twistingSheafClass_eq_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨infinitySectionTwistingSheafOneIso R n⟩

/-- The infinity section pulls each twist back to the corresponding power of its quotient. -/
@[simp]
theorem pullback_infinitySection_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (infinitySection R n)).obj
        (twistingSheaf R n m)) = projectiveLine.twistingSheafClass R (m * n) := by
  rw [← LineBundleClass.pullback_mk, twistingSheaf_def,
    projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow,
    LineBundleClass.pullback_zpow,
    ← twistingSheaf_def, LineBundleClass.pullback_mk, pullback_infinitySection_twistingSheaf_one]
  simp only [projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (n : ℤ),
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (n * m), mul_comm m, zpow_mul]

/-- The zero section pulls each twist back to the corresponding power of its quotient. -/
@[simp]
theorem pullback_zeroSection_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (zeroSection R n)).obj
        (twistingSheaf R n m)) = projectiveLine.twistingSheafClass R 0 := by
  rw [← LineBundleClass.pullback_mk, twistingSheaf_def,
    projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow,
    LineBundleClass.pullback_zpow,
    ← twistingSheaf_def, LineBundleClass.pullback_mk, pullback_zeroSection_twistingSheaf_one]
  simp only [projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0, zpow_zero, one_zpow]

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

/-- The pullback of `s` is determined by the restricted relative twist and fibre class. -/
theorem pullback_negativeSectionClass {Y : Scheme.{u}} (g : Y ⟶ hirzebruchSurface R n) :
    LineBundleClass.pullback g (negativeSectionClass R n) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (twistingSheaf R n 1)) *
        (LineBundleClass.pullback g (fiberClass R n))⁻¹ ^ n := by
  rw [negativeSectionClass_def, LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_mk]

/-- Pulling back `s = [𝒪(1)] - n f` along `σ₀` gives `𝒪_{ℙ¹}(-n)`. -/
@[simp]
theorem pullback_zeroSection_negativeSectionClass :
    LineBundleClass.pullback (zeroSection R n) (negativeSectionClass R n) =
      projectiveLine.twistingSheafClass R (-(n : ℤ)) := by
  simp only [pullback_negativeSectionClass, pullback_zeroSection_twistingSheaf_one,
    pullback_zeroSection_fiberClass, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (-(n : ℤ)), zpow_zero, one_mul, inv_pow]
  rw [← zpow_natCast, zpow_neg]

/-- Pulling back `s = [𝒪(1)] - n f` along `σ_∞` gives the trivial class `𝒪_{ℙ¹}(0)`. -/
@[simp]
theorem pullback_infinitySection_negativeSectionClass :
    LineBundleClass.pullback (infinitySection R n) (negativeSectionClass R n) =
      projectiveLine.twistingSheafClass R 0 := by
  simp only [pullback_negativeSectionClass, pullback_infinitySection_twistingSheaf_one,
    pullback_infinitySection_fiberClass, projectiveLine.twistingSheafClass_eq_mk,
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (n : ℤ),
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R 0, zpow_zero, inv_pow]
  rw [← zpow_natCast, mul_inv_cancel]

/-- The homomorphism `ℤ × ℤ →+ Additive (Pic(F_n))` sending `(a, b)` to `a s + b f`. -/
def picardHom :
    ℤ × ℤ →+ Additive (LineBundleClass (hirzebruchSurface R n)) :=
  (zmultiplesHom _ (Additive.ofMul (negativeSectionClass R n))).coprod
    (zmultiplesHom _ (Additive.ofMul (fiberClass R n)))

/-- On coordinates `(a, b)`, the Picard homomorphism multiplies the indicated powers of `s`
and `f`. -/
@[simp] theorem picardHom_apply (a b : ℤ) :
    picardHom R n (a, b) =
      Additive.ofMul (negativeSectionClass R n ^ a * fiberClass R n ^ b) := by
  simp only [picardHom, AddMonoidHom.coprod_apply, zmultiplesHom_apply,
    ofMul_mul, ofMul_zpow]

end TauCeti.AlgebraicGeometry.hirzebruchSurface
