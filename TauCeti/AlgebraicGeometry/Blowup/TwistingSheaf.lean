/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
public import TauCeti.AlgebraicGeometry.Blowup.Exceptional
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.ReesAlgebra
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Image
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# The exceptional ideal of an affine blowup is the twisting sheaf `𝒪(1)`

Let `I` be an ideal of a commutative ring `R`, and let `E` be the exceptional divisor of the blowup
`Proj R[It] ⟶ Spec R`: the scheme-theoretic inverse image of the centre `V(I)`. Its ideal sheaf
`I · 𝒪` is isomorphic to the Rees twisting sheaf `𝒪(1)`
(`TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdealIsoTwistingSheaf`). In the standard
trivialization of `𝒪(1)` on the standard open `D₊(a t)`, the isomorphism sends the generator `a t`
to the pullback of `a ∈ I` (`affineBlowupExceptionalIdealIsoTwistingSheaf_inv_app_chartGenerator`).
Consequently the conormal sheaf of `E` is the restriction of `𝒪(1)` to `E`.

The comparison map `𝒪(1) ⟶ 𝒪` is multiplication by the global section of `𝒪(-1)` that is the
inverse variable `t⁻¹` on every chart. On `D₊(a t)` it sends the generator `a t` to `a`, which is
a nonzerodivisor on the affine blowup chart `Spec R[I/a]` and generates the exceptional ideal there.

In the Picard group, the class of the exceptional ideal `I · 𝒪` (i.e. `𝒪(-E)`) is therefore the
class of `𝒪(1)`. When `I` is finitely generated, `Proj R[It]` is quasi-compact, so `𝒪(-E)` is
ample and relatively ample for the blowup `Proj R[It] ⟶ Spec R`
(`TauCeti.AlgebraicGeometry.isRelativelyAmple_affineBlowupExceptionalIdeal`).

## Main definitions

* `TauCeti.AlgebraicGeometry.affineBlowupExceptionalIdealIsoTwistingSheaf R I`: the ideal sheaf of
  the exceptional divisor of `Proj R[It]` is isomorphic to `𝒪(1)`.
* `TauCeti.AlgebraicGeometry.affineBlowupExceptionalConormalIsoPullbackTwistingSheaf R I`: the
  conormal sheaf of the exceptional divisor is the restriction of `𝒪(1)` to it.

## Main results

* `TauCeti.AlgebraicGeometry.mk_affineBlowupExceptionalIdeal`: the line-bundle class of the
  exceptional ideal is the class of `𝒪(1)`.
* `TauCeti.AlgebraicGeometry.isAmple_affineBlowupExceptionalIdeal`: for finitely generated `I`,
  the exceptional ideal is ample on `Proj R[It]`.
* `TauCeti.AlgebraicGeometry.isRelativelyAmple_affineBlowupExceptionalIdeal`: for finitely
  generated `I`, the exceptional ideal is relatively ample for `Proj R[It] ⟶ Spec R`.

## References

* [The Stacks Project, Lemma 02OS](https://stacks.math.columbia.edu/tag/02OS): on the blowup, the
  exceptional ideal `I · 𝒪` is the twisting sheaf `𝒪(1)`.
* [The Stacks Project, Lemma 02NS](https://stacks.math.columbia.edu/tag/02NS): `𝒪(1)` is
  relatively ample for the blowup of a finite type ideal.
* Adapted from the [QPainleve](https://github.com/q-painleve-lean/QPainleve) formalization
  (Apache-2.0).
* The conormal comparison on an affine chart is adapted from [QPainleve's exceptional curves of
  point blowups](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Exceptional/FirstKind.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Polynomial
  reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

open Proj

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

private abbrev chartOpen (a : I) : (Proj (grade I)).Opens :=
  basicOpen (grade I) (monomialDegreeOne a.property)

private theorem isAffineOpen_chartOpen (a : I) : IsAffineOpen (chartOpen a) :=
  isAffineOpen_basicOpen _ _ (monomialDegreeOne_mem_grade a.property) one_pos

/-! ### The inverse variable `t⁻¹` as a global section of `𝒪(-1)` -/

/-- On `D₊(a t)`, the section `a / (a t)` of `𝒪(-1)`, which is the inverse variable `t⁻¹`. -/
private def inverseVariableOnChart (a : I) :
    Γ(twistingSheaf (grade I) (-1), chartOpen a) :=
  twistingSheaf.const (i := 1) (j := 0) (by decide)
    (gradeZeroEquiv I a : reesAlgebra I) (monomialDegreeOne a.property)
    (gradeZeroEquiv I a).property (monomialDegreeOne_mem_grade a.property) _ le_rfl

private theorem inverseVariableOnChart_compatible (a b : I) :
    (twistingSheaf (grade I) (-1)).presheaf.map (homOfLE inf_le_left).op
        (inverseVariableOnChart a) =
      (twistingSheaf (grade I) (-1)).presheaf.map (homOfLE inf_le_right).op
        (inverseVariableOnChart b) := by
  simp only [inverseVariableOnChart, twistingSheaf.res_const]
  apply twistingSheaf.const_ext
  apply Subtype.ext
  simp [coe_gradeZeroEquiv, coe_monomialDegreeOne, C_mul_monomial, mul_comm]

private theorem exists_inverseVariable (I : Ideal R) :
    ∃ s : Γ(twistingSheaf (grade I) (-1), ⊤), ∀ a : I,
      (twistingSheaf (grade I) (-1)).presheaf.map (chartOpen a).leTop.op s =
        inverseVariableOnChart a := by
  let F := twistingSheaf (grade I) (-1)
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj (grade I)))
    chartOpen ⊤ (fun a ↦ (chartOpen a).leTop) (iSup_basicOpen_monomialDegreeOne_coe I).ge
    inverseVariableOnChart inverseVariableOnChart_compatible
  exact ⟨s, hs⟩

/-- The global section `t⁻¹` of `𝒪(-1)`, glued from the charts `D₊(a t)`. -/
private def inverseVariable (I : Ideal R) : Γ(twistingSheaf (grade I) (-1), ⊤) :=
  (exists_inverseVariable I).choose

private theorem res_inverseVariable (a : I) :
    (twistingSheaf (grade I) (-1)).presheaf.map (chartOpen a).leTop.op (inverseVariable I) =
      inverseVariableOnChart a :=
  (exists_inverseVariable I).choose_spec a

/-! ### The comparison map `𝒪(1) ⟶ 𝒪` -/

/-- The pullback of a function `a` on `Spec R`, restricted to an open of `Proj R[It]`. -/
private def coefficientSection (U : (Proj (grade I)).Opens) (a : R) : Γ(Proj (grade I), U) :=
  (Proj.toSpecCoeff (grade I)).appLE ⊤ U (le_top.trans (Scheme.Hom.preimage_top _).ge)
    ((Scheme.ΓSpecIso (.of R)).inv a)

private theorem coefficientSection_apply (U : (Proj (grade I)).Opens) (a : R) (x : U) :
    ((coefficientSection (I := I) U a).val x).val =
      Localization.mk (gradeZeroEquiv I a : reesAlgebra I) 1 := by
  dsimp only [coefficientSection, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply]
  -- Restriction of sections on `Proj` preserves their values at points in the localization.
  exact (val_toSpecCoeff_appTop_apply (grade I) a ⟨x.val, trivial⟩).trans
    (congrArg (Localization.mk · 1)
      (by rw [gradeZeroEquiv_apply, SetLike.GradeZero.coe_algebraMap]))

/-- Multiplication by `t⁻¹`, from `𝒪(1)` to the structure sheaf. -/
private def twistingSheafToStructureSheaf (I : Ideal R) :
    twistingSheaf (grade I) 1 ⟶ 𝟙_ (Proj (grade I)).Modules := by
  let t (U : (Proj (grade I)).Opens) :=
    (twistingSheaf (grade I) (-1)).presheaf.map U.leTop.op (inverseVariable I)
  let μ (U : (Proj (grade I)).Opens) :=
    (sectionsLinearEquivTwistingSheafZero (grade I) U).symm.toLinearMap.comp
      ((twistingSheaf.mul (grade I) U 1 (-1)).flip (t U))
  refine
    { val.app := fun U ↦
        ConcreteCategory.ofHom (C := ModuleCat Γ(Proj (grade I), U.unop)) (μ U.unop)
      val.naturality := ?_ }
  intro U V i
  ext s
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have ht : (twistingSheaf (grade I) (-1)).presheaf.map i (t U.unop) = t V.unop := by
    dsimp only [t]
    rw [← Functor.map_comp_apply, Subsingleton.elim (U.unop.leTop.op ≫ i) V.unop.leTop.op]
  let p := twistingSheaf.mul (grade I) U.unop 1 (-1) s (t U.unop)
  let q := twistingSheaf.mul (grade I) V.unop 1 (-1)
    ((twistingSheaf (grade I) 1).presheaf.map i s) (t V.unop)
  have hp : (twistingSheaf (grade I) 0).presheaf.map i p = q :=
    (twistingSheaf.res_mul i.unop s (t U.unop)).trans
      (congrArg (twistingSheaf.mul (grade I) V.unop 1 (-1) _) ht)
  calc
    _ = q.val x := sectionsLinearEquivTwistingSheafZero_symm_apply_val V.unop q x
    _ = p.val (i.unop x) :=
      (congrArg (fun z : Γ(twistingSheaf (grade I) 0, V.unop) ↦ z.val x) hp.symm).trans
        (twistingSheaf.res_apply i.unop p x)
    _ = ((μ U.unop s).val (i.unop x)).val :=
      (sectionsLinearEquivTwistingSheafZero_symm_apply_val U.unop p (i.unop x)).symm
    _ = _ := congrArg HomogeneousLocalization.val (Proj.res_apply (grade I) i (μ U.unop s) x).symm

private theorem twistingSheafToStructureSheaf_app (U : (Proj (grade I)).Opens)
    (s : Γ(twistingSheaf (grade I) 1, U)) :
    (twistingSheafToStructureSheaf I).app U s =
      (sectionsLinearEquivTwistingSheafZero (grade I) U).symm
        (twistingSheaf.mul (grade I) U 1 (-1) s
          ((twistingSheaf (grade I) (-1)).presheaf.map U.leTop.op (inverseVariable I))) :=
  rfl

/-- On `D₊(a t)`, multiplication by `t⁻¹` sends the generator `a t` of `𝒪(1)` to `a`. -/
private theorem twistingSheafToStructureSheaf_app_chartGenerator (a : I)
    (U : (Proj (grade I)).Opens) (hU : U ≤ chartOpen a) :
    (twistingSheafToStructureSheaf I).app U
        (twistingSheaf.chartGenerator 1 (monomialDegreeOne a.property)
          (monomialDegreeOne_mem_grade a.property) U hU) =
      coefficientSection U (a : R) := by
  have hres :
      (twistingSheaf (grade I) (-1)).presheaf.map U.leTop.op (inverseVariable I) =
        (twistingSheaf (grade I) (-1)).presheaf.map (homOfLE hU).op (inverseVariableOnChart a) := by
    rw [← res_inverseVariable, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg
      (fun (i : U ⟶ ⊤) ↦ (twistingSheaf (grade I) (-1)).presheaf.map i.op (inverseVariable I))
      (Subsingleton.elim _ _)
  apply (sectionsLinearEquivTwistingSheafZero (grade I) U).injective
  apply twistingSheaf.ext
  intro x
  simp only [twistingSheafToStructureSheaf_app, hres, LinearEquiv.apply_symm_apply,
    twistingSheaf.mul_apply, twistingSheaf.chartGenerator_apply, inverseVariableOnChart,
    twistingSheaf.res_const, twistingSheaf.const_apply,
    sectionsLinearEquivTwistingSheafZero_apply_apply, coefficientSection_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [mul_comm]

private theorem twistingSheafToStructureSheaf_app_chartSectionsLinearEquiv (a : I)
    (U : (Proj (grade I)).Opens) (hU : U ≤ chartOpen a) (r : Γ(Proj (grade I), U)) :
    (twistingSheafToStructureSheaf I).app U
        (twistingSheaf.chartSectionsLinearEquiv 1 (monomialDegreeOne a.property)
          (monomialDegreeOne_mem_grade a.property) U hU r) =
      r * coefficientSection U (a : R) := by
  rw [twistingSheaf.chartSectionsLinearEquiv_apply]
  exact ((twistingSheafToStructureSheaf I).app_smul r
    (twistingSheaf.chartGenerator 1 (monomialDegreeOne a.property)
      (monomialDegreeOne_mem_grade a.property) U hU)).trans
    (congrArg (r * ·) (twistingSheafToStructureSheaf_app_chartGenerator a U hU))

/-! ### Comparison with the affine blowup chart -/

private abbrev chartι (a : I) :=
  affineBlowupι (Localization.Away (a : R)) a.property

private abbrev chartAlgebra (a : I) :=
  I.affineBlowup (a : R) (Localization.Away (a : R))

private theorem chartOpen_le_preimage (a : I) : ⊤ ≤ chartι a ⁻¹ᵁ chartOpen a := by
  have h : (chartι a).opensRange = chartOpen a :=
    opensRange_affineBlowupι (Localization.Away (a : R)) a.property
  exact h ▸ (fun x _ ↦ ⟨x, rfl⟩ : ⊤ ≤ chartι a ⁻¹ᵁ (chartι a).opensRange)

/-- The ring isomorphism `Γ(D₊(a t)) ≅ R[I/a]` given by the affine blowup chart. -/
private def chartRingHom (a : I) :=
  (chartι a).appLE (chartOpen a) ⊤ (chartOpen_le_preimage a)

private instance (a : I) : IsIso (chartRingHom a) := by
  have hImage : (chartι a) ''ᵁ ⊤ = chartOpen a := (chartι a).image_top_eq_opensRange.trans
    (opensRange_affineBlowupι (Localization.Away (a : R)) a.property)
  unfold chartRingHom
  apply ((chartι a).appLE_congr (chartOpen_le_preimage a) hImage.symm rfl
    (fun {_ _} f ↦ IsIso f)).mpr
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

private theorem chartRingHom_coefficientSection (a : I) :
    chartRingHom a (coefficientSection (chartOpen a) (a : R)) =
      (Scheme.ΓSpecIso (.of (chartAlgebra a))).inv (algebraMap R (chartAlgebra a) a) := by
  have hmap : chartι a ≫ Proj.toSpecCoeff (grade I) =
      Spec.map (CommRingCat.ofHom (algebraMap R (chartAlgebra a))) := by
    rw [toSpecCoeff_reesAlgebra]
    exact affineBlowupι_toSpecZero _ a.property
  have hComp : (Proj.toSpecCoeff (grade I)).appLE ⊤ (chartOpen a)
        (le_top.trans (Scheme.Hom.preimage_top _).ge) ≫ chartRingHom a =
      (Spec.map (CommRingCat.ofHom (algebraMap R (chartAlgebra a)))).appTop := by
    rw [chartRingHom, Scheme.Hom.appLE_comp_appLE]
    exact (Scheme.Hom.congr_appLE _ hmap ⊤ ⊤ _ le_top).trans (Scheme.Hom.appLE_eq_app _)
  rw [coefficientSection, ← CommRingCat.comp_apply, hComp]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap R (chartAlgebra a)))) (a : R)).symm

/-- On every open inside `D₊(a t)`, the pullback of `a` is a nonzerodivisor. -/
private theorem isSMulRegular_coefficientSection (a : I) (U : (Proj (grade I)).Opens)
    (hU : U ≤ chartOpen a) :
    IsSMulRegular Γ(Proj (grade I), U) (coefficientSection U (a : R)) := by
  have hChart : IsSMulRegular Γ(Spec (.of (chartAlgebra a)), ⊤)
      (chartRingHom a (coefficientSection (chartOpen a) (a : R))) := by
    rw [chartRingHom_coefficientSection]
    exact Scheme.isSMulRegular_ΓSpecIso_inv (Ideal.isRegular_algebraMap_affineBlowup
      (I := I) (a := (a : R)) (S := Localization.Away (a : R))).left
  have h := (TauCeti.isSMulRegular_map_iff (asIso (chartRingHom a)).commRingCatIsoToRingEquiv
    (coefficientSection (chartOpen a) (a : R))).mp hChart
  have hRestriction : (Proj (grade I)).presheaf.map (homOfLE hU).op
      (coefficientSection (chartOpen a) (a : R)) = coefficientSection U (a : R) := by
    rw [coefficientSection, coefficientSection, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact hRestriction ▸ (isAffineOpen_chartOpen a).isSMulRegular_map hU h

private theorem injective_twistingSheafToStructureSheaf_app_of_le (a : I)
    (U : (Proj (grade I)).Opens) (hU : U ≤ chartOpen a) :
    Function.Injective ((twistingSheafToStructureSheaf I).app U) := by
  let e := twistingSheaf.chartSectionsLinearEquiv 1 (monomialDegreeOne a.property)
    (monomialDegreeOne_mem_grade a.property) U hU
  intro s t h
  obtain ⟨r, rfl⟩ := e.surjective s
  obtain ⟨q, rfl⟩ := e.surjective t
  congr 1
  apply isSMulRegular_coefficientSection a U hU
  have hm : r * coefficientSection U (a : R) = q * coefficientSection U (a : R) :=
    (twistingSheafToStructureSheaf_app_chartSectionsLinearEquiv a U hU r).symm.trans
      (h.trans (twistingSheafToStructureSheaf_app_chartSectionsLinearEquiv a U hU q))
  simpa only [smul_eq_mul, mul_comm] using hm

private instance (I : Ideal R) : Mono (twistingSheafToStructureSheaf I) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U s t h
  refine TopCat.Presheaf.IsSheaf.section_ext (twistingSheaf (grade I) 1).isSheaf fun x hx ↦ ?_
  obtain ⟨a, ha⟩ :=
    Opens.mem_iSup.mp ((iSup_basicOpen_monomialDegreeOne_coe I).ge (Opens.mem_top x))
  refine ⟨U.unop ⊓ chartOpen a, inf_le_left, ⟨hx, ha⟩,
    injective_twistingSheafToStructureSheaf_app_of_le a _ inf_le_right ?_⟩
  let i : U.unop ⊓ chartOpen a ⟶ U.unop := homOfLE inf_le_left
  have hs := (twistingSheafToStructureSheaf I).mapPresheaf.naturality_apply i.op s
  have ht := (twistingSheafToStructureSheaf I).mapPresheaf.naturality_apply i.op t
  exact (hs.trans (congrArg
    ((𝟙_ (Proj (grade I)).Modules).presheaf.map i.op) h)).trans ht.symm

/-- On `D₊(a t)`, the exceptional ideal is generated by the pullback of `a`. -/
private theorem ideal_exceptional_chartOpen (a : I) :
    (affineBlowupExceptionalIdeal I).ideal ⟨chartOpen a, isAffineOpen_chartOpen a⟩ =
      Ideal.span {coefficientSection (chartOpen a) (a : R)} := by
  have he : Function.Bijective (chartRingHom a).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hmap : Function.LeftInverse (Ideal.comap (chartRingHom a).hom)
      (Ideal.map (chartRingHom a).hom) :=
    fun _ ↦ Ideal.comap_map_of_bijective _ he
  have hComap := ideal_comap_of_le (affineBlowupExceptionalIdeal I) (chartι a)
    ⟨chartOpen a, isAffineOpen_chartOpen a⟩ ⟨⊤, isAffineOpen_top _⟩ (chartOpen_le_preimage a)
  refine hmap.injective (hComap.symm.trans ?_)
  rw [comap_affineBlowupι_affineBlowupExceptionalIdeal _ a.property,
    Ideal.map_span, Set.image_singleton, ofIdealTop_ideal, chartRingHom_coefficientSection]
  -- The restriction from the top open to itself is the identity.
  change Ideal.map ((Spec (.of (chartAlgebra a))).presheaf.map (𝟙 (op ⊤))).hom _ = _
  rw [(Spec (.of (chartAlgebra a))).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]

private theorem imageIdeal_twistingSheafToStructureSheaf (a : I) :
    (twistingSheafToStructureSheaf I).imageIdeal (chartOpen a) =
      Ideal.span {coefficientSection (chartOpen a) (a : R)} := by
  ext r
  rw [Scheme.Modules.Hom.mem_imageIdeal, Ideal.mem_span_singleton']
  let e := twistingSheaf.chartSectionsLinearEquiv 1 (monomialDegreeOne a.property)
    (monomialDegreeOne_mem_grade a.property) (chartOpen a) le_rfl
  refine e.surjective.exists.trans ?_
  exact exists_congr fun c ↦
    Iff.of_eq (congrArg (· = r)
      (twistingSheafToStructureSheaf_app_chartSectionsLinearEquiv a _ le_rfl c))

variable (I) in
private theorem imageIdealSheaf_twistingSheafToStructureSheaf :
    (twistingSheafToStructureSheaf I).imageIdealSheaf = affineBlowupExceptionalIdeal I := by
  refine ext_of_comap_iSup_opensRange_eq_top (fun (a : I) ↦ (chartOpen a).ι) ?_ fun a ↦ ?_
  · simpa only [Scheme.Opens.opensRange_ι] using iSup_basicOpen_monomialDegreeOne_coe I
  rw [comap_ι_eq_ofIdealTop _ ⟨chartOpen a, isAffineOpen_chartOpen a⟩,
    comap_ι_eq_ofIdealTop _ ⟨chartOpen a, isAffineOpen_chartOpen a⟩,
    Scheme.Modules.Hom.imageIdealSheaf_ideal, imageIdeal_twistingSheafToStructureSheaf,
    ideal_exceptional_chartOpen]

/-! ### The isomorphism and its consequences -/

variable (R I) in
/-- **The exceptional ideal is `𝒪(1)`.** The ideal sheaf `I · 𝒪` of the exceptional divisor of the
blowup `Proj R[It] ⟶ Spec R` is isomorphic to the twisting sheaf `𝒪(1)` of the Rees algebra. -/
def affineBlowupExceptionalIdealIsoTwistingSheaf :
    (affineBlowupExceptionalIdeal I).sheaf ≅ twistingSheaf (grade I) 1 :=
  ((twistingSheafToStructureSheaf I).imageIdealSheafIso ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf
      (imageIdealSheaf_twistingSheafToStructureSheaf I))).symm

variable (I) in
private theorem affineBlowupExceptionalIdealIsoTwistingSheaf_inv_comp_sheafι :
    (affineBlowupExceptionalIdealIsoTwistingSheaf R I).inv ≫
        (affineBlowupExceptionalIdeal I).sheafι =
      twistingSheafToStructureSheaf I := by
  have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf
      (imageIdealSheaf_twistingSheafToStructureSheaf I)) ≫
        (affineBlowupExceptionalIdeal I).sheafι =
      (twistingSheafToStructureSheaf I).imageIdealSheaf.sheafι := by
    simpa only [eqToHom_refl, Category.comp_id] using
      (eqToHom_naturality (f := Scheme.IdealSheafData.sheaf)
        (g := fun _ ↦ 𝟙_ (Proj (grade I)).Modules) Scheme.IdealSheafData.sheafι
        (imageIdealSheaf_twistingSheafToStructureSheaf I)).symm
  simp only [affineBlowupExceptionalIdealIsoTwistingSheaf, Iso.symm_inv, Iso.trans_hom,
    eqToIso.hom]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hι).trans (twistingSheafToStructureSheaf I).imageIdealSheafIso_hom_ι)

/-- **The exceptional ideal in the standard trivialization of `𝒪(1)`.** On every open inside the
standard open `D₊(a t)` of `Proj R[It]`, the isomorphism of the exceptional ideal with `𝒪(1)` sends
the generator `a t` of `𝒪(1)` to the pullback of `a ∈ I` along `Proj R[It] ⟶ Spec R`. -/
@[simp]
theorem affineBlowupExceptionalIdealIsoTwistingSheaf_inv_app_chartGenerator
    (a : I) (U : (Proj (grade I)).Opens)
    (hU : U ≤ basicOpen (grade I) (monomialDegreeOne a.property)) :
    (affineBlowupExceptionalIdeal I).sheafι.app U
      ((affineBlowupExceptionalIdealIsoTwistingSheaf R I).inv.app U
        (twistingSheaf.chartGenerator 1 (monomialDegreeOne a.property)
          (monomialDegreeOne_mem_grade a.property) U hU)) =
      (Proj.toSpecCoeff (grade I)).appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv (a : R)) := by
  have h := (Scheme.Modules.Hom.comp_app (U := U)
    (affineBlowupExceptionalIdealIsoTwistingSheaf R I).inv
    (affineBlowupExceptionalIdeal I).sheafι).symm.trans
    (congrArg (fun f ↦ f.app U) (affineBlowupExceptionalIdealIsoTwistingSheaf_inv_comp_sheafι I))
  simpa only [ConcreteCategory.comp_apply,
    twistingSheafToStructureSheaf_app_chartGenerator a U hU, coefficientSection] using
    ConcreteCategory.congr_hom h
      (twistingSheaf.chartGenerator 1 (monomialDegreeOne a.property)
        (monomialDegreeOne_mem_grade a.property) U hU)

variable (R I) in
/-- **The conormal sheaf of the exceptional divisor is `𝒪(1)` restricted to it.** For the blowup
`Proj R[It] ⟶ Spec R`, the conormal sheaf `I · 𝒪 / I² · 𝒪` of the exceptional divisor is the
pullback of the twisting sheaf `𝒪(1)` to the exceptional divisor. -/
def affineBlowupExceptionalConormalIsoPullbackTwistingSheaf :
    (affineBlowupExceptionalIdeal I).subschemeι.conormal.obj ≅
      (Scheme.Modules.pullback (affineBlowupExceptionalIdeal I).subschemeι).obj
        (twistingSheaf (grade I) 1) :=
  (affineBlowupExceptionalIdeal I).subschemeι.conormalObjIsoPullbackKer ≪≫
    (Scheme.Modules.pullback (affineBlowupExceptionalIdeal I).subschemeι).mapIso
      (eqToIso (congrArg Scheme.IdealSheafData.sheaf
          (affineBlowupExceptionalIdeal I).ker_subschemeι) ≪≫
        affineBlowupExceptionalIdealIsoTwistingSheaf R I)

variable (I) in
/-- **The class of the exceptional ideal is the class of `𝒪(1)`.** In the Picard group of the
blowup `Proj R[It]`, the invertible exceptional ideal `I · 𝒪` (i.e. `𝒪(-E)`) has the class of the
twisting sheaf `𝒪(1)`. -/
theorem mk_affineBlowupExceptionalIdeal :
    LineBundleClass.mk (isEffectiveCartier_affineBlowupExceptionalIdeal I).toInvertibleSheaf =
      LineBundleClass.mk ⟨twistingSheaf (grade I) 1, isInvertible_twistingSheaf_reesAlgebra I 1⟩ :=
  LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (IsEffectiveCartier.toInvertibleSheaf_obj _) ≪≫
    affineBlowupExceptionalIdealIsoTwistingSheaf R I⟩

/-- **The exceptional ideal is ample.** For a finitely generated ideal `I`, the invertible
exceptional ideal `I · 𝒪 = 𝒪(-E) ≅ 𝒪(1)` is ample on the blowup `Proj R[It]`. -/
theorem isAmple_affineBlowupExceptionalIdeal (hI : I.FG) :
    (LineBundleClass.mk
      (isEffectiveCartier_affineBlowupExceptionalIdeal I).toInvertibleSheaf).IsAmple := by
  have : IsProper (Proj.toSpecCoeff (grade I)) :=
    (toSpecCoeff_reesAlgebra I).symm ▸ isProper_toSpecZero_reesAlgebra hI
  have : CompactSpace (Proj (grade I)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff (grade I))
  rw [mk_affineBlowupExceptionalIdeal]
  exact Proj.isAmple_twistingSheaf (fun a : I ↦ monomialDegreeOne a.property)
    (fun a ↦ monomialDegreeOne_mem_grade a.property) (iSup_basicOpen_monomialDegreeOne_coe I)
    (n := 1) one_pos

/-- **The exceptional ideal is relatively ample.** For a finitely generated ideal `I`, the
invertible exceptional ideal `I · 𝒪 = 𝒪(-E) ≅ 𝒪(1)` is relatively ample for the blowup
`Proj R[It] ⟶ Spec R`. -/
theorem isRelativelyAmple_affineBlowupExceptionalIdeal (hI : I.FG) :
    (LineBundleClass.mk
      (isEffectiveCartier_affineBlowupExceptionalIdeal I).toInvertibleSheaf).IsRelativelyAmple
        (Proj.toSpecCoeff (grade I)) :=
  (LineBundleClass.isRelativelyAmple_iff_isAmple _ _).mpr
    (isAmple_affineBlowupExceptionalIdeal hI)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry RingTheory.Sequence

variable {X : Scheme.{u}}

/-- If the centre of a blowup is generated by a weakly regular pair on an affine open,
pulling the exceptional ideal back to the projective line over that part of the centre gives
the twisting sheaf `𝒪(1)`. The map from the line is the one in
`isPullback_blowupChart_projectiveLine`. -/
def blowupChartPullbackExceptionalIdealIso (J : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a b : Γ(X, U)}
    (hab : IsWeaklyRegular Γ(X, U) [a, b]) (hJ : Ideal.ofList [a, b] = J.ideal ⟨U, hU⟩) :
    let K := J.ideal ⟨U, hU⟩
    let E₀ := (ofIdealTop (K.map (Scheme.ΓSpecIso (.of Γ(X, U))).inv.hom)).comap
      (Proj.toSpecCoeff (reesAlgebra.grade K))
    let i := (affineBlowupExceptionalIsoProjectiveLine hab hJ).inv ≫ E₀.subschemeι
    (Scheme.Modules.pullback (i ≫ J.blowupChart hU)).obj (J.comap J.blowupToBase).sheaf ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule (Γ(X, U) ⧸ K)
        (Fin 2 → Γ(X, U) ⧸ K)) 1 := by
  dsimp only
  let E := J.comap J.blowupToBase
  let K := J.ideal ⟨U, hU⟩
  let c := J.blowupChart hU
  let E₀ := (ofIdealTop (K.map (Scheme.ΓSpecIso (.of Γ(X, U))).inv.hom)).comap
    (Proj.toSpecCoeff (reesAlgebra.grade K))
  let i := (affineBlowupExceptionalIsoProjectiveLine hab hJ).inv ≫ E₀.subschemeι
  have hE : E.comap c = E₀ := J.comap_blowupChart_comap_blowupToBase hU
  have ei : (Scheme.Modules.pullback i).obj (Proj.twistingSheaf (reesAlgebra.grade K) 1) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule (Γ(X, U) ⧸ K)
        (Fin 2 → Γ(X, U) ⧸ K)) 1 := by
    dsimp only [i]
    rw [affineBlowupExceptionalIsoProjectiveLine_eq]
    exact affineBlowupExceptionalProjSymmetricAlgebraPullbackTwistingSheafIso hab hJ 1
  exact ((Scheme.Modules.pullbackComp i c).app E.sheaf).symm ≪≫
    (Scheme.Modules.pullback i).mapIso
      (asIso (E.pullbackSheafHom c) ≪≫
        eqToIso (congrArg sheaf (hE.trans (affineBlowupExceptionalIdeal_def K).symm)) ≪≫
        affineBlowupExceptionalIdealIsoTwistingSheaf Γ(X, U) K) ≪≫
    ei

end AlgebraicGeometry.Scheme.IdealSheafData
