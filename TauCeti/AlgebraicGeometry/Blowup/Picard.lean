/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.Blowup.Regular

import TauCeti.AlgebraicGeometry.Blowup.Modification

import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Picard groups of point blowups

On a Noetherian locally factorial integral scheme, removing a point of codimension at least
two preserves the Picard group. If the blowup at that point is locally factorial and its
exceptional divisor is a curve of the first kind, the blowup adds one free generator to the
Picard group. It is the class of the exceptional divisor, and the negative of the degree on
the exceptional projective line measures its coefficient.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 3.2.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Blowup/Picard.lean`.
-/

public noncomputable section

open CategoryTheory Limits Order TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) {p : X}

local notation "π" => blowupToBase I
local notation "E" => comap I π
local notation "U" => Closeds.compl (support I)
local notation "j" => Scheme.Opens.ι (π ⁻¹ᵁ U)
local notation "iU" => Scheme.Opens.ι U

/-- The class of the line bundle of the exceptional divisor on the blowup of an ideal. -/
def blowupExceptionalClass : LineBundleClass I.blowup :=
  (LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹

/-- The class of the exceptional divisor is the inverse of the class of its ideal. -/
theorem blowupExceptionalClass_def :
    I.blowupExceptionalClass =
      (LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ := (rfl)

/-- When the centre is supported at one point, a line bundle from the base restricts
trivially to the scheme-theoretic exceptional fibre. -/
theorem pullback_exceptionalSubschemeι_comp_blowupToBase_eq_one (hI : (I.support : Set X) = {p})
    (a : LineBundleClass X) :
    pullback ((E).subschemeι ≫ π) a = 1 := by
  let c := (I.comapIso π).hom ≫ Limits.pullback.snd π I.subschemeι
  have hc : c ≫ I.subschemeι = (E).subschemeι ≫ π := by
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, comapIso_hom_fst]
  have hconstant (x : I.subscheme) : I.subschemeι x = p := by
    have hx : I.subschemeι x ∈ (I.support : Set X) :=
      I.range_subschemeι ▸ Set.mem_range_self x
    simpa only [hI, Set.mem_singleton_iff] using hx
  have hpRange : p ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι, hI]
    exact Set.mem_singleton p
  obtain ⟨q, -⟩ := hpRange
  have htriv : pullback I.subschemeι a = 1 :=
    eq_one_of_forall_specializes (x := q) (fun x ↦ specializes_of_eq
      (I.subschemeι.isClosedEmbedding.injective ((hconstant x).trans (hconstant q).symm))) _
  rw [← hc, ← pullback_comp, htriv, pullback_one]

section Factorial

variable [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Pullback along a blowup whose centre is supported at a point of codimension at
least two is injective on the Picard group of a Noetherian locally factorial integral scheme. -/
theorem pullback_blowupToBase_injective_of_support_eq_singleton
    (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p) :
    Function.Injective (pullback π) := by
  have hrestrict : Function.Injective (pullbackHom iU) := by
    refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
    rw [pullbackHom_apply] at ha
    have hs : {primeDivisorClass η | (η : CodimensionOnePoint X)
        (_ : (η : X) ∉ Set.range iU)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨η, hη, rfl⟩
      have hm : (η : X) = p := by
        simpa only [Scheme.Opens.range_ι, Closeds.coe_compl, Set.mem_compl_iff,
          not_not, hI, Set.mem_singleton_iff] using hη
      exact hp.ne' (hm ▸ η.property)
    have h := (pullback_eq_one_iff_mem_closure_of_isOpenImmersion iU).mp ha
    rwa [hs, Subgroup.closure_empty, Subgroup.mem_bot] at h
  intro a b hab
  let e := asIso (π ∣_ U)
  have restrict (d : LineBundleClass X) :
      pullback j (pullback π d) = pullbackEquiv e (pullback iU d) := by
    simp only [pullbackEquiv_apply, e, asIso_hom, pullback_comp, morphismRestrict_ι]
  apply hrestrict
  apply (pullbackEquiv e).injective
  rw [pullbackHom_apply, pullbackHom_apply, ← restrict, ← restrict, hab]

end Factorial

private def picardBlowupHom :
    Additive (LineBundleClass X) × ℤ →+ Additive (LineBundleClass I.blowup) :=
  (MonoidHom.toAdditive (pullbackHom π)).coprod
    (zmultiplesHom _ (Additive.ofMul I.blowupExceptionalClass))

private theorem picardBlowupHom_toMul (a : Additive (LineBundleClass X) × ℤ) :
    (picardBlowupHom I a).toMul = pullback π a.1.toMul * I.blowupExceptionalClass ^ a.2 := by
  rw [picardBlowupHom, AddMonoidHom.coprod_apply, zmultiplesHom_apply, toMul_add,
    toMul_zsmul, MonoidHom.toAdditive_apply_apply, pullbackHom_apply, toMul_ofMul, toMul_ofMul]

private theorem intersectionNumber_picardBlowupHom (hI : (I.support : Set X) = {p})
    {κ : Type u} [Field κ] (e : projectiveLine κ ≅ (E).subscheme)
    (he : intersectionNumber κ (e.hom ≫ (E).subschemeι) I.blowupExceptionalClass = -1)
    (a : Additive (LineBundleClass X) × ℤ) :
    intersectionNumber κ (e.hom ≫ (E).subschemeι) (picardBlowupHom I a).toMul = -a.2 := by
  let d := (projectiveLine.picardDegreeEquiv κ).toAddMonoidHom.comp
    (MonoidHom.toAdditive (pullbackHom (e.hom ≫ (E).subschemeι)))
  have hd (c : LineBundleClass I.blowup) :
      d (Additive.ofMul c) = intersectionNumber κ (e.hom ≫ (E).subschemeι) c := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      projectiveLine.picardDegreeEquiv_apply, MonoidHom.toAdditive_apply_apply, pullbackHom_apply,
      LineBundleClass.intersectionNumber_def, toMul_ofMul, toMul_ofMul]
  have hbase : intersectionNumber κ (e.hom ≫ (E).subschemeι) (pullback π a.1.toMul) = 0 := by
    rw [LineBundleClass.intersectionNumber_def, pullback_comp, Category.assoc, ← pullback_comp,
      I.pullback_exceptionalSubschemeι_comp_blowupToBase_eq_one hI, pullback_one, eulerDegree_one]
  rw [← hd, ofMul_toMul, picardBlowupHom, AddMonoidHom.coprod_apply, zmultiplesHom_apply,
    map_add, map_zsmul, MonoidHom.toAdditive_apply_apply, pullbackHom_apply, hd, hd, hbase, he]
  simp

section Decomposition

variable [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [∀ x : I.blowup, UniqueFactorizationMonoid (I.blowup.presheaf.stalk x)]

private theorem picardBlowupHom_surjective
    (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p)
    (hE : (E).IsExceptionalCurveOfFirstKind) : Function.Surjective (picardBlowupHom I) := by
  have hgen : genericPoint X ∉ I.support := by
    rw [← SetLike.mem_coe, hI, Set.mem_singleton_iff]
    intro h
    have hzero := coheight_eq_zero.mpr
      (TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint (X := X))
    rw [← h, hzero] at hp
    norm_num at hp
  have : IsIntegral I.blowup := I.isIntegral_blowup fun h ↦ hgen (by rw [h]; trivial)
  have : IsNoetherian I.blowup := isNoetherian_of_finiteType π
  intro a
  let e := asIso (π ∣_ U)
  obtain ⟨b, hb⟩ := pullback_surjective_of_isOpenImmersion iU
    (pullback e.inv (pullback j a.toMul))
  have hb' : pullback j (pullback π b) = pullback j a.toMul := by
    rw [pullback_comp, ← morphismRestrict_ι, ← pullback_comp, hb]
    -- Use the restriction isomorphism to cancel the two pullbacks.
    simpa only [pullbackEquiv_symm, pullbackEquiv_apply, Iso.symm_hom, e, asIso_hom]
      using (pullbackEquiv e).apply_symm_apply (pullback j a.toMul)
  have hquot : pullback j (a.toMul / pullback π b) = 1 := by
    rw [div_eq_mul_inv, pullback_mul, pullback_inv, hb', mul_inv_cancel]
  have := hE.isIntegral_subscheme
  rw [← compl_support_comap] at hquot
  obtain ⟨n, hn⟩ := (I.isEffectiveCartier_comap_blowupToBase.pullback_compl_eq_one_iff
    _).mp hquot
  rw [← I.blowupExceptionalClass_def] at hn
  refine ⟨(Additive.ofMul b, n), Additive.toMul.injective ?_⟩
  rw [picardBlowupHom_toMul, toMul_ofMul, hn, mul_comm, div_mul_cancel]

omit [∀ x : I.blowup, UniqueFactorizationMonoid (I.blowup.presheaf.stalk x)] in
private theorem picardBlowupHom_injective (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p)
    (hE : (E).IsExceptionalCurveOfFirstKind) : Function.Injective (picardBlowupHom I) := by
  obtain ⟨_, κ, _, e, he⟩ := isExceptionalCurveOfFirstKind_iff_intersectionNumber.mp hE
  intro a b hab
  rw [← I.blowupExceptionalClass_def] at he
  have hd := intersectionNumber_picardBlowupHom I hI e he
  have hn : a.2 = b.2 := by
    apply neg_injective
    rw [← hd a, ← hd b, hab]
  have hb := congrArg Additive.toMul hab
  rw [picardBlowupHom_toMul, picardBlowupHom_toMul, hn] at hb
  exact Prod.ext (Additive.toMul.injective
    (I.pullback_blowupToBase_injective_of_support_eq_singleton hI hp (mul_right_cancel hb))) hn

/-- The Picard group of a locally factorial point blowup with first-kind exceptional fibre
is the Picard group of its base with one free generator for the exceptional divisor. -/
def picardBlowupEquiv (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p)
    (hE : (E).IsExceptionalCurveOfFirstKind) :
    Additive (LineBundleClass X) × ℤ ≃+ Additive (LineBundleClass I.blowup) :=
  AddEquiv.ofBijective (picardBlowupHom I)
    ⟨picardBlowupHom_injective I hI hp hE, picardBlowupHom_surjective I hI hp hE⟩

/-- The coordinates `(L, n)` give `π*L ⊗ 𝒪(nE)` under the Picard group equivalence. -/
@[simp]
theorem picardBlowupEquiv_apply_toMul (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p)
    (hE : (E).IsExceptionalCurveOfFirstKind) (a : Additive (LineBundleClass X) × ℤ) :
    (I.picardBlowupEquiv hI hp hE a).toMul =
      pullback π a.1.toMul * I.blowupExceptionalClass ^ a.2 :=
  picardBlowupHom_toMul I a

/-- The exceptional coefficient is minus the degree on the exceptional projective line. -/
theorem picardBlowupEquiv_symm_snd_eq_neg_intersectionNumber
    (hI : (I.support : Set X) = {p}) (hp : 1 < coheight p) (hE : (E).IsExceptionalCurveOfFirstKind)
    {κ : Type u} [Field κ] (e : projectiveLine κ ≅ (E).subscheme)
    (he : intersectionNumber κ (e.hom ≫ (E).subschemeι) I.blowupExceptionalClass = -1)
    (a : Additive (LineBundleClass I.blowup)) :
    ((I.picardBlowupEquiv hI hp hE).symm a).2 = -intersectionNumber κ (e.hom ≫ (E).subschemeι)
      a.toMul := by
  let P := I.picardBlowupEquiv hI hp hE
  have hb : picardBlowupHom I (P.symm a) = a := P.apply_symm_apply a
  have h := intersectionNumber_picardBlowupHom I hI e he (P.symm a)
  rw [hb] at h
  rw [h, neg_neg]

end Decomposition

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

local notation "J[" p "]" => Scheme.Hom.ker (Scheme.fromSpecResidueField _ p)

private theorem one_lt_coheight_of_ringKrullDim_stalk_eq_two {X : Scheme.{u}} {p : X}
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) : 1 < coheight p := by
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  rw [WithBot.coe_injective hdim]
  norm_num

private theorem isRegular_blowup_ker_fromSpecResidueField {X : Scheme.{u}} [IsRegular X] {p : X}
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    IsRegular J[p].blowup := by
  rw [Hom.ker_eq_vanishingIdeal_closure_range, range_fromSpecResidueField]
  exact IdealSheafData.isRegular_blowup_vanishingIdeal_closure_singleton hp hdim

variable (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] [IsRegular X] {p : X}

/-- The Picard group after blowing up a regular integral scheme at a closed point of local
dimension two is the original Picard group with one free exceptional generator. -/
def picardPointBlowupEquiv (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    Additive (LineBundleClass X) × ℤ ≃+ Additive (LineBundleClass J[p].blowup) :=
  have := isRegular_blowup_ker_fromSpecResidueField hp hdim
  J[p].picardBlowupEquiv (support_ker_fromSpecResidueField_of_isClosed hp)
    (one_lt_coheight_of_ringKrullDim_stalk_eq_two hdim)
    (IdealSheafData.isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim)

/-- The coordinates of the point-blowup equivalence use pullback in the first factor and the
class of the exceptional divisor in the second. -/
@[simp]
theorem picardPointBlowupEquiv_apply_toMul (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (a : Additive (LineBundleClass X) × ℤ) :
    (X.picardPointBlowupEquiv hp hdim a).toMul =
      pullback J[p].blowupToBase a.1.toMul * J[p].blowupExceptionalClass ^ a.2 := by
  simp only [picardPointBlowupEquiv, IdealSheafData.picardBlowupEquiv_apply_toMul]

/-- The exceptional coefficient of the point-blowup equivalence is minus the degree on the
exceptional projective line. -/
theorem picardPointBlowupEquiv_symm_snd_eq_neg_intersectionNumber (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) {κ : Type u} [Field κ]
    (e : projectiveLine κ ≅ (J[p].comap J[p].blowupToBase).subscheme)
    (he : intersectionNumber κ (e.hom ≫ (J[p].comap J[p].blowupToBase).subschemeι)
      J[p].blowupExceptionalClass = -1)
    (a : Additive (LineBundleClass J[p].blowup)) :
    ((X.picardPointBlowupEquiv hp hdim).symm a).2 =
      -intersectionNumber κ (e.hom ≫ (J[p].comap J[p].blowupToBase).subschemeι) a.toMul :=
  have := isRegular_blowup_ker_fromSpecResidueField hp hdim
  IdealSheafData.picardBlowupEquiv_symm_snd_eq_neg_intersectionNumber _
    (support_ker_fromSpecResidueField_of_isClosed hp)
    (one_lt_coheight_of_ringKrullDim_stalk_eq_two hdim)
    (IdealSheafData.isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim)
    e he a

end AlgebraicGeometry.Scheme
