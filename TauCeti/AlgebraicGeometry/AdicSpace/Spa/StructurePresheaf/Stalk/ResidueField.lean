/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.Topology.Algebra.Valued.CompletionDense
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.LocalRing

/-!
# The completed residue field of a stalk of `Spa A`

For a complete Hausdorff Huber pair and `x ∈ Spa A`, the residue field of the prime `supp x`
of `A` maps to the residue field `k(x)` of the stalk of the structure presheaf with dense image.
Hence the two completed residue fields agree (Huber, *Étale cohomology of rigid analytic varieties
and adic spaces*, §1.1). No sheafiness is assumed.

## Main definitions

* `TauCeti.ValuationSpectrum.residueFieldToStalk`: the map `κ(supp x) →+* k(x)`.
* `TauCeti.ValuationSpectrum.stalkResidueFieldCompletionEquiv`: the isomorphism of completions.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace UniformSpace

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

universe u

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
  (P : PairOfDefinition A) (Aplus : Subring A)
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Aplus)

/-- The map from `A` to the residue field of the stalk at `x` has kernel `supp x`. -/
theorem ker_residue_comp_presentationLimitGlobalGerm (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    RingHom.ker ((IsLocalRing.residue _).comp (presentationLimitGlobalGerm P Aplus x)) =
      x.val.supp := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  ext a
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    ← supp_presentationLimitStalkValuation hAplus hP x, ← Ideal.mem_comap, ← supp_comap,
    comap_presentationLimitGlobalGerm P Aplus hAplus hP x]

/-- The map from the residue field of the prime `supp x` to the residue field of the stalk. -/
noncomputable def residueFieldToStalk (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    x.val.supp.ResidueField →+*
      IsLocalRing.ResidueField ((presentationLimitPresheafInCommRingCat P Aplus).stalk x) :=
  letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  have hk := ker_residue_comp_presentationLimitGlobalGerm P Aplus hAplus hP x
  IsFractionRing.lift (A := A ⧸ x.val.supp)
    (g := Ideal.Quotient.lift x.val.supp
      ((IsLocalRing.residue _).comp (presentationLimitGlobalGerm P Aplus x))
      fun a ha ↦ by rwa [← hk] at ha)
    (RingHom.lift_injective_of_ker_le_ideal _ _ hk.le)

/-- On coefficients, `residueFieldToStalk` is the residue of the global germ.

This is not a `simp` lemma: `simp` rewrites the stalk in the type of the left-hand side. -/
theorem residueFieldToStalk_algebraMap (x : spa Aplus) (a : A) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    residueFieldToStalk P Aplus hAplus hP x (algebraMap A x.val.supp.ResidueField a) =
      IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus x a) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [IsScalarTower.algebraMap_apply A (A ⧸ x.val.supp) x.val.supp.ResidueField,
    Ideal.Quotient.algebraMap_eq, residueFieldToStalk, IsFractionRing.lift_algebraMap]
  exact Ideal.Quotient.lift_mk _ _ _

/-- The stalk valuation on `k(x)` restricts to the valuation of `x` on `κ(supp x)`. -/
theorem isEquiv_comap_residueFieldToStalk (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    ((presentationLimitStalkResidueValuation hAplus hP x).valuation.comap
      (residueFieldToStalk P Aplus hAplus hP x)).IsEquiv (residueFieldValuation x.val) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  set w := presentationLimitStalkResidueValuation hAplus hP x
  have h : comap (residueFieldToStalk P Aplus hAplus hP x) w =
      ofValuation (residueFieldValuation x.val) := by
    apply comap_algebraMap_residueField_injective x.val.supp
    have hcomp : (residueFieldToStalk P Aplus hAplus hP x).comp
        (algebraMap A x.val.supp.ResidueField) =
          (IsLocalRing.residue _).comp (presentationLimitGlobalGerm P Aplus x) :=
      RingHom.ext fun a ↦ residueFieldToStalk_algebraMap P Aplus hAplus hP x a
    rw [comap_algebraMap_residueField_ofValuation, ← Function.comp_apply
      (f := comap (algebraMap A x.val.supp.ResidueField)), ← comap_comp, hcomp, comap_comp,
      Function.comp_apply, comap_residue_presentationLimitStalkResidueValuation,
      comap_presentationLimitGlobalGerm]
  have h' : ofValuation (w.valuation.comap (residueFieldToStalk P Aplus hAplus hP x)) =
      ofValuation (residueFieldValuation x.val) := by
    rw [← comap_ofValuation, ofValuation_valuation, h]
  exact (isEquiv_valuation_ofValuation _).symm.trans
    (h' ▸ isEquiv_valuation_ofValuation (residueFieldValuation x.val))

/-- **`κ(supp x)` is dense in `k(x)`**: every element of the residue field of the stalk is
approximated by elements of `κ(supp x)` to any precision. -/
theorem exists_valuation_residueFieldToStalk_sub_lt (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    ∀ l r : IsLocalRing.ResidueField ((presentationLimitPresheafInCommRingCat P Aplus).stalk x),
      r ≠ 0 → ∃ a, (presentationLimitStalkResidueValuation hAplus hP x).valuation
          (residueFieldToStalk P Aplus hAplus hP x a - l) <
        (presentationLimitStalkResidueValuation hAplus hP x).valuation r := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  intro l r hr
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective l
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  -- represent `t` and `u` over one rational neighbourhood
  obtain ⟨U, hxU, s, hs⟩ := (presentationLimitPresheafInCommRingCat P Aplus).exists_germ_eq t
  obtain ⟨V, hxV, s', hs'⟩ := (presentationLimitPresheafInCommRingCat P Aplus).exists_germ_eq u
  obtain ⟨p, hp, hxp, hpUV⟩ := exists_presentation_mem_spaBasicOpen_le P
    (U := U ⊓ V) (x := x) ⟨hxU, hxV⟩
  have key : ∀ (W : Opens ↥(spa Aplus)) (_ : spaBasicOpen Aplus p.num p.den ≤ W) (hxW : x ∈ W)
      (s : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op W)),
      ∃ g, (presentationLimitRationalGerm hAplus p hp x hxp).hom g =
        (presentationLimitPresheafInCommRingCat P Aplus).germ W x hxW s := by
    intro W hle hxW s
    refine ⟨(presentationLimitRationalIsoInCommRingCat hAplus p hp).hom
      ((presentationLimitPresheafInCommRingCat P Aplus).map (homOfLE hle).op s), ?_⟩
    rw [presentationLimitRationalGerm_def, CommRingCat.comp_apply, Iso.hom_inv_id_apply,
      TopCat.Presheaf.germ_res_apply]
  obtain ⟨g, hg⟩ := key U (hpUV.trans inf_le_left) hxU s
  obtain ⟨h, hh⟩ := key V (hpUV.trans inf_le_right) hxV s'
  rw [hs] at hg
  rw [hs'] at hh
  -- pass to the completed localisation
  let := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  set e := Presentation.completionLocObjCommRingCatIso p
  set G := (e.inv ≫ presentationLimitRationalGerm hAplus p hp x hxp).hom with hG
  set z := ((spaCompletedLocalizationHomeomorph P Aplus hP p.num p.den _
    p.hasDenominatorPower).symm ⟨x, mem_spaBasicOpen.mp hxp⟩)
  set w := presentationLimitStalkResidueValuation hAplus hP x with hw
  have hcomap : comap ((IsLocalRing.residue _).comp G) w = z.val := by
    rw [comap_comp, Function.comp_apply, hw,
      comap_residue_presentationLimitStalkResidueValuation, hG, CommRingCat.hom_comp, comap_comp,
      Function.comp_apply, comap_presentationLimitRationalGerm_presentationLimitStalkValuation,
      rationalLocalizationPoint_def, comap_hom_comap_hom, Iso.inv_hom_id, CommRingCat.hom_id,
      comap_id, id_eq]
  have hlt : ∀ c d, z.val.valuation c < z.val.valuation d ↔
      w.valuation (IsLocalRing.residue _ (G c)) < w.valuation (IsLocalRing.residue _ (G d)) := by
    intro c d
    rw [← hcomap, ← not_le, ← not_le, valuation_le_iff, valuation_le_iff, comap_vle,
      RingHom.comp_apply, RingHom.comp_apply]
  have hGg : G (e.hom g) = t := by
    rw [hG, CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply, hg]
  have hGh : G (e.hom h) = u := by
    rw [hG, CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply, hh]
  have hh0 : z.val.valuation 0 < z.val.valuation (e.hom h) := by
    rw [hlt, map_zero, map_zero, map_zero, hGh]
    exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr)
  have hzc : z.val.valuation.IsContinuous :=
    (isContinuous_def _).mp ((mem_cont_iff _).mp (spa_subset_cont _ z.property))
  have hO : IsOpen {c | z.val.valuation (c - e.hom g) < z.val.valuation (e.hom h)} :=
    (Valuation.isContinuous_def.mp hzc (e.hom h)).preimage (continuous_sub_right (e.hom g))
  obtain ⟨a, ha⟩ := (Completion.denseRange_coe :
    DenseRange ((↑) : Localization.Away p.den → _)).exists_mem_open hO
    ⟨e.hom g, show z.val.valuation (e.hom g - e.hom g) < _ by rwa [sub_self]⟩
  rw [Set.mem_ofPred_eq, hlt, map_sub, map_sub, hGg, hGh] at ha
  -- the approximant is a fraction with a power of the denominator
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers p.den) a
  have hgerm : ∀ c : A,
      G ((algebraMap A (Localization.Away p.den) c : Localization.Away p.den) :
        Completion (Localization.Away p.den)) = presentationLimitGlobalGerm P Aplus x c := by
    intro c
    have h := DFunLike.congr_fun
      (presentationLimitRationalGerm_comp_toCompletionLoc P Aplus hAplus p hp x hxp) c
    rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      toCompletionLoc_apply] at h
    exact h
  have hden : IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus x (p.den ^ n)) ≠ 0 := by
    rw [← hgerm, map_pow]
    exact (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away p.den) p.den).pow n).map
      (((IsLocalRing.residue _).comp G).comp Completion.coeRingHom)).ne_zero
  refine ⟨algebraMap A x.val.supp.ResidueField b /
    algebraMap A x.val.supp.ResidueField (p.den ^ n), ?_⟩
  have hfrac : residueFieldToStalk P Aplus hAplus hP x
      (algebraMap A x.val.supp.ResidueField b /
        algebraMap A x.val.supp.ResidueField (p.den ^ n)) =
      IsLocalRing.residue _ (G a) := by
    rw [map_div₀, residueFieldToStalk_algebraMap, residueFieldToStalk_algebraMap,
      div_eq_iff hden, ← hgerm, ← hgerm, ← map_mul, ← map_mul,
      ← Completion.coe_mul, hb]
  rw [hfrac]
  exact ha

/-- **The completed residue field of the stalk at `x`** is the completed residue field of the
point `x` of the valuation spectrum. -/
noncomputable def stalkResidueFieldCompletionEquiv (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    (residueFieldValuation x.val).Completion ≃+*
      (presentationLimitStalkResidueValuation hAplus hP x).valuation.Completion :=
  letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  Valuation.completionRingEquivOfDense _ _ (residueFieldToStalk P Aplus hAplus hP x)
    (isEquiv_comap_residueFieldToStalk P Aplus hAplus hP x)
    (exists_valuation_residueFieldToStalk_sub_lt P Aplus hAplus hP x)

/-- On coefficients, the isomorphism of completed residue fields is the residue of the global
germ. -/
@[simp]
theorem stalkResidueFieldCompletionEquiv_residueFieldCompletionMap (x : spa Aplus) (a : A) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    stalkResidueFieldCompletionEquiv P Aplus hAplus hP x (residueFieldCompletionMap x.val a) =
      ((WithVal.toVal (presentationLimitStalkResidueValuation hAplus hP x).valuation
        (IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus x a)) :
          WithVal (presentationLimitStalkResidueValuation hAplus hP x).valuation) :
        (presentationLimitStalkResidueValuation hAplus hP x).valuation.Completion) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [residueFieldCompletionMap_apply, stalkResidueFieldCompletionEquiv,
    Valuation.completionRingEquivOfDense_coe, ← residueFieldToStalk_algebraMap P Aplus hAplus hP]
  rfl

variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  (P' : PairOfDefinition B) (Bplus : Subring B)
  (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)

/-- The residue-field map of a morphism `Spa B ⟶ Spa A` is compatible with its ring map
`A →+* B`. -/
theorem residueFieldMap_residue_presentationLimitGlobalGerm
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (x : presentationLimitPreAdicSpace P' Bplus hBplus hP') (a : A) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP (f.base x)
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hBplus hP' x
    f.residueFieldMap x
        (IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus (f.base x) a)) =
      IsLocalRing.residue _ (presentationLimitGlobalGerm P' Bplus x
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f a)) := by
  refine (PreAdicSpace.Hom.residueFieldMap_residue f x _).trans ?_
  exact congrArg (IsLocalRing.residue _) (DFunLike.congr_fun
    (presentationLimitGlobalGerm_comp_presentationLimitHomRingHom P Aplus hAplus hP P' Bplus
      hBplus hP' f x) a).symm

end TauCeti.ValuationSpectrum

end
