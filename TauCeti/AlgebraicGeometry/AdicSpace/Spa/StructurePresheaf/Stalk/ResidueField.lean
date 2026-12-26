/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.Topology.Algebra.Valued.CompletionDense
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.LocalRing

/-!
# The completed residue field of a stalk of `Spa A`

For a complete Hausdorff Huber pair and `x ∈ Spa A`, the residue field of the prime `supp x`
of `A` maps to the residue field `k(x)` of the stalk of the structure presheaf with dense image.
Hence the two residue fields have the same completion for their valuations (Huber, *Étale
cohomology of rigid analytic varieties and adic spaces*, §1.1). At a non-analytic point, where the
completed residue field carries the discrete uniformity instead, nothing is claimed here. No
sheafiness is assumed.

## Main definitions

* `TauCeti.ValuationSpectrum.residueFieldToStalkResidueField`: the map `κ(supp x) →+* k(x)`.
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
noncomputable def residueFieldToStalkResidueField (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    x.val.supp.ResidueField →+*
      IsLocalRing.ResidueField ((presentationLimitPresheafInCommRingCat P Aplus).stalk x) :=
  letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  have hk := ker_residue_comp_presentationLimitGlobalGerm P Aplus hAplus hP x
  Ideal.ResidueField.lift x.val.supp
    ((IsLocalRing.residue _).comp (presentationLimitGlobalGerm P Aplus x)) hk.ge
    fun _ ha ↦ isUnit_iff_ne_zero.mpr fun h ↦ ha (hk.le h)

/-- On coefficients, `residueFieldToStalkResidueField` is the residue of the global germ.

This is not a `simp` lemma: `simp` rewrites the stalk in the type of the left-hand side. -/
theorem residueFieldToStalkResidueField_algebraMap (x : spa Aplus) (a : A) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    residueFieldToStalkResidueField P Aplus hAplus hP x (algebraMap A x.val.supp.ResidueField a) =
      IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus x a) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [residueFieldToStalkResidueField]
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ a

/-- The pullback of the stalk valuation on `k(x)` to `κ(supp x)` is equivalent to the valuation
of `x`. -/
theorem isEquiv_comap_residueFieldToStalkResidueField (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    ((presentationLimitStalkResidueValuation hAplus hP x).valuation.comap
      (residueFieldToStalkResidueField P Aplus hAplus hP x)).IsEquiv
        (residueFieldValuation x.val) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  set w := presentationLimitStalkResidueValuation hAplus hP x
  have h : comap (residueFieldToStalkResidueField P Aplus hAplus hP x) w =
      ofValuation (residueFieldValuation x.val) := by
    apply comap_algebraMap_residueField_injective x.val.supp
    have hcomp : (residueFieldToStalkResidueField P Aplus hAplus hP x).comp
        (algebraMap A x.val.supp.ResidueField) =
          (IsLocalRing.residue _).comp (presentationLimitGlobalGerm P Aplus x) :=
      RingHom.ext fun a ↦ residueFieldToStalkResidueField_algebraMap P Aplus hAplus hP x a
    rw [comap_algebraMap_residueField_ofValuation, ← Function.comp_apply
      (f := comap (algebraMap A x.val.supp.ResidueField)), ← comap_comp, hcomp, comap_comp,
      Function.comp_apply, comap_residue_presentationLimitStalkResidueValuation,
      comap_presentationLimitGlobalGerm]
  intro a b
  rw [Valuation.comap_apply, Valuation.comap_apply, valuation_map_le_iff h]
  exact isEquiv_valuation_ofValuation _ a b

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
/-- The residue stalk valuation pulls back to the point of the completed localisation which lies
over `x`. -/
private theorem comap_residue_comp_rationalGerm (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) (x : spa Aplus)
    (hxp : x ∈ spaBasicOpen Aplus p.num p.den) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    comap ((IsLocalRing.residue _).comp ((Presentation.completionLocObjCommRingCatIso p).inv ≫
        presentationLimitRationalGerm hAplus p hp x hxp).hom)
        (presentationLimitStalkResidueValuation hAplus hP x) =
      ((spaCompletedLocalizationHomeomorph P Aplus hP p.num p.den _
        p.hasDenominatorPower).symm ⟨x, mem_spaBasicOpen.mp hxp⟩).val := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  let := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  rw [comap_comp, Function.comp_apply,
    comap_residue_presentationLimitStalkResidueValuation, CommRingCat.hom_comp, comap_comp,
    Function.comp_apply, comap_presentationLimitRationalGerm_presentationLimitStalkValuation,
    rationalLocalizationPoint_def, comap_hom_comap_hom, Iso.inv_hom_id, CommRingCat.hom_id,
    comap_id, id_eq]

/-- On coefficients, the germ map of the completed localisation is the global germ. -/
private theorem rationalGerm_coe_algebraMap (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) (x : spa Aplus)
    (hxp : x ∈ spaBasicOpen Aplus p.num p.den) (c : A) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    ((Presentation.completionLocObjCommRingCatIso p).inv ≫
        presentationLimitRationalGerm hAplus p hp x hxp).hom
        ((algebraMap A (Localization.Away p.den) c : Localization.Away p.den) :
          Completion (Localization.Away p.den)) =
      presentationLimitGlobalGerm P Aplus x c := by
  let := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have h := DFunLike.congr_fun
    (toCompletionLoc_comp_presentationLimitRationalGerm P Aplus hAplus p hp x hxp) c
  rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    toCompletionLoc_apply] at h
  exact h

/-- The residue of the germ of an element of the localisation comes from `κ(supp x)`. -/
private theorem exists_residueFieldToStalkResidueField_eq (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) (x : spa Aplus)
    (hxp : x ∈ spaBasicOpen Aplus p.num p.den) (a : Localization.Away p.den) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    ∃ k, residueFieldToStalkResidueField P Aplus hAplus hP x k =
      IsLocalRing.residue _ (((Presentation.completionLocObjCommRingCatIso p).inv ≫
        presentationLimitRationalGerm hAplus p hp x hxp).hom
          (a : Completion (Localization.Away p.den))) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  let := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  set G := ((Presentation.completionLocObjCommRingCatIso p).inv ≫
    presentationLimitRationalGerm hAplus p hp x hxp).hom
  -- `a` is a fraction with a power of the denominator
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj p.den a
  have hgerm : ∀ c : A,
      G ((algebraMap A (Localization.Away p.den) c : Localization.Away p.den) :
        Completion (Localization.Away p.den)) = presentationLimitGlobalGerm P Aplus x c :=
    rationalGerm_coe_algebraMap P Aplus hAplus p hp x hxp
  have hden : IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus x (p.den ^ n)) ≠ 0 := by
    rw [← hgerm, map_pow]
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away p.den) p.den n).map
      (((IsLocalRing.residue _).comp G).comp Completion.coeRingHom)).ne_zero
  refine ⟨algebraMap A x.val.supp.ResidueField b /
    algebraMap A x.val.supp.ResidueField (p.den ^ n), ?_⟩
  rw [map_div₀, residueFieldToStalkResidueField_algebraMap,
    residueFieldToStalkResidueField_algebraMap, div_eq_iff hden, ← hgerm, ← hgerm, ← map_mul,
    ← map_mul, ← Completion.coe_mul, map_pow, hb]

/-- **`κ(supp x)` is dense in `k(x)`**: every element of the residue field of the stalk is
approximated by elements of `κ(supp x)` to any precision. -/
theorem exists_valuation_residueFieldToStalkResidueField_sub_lt (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    ∀ l r : IsLocalRing.ResidueField ((presentationLimitPresheafInCommRingCat P Aplus).stalk x),
      r ≠ 0 → ∃ a, (presentationLimitStalkResidueValuation hAplus hP x).valuation
          (residueFieldToStalkResidueField P Aplus hAplus hP x a - l) <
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
  obtain ⟨g, hg⟩ := exists_presentationLimitRationalGerm_hom_eq_germ hAplus x p hp hxp
    (hpUV.trans inf_le_left) hxU s
  obtain ⟨h, hh⟩ := exists_presentationLimitRationalGerm_hom_eq_germ hAplus x p hp hxp
    (hpUV.trans inf_le_right) hxV s'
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
  set w := presentationLimitStalkResidueValuation hAplus hP x
  have hcomap : comap ((IsLocalRing.residue _).comp G) w = z.val :=
    comap_residue_comp_rationalGerm P Aplus hAplus hP p hp x hxp
  have hlt : ∀ c d, z.val.valuation c < z.val.valuation d ↔
      w.valuation (IsLocalRing.residue _ (G c)) < w.valuation (IsLocalRing.residue _ (G d)) :=
    fun c d ↦ lt_iff_lt_of_le_iff_le (valuation_map_le_iff hcomap d c).symm
  have hGg : G (e.hom g) = t := by
    rw [hG, CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply, hg]
  have hGh : G (e.hom h) = u := by
    rw [hG, CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply, hh]
  have hzc : z.val.valuation.IsContinuous :=
    (isContinuous_def _).mp ((mem_cont_iff _).mp (spa_subset_cont _ z.property))
  have hne : z.val.valuation (e.hom h) ≠ 0 := by
    refine (valuation_map_eq_zero_iff hcomap _).not.mp ?_
    rw [RingHom.comp_apply, hGh]
    exact (Valuation.ne_zero_iff _).mpr hr
  obtain ⟨a, ha⟩ := (Completion.denseRange_coe :
    DenseRange ((↑) : Localization.Away p.den → _)).mem_nhds (hzc.sub_lt_mem_nhds (e.hom g) hne)
  rw [Set.mem_ofPred_eq, hlt, map_sub, map_sub, hGg, hGh] at ha
  obtain ⟨k, hk⟩ := exists_residueFieldToStalkResidueField_eq P Aplus hAplus hP p hp x hxp a
  exact ⟨k, by rw [hk]; exact ha⟩

/-- **The completed residue field of the stalk at `x`** is the completed residue field of the
point `x` of the valuation spectrum.

Both completions are taken for the valuation topology. At a non-analytic point the completed
residue field of an adic space uses the discrete topology, which this map does not address. -/
noncomputable def stalkResidueFieldCompletionEquiv (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    (residueFieldValuation x.val).Completion ≃+*
      (presentationLimitStalkResidueValuation hAplus hP x).valuation.Completion :=
  letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  Valuation.completionRingEquivOfDense _ _ (residueFieldToStalkResidueField P Aplus hAplus hP x)
    (isEquiv_comap_residueFieldToStalkResidueField P Aplus hAplus hP x)
    (exists_valuation_residueFieldToStalkResidueField_sub_lt P Aplus hAplus hP x)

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
    Valuation.completionRingEquivOfDense_coe,
    ← residueFieldToStalkResidueField_algebraMap P Aplus hAplus hP]
  -- both sides are the class of `residueFieldToStalkResidueField` applied to `a`:
  -- `WithVal.map_apply` and `WithVal.algebraMap_right_apply` hold by definition
  rfl

/-- On the residue field of `supp x`, the isomorphism of completed residue fields is
`residueFieldToStalkResidueField`.

This is not a `simp` lemma: `simp` rewrites the stalk in the type of the right-hand side. -/
theorem stalkResidueFieldCompletionEquiv_coe (x : spa Aplus)
    (a : WithVal (residueFieldValuation x.val)) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    stalkResidueFieldCompletionEquiv P Aplus hAplus hP x
        (a : (residueFieldValuation x.val).Completion) =
      ((WithVal.toVal (presentationLimitStalkResidueValuation hAplus hP x).valuation
        (residueFieldToStalkResidueField P Aplus hAplus hP x a.ofVal) :
          WithVal (presentationLimitStalkResidueValuation hAplus hP x).valuation) :
        (presentationLimitStalkResidueValuation hAplus hP x).valuation.Completion) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [stalkResidueFieldCompletionEquiv, Valuation.completionRingEquivOfDense_coe,
    WithVal.map_apply]

/-- The isomorphism of completed residue fields is continuous. -/
theorem continuous_stalkResidueFieldCompletionEquiv (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    Continuous (stalkResidueFieldCompletionEquiv P Aplus hAplus hP x) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [stalkResidueFieldCompletionEquiv]
  exact Valuation.continuous_completionRingEquivOfDense _ _

/-- The inverse of the isomorphism of completed residue fields is continuous. -/
theorem continuous_stalkResidueFieldCompletionEquiv_symm (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    Continuous (stalkResidueFieldCompletionEquiv P Aplus hAplus hP x).symm := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [stalkResidueFieldCompletionEquiv]
  exact Valuation.continuous_completionRingEquivOfDense_symm _ _

/-- The isomorphism of completed residue fields is compatible with the extended valuations. -/
theorem isEquiv_comap_stalkResidueFieldCompletionEquiv (x : spa Aplus) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
    ((Valued.v :
        Valuation (presentationLimitStalkResidueValuation hAplus hP x).valuation.Completion _).comap
      (stalkResidueFieldCompletionEquiv P Aplus hAplus hP x).toRingHom).IsEquiv
      (Valued.v : Valuation (residueFieldValuation x.val).Completion _) := by
  have := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  rw [stalkResidueFieldCompletionEquiv]
  exact Valuation.isEquiv_comap_completionRingEquivOfDense _ _

end TauCeti.ValuationSpectrum

end
