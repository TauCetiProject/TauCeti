/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.Ideal.AffineBlowup.StrictTransform
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# Multiplicities in total transforms of Cartier divisors

When the associated graded ring of the center has no zero divisors, on a blowup chart of an
order-one nonzerodivisor the total-transform ideal of an equation of order `m` factors as the
ideal of the strict transform times the `m`th exceptional power. Since the associated graded
ring of a regular local ring is a domain, for an effective Cartier divisor on a scheme blown up
at a closed point with regular local ring this gives the global formula with the stalk order as
exponent (`IsEffectiveCartier.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed`). The
comparison is made on the blowup of the local spectrum and on the exceptional complement.

The chart calculation adapts `QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Multiplicity.lean`
from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

private theorem comap_ker_blowupMap_of_principal (I D : X.IdealSheafData)
    {B : Type u} [CommRing B] (c : Spec (.of B) ⟶ I.blowup) [Flat c] {e f : B}
    (hD : (D.comap I.blowupToBase).comap c =
      ofIdealTop ((Ideal.span {f}).map (Scheme.ΓSpecIso (.of B)).inv.hom))
    (hE : (I.comap I.blowupToBase).comap c =
      ofIdealTop ((Ideal.span {e}).map (Scheme.ΓSpecIso (.of B)).inv.hom)) :
    let q := Ideal.Quotient.mk (Ideal.span {f})
    ((I.blowupMap D.subschemeι).ker).comap c =
      (Spec.map (CommRingCat.ofHom ((algebraMap _ (Localization.Away (q e))).comp q))).ker := by
  let Q := B ⧸ Ideal.span {f}
  let q : B →+* Q := Ideal.Quotient.mk _
  let d := Spec.map (CommRingCat.ofHom q)
  let l := Spec.map (CommRingCat.ofHom (algebraMap Q (Localization.Away (q e))))
  have : IsClosedImmersion d := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hd : d.ker = (D.comap I.blowupToBase).comap c := by
    rw [hD, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  let V : (Spec (.of B)).Opens := c ⁻¹ᵁ (I.comap I.blowupToBase).support.compl
  have hV : V = (PrimeSpectrum.basicOpen e : (Spec (.of B)).Opens) := by
    dsimp only [V]
    rw [← compl_support_comap, hE]
    apply TopologicalSpace.Opens.ext
    -- Express both opens as complements of the same zero locus in the affine spectrum.
    change ((ofIdealTop ((Ideal.span {e}).map (Scheme.ΓSpecIso (.of B)).inv.hom)).support :
      Set (Spec (.of B)))ᶜ = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B))
    rw [coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap,
      Ideal.comap_map_of_bijective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv),
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl, PrimeSpectrum.zeroLocus_span]
    rfl
  have hl : Set.range l = Set.range (d ⁻¹ᵁ V).ι := by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι, hV, SpecMap_preimage_basicOpen]
    exact congrArg SetLike.coe (Scheme.Hom.opensRange_localizationAway (R := .of Q) (q e))
  let iso := IsOpenImmersion.isoOfRangeEq l (d ⁻¹ᵁ V).ι hl
  have hcomp : iso.hom ≫ (d ⁻¹ᵁ V).ι = l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hl
  dsimp only
  rw [comap_ker_blowupMap_subschemeι_eq_map_comap, comap_comp D, ← hd,
    ← ker_eq_comap_of_isPullback d (isPullback_morphismRestrict d V), map_ker,
    morphismRestrict_ι, CommRingCat.ofHom_comp, Spec.map_comp]
  -- Use the localization arrows as named maps to compare the two kernels.
  change ((d ⁻¹ᵁ V).ι ≫ d).ker = (l ≫ d).ker
  rw [← hcomp, Category.assoc]
  exact (Scheme.Hom.ker_comp_of_isIso iso.hom _).symm

/-- If the associated graded ring of the center has no zero divisors, then on the affine blowup
chart of an order-one nonzerodivisor, the total transform of a principal equation of order `m` is
the strict transform times the `m`th exceptional power. -/
theorem comap_eq_pow_mul_ker_blowupMap_on_affineBlowupChart (I D : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a f : Γ(X, U)}
    [NoZeroDivisors (I.ideal ⟨U, hU⟩).AssociatedGraded]
    (ha : a ∈ I.ideal ⟨U, hU⟩) (ha₂ : a ∉ I.ideal ⟨U, hU⟩ ^ 2)
    (haReg : IsLeftRegular a) (hD : D.ideal ⟨U, hU⟩ = Ideal.span {f}) {m : ℕ}
    (hf : f ∈ I.ideal ⟨U, hU⟩ ^ m) (hf' : f ∉ I.ideal ⟨U, hU⟩ ^ (m + 1)) :
    let c := affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU
    (D.comap I.blowupToBase).comap c =
      ((I.comap I.blowupToBase).comap c) ^ m * ((I.blowupMap D.subschemeι).ker).comap c := by
  let J := I.ideal ⟨U, hU⟩
  let B := J.affineBlowup a (Localization.Away a)
  let c := affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU
  have hD' : (D.comap I.blowupToBase).comap c =
      ofIdealTop ((Ideal.span {algebraMap Γ(X, U) B f}).map
        (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    rw [comap_affineBlowupι_blowupChart hU (Localization.Away a) ha, hD, Ideal.map_span,
      Set.image_singleton]
  have hI' := comap_affineBlowupι_blowupChart (I := I) (L := I) hU (Localization.Away a) ha
  have hE := hI'.trans (by rw [Ideal.map_algebraMap_affineBlowup ha])
  have : IsOpenImmersion c := IsOpenImmersion.comp _ _
  have hstr := comap_ker_blowupMap_of_principal I D c hD' hE
  dsimp only at hstr ⊢
  rw [hstr, hI', comap_affineBlowupι_blowupChart hU (Localization.Away a) ha, hD,
    Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ← ofIdealTop_pow, ← Ideal.map_pow,
    ← ofIdealTop_mul, ← Ideal.map_mul,
    Ideal.map_span_singleton_eq_pow_mul_ker_away_quotient_affineBlowup ha ha₂ haReg hf hf']

/-- Suppose that on an affine open the associated graded ring of the center has no zero divisors,
the center is generated by order-one nonzerodivisors, and `D` is principal, generated by an
equation of exact order `m`. Then the chart factorizations give the total-transform formula over
the entire affine open. -/
theorem comap_eq_pow_mul_ker_blowupMap_on_blowupChart (I D : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    [NoZeroDivisors (I.ideal ⟨U, hU⟩).AssociatedGraded]
    {ι : Type*} (a : ι → Γ(X, U)) (ha : Ideal.span (Set.range a) = I.ideal ⟨U, hU⟩)
    (ha₂ : ∀ i, a i ∉ I.ideal ⟨U, hU⟩ ^ 2) (haReg : ∀ i, IsLeftRegular (a i))
    (hD : D.ideal ⟨U, hU⟩ = Ideal.span {f}) {m : ℕ}
    (hf : f ∈ I.ideal ⟨U, hU⟩ ^ m) (hf' : f ∉ I.ideal ⟨U, hU⟩ ^ (m + 1)) :
    (D.comap I.blowupToBase).comap (I.blowupChart hU) =
      ((I.comap I.blowupToBase).comap (I.blowupChart hU)) ^ m *
        ((I.blowupMap D.subschemeι).ker).comap (I.blowupChart hU) := by
  have hmem (i : ι) : a i ∈ I.ideal ⟨U, hU⟩ := by
    rw [← ha]
    exact Ideal.subset_span (Set.mem_range_self i)
  let chart (i : ι) := affineBlowupι (Localization.Away (a i)) (hmem i)
  apply ext_of_comap_iSup_opensRange_eq_top chart (iSup_opensRange_affineBlowupι ha)
  intro i
  simpa only [comap_mul, comap_pow, ← comap_comp, chart, Category.assoc] using
    I.comap_eq_pow_mul_ker_blowupMap_on_affineBlowupChart D hU (hmem i) (ha₂ i)
      (haReg i) hD hf hf'

section Affine

variable [IsAffine X] [IsRegularLocalRing Γ(X, (⊤ : X.Opens))]

/-- In the blowup of the spectrum of a regular local ring at its closed point, a principal
equation of order `m` has total transform equal to its strict transform times the `m`th
exceptional power. -/
theorem comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isRegularLocalRing (I D : X.IdealSheafData)
    (hI : I.ideal ⟨⊤, isAffineOpen_top X⟩ = maximalIdeal Γ(X, (⊤ : X.Opens)))
    {f : Γ(X, (⊤ : X.Opens))} (hD : D.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {f})
    {m : ℕ} (hf : f ∈ maximalIdeal Γ(X, (⊤ : X.Opens)) ^ m)
    (hf' : f ∉ maximalIdeal Γ(X, (⊤ : X.Opens)) ^ (m + 1)) :
    D.comap I.blowupToBase = (I.comap I.blowupToBase) ^ m * (I.blowupMap D.subschemeι).ker := by
  let R := Γ(X, (⊤ : X.Opens))
  let hU := isAffineOpen_top X
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  let a : s → R := Subtype.val
  have ha : Ideal.span (Set.range a) = I.ideal ⟨⊤, hU⟩ := by
    rw [Subtype.range_val, hI]
    exact hspan
  -- A member of a minimal generating set of the maximal ideal lies outside its square:
  -- otherwise, by Nakayama's lemma, the remaining members would already generate it.
  have ha₂ : ∀ i, a i ∉ I.ideal ⟨⊤, hU⟩ ^ 2 := by
    classical
    rintro ⟨x, hx⟩ hx2
    rw [hI] at hx2
    have hle : maximalIdeal R ≤ Ideal.span (s.erase x : Set R) := by
      refine Submodule.le_of_le_smul_of_le_jacobson (maximalIdeal R).fg_of_isNoetherianRing
        (ringJacobson_eq_maximalIdeal R).ge ?_
      rw [smul_eq_mul, ← pow_two]
      calc maximalIdeal R = Ideal.span {x} ⊔ Ideal.span (s.erase x : Set R) := by
            rw [← Ideal.span_union, ← Set.insert_eq, ← Finset.coe_insert, Finset.insert_erase hx]
            exact hspan.symm
        _ ≤ Ideal.span (s.erase x : Set R) ⊔ maximalIdeal R ^ 2 := by
          rw [sup_comm]
          exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hx2) _
    have heq : Submodule.span R (s.erase x : Set R) = maximalIdeal R :=
      le_antisymm (Ideal.span_le.mpr fun y hy ↦ hspan ▸ Ideal.subset_span
        (Finset.mem_of_mem_erase hy)) hle
    have hrank := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (s.erase x).finite_toSet
    rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem hx] at hrank
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have haReg (i : s) : IsLeftRegular (a i) := by
    refine (IsRegular.of_ne_zero (a := a i) fun h ↦ ha₂ i ?_).left
    rw [h]
    exact Ideal.zero_mem _
  have : NoZeroDivisors (I.ideal ⟨⊤, hU⟩).AssociatedGraded :=
    hI.symm ▸ (inferInstance : NoZeroDivisors (maximalIdeal R).AssociatedGraded)
  have : IsIso (I.blowupChart hU) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [opensRange_blowupChart, Scheme.Hom.preimage_top])
  apply (comap_inj_of_isIso (I.blowupChart hU)).mp
  rw [comap_mul, comap_pow]
  exact I.comap_eq_pow_mul_ker_blowupMap_on_blowupChart D hU a ha ha₂ haReg hD
    (hI.symm ▸ hf) (hI.symm ▸ hf')

end Affine

omit [IsLocallyNoetherian X] in
private theorem eq_of_comap_blowupMap_fromSpecStalk_of_comap_exceptionalCompl
    (I : X.IdealSheafData) (p : X) (hI : (I.support : Set X) = {p})
    {D F : I.blowup.IdealSheafData}
    (hlocal : D.comap (I.blowupMap (X.fromSpecStalk p)) =
      F.comap (I.blowupMap (X.fromSpecStalk p)))
    (hoff : let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
      D.comap W.ι = F.comap W.ι) : D = F := by
  have h (R : Type u) [CommRing R] [IsLocalRing R] (q : Spec (.of R) ⟶ I.blowup) :
      D.comap q = F.comap q := by
    let π := I.blowupToBase
    by_cases hp : (q ≫ π) (closedPoint R) = p
    · obtain ⟨b, hb⟩ : ∃ b : Spec (.of R) ⟶ Spec (X.presheaf.stalk p),
          b ≫ X.fromSpecStalk p = q ≫ π := by
        rw [← hp]
        exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q ≫ π)⟩
      let sq := I.isPullback_blowupMap_of_flat (X.fromSpecStalk p)
      rw [← sq.lift_snd b q hb, comap_comp, comap_comp, hlocal]
    · let W : I.blowup.Opens := (I.comap π).support.compl
      have hw : (closedPoint R : Spec (.of R)) ∈ q ⁻¹ᵁ W := by
        dsimp only [W]
        rw [compl_support_comap, ← Scheme.Hom.comp_preimage]
        apply (Scheme.Hom.mem_preimage (q ≫ π) (x := (closedPoint R : Spec (.of R)))).mpr
        have hnot : (q ≫ π) (closedPoint R) ∉ (I.support : Set X) := by simpa [hI] using hp
        exact hnot
      have hrange : Set.range q ⊆ Set.range W.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        exact (IsLocalRing.specializes_closedPoint z).mem_open (q ⁻¹ᵁ W).isOpen hw
      rw [← IsOpenImmersion.lift_fac W.ι q hrange, comap_comp, comap_comp, hoff]
  exact le_antisymm (le_of_comap_Spec_isLocalRing fun R _ _ q ↦ (h R q).le)
    (le_of_comap_Spec_isLocalRing fun R _ _ q ↦ (h R q).ge)

private theorem comap_blowupToBase_eq_pow_mul_ker_blowupMap_on_localSpectrum
    (I : X.IdealSheafData) (p : X) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hI : I.stalkIdeal p = maximalIdeal _)
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    let ψ := X.fromSpecStalk p
    let I' := I.comap ψ
    let D' := D.comap ψ
    D'.comap I'.blowupToBase =
      (I'.comap I'.blowupToBase) ^ (D.stalkOrder p).toNat * (I'.blowupMap D'.subschemeι).ker := by
  obtain ⟨U, hpU, f, hf, heq⟩ := (isEffectiveCartier_iff D).mp hD p
  let hU : IsAffineOpen U.val := U.property
  let R := X.presheaf.stalk p
  let g := X.presheaf.germ U.val p hpU
  let ψ := X.fromSpecStalk p
  let Y := Spec R
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let V : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let I' := I.comap ψ
  let D' := D.comap ψ
  have hψ (J : X.IdealSheafData) : (J.comap ψ).ideal V = (J.stalkIdeal p).map e.toRingHom := by
    dsimp only [ψ]
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hpU, IsAffineOpen.fromSpecStalk,
      comap_SpecMap_fromSpec_eq_ofIdealTop, ← J.stalkIdeal_eq_map U p hpU]
    let Jₚ := (J.stalkIdeal p).map (Scheme.ΓSpecIso R).inv.hom
    -- Read global sections through the affine correspondence.
    change (ofIdealTop Jₚ).ideal ⟨⊤, isAffineOpen_top Y⟩ = Jₚ
    exact (equivOfIsAffine (X := Y)).apply_symm_apply Jₚ
  have hD' : D.stalkIdeal p = Ideal.span {g f} := by
    rw [D.stalkIdeal_eq_map U p hpU, heq, Ideal.map_span, Set.image_singleton]
  let : Algebra Γ(X, U) R := g.hom.toAlgebra
  have : IsLocalization.AtPrime R (U.property.primeIdealOf ⟨p, hpU⟩).asIdeal :=
    U.property.isLocalization_stalk ⟨p, hpU⟩
  have hreg : IsSMulRegular R (g f) :=
    (isSMulRegular_algebraMap_iff R).mp (hf.of_isLocalization R
      (U.property.primeIdealOf ⟨p, hpU⟩).asIdeal.primeCompl)
  have hord : D.stalkOrder p ≠ ⊤ := by
    rw [D.stalkOrder_def, ne_eq, Ideal.localOrder_eq_top_iff_eq_bot, hD',
      Ideal.span_singleton_eq_bot]
    exact hreg.isLeftRegular.ne_zero
  have hm := ENat.natCast_toNat hord
  let : IsRegularLocalRing Γ(Y, (⊤ : Y.Opens)) := IsRegularLocalRing.of_ringEquiv e
  have hI' : I'.ideal V = maximalIdeal Γ(Y, (⊤ : Y.Opens)) :=
    (hψ I).trans (hI.symm ▸ map_ringEquiv_maximalIdeal e)
  have hEq : D'.ideal V = Ideal.span {e (g f)} := by
    rw [hψ, hD', Ideal.map_span, Set.image_singleton,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have hmem (n : ℕ) : e (g f) ∈ maximalIdeal Γ(Y, (⊤ : Y.Opens)) ^ n ↔
      (n : ℕ∞) ≤ D.stalkOrder p := by
    rw [D.natCast_le_stalkOrder_iff, hD', Ideal.span_singleton_le_iff_mem,
      ← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
    exact ⟨fun h ↦ by
      rwa [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ e.bijective] at h,
      Ideal.mem_map_of_mem _⟩
  exact I'.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isRegularLocalRing D' hI' hEq
    ((hmem _).mpr hm.le) (fun h ↦ by
      have hle := (hmem _).mp h
      rw [← hm] at hle
      exact Nat.not_succ_le_self _ (by exact_mod_cast hle))

/-- The total transform of an effective Cartier divisor in the blowup of a closed point is its
strict transform plus the stalk order times the exceptional divisor, provided the local ring at
the center is regular. Here the equality is written as a product of ideal sheaves on the
blowup. -/
theorem IsEffectiveCartier.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) {p : X}
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)] :
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    D.comap I.blowupToBase =
      (I.comap I.blowupToBase) ^ (D.stalkOrder p).toNat * (I.blowupMap D.subschemeι).ker := by
  let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
  let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
  obtain ⟨U, hpU, _⟩ := (isEffectiveCartier_iff D).mp hD p
  have hI : I.stalkIdeal p = maximalIdeal (X.presheaf.stalk p) := by
    rw [I.stalkIdeal_eq_map U p hpU]
    have h := map_ideal_vanishingIdeal_closure_singleton_of_specializes
      (U := U) hpU (specializes_refl p)
    simpa only [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id] using h
  have hs : (I.support : Set X) = {p} := by
    rw [coe_support_vanishingIdeal, Closeds.coe_mk, hp.closure_eq]
  refine I.eq_of_comap_blowupMap_fromSpecStalk_of_comap_exceptionalCompl p hs ?_ ?_
  · rw [comap_mul, comap_pow, comap_comap_blowupMap,
      comap_ker_blowupMap_subschemeι_blowupMap_of_flat, ← comap_comp, blowupMap_blowupToBase,
      comap_comp]
    exact I.comap_blowupToBase_eq_pow_mul_ker_blowupMap_on_localSpectrum p hI hD
  · have hW : (I.comap I.blowupToBase).comap W.ι = ⊤ :=
      (comap_eq_top_iff _ _).mpr (Scheme.Opens.ι_preimage_self W)
    dsimp only
    rw [comap_mul, comap_pow, hW, ← one_eq_top, one_pow, one_mul,
      comap_ker_blowupMap_subschemeι_compl_support_eq_comap]

end AlgebraicGeometry.Scheme.IdealSheafData
