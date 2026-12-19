/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

public import TauCeti.AlgebraicGeometry.Blowup.Modification
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.DivisorialValuation
import TauCeti.RingTheory.Subring.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.DivisorialValuation
import TauCeti.RingTheory.Valuation.Discrete.IteratedDivision
import TauCeti.RingTheory.Valuation.Ideal.Map
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-!
# Zariski's lemma for divisorial valuations

Iteratively blowing up the center of a DVR `V ⊆ K(X)` yields stages (`ZariskiStage`,
`zariskiStage`) exhausting `V` (`iSup_stalkSubringOver_zariskiStage`). For divisorial valuations,
some finite stage has center stalk equal to `V`
(`exists_zariskiStage_stalkSubringOver_eq_and_ord_eq`, Kollár–Mori Lemma 2.45).
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace TauCeti.Localization

namespace TauCeti.AlgebraicGeometry

open Scheme.Hom

universe u

/-- A blowup tower of length `n` over `X` equipped with a compatible lift from `Spec V`.
The Zariski sequence chooses each successive blowup using the center of this lift. -/
structure ZariskiStage (X : Scheme.{u}) [IsIntegral X] (V : ValuationSubring X.functionField)
    (n : ℕ) where
  /-- The scheme at stage `n`. -/
  scheme : Scheme.{u}
  [isIntegral : IsIntegral scheme]
  [isLocallyNoetherian : IsLocallyNoetherian scheme]
  /-- The blowup tower of length `n` from `scheme` down to `X`. -/
  tower : BlowupTower X n scheme
  [isModification : IsModification tower.toBase]
  /-- The valuative lift `Spec V ⟶ scheme`. -/
  lift : Spec (.of V) ⟶ scheme
  /-- Compatibility of `lift` with the generic point map `fromBaseFunctionField`. -/
  lift_fromBase :
    Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ lift =
      fromBaseFunctionField tower.toBase

attribute [instance] ZariskiStage.isIntegral ZariskiStage.isLocallyNoetherian
  ZariskiStage.isModification

namespace ZariskiStage

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField} {n : ℕ}

/-- The center of `V` at stage `S`: the image of the closed point of `Spec V`. -/
noncomputable def center (S : ZariskiStage X V n) : S.scheme :=
  S.lift (closedPoint (CommRingCat.of V))

/-- The center is the image of the closed point of the valuation ring. -/
theorem center_eq (S : ZariskiStage X V n) : S.center = S.lift (closedPoint (CommRingCat.of V)) :=
  (rfl)

/-- The vanishing ideal sheaf of the closure of the center at stage `S`. -/
noncomputable def centerIdeal (S : ZariskiStage X V n) : S.scheme.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {S.center}, isClosed_closure⟩

/-- The center ideal is the vanishing ideal of the closure of the center. -/
theorem centerIdeal_eq (S : ZariskiStage X V n) :
    S.centerIdeal = Scheme.IdealSheafData.vanishingIdeal ⟨closure {S.center}, isClosed_closure⟩ :=
  (rfl)

/-- The support of the center ideal is the closure of the center. -/
@[simp]
theorem centerIdeal_support (S : ZariskiStage X V n) :
    S.centerIdeal.support = ⟨closure {S.center}, isClosed_closure⟩ := by
  rw [centerIdeal_eq, Scheme.IdealSheafData.support_vanishingIdeal]

/-- On an affine open containing the center, the center ideal is its corresponding prime ideal. -/
theorem centerIdeal_ideal (S : ZariskiStage X V n) (U : S.scheme.affineOpens)
    (h : S.center ∈ U.val) :
    S.centerIdeal.ideal U = (U.property.primeIdealOf ⟨S.center, h⟩).asIdeal := by
  rw [centerIdeal_eq, Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal _ _ h]

/-- The center has positive local dimension for a nontrivial valuation. -/
theorem ringKrullDim_stalk_center_pos (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    0 < ringKrullDim (S.scheme.presheaf.stalk S.center) :=
  ringKrullDim_pos_of_lift (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase (fun h ↦
      hV (ValuationSubring.toSubring_injective (h.trans ValuationSubring.toSubring_top.symm)))

/-- The support of the center ideal is not the whole scheme when `V ≠ ⊤`. -/
lemma centerIdeal_support_ne_top (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    S.centerIdeal.support ≠ ⊤ :=
  Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top
    (S.ringKrullDim_stalk_center_pos hV)

/-- At each stage the stalk at the center is a subring of the valuation ring. -/
theorem stalkSubringOver_le (S : ZariskiStage X V n) :
    S.tower.toBase.stalkSubringOver S.center ≤ V.toSubring := by
  rw [center_eq]
  exact stalkSubringOver_le_of_lift (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase

/-- Units of `V` in the center stalk subring have inverses there. -/
theorem inv_mem_stalkSubringOver_of_isUnit (S : ZariskiStage X V n) {x : X.functionField}
    (hx : x ∈ S.tower.toBase.stalkSubringOver S.center)
    (hu : IsUnit (⟨x, S.stalkSubringOver_le hx⟩ : V)) :
    x⁻¹ ∈ S.tower.toBase.stalkSubringOver S.center :=
  Scheme.Hom.inv_mem_stalkSubringOver_of_isUnit (V := V.toSubring) S.tower.toBase S.lift
    S.lift_fromBase hx hu

end ZariskiStage

section BlowupStep

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField}

private theorem exists_ideal_ne_bot_of_lift (hV : V ≠ ⊤) {n : ℕ}
    (S : ZariskiStage X V n) {U : S.scheme.Opens} (hU : IsAffineOpen U) (hyU : S.center ∈ U)
    (φ : Γ(S.scheme, U) →+* V)
    (hcoe : ∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
      (S.scheme.presheaf.germ U S.center hyU r)) :
    ∃ a ∈ S.centerIdeal.ideal ⟨U, hU⟩, φ a ≠ 0 := by
  have hne_bot : S.centerIdeal.ideal ⟨U, hU⟩ ≠ ⊥ := fun hbot ↦ by
    have hdim := S.ringKrullDim_stalk_center_pos hV
    have hmax : maximalIdeal (S.scheme.presheaf.stalk S.center) = ⊥ := by
      rw [S.centerIdeal_eq] at hbot
      rw [← Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_eq_maximalIdeal
        (U := ⟨U, hU⟩) hyU, hbot, Ideal.map_bot]
    rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hmax)] at hdim
    exact lt_irrefl 0 hdim
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨a, haJ, fun h ↦ ha0 ?_⟩
  have : Nonempty U := ⟨⟨S.center, hyU⟩⟩
  refine S.scheme.germToFunctionField_injective U ?_
  rw [← S.scheme.algebraMap_germ_eq_germToFunctionField hyU,
    ← S.scheme.algebraMap_germ_eq_germToFunctionField hyU]
  exact congrArg (algebraMap (S.scheme.presheaf.stalk S.center) S.scheme.functionField) <|
    (stalkToBaseFunctionField_injective S.tower.toBase S.center)
      (by rw [← hcoe, ← hcoe, h, map_zero])

private theorem exists_affineOpen_mem_and_fg_ideal (hV : V ≠ ⊤) {n : ℕ}
    (S : ZariskiStage X V n) :
    ∃ (U : S.scheme.Opens) (hU : IsAffineOpen U) (hyU : S.center ∈ U) (φ : Γ(S.scheme, U) →+* V),
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.lift ∧
      (∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
        (S.scheme.presheaf.germ U S.center hyU r)) ∧
      (S.centerIdeal.ideal ⟨U, hU⟩).FG ∧ (∃ a ∈ S.centerIdeal.ideal ⟨U, hU⟩, φ a ≠ 0) ∧
      ∀ r, r ∈ S.centerIdeal.ideal ⟨U, hU⟩ ↔ ¬ IsUnit (φ r) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := S.center) (U := ⊤) trivial
  rw [S.center_eq] at hyU
  let φ : Γ(S.scheme, U) →+* V :=
    (S.scheme.presheaf.germ U _ hyU ≫ Scheme.stalkClosedPointTo S.lift).hom
  have hspec : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.lift := by
    dsimp only [φ]
    rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
      hU.fromSpecStalk_eq_fromSpecStalk hyU, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hcoe (r : Γ(S.scheme, U)) : (φ r : X.functionField) =
      stalkToBaseFunctionField S.tower.toBase _
        (S.scheme.presheaf.germ U _ hyU r) := by
    rw [stalkToBaseFunctionField_apply,
      ← S.tower.toBase.stalkClosedPointTo_comp_of_specMap_eq_apply
        (algebraMap V X.functionField) S.lift S.lift_fromBase,
      ValuationSubring.algebraMap_apply]
    simp [φ]
  have hcomap : (maximalIdeal V).comap φ = S.centerIdeal.ideal ⟨U, hU⟩ := by
    exact (hU.comap_maximalIdeal_germ_stalkClosedPointTo S.lift hyU).trans
      (S.centerIdeal_ideal ⟨U, hU⟩ hyU).symm
  refine ⟨U, hU, hyU, φ, hspec, hcoe, S.centerIdeal.fg_ideal ⟨U, hU⟩,
    exists_ideal_ne_bot_of_lift hV S hU hyU φ hcoe, fun r ↦ ?_⟩
  rw [← hcomap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]

private theorem specMap_comp_blowupChartLift_eq_fromBase {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
    (l : Spec (.of V) ⟶ Y)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)
    {U : Y.Opens} (hU : IsAffineOpen U) {I : Y.IdealSheafData} (hI : I.support ≠ ⊤)
    {a₀ : Γ(Y, U)} (ha₀ : a₀ ∈ I.ideal ⟨U, hU⟩) {S : Type u} [CommRing S] [Algebra Γ(Y, U) S]
    [IsLocalization.Away a₀ S] (ψ : (I.ideal ⟨U, hU⟩).affineBlowup a₀ S →+* V) (φ : Γ(Y, U) →+* V)
    (hψφ : ∀ r, ψ (algebraMap Γ(Y, U) _ r) = φ r)
    (hspec : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = l) :
    let m : Spec (.of V) ⟶ I.blowup :=
      Spec.map (CommRingCat.ofHom ψ) ≫ affineBlowupι S ha₀ ≫ I.blowupChart hU
    have : IsIntegral I.blowup := I.isIntegral_blowup hI
    have : IsModification I.blowupToBase :=
      Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace (X := Y) (I := I) hI
    m ≫ I.blowupToBase = l ∧
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ m =
        fromBaseFunctionField (I.blowupToBase ≫ p) := by
  intro m _ _
  have hm_base : m ≫ I.blowupToBase = l := by
    dsimp [m]
    have hcomp : CommRingCat.ofHom (algebraMap Γ(Y, U) _) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom φ := CommRingCat.hom_ext (RingHom.ext hψφ)
    rw [Category.assoc, Category.assoc, I.blowupChart_blowupToBase hU,
      affineBlowupι_toSpecCoeff_assoc, ← Spec.map_comp_assoc, hcomp, hspec]
  refine ⟨hm_base, ?_⟩
  let U₀ : Y.Opens := I.support.compl
  have hgen : genericPoint Y ∉ I.support := fun hg ↦ hI <| eq_top_iff.mpr fun z _ ↦
    I.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hg) (by simp)
  have hrange : Set.range (fromBaseFunctionField p) ⊆ Set.range U₀.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [fromBaseFunctionField_def, TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField,
      Scheme.Hom.comp_apply]
    have hmem : Y.fromSpecStalk (genericPoint Y) (Spec.map (inv p.functionFieldMap) x) ∈
        Set.range (Y.fromSpecStalk (genericPoint Y)) := ⟨_, rfl⟩
    rwa [eq_genericPoint_of_mem_range_fromSpecStalk hmem]
  let g : Spec X.functionField ⟶ U₀ := IsOpenImmersion.lift U₀.ι (fromBaseFunctionField p) hrange
  have hg : g ≫ U₀.ι = fromBaseFunctionField p := IsOpenImmersion.lift_fac _ _ _
  exact (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [Category.assoc, hm_base, hl, hg])).trans
    (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [fromBaseFunctionField_comp_comp, hg])).symm

private theorem exists_div_mem_stalkSubringOver_aux {n : ℕ} (S : ZariskiStage X V n)
    {U : S.scheme.Opens} (hU : IsAffineOpen U) (hyU : S.center ∈ U) (φ : Γ(S.scheme, U) →+* V)
    (hcoe : ∀ r, (φ r : X.functionField) = stalkToBaseFunctionField S.tower.toBase S.center
      (S.scheme.presheaf.germ U S.center hyU r))
    (hiff : ∀ r, r ∈ S.centerIdeal.ideal ⟨U, hU⟩ ↔ ¬ IsUnit (φ r))
    {Y' : Scheme.{u}} [IsIntegral Y'] (q : Y' ⟶ S.scheme) [IsDominant q]
    [IsIso q.functionFieldMap] (l' : Spec (.of V) ⟶ Y') (hl'_base : l' ≫ q = S.lift)
    {a₀ : Γ(S.scheme, U)} (ha₀_ne : φ a₀ ≠ 0)
    (hdiv_img : ∀ x ∈ S.centerIdeal.ideal ⟨U, hU⟩, ((φ x : V) : X.functionField) /
      (φ a₀ : X.functionField) ∈ stalkSubringOver (q ≫ S.tower.toBase)
        (l' (closedPoint (CommRingCat.of V))))
    (b : X.functionField) (hb : b ∈ stalkSubringOver S.tower.toBase S.center)
    (hb_nu : ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ : V)) :
    b / (φ a₀ : X.functionField) ∈
      stalkSubringOver (q ≫ S.tower.toBase) (l' (closedPoint (CommRingCat.of V))) := by
  obtain ⟨g, rfl⟩ := S.tower.toBase.mem_stalkSubringOver_iff.mp hb
  obtain ⟨x, s, hs, _, hgs⟩ := hU.exists_mul_germ_eq_germ hyU g
  have hsJ : s ∉ S.centerIdeal.ideal ⟨U, hU⟩ := by
    rwa [S.centerIdeal_ideal ⟨U, hU⟩ hyU]
  have hs_unit : IsUnit (φ s) := by_contra fun h ↦ hsJ ((hiff s).mpr h)
  have hmul : stalkToBaseFunctionField S.tower.toBase S.center g * (φ s : X.functionField) =
      (φ x : X.functionField) := by
    rw [hcoe s, hcoe x, ← map_mul, hgs]
  have hx_nu : ¬ IsUnit (φ x) := fun hxu ↦ hb_nu <| isUnit_of_mul_isUnit_left
    ((Subtype.ext hmul : (⟨stalkToBaseFunctionField S.tower.toBase S.center g,
      S.stalkSubringOver_le
        (S.tower.toBase.stalkToBaseFunctionField_mem_stalkSubringOver S.center g)⟩ : V) *
      φ s = φ x) ▸ hxu)
  have hqz : q (l' (closedPoint (CommRingCat.of V))) = S.center := by
    rw [S.center_eq, ← hl'_base]
    exact (Scheme.Hom.comp_apply l' q _).symm
  have hs_inv := stalkSubringOver_le_comp S.tower.toBase q hqz
    (S.inv_mem_stalkSubringOver_of_isUnit
      (S.tower.toBase.mem_stalkSubringOver_iff.mpr ⟨_, (hcoe s).symm⟩) hs_unit)
  have ht0 : (φ a₀ : X.functionField) ≠ 0 := fun h ↦ ha₀_ne (Subtype.ext h)
  have hs0 : (φ s : X.functionField) ≠ 0 := fun h ↦ hs_unit.ne_zero (Subtype.ext h)
  have hdiv : stalkToBaseFunctionField S.tower.toBase S.center g / (φ a₀ : X.functionField) =
      ((φ x : X.functionField) / (φ a₀ : X.functionField)) * (φ s : X.functionField)⁻¹ := by
    rw [← hmul]; field_simp [hs0, ht0]
  exact hdiv ▸ Subring.mul_mem _ (hdiv_img x ((hiff x).mpr hx_nu)) hs_inv

end BlowupStep

section ZariskiSequence

namespace ZariskiStage

variable {X : Scheme.{u}} [IsIntegral X] {V : ValuationSubring X.functionField} {n : ℕ}

/-- The blowup of the center ideal is integral when `V ≠ ⊤`. -/
theorem isIntegral_blowup (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    IsIntegral S.centerIdeal.blowup :=
  S.centerIdeal.isIntegral_blowup (S.centerIdeal_support_ne_top hV)

/-- Blowing up the center ideal gives a modification when `V ≠ ⊤`. -/
theorem isModification_blowupToBase (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    IsModification S.centerIdeal.blowupToBase :=
  Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace
    (I := S.centerIdeal) (S.centerIdeal_support_ne_top hV)

private theorem exists_next_lift (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    let := S.isIntegral_blowup hV
    let := S.isModification_blowupToBase hV
    ∃ m : Spec (.of V) ⟶ S.centerIdeal.blowup,
      m ≫ S.centerIdeal.blowupToBase = S.lift ∧
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ m =
        fromBaseFunctionField (S.centerIdeal.blowupToBase ≫ S.tower.toBase) ∧
      ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
        t ≠ 0 ∧ ¬ IsUnit (⟨t, S.stalkSubringOver_le ht⟩ : V) ∧
        ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
          ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ : V) →
            b / t ∈ stalkSubringOver (S.centerIdeal.blowupToBase ≫ S.tower.toBase)
              (m (closedPoint (CommRingCat.of V))) := by
  intro hIntegral hModification
  let hI := S.centerIdeal_support_ne_top hV
  obtain ⟨U, hU, hyU, φ, hspec, hcoe, hfg, hnonzero, hiff⟩ :=
    exists_affineOpen_mem_and_fg_ideal hV S
  obtain ⟨a₀, ha₀, hdvd⟩ := Ideal.exists_mem_forall_dvd_map_of_fg φ hfg
  have ha₀_ne : φ a₀ ≠ 0 :=
    let ⟨x, hx, hx0⟩ := hnonzero; fun h ↦ hx0 (zero_dvd_iff.mp (h ▸ hdvd x hx))
  let _ := φ.toAlgebra; let R := Localization.Away a₀
  let ψ := (S.centerIdeal.ideal ⟨U, hU⟩).affineBlowupLift a₀ R
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      Ideal.mem_comap.mpr (Ideal.mem_span_singleton.mpr (hdvd x hx)))
    (mul_right_injective₀ ha₀_ne)
  let c := affineBlowupι R ha₀ ≫ S.centerIdeal.blowupChart hU
  let m : Spec (.of V) ⟶ S.centerIdeal.blowup := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c
  obtain ⟨hm_base, hm_from⟩ := specMap_comp_blowupChartLift_eq_fromBase S.tower.toBase S.lift
    S.lift_fromBase hU hI ha₀ ψ.toRingHom φ ψ.commutes hspec
  have hdiv_img (x : Γ(S.scheme, U)) (hxJ : x ∈ S.centerIdeal.ideal ⟨U, hU⟩) :
      ((φ x : V) : X.functionField) / (φ a₀ : X.functionField) ∈
        stalkSubringOver (S.centerIdeal.blowupToBase ≫ S.tower.toBase)
          (m (closedPoint (CommRingCat.of V))) := by
    have hval : ((ψ.toRingHom ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩ : V) :
        X.functionField) = (φ x : X.functionField) / (φ a₀ : X.functionField) := by
      rw [eq_div_iff (fun h ↦ ha₀_ne (Subtype.ext h)), mul_comm, ← MulMemClass.coe_mul]
      exact congrArg Subtype.val (Ideal.algebraMap_mul_algHom_divBy ψ hxJ)
    rw [← hval]
    exact
      coe_ringHom_mem_stalkSubringOver_of_specMap_comp (V := V.toSubring)
        (S.centerIdeal.blowupToBase ≫ S.tower.toBase) c ψ.toRingHom hm_from
        ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩
  refine ⟨m, hm_base, hm_from,
    (φ a₀ : X.functionField), S.tower.toBase.mem_stalkSubringOver_iff.mpr ⟨_, (hcoe a₀).symm⟩,
    fun h ↦ ha₀_ne (Subtype.ext h), (hiff a₀).mp ha₀, ?_⟩
  exact exists_div_mem_stalkSubringOver_aux S hU hyU φ hcoe hiff S.centerIdeal.blowupToBase m
    hm_base ha₀_ne hdiv_img

/-- The valuative lift to the blowup chart determined by the center ideal. -/
noncomputable def nextLift (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    Spec (.of V) ⟶ S.centerIdeal.blowup := by
  exact (exists_next_lift hV S).choose

/-- The selected lift lies over the preceding valuative lift. -/
@[simp]
theorem nextLift_comp_blowupToBase (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    S.nextLift hV ≫ S.centerIdeal.blowupToBase = S.lift := by
  exact (exists_next_lift hV S).choose_spec.1

/-- The selected lift extends the generic point of the base. -/
theorem specMap_comp_nextLift (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    letI := S.isIntegral_blowup hV
    letI := S.isModification_blowupToBase hV
    Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ S.nextLift hV =
      fromBaseFunctionField (S.centerIdeal.blowupToBase ≫ S.tower.toBase) :=
  (exists_next_lift hV S).choose_spec.2.1

/-- The selected lift realizes division by a common nonunit of the preceding stalk. -/
theorem nextLift_spec (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    letI := S.isIntegral_blowup hV
    letI := S.isModification_blowupToBase hV
      ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
        t ≠ 0 ∧ ¬ IsUnit (⟨t, S.stalkSubringOver_le ht⟩ : V) ∧
        ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
          ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ : V) →
            b / t ∈ stalkSubringOver (S.centerIdeal.blowupToBase ≫ S.tower.toBase)
              (S.nextLift hV (closedPoint (CommRingCat.of V))) :=
  (exists_next_lift hV S).choose_spec.2.2

/-- Advance one step in the Zariski center-blowup tower by blowing up `S.centerIdeal`. -/
-- The public next_tower and next_lift statements require the successor scheme to reduce.
@[expose] noncomputable def next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ZariskiStage X V (n + 1) := by
  have := S.isIntegral_blowup hV
  have := S.isModification_blowupToBase hV
  have : IsLocallyNoetherian S.centerIdeal.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian S.centerIdeal.blowupToBase
  have : IsModification (S.tower.snoc S.centerIdeal).toBase :=
    S.tower.toBase_snoc _ ▸ IsModification.comp _ _
  exact { scheme := S.centerIdeal.blowup, tower := S.tower.snoc S.centerIdeal
          lift := S.nextLift hV
          lift_fromBase := by
            rw [fromBaseFunctionField_congr (S.tower.toBase_snoc _)]
            exact S.specMap_comp_nextLift hV }

/-- The successor scheme is the blowup of the center ideal. -/
@[simp]
theorem next_scheme (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).scheme = S.centerIdeal.blowup := (rfl)

/-- The successor tower appends the blowup of the current center. -/
@[simp]
theorem next_tower (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).tower = S.tower.snoc S.centerIdeal := (rfl)

/-- The successor tower projects through the new blowup. -/
theorem next_toBase (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).tower.toBase = S.centerIdeal.blowupToBase ≫ S.tower.toBase :=
  (congrArg (fun T : BlowupTower X (n + 1) S.centerIdeal.blowup ↦ T.toBase)
    (S.next_tower hV)).trans (S.tower.toBase_snoc _)

/-- The successor stage carries the chosen lift to the blowup. -/
@[simp] theorem next_lift (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).lift = S.nextLift hV := (rfl)

/-- The center of the next stage projects to the current center. -/
@[simp]
theorem blowupToBase_next_center (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    S.centerIdeal.blowupToBase (S.next hV).center = S.center := by
  exact congrArg (fun f ↦ f (closedPoint (CommRingCat.of V))) (S.nextLift_comp_blowupToBase hV)


/-- The successor center stalk is computed on the blowup of the center ideal. -/
theorem stalkSubringOver_next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    letI := S.isIntegral_blowup hV
    letI := S.isModification_blowupToBase hV
    stalkSubringOver (S.next hV).tower.toBase (S.next hV).center =
      stalkSubringOver (S.centerIdeal.blowupToBase ≫ S.tower.toBase) (S.next hV).center := by
  exact stalkSubringOver_congr (S.next_toBase hV) _

/-- Monotonicity of `stalkSubringOver` from stage `S` to `S.next`. -/
theorem stalkSubringOver_le_next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    stalkSubringOver S.tower.toBase S.center ≤
      stalkSubringOver (S.next hV).tower.toBase (S.next hV).center := by
  have := S.isIntegral_blowup hV
  have := S.isModification_blowupToBase hV
  rw [S.stalkSubringOver_next hV]
  exact stalkSubringOver_le_comp S.tower.toBase S.centerIdeal.blowupToBase
    (S.blowupToBase_next_center hV)

/-- **Blowup division property.** Each step `S ↦ S.next` yields a nonzero nonunit
`t ∈ stalkSubringOver S.tower.toBase S.center` dividing all nonunits inside `S.next`. -/
theorem exists_div_mem_stalkSubringOver_next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
      t ≠ 0 ∧ ¬ IsUnit (⟨t, S.stalkSubringOver_le ht⟩ : V) ∧
      ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
        ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ : V) →
          b / t ∈ stalkSubringOver (S.next hV).tower.toBase (S.next hV).center := by
  rw [S.stalkSubringOver_next hV, (S.next hV).center_eq, S.next_lift hV]
  exact S.nextLift_spec hV

end ZariskiStage

/-- The Zariski sequence of center blowups starting from `(X, l₀)`. -/
-- Stage-zero equalities compare dependent towers and lifts over X by definitional equality.
@[expose] noncomputable def zariskiStage (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (V : ValuationSubring X.functionField) (hV : V ≠ ⊤)
    (l₀ : Spec (.of V) ⟶ X)
    (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X) : (n : ℕ) → ZariskiStage X V n
  | 0 =>
    haveI : IsModification (BlowupTower.nil (X := X)).toBase :=
      (BlowupTower.toBase_nil (X := X)).symm ▸ IsModification.of_isIso (𝟙 X)
    { scheme := X, tower := BlowupTower.nil, lift := l₀,
      lift_fromBase := by
        simpa only [BlowupTower.toBase_nil, fromBaseFunctionField_id] using hl₀ }
  | n + 1 => (zariskiStage X V hV l₀ hl₀ n).next hV

section ZariskiTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {V : ValuationSubring X.functionField} (hV : V ≠ ⊤)
  (l₀ : Spec (.of V) ⟶ X)
  (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
    TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField X)

/-- Stage `0` of the Zariski sequence is the base scheme `X`. -/
@[simp]
theorem zariskiStage_zero_scheme : (zariskiStage X V hV l₀ hl₀ 0).scheme = X := (rfl)

/-- Stage `0` of the Zariski sequence has the empty blowup tower. -/
@[simp]
theorem zariskiStage_zero_tower :
    (zariskiStage X V hV l₀ hl₀ 0).tower = BlowupTower.nil := (rfl)

/-- Stage `0` of the Zariski sequence carries the initial valuative lift `l₀`. -/
@[simp]
theorem zariskiStage_zero_lift :
    (zariskiStage X V hV l₀ hl₀ 0).lift = l₀ := (rfl)

/-- The initial center is the image of the closed point under the chosen lift. -/
@[simp]
theorem zariskiStage_zero_center :
    (zariskiStage X V hV l₀ hl₀ 0).center = l₀ (closedPoint (CommRingCat.of V)) := (rfl)

/-- The initial stage has the identity projection. -/
@[simp↓]
theorem zariskiStage_zero_toBase :
    (zariskiStage X V hV l₀ hl₀ 0).tower.toBase = 𝟙 X := BlowupTower.toBase_nil

/-- Stage `n + 1` of the Zariski sequence is the successor of stage `n`. -/
@[simp]
theorem zariskiStage_succ (n : ℕ) :
    zariskiStage X V hV l₀ hl₀ (n + 1) = (zariskiStage X V hV l₀ hl₀ n).next hV := (rfl)

/-- At stage zero the center stalk is the original local ring inside the function field. -/
theorem stalkSubringOver_zariskiStage_zero :
    stalkSubringOver (zariskiStage X V hV l₀ hl₀ 0).tower.toBase
      (zariskiStage X V hV l₀ hl₀ 0).center =
      stalkSubringOver (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) := by
  rw [← zariskiStage_zero_center hV l₀ hl₀]
  exact stalkSubringOver_congr (zariskiStage_zero_toBase hV l₀ hl₀) _

/-- Monotonicity of the center local rings along the Zariski blowup tower. -/
theorem stalkSubringOver_zariskiStage_mono :
    Monotone (fun n : ℕ ↦
      stalkSubringOver (zariskiStage X V hV l₀ hl₀ n).tower.toBase
        (zariskiStage X V hV l₀ hl₀ n).center) :=
  monotone_nat_of_le_succ fun n ↦ (zariskiStage X V hV l₀ hl₀ n).stalkSubringOver_le_next hV

private theorem exists_eq_div_stalkSubringOver_zariskiStage_zero : ∀ x ∈ V,
    ∃ a ∈ stalkSubringOver (zariskiStage X V hV l₀ hl₀ 0).tower.toBase
      (zariskiStage X V hV l₀ hl₀ 0).center,
    ∃ b ∈ stalkSubringOver (zariskiStage X V hV l₀ hl₀ 0).tower.toBase
      (zariskiStage X V hV l₀ hl₀ 0).center, b ≠ 0 ∧ x = a / b := by
  intro x _
  rw [stalkSubringOver_zariskiStage_zero]
  obtain ⟨a, b, hb, hab⟩ :=
    IsFractionRing.div_surjective (A := X.presheaf.stalk (l₀ (closedPoint (CommRingCat.of V)))) x
  refine ⟨stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) a, ?_,
    stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) b, ?_, ?_, ?_⟩
  · exact stalkToBaseFunctionField_mem_stalkSubringOver (𝟙 X) _ a
  · exact stalkToBaseFunctionField_mem_stalkSubringOver (𝟙 X) _ b
  · intro h
    apply nonZeroDivisors.ne_zero hb
    apply stalkToBaseFunctionField_injective (𝟙 X) _
    rwa [map_zero]
  · simp [hab]

/-- For a DVR `V`, the union of center local rings along the tower is `V`. -/
theorem iSup_stalkSubringOver_zariskiStage [IsDiscreteValuationRing V] :
    ⨆ n, stalkSubringOver (zariskiStage X V hV l₀ hl₀ n).tower.toBase
        (zariskiStage X V hV l₀ hl₀ n).center =
      V.toSubring :=
  ValuationSubring.iSup_eq_toSubring_of_exists_div_mem_succ V _
    (fun n ↦ (zariskiStage X V hV l₀ hl₀ n).stalkSubringOver_le)
    (exists_eq_div_stalkSubringOver_zariskiStage_zero hV l₀ hl₀)
    (fun n _ hx hunit ↦
      (zariskiStage X V hV l₀ hl₀ n).inv_mem_stalkSubringOver_of_isUnit hx hunit)
    fun n ↦ (zariskiStage X V hV l₀ hl₀ n).exists_div_mem_stalkSubringOver_next hV

end ZariskiTower

end ZariskiSequence

section ZariskisLemma

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

private theorem exists_zariskiStage_stalkSubringOver_eq [IsLocallyNoetherian X]
    [LocallyOfFiniteType f] (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    let V := divisorialValuationSubring f η
    let l₀ := divisorialCenterLift f η; let hl₀ := divisorialCenterLift_fromBase f η
    let hV : V ≠ ⊤ := ValuationSubring.ne_top_of_isDiscreteValuationRing
    ∃ n, stalkSubringOver (zariskiStage X V hV l₀ hl₀ n).tower.toBase
      (zariskiStage X V hV l₀ hl₀ n).center = V.toSubring := by
  intro V l₀ hl₀ hV
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f η) (U := ⊤) trivial
  obtain ⟨W, hW, hηW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := η) (U := f ⁻¹ᵁ U) hηU
  have : Nonempty W := ⟨⟨η, hηW⟩⟩
  have hB_le_fun (r : Γ(Y, W)) : f.sectionToBaseFunctionField W r ∈ V :=
    (f.coe_stalkEquivDivisorialValuationSubring_germ hηW r) ▸ Subtype.property _
  obtain ⟨s, hsV, hsB⟩ := exists_finset_closure_le_of_finiteType f hU hηU hW hηW hWU
  exact Subring.exists_eq_of_directed_of_iSup_eq V.toSubring _ 0
    (stalkSubringOver_zariskiStage_mono hV l₀ hl₀).directed_le
    (iSup_stalkSubringOver_zariskiStage hV l₀ hl₀)
    (fun n _ hx hunit ↦
      (zariskiStage X V hV l₀ hl₀ n).inv_mem_stalkSubringOver_of_isUnit hx hunit)
    ⟨s, hsV.trans (Set.range_subset_iff.mpr hB_le_fun),
      hsB.trans (Subring.closure_mono (Set.union_subset_union_left _ (by
        rw [stalkSubringOver_zariskiStage_zero, divisorialCenterLift_closedPoint])))⟩
    (exists_div_mem_range_of_isAffineOpen_divisorialValuationSubring f hW hηW)

/-- **Zariski's lemma (Kollár–Mori, Lemma 2.45).** For a dominant locally of finite type birational
`f : Y ⟶ X` of integral schemes with `X` locally Noetherian, and a DVR stalk `η : Y`, iteratively
blowing up the center reaches, after finitely many steps, a stage with
codimension-one center, DVR stalk `V`, and matching order of
vanishing. -/
theorem exists_zariskiStage_stalkSubringOver_eq_and_ord_eq
    [IsLocallyNoetherian X] [LocallyOfFiniteType f]
    (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
    let V := divisorialValuationSubring f η
    let S := zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing
      (divisorialCenterLift f η) (divisorialCenterLift_fromBase f η)
    ∃ n : ℕ, stalkSubringOver (S n).tower.toBase (S n).center = V.toSubring ∧
      IsDiscreteValuationRing ((S n).scheme.presheaf.stalk (S n).center) ∧
      Order.coheight (S n).center = 1 ∧ ∀ g : X.functionField,
        (S n).scheme.ord ((S n).tower.toBase.functionFieldMap g) (S n).center =
          Y.ord (f.functionFieldMap g) η := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  intro V S
  obtain ⟨n, hn⟩ := exists_zariskiStage_stalkSubringOver_eq f η
  let Sn := S n
  let eS : Sn.scheme.presheaf.stalk Sn.center ≃+* V :=
    (Sn.tower.toBase.stalkEquivStalkSubringOver Sn.center).trans (RingEquiv.subringCongr hn)
  have hDVR := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eS.symm
  have hcoS := Scheme.coheight_eq_one_of_isDiscreteValuationRing (x := Sn.center)
  exact ⟨n, hn, hDVR, hcoS,
    ord_functionFieldMap_eq_of_ringEquiv_divisorialValuationSubring
      f η Sn.tower.toBase eS (fun a ↦ by
      dsimp only [eS]
      rw [RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply,
        coe_stalkEquivStalkSubringOver])⟩

end ZariskisLemma

end TauCeti.AlgebraicGeometry
