/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

public import TauCeti.AlgebraicGeometry.Blowup.Modification
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.DivisorialValuation
import TauCeti.RingTheory.Valuation.Discrete.BlowupChain
import TauCeti.RingTheory.Valuation.Ideal.Map
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-!
# Zariski's lemma for divisorial valuations

Iteratively blowing up the center of a DVR `V ⊆ K(X)` yields stages (`ZariskiStage`,
`zariskiStage`) exhausting `V` (`iSup_stalkSubringOver_zariskiStage`), terminating finitely for
divisorial valuations (`zariskis_lemma`, Kollár–Mori Lemma 2.45).
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace TauCeti.Localization

namespace TauCeti.AlgebraicGeometry

open Scheme.Hom

universe u

-- The general stalk lemmas use the underlying local subring of the valuation ring.
local instance {K : Type*} [Field K] (V : ValuationSubring K) : IsLocalRing V.toSubring :=
  inferInstanceAs (IsLocalRing V)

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
@[simp]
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

/-- The support of the center ideal is not the whole scheme when `V ≠ ⊤`. -/
lemma centerIdeal_support_ne_top (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    S.centerIdeal.support ≠ ⊤ :=
  Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top
    (ringKrullDim_pos_of_lift (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase (fun h ↦
      hV (ValuationSubring.toSubring_injective (h.trans ValuationSubring.toSubring_top.symm))))

/-- At each stage the stalk at the center is a subring of the valuation ring. -/
theorem stalkSubringOver_le (S : ZariskiStage X V n) :
    S.tower.toBase.stalkSubringOver S.center ≤ V.toSubring := by
  rw [center_eq]
  exact stalkSubringOver_le_of_lift (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase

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
    have hdim : 0 < ringKrullDim (S.scheme.presheaf.stalk S.center) :=
      ringKrullDim_pos_of_lift (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase (fun h ↦
      hV (ValuationSubring.toSubring_injective (h.trans ValuationSubring.toSubring_top.symm)))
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
  have : Nonempty U := ⟨⟨S.center, hyU⟩⟩
  let y : S.scheme := S.lift (closedPoint (CommRingCat.of V))
  have hyU' : y ∈ U := hyU
  let φ : Γ(S.scheme, U) →+* V :=
    (S.scheme.presheaf.germ U y hyU' ≫ Scheme.stalkClosedPointTo S.lift).hom
  have hspec : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.lift := by
    rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
      hU.fromSpecStalk_eq_fromSpecStalk hyU', Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hcoe (r : Γ(S.scheme, U)) : (φ r : X.functionField) =
      stalkToBaseFunctionField S.tower.toBase S.center
        (S.scheme.presheaf.germ U S.center hyU r) := by
    rw [stalkToBaseFunctionField_apply]
    exact congrArg
      (fun f : S.scheme.presheaf.stalk y ⟶ X.functionField ↦ f (S.scheme.presheaf.germ U y hyU' r))
      (S.tower.toBase.stalkClosedPointTo_comp_of_specMap_eq (algebraMap V X.functionField)
        S.lift S.lift_fromBase)
  have hcomap : (maximalIdeal V).comap φ = S.centerIdeal.ideal ⟨U, hU⟩ := by
    let _ := (S.scheme.presheaf.germ U y hyU').hom.toAlgebra
    have := hU.isLocalization_stalk ⟨y, hyU'⟩
    have hci : S.centerIdeal.ideal ⟨U, hU⟩ = (hU.primeIdealOf ⟨y, hyU'⟩).asIdeal :=
      S.centerIdeal_ideal ⟨U, hU⟩ hyU
    rw [hci, ← IsLocalization.AtPrime.under_maximalIdeal (S.scheme.presheaf.stalk y)
        (hU.primeIdealOf ⟨y, hyU'⟩).asIdeal]
    dsimp only [φ]
    rw [CommRingCat.hom_comp, ← Ideal.comap_comap, maximalIdeal_comap]
    rfl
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
    rw [fromBaseFunctionField_def, Scheme.Hom.comp_apply]
    have hmem : Y.fromSpecStalk (genericPoint Y) (Spec.map (inv p.functionFieldMap) x) ∈
        Set.range (Y.fromSpecStalk (genericPoint Y)) := ⟨_, rfl⟩
    rwa [eq_genericPoint_of_mem_range_fromSpecStalk hmem]
  let g : Spec X.functionField ⟶ U₀ := IsOpenImmersion.lift U₀.ι (fromBaseFunctionField p) hrange
  have hg : g ≫ U₀.ι = fromBaseFunctionField p := IsOpenImmersion.lift_fac _ _ _
  exact (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [Category.assoc, hm_base, hl, hg])).trans
    (I.eq_comp_inv_blowupToBase_restrict_compl_support _ g (by
      rw [fromBaseFunctionField_comp_hom, hg])).symm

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
  let _ := (S.scheme.presheaf.germ U S.center hyU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨S.center, hyU⟩
  obtain ⟨⟨x, ⟨s, hs⟩⟩, hgs⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨S.center, hyU⟩).asIdeal.primeCompl g
  have hsJ : s ∉ S.centerIdeal.ideal ⟨U, hU⟩ := by
    rwa [S.centerIdeal_ideal ⟨U, hU⟩ hyU]
  have hs_unit : IsUnit (φ s) := by_contra fun h ↦ hsJ ((hiff s).mpr h)
  have hmul : stalkToBaseFunctionField S.tower.toBase S.center g * (φ s : X.functionField) =
      (φ x : X.functionField) := by
    have hgs' : g * S.scheme.presheaf.germ U S.center hyU s =
        S.scheme.presheaf.germ U S.center hyU x := hgs
    rw [hcoe s, hcoe x, ← map_mul, hgs']
  have hx_nu : ¬ IsUnit (φ x) := fun hxu ↦ hb_nu <| isUnit_of_mul_isUnit_left
    ((Subtype.ext hmul : (⟨stalkToBaseFunctionField S.tower.toBase S.center g,
      S.stalkSubringOver_le
        (S.tower.toBase.stalkToBaseFunctionField_mem_stalkSubringOver S.center g)⟩ : V) *
      φ s = φ x) ▸ hxu)
  have hqz : q (l' (closedPoint (CommRingCat.of V))) = S.center :=
    congrArg (fun f : Spec (.of V) ⟶ S.scheme ↦ f (closedPoint (CommRingCat.of V))) hl'_base
  have hs_inv := stalkSubringOver_le_comp S.tower.toBase q hqz
    (inv_mem_stalkSubringOver_of_isUnit (V := V.toSubring) S.tower.toBase S.lift S.lift_fromBase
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

private theorem exists_next_with_spec (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ∃ (S' : ZariskiStage X V (n + 1)) (h : S'.scheme = S.centerIdeal.blowup),
      (h ▸ S'.tower : BlowupTower X (n + 1) S.centerIdeal.blowup) = S.tower.snoc S.centerIdeal ∧
      S'.lift ≫ eqToHom h ≫ S.centerIdeal.blowupToBase = S.lift ∧
      stalkSubringOver S.tower.toBase S.center ≤ stalkSubringOver S'.tower.toBase S'.center ∧
      ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
        t ≠ 0 ∧ ¬ IsUnit (⟨t, S.stalkSubringOver_le ht⟩ : V) ∧
        ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
          ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ :
            V) → b / t ∈ stalkSubringOver S'.tower.toBase S'.center := by
  let hI := S.centerIdeal_support_ne_top hV
  have : IsIntegral S.centerIdeal.blowup := S.centerIdeal.isIntegral_blowup hI
  have : IsLocallyNoetherian S.centerIdeal.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian S.centerIdeal.blowupToBase
  have : IsModification S.centerIdeal.blowupToBase :=
    Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace (I := S.centerIdeal) hI
  have : IsModification (S.tower.snoc S.centerIdeal).toBase :=
    S.tower.toBase_snoc _ ▸ IsModification.comp _ _
  obtain ⟨U, hU, hyU, φ, hspec, hcoe, hfg, hnonzero, hiff⟩ := exists_affineOpen_mem_and_fg_ideal hV S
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
  let S' : ZariskiStage X V (n + 1) :=
    { scheme := S.centerIdeal.blowup, tower := S.tower.snoc S.centerIdeal, lift := m,
      lift_fromBase := by simpa only [BlowupTower.toBase_snoc] using hm_from }
  have hqz : S.centerIdeal.blowupToBase S'.center = S.center :=
    congrArg (fun g : Spec (.of V) ⟶ S.scheme ↦ g (closedPoint (CommRingCat.of V))) hm_base
  have hle : stalkSubringOver S.tower.toBase S.center ≤
      stalkSubringOver S'.tower.toBase S'.center := by
    simpa only [S', BlowupTower.toBase_snoc] using
      stalkSubringOver_le_comp S.tower.toBase S.centerIdeal.blowupToBase hqz
  have hdiv_img (x : Γ(S.scheme, U)) (hxJ : x ∈ S.centerIdeal.ideal ⟨U, hU⟩) :
      ((φ x : V) : X.functionField) / (φ a₀ : X.functionField) ∈
        stalkSubringOver S'.tower.toBase S'.center := by
    have hval : ((ψ.toRingHom ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩ : V) :
        X.functionField) = (φ x : X.functionField) / (φ a₀ : X.functionField) := by
      rw [eq_div_iff (fun h ↦ ha₀_ne (Subtype.ext h)), mul_comm, ← MulMemClass.coe_mul]
      exact congrArg Subtype.val (Ideal.algebraMap_mul_algHom_divBy ψ hxJ)
    rw [← hval]
    simpa only [S', BlowupTower.toBase_snoc, center, m] using!
      coe_ringHom_mem_stalkSubringOver_of_specMap_comp (V := V.toSubring)
        (S.centerIdeal.blowupToBase ≫ S.tower.toBase) c ψ.toRingHom hm_from
        ⟨divBy x a₀, Ideal.divBy_mem_affineBlowup hxJ⟩
  refine ⟨S', rfl, rfl, by simpa only [S', eqToHom_refl, Category.id_comp] using hm_base, hle,
    (φ a₀ : X.functionField), S.tower.toBase.mem_stalkSubringOver_iff.mpr ⟨_, (hcoe a₀).symm⟩,
    fun h ↦ ha₀_ne (Subtype.ext h), (hiff a₀).mp ha₀, ?_⟩
  simpa only [S', BlowupTower.toBase_snoc, center] using
    exists_div_mem_stalkSubringOver_aux S hU hyU φ hcoe hiff S.centerIdeal.blowupToBase m
      hm_base ha₀_ne (by simpa only [S', BlowupTower.toBase_snoc, center] using hdiv_img)

/-- Advance one step in the Zariski center-blowup tower by blowing up `S.centerIdeal`. -/
noncomputable def next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ZariskiStage X V (n + 1) :=
  (exists_next_with_spec hV S).choose

@[simp]
theorem next_scheme (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).scheme = S.centerIdeal.blowup :=
  (exists_next_with_spec hV S).choose_spec.choose

/-- The successor tower is obtained by appending the blowup of the current center. -/
@[simp]
theorem next_tower (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ((S.next_scheme hV) ▸ (S.next hV).tower : BlowupTower X (n + 1) S.centerIdeal.blowup) =
      S.tower.snoc S.centerIdeal :=
  (exists_next_with_spec hV S).choose_spec.choose_spec.1

/-- The successor lift projects to the current lift under the blowup projection. -/
@[simp]
theorem next_lift_comp (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    (S.next hV).lift ≫ eqToHom (S.next_scheme hV) ≫ S.centerIdeal.blowupToBase = S.lift :=
  (exists_next_with_spec hV S).choose_spec.choose_spec.2.1

/-- Monotonicity of `stalkSubringOver` from stage `S` to `S.next`. -/
theorem stalkSubringOver_le_next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    stalkSubringOver S.tower.toBase S.center ≤ stalkSubringOver (S.next hV).tower.toBase (S.next hV).center :=
  (exists_next_with_spec hV S).choose_spec.choose_spec.2.2.1

/-- **Blowup division property.** Each step `S ↦ S.next` yields a nonzero nonunit
`t ∈ stalkSubringOver S.tower.toBase S.center` dividing all nonunits inside `S.next`. -/
theorem exists_div_mem_stalkSubringOver_next (hV : V ≠ ⊤) (S : ZariskiStage X V n) :
    ∃ (t : X.functionField) (ht : t ∈ stalkSubringOver S.tower.toBase S.center),
      t ≠ 0 ∧ ¬ IsUnit (⟨t, S.stalkSubringOver_le ht⟩ : V) ∧
      ∀ b (hb : b ∈ stalkSubringOver S.tower.toBase S.center),
        ¬ IsUnit (⟨b, S.stalkSubringOver_le hb⟩ : V) →
          b / t ∈ stalkSubringOver (S.next hV).tower.toBase (S.next hV).center :=
  (exists_next_with_spec hV S).choose_spec.choose_spec.2.2.2

end ZariskiStage

/-- The Zariski sequence of center blowups starting from `(X, l₀)`. -/
noncomputable def zariskiStage (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (V : ValuationSubring X.functionField) (hV : V ≠ ⊤)
    (l₀ : Spec (.of V) ⟶ X)
    (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
      fromBaseFunctionField (𝟙 X)) : (n : ℕ) → ZariskiStage X V n
  | 0 =>
    haveI : IsModification (BlowupTower.nil (X := X)).toBase :=
      (BlowupTower.toBase_nil (X := X)).symm ▸ IsModification.of_isIso (𝟙 X)
    { scheme := X, tower := BlowupTower.nil, lift := l₀,
      lift_fromBase := by simpa only [BlowupTower.toBase_nil] using hl₀ }
  | n + 1 => (zariskiStage X V hV l₀ hl₀ n).next hV

section ZariskiTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {V : ValuationSubring X.functionField} (hV : V ≠ ⊤)
  (l₀ : Spec (.of V) ⟶ X)
  (hl₀ : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l₀ =
    fromBaseFunctionField (𝟙 X))

/-- Stage `0` of the Zariski sequence is the base scheme `X`. -/
@[simp]
theorem zariskiStage_zero_scheme : (zariskiStage X V hV l₀ hl₀ 0).scheme = X := (rfl)

/-- Stage `0` of the Zariski sequence has the empty blowup tower. -/
@[simp]
theorem zariskiStage_zero_tower :
    cast (congrArg (BlowupTower X 0) (zariskiStage_zero_scheme hV l₀ hl₀))
      (zariskiStage X V hV l₀ hl₀ 0).tower = BlowupTower.nil := (rfl)

/-- Stage `0` of the Zariski sequence carries the initial valuative lift `l₀`. -/
@[simp]
theorem zariskiStage_zero_lift :
    (zariskiStage X V hV l₀ hl₀ 0).lift ≫ eqToHom (zariskiStage_zero_scheme hV l₀ hl₀) = l₀ :=
  Category.comp_id l₀

/-- Stage `n + 1` of the Zariski sequence is the successor of stage `n`. -/
@[simp]
theorem zariskiStage_succ (n : ℕ) :
    zariskiStage X V hV l₀ hl₀ (n + 1) = (zariskiStage X V hV l₀ hl₀ n).next hV := (rfl)

/-- Monotonicity of the center local rings along the Zariski blowup tower. -/
theorem stalkSubringOver_zariskiStage_mono :
    Monotone (fun n : ℕ ↦
      stalkSubringOver (zariskiStage X V hV l₀ hl₀ n).tower.toBase
        (zariskiStage X V hV l₀ hl₀ n).center) :=
  monotone_nat_of_le_succ fun n ↦ (zariskiStage X V hV l₀ hl₀ n).stalkSubringOver_le_next hV

private theorem hfrac_zariskiStage : ∀ x ∈ V,
    ∃ a ∈ stalkSubringOver (zariskiStage X V hV l₀ hl₀ 0).tower.toBase
      (zariskiStage X V hV l₀ hl₀ 0).center,
    ∃ b ∈ stalkSubringOver (zariskiStage X V hV l₀ hl₀ 0).tower.toBase
      (zariskiStage X V hV l₀ hl₀ 0).center, b ≠ 0 ∧ x = a / b := by
  intro x _
  obtain ⟨a, b, hb, hab⟩ :=
    IsFractionRing.div_surjective (A := X.presheaf.stalk (l₀ (closedPoint (CommRingCat.of V)))) x
  refine ⟨stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) a, ?_,
    stalkToBaseFunctionField (𝟙 X) (l₀ (closedPoint (CommRingCat.of V))) b, ?_, ?_, ?_⟩
  · simpa only [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center_eq] using
      stalkToBaseFunctionField_mem_stalkSubringOver (𝟙 X) _ a
  · simpa only [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center_eq] using
      stalkToBaseFunctionField_mem_stalkSubringOver (𝟙 X) _ b
  · intro h
    apply nonZeroDivisors.ne_zero hb
    apply stalkToBaseFunctionField_injective (𝟙 X) _
    rwa [map_zero]
  · simp only [stalkToBaseFunctionField_apply, Scheme.Hom.functionFieldMap_id, IsIso.inv_id,
      CommRingCat.hom_id, RingHom.id_apply, hab]

/-- **Zariski blowup chain exhaustion.** The union of center local rings along the tower is `V`. -/
theorem iSup_stalkSubringOver_zariskiStage [IsDiscreteValuationRing V] :
    ⨆ n, stalkSubringOver (zariskiStage X V hV l₀ hl₀ n).tower.toBase
        (zariskiStage X V hV l₀ hl₀ n).center =
      V.toSubring :=
  ValuationSubring.iSup_eq_toSubring_of_blowup_chain V _
    (fun n ↦ stalkSubringOver_le_of_lift (V := V.toSubring) _ _ (zariskiStage X V hV l₀ hl₀ n).lift_fromBase)
    (hfrac_zariskiStage hV l₀ hl₀)
    (fun n _ hx hunit ↦
      inv_mem_stalkSubringOver_of_isUnit (V := V.toSubring) _ _ (zariskiStage X V hV l₀ hl₀ n).lift_fromBase hx hunit)
    fun n ↦ (zariskiStage X V hV l₀ hl₀ n).exists_div_mem_stalkSubringOver_next hV

end ZariskiTower

end ZariskiSequence

section ZariskisLemma

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

private theorem exists_finset_closure_le_of_finiteType [LocallyOfFiniteType f] {η : Y}
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : f η ∈ U) {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) (hWU : W ≤ f ⁻¹ᵁ U) (V : ValuationSubring X.functionField) :
    have : Nonempty U := ⟨⟨f η, hηU⟩⟩
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    let ιW : Γ(Y, W) →+* X.functionField :=
      f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom
    (∀ r, ιW r ∈ V) → ∃ s' : Finset X.functionField, (s' : Set X.functionField) ⊆ V ∧
      ιW.range ≤ Subring.closure
        ((stalkSubringOver (𝟙 X) (f η) : Set X.functionField) ∪ (s' : Set X.functionField)) := by
  classical
  intro _ _ ιW hB_le
  let _ := (f.appLE U W hWU).hom.toAlgebra
  obtain ⟨s, hs⟩ := (f.finiteType_appLE hU hW hWU).out
  refine ⟨s.image ιW, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨g, _, rfl⟩ := hx; exact hB_le g
  · have hgerm (r : Γ(X, U)) : ιW (algebraMap Γ(X, U) Γ(Y, W) r) ∈
        stalkSubringOver (𝟙 X) (f η) := by
      refine (mem_stalkSubringOver_iff (𝟙 X)).mpr ⟨X.presheaf.germ U (f η) hηU r, ?_⟩
      have h1 : ιW (algebraMap Γ(X, U) Γ(Y, W) r) = X.germToFunctionField U r := by
        simpa [ιW, RingHom.algebraMap_toAlgebra] using
          congrArg (fun h : Γ(X, U) ⟶ X.functionField ↦ h r)
            (by rw [reassoc_of% (f.appLE_germToFunctionField U W hWU), IsIso.hom_inv_id,
              Category.comp_id] :
              f.appLE U W hWU ≫ Y.germToFunctionField W ≫ inv f.functionFieldMap =
                X.germToFunctionField U)
      simp [h1, X.algebraMap_germ_eq_germToFunctionField hηU]
    rintro _ ⟨y, rfl⟩
    have hy' : y ∈ Subring.closure
        (Set.range (algebraMap Γ(X, U) Γ(Y, W)) ∪ (s : Set Γ(Y, W))) :=
      Algebra.mem_adjoin_iff.mp (hs ▸ Algebra.mem_top)
    refine Subring.closure_mono ?_ (Subring.mem_closure_image_of ιW hy')
    rintro _ ⟨y, ⟨r, rfl⟩ | hy, rfl⟩
    · exact Or.inl (hgerm r)
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιW hy))

private theorem exists_div_mem_range_of_isAffineOpen {η : Y}
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) :
    let V := divisorialValuationSubring f η
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    let ιW : Γ(Y, W) →+* X.functionField :=
      f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom
    ∀ x ∈ V, ∃ b ∈ ιW.range, ∃ t : V, (t : X.functionField) ∈ ιW.range ∧ IsUnit t ∧ x = b / t := by
  intro V _ ιW x hx
  obtain ⟨a, ha⟩ := (IsDiscreteValuationRing.equivValuationSubring
    (A := Y.presheaf.stalk η) (K := Y.functionField)).surjective
      ⟨f.functionFieldMap.hom x, (f.mem_divisorialValuationSubring_iff η).mp hx⟩
  let _ := (Y.presheaf.germ W η hηW).hom.toAlgebra; have := hW.isLocalization_stalk ⟨η, hηW⟩
  obtain ⟨⟨num, ⟨den, hden⟩⟩, hnum⟩ :=
    IsLocalization.surj (hW.primeIdealOf ⟨η, hηW⟩).asIdeal.primeCompl a
  have hden_unit := IsLocalization.map_units (Y.presheaf.stalk η) ⟨den, hden⟩
  have hden_u : IsUnit (Y.presheaf.germ W η hηW den) := by
    simpa only [RingHom.algebraMap_toAlgebra (Y.presheaf.germ W η hηW).hom] using hden_unit
  let t : V := stalkEquivDivisorialValuationSubring f η (Y.presheaf.germ W η hηW den)
  have ht_eq : (t : X.functionField) = ιW den := by
    simp [t, ιW, coe_stalkEquivDivisorialValuationSubring,
      Y.algebraMap_germ_eq_germToFunctionField hηW]
  refine ⟨ιW num, ⟨num, rfl⟩, t, ⟨den, ht_eq.symm⟩,
    hden_u.map (stalkEquivDivisorialValuationSubring f η).toRingHom, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso f.functionFieldMap).injective
  have hden0 : Y.germToFunctionField W den ≠ 0 := by
    have h1 := (map_ne_zero_iff (algebraMap (Y.presheaf.stalk η) Y.functionField)
      (IsFractionRing.injective _ _)).mpr hden_u.ne_zero
    rwa [Y.algebraMap_germ_eq_germToFunctionField hηW] at h1
  have hinv (r : Γ(Y, W)) : f.functionFieldMap.hom (ιW r) = Y.germToFunctionField W r := by
    simp only [ιW, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← f.functionFieldEquiv_apply, f.functionFieldEquiv.apply_symm_apply]
  have ha_eq : algebraMap (Y.presheaf.stalk η) Y.functionField a = f.functionFieldMap.hom x :=
    congrArg Subtype.val ha
  have hnum' : a * Y.presheaf.germ W η hηW den = Y.presheaf.germ W η hηW num := hnum
  rw [map_div₀, ht_eq, hinv, hinv, ← ha_eq, eq_div_iff hden0,
    ← Y.algebraMap_germ_eq_germToFunctionField hηW,
    ← Y.algebraMap_germ_eq_germToFunctionField hηW, ← map_mul, hnum']

private theorem exists_zariskiStage_stalkSubringOver_eq [IsLocallyNoetherian X]
    [LocallyOfFiniteType f] (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    let V := divisorialValuationSubring f η
    let l₀ := divisorialCenterLift f η; let hl₀ := divisorialCenterLift_fromBase f η
    ∃ n, stalkSubringOver (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ n).tower.toBase
      (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ n).center = V.toSubring := by
  intro V l₀ hl₀
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f η) (U := ⊤) trivial
  obtain ⟨W, hW, hηW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := η) (U := f ⁻¹ᵁ U) hηU
  have : Nonempty W := ⟨⟨η, hηW⟩⟩
  let ιW : Γ(Y, W) →+* X.functionField :=
    f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom
  have hB_le_fun (r : Γ(Y, W)) : ιW r ∈ V := by
    dsimp only [V]
    rw [f.mem_divisorialValuationSubring_iff η]
    simp only [ιW, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← f.functionFieldEquiv_apply, f.functionFieldEquiv.apply_symm_apply,
      ← Y.algebraMap_germ_eq_germToFunctionField hηW]
    exact (IsDiscreteValuationRing.equivValuationSubring (K := Y.functionField) _).property
  have hle0 : stalkSubringOver (𝟙 X) (f η) ≤ stalkSubringOver
      (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ 0).tower.toBase (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ 0).center := by
    have hqz : (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ 0).tower.toBase (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ 0).center =
        f η := by
      dsimp only [V, l₀]; rw [zariskiStage, BlowupTower.toBase_nil, ZariskiStage.center,
        divisorialCenterLift_closedPoint]; rfl
    simpa only [Category.comp_id] using
      stalkSubringOver_le_comp (𝟙 X) (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ 0).tower.toBase hqz
  obtain ⟨s, hsV, hsB⟩ := exists_finset_closure_le_of_finiteType f hU hηU hW hηW hWU V hB_le_fun
  exact Subring.exists_eq_of_directed_of_iSup_eq V.toSubring _ 0
    (stalkSubringOver_zariskiStage_mono ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀).directed_le
    (iSup_stalkSubringOver_zariskiStage ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀)
    (fun n x hx hunit ↦
      inv_mem_stalkSubringOver_of_isUnit (V := V.toSubring) _ _ (zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing l₀ hl₀ n).lift_fromBase hx hunit)
    ⟨s, hsV, hsB.trans (Subring.closure_mono (Set.union_subset_union_left _ hle0))⟩
    (exists_div_mem_range_of_isAffineOpen f hW hηW)

private theorem ord_eq_of_stalkSubringOver_eq [IsLocallyNoetherian Y] (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (p : Z ⟶ X) [IsDominant p] [IsIso p.functionFieldMap] {z : Z}
    (e : Z.presheaf.stalk z ≃+* divisorialValuationSubring f η)
    (he : ∀ a, (e a : X.functionField) = stalkToBaseFunctionField p z a)
    (g : X.functionField) :
    Z.ord (p.functionFieldMap g) z = Y.ord (f.functionFieldMap g) η := by
  let σ : Z.presheaf.stalk z ≃+* Y.presheaf.stalk η :=
    e.trans (stalkEquivDivisorialValuationSubring f η).symm
  let τ : Z.functionField ≃+* Y.functionField :=
    p.functionFieldEquiv.symm.trans f.functionFieldEquiv
  have hcompat (a : Z.presheaf.stalk z) : τ (algebraMap (Z.presheaf.stalk z) Z.functionField a) =
      algebraMap (Y.presheaf.stalk η) Y.functionField (σ a) := by
    have hs : (e a : X.functionField) = (inv f.functionFieldMap).hom
        (algebraMap (Y.presheaf.stalk η) Y.functionField (σ a)) := by
      simpa [σ] using coe_stalkEquivDivisorialValuationSubring f η (σ a)
    rw [RingEquiv.trans_apply, Scheme.Hom.functionFieldEquiv_symm_apply,
      ← stalkToBaseFunctionField_apply, ← he a, hs, ← f.functionFieldEquiv_symm_apply,
      f.functionFieldEquiv.apply_symm_apply]
  have hτ : τ (p.functionFieldMap.hom g) = f.functionFieldMap.hom g := by
    rw [RingEquiv.trans_apply, ← p.functionFieldEquiv_apply, p.functionFieldEquiv.symm_apply_apply,
      f.functionFieldEquiv_apply]
  rw [← hτ]
  exact (_root_.AlgebraicGeometry.Scheme.ord_eq_of_stalkRingEquiv σ τ.toRingHom hcompat _).symm

/-- **Zariski's lemma (Kollár–Mori, Lemma 2.45).** For a dominant locally of finite type birational
`f : Y ⟶ X` of integral schemes with `X` locally Noetherian, and a DVR stalk `η : Y`, blowing up
the center reaches a stage with codimension-one center, DVR stalk `V`, and matching order of
vanishing. -/
theorem zariskis_lemma [IsLocallyNoetherian X] [LocallyOfFiniteType f]
    (η : Y) [IsDiscreteValuationRing (Y.presheaf.stalk η)] :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
    let V := divisorialValuationSubring f η
    let S := zariskiStage X V ValuationSubring.ne_top_of_isDiscreteValuationRing (divisorialCenterLift f η) (divisorialCenterLift_fromBase f η)
    ∃ n : ℕ, stalkSubringOver (S n).tower.toBase (S n).center = V.toSubring ∧
      IsDiscreteValuationRing ((S n).scheme.presheaf.stalk (S n).center) ∧
      Order.coheight (S n).center = 1 ∧ ∀ g : X.functionField,
        (S n).scheme.ord ((S n).tower.toBase.functionFieldMap g) (S n).center =
          Y.ord (f.functionFieldMap g) η := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  intro V S
  obtain ⟨n, hn⟩ := exists_zariskiStage_stalkSubringOver_eq f η
  let Sn := S n
  let φ : Sn.scheme.presheaf.stalk Sn.center →+* V :=
    (stalkToBaseFunctionField Sn.tower.toBase Sn.center).codRestrict V.toSubring
      fun a ↦ hn ▸ Sn.tower.toBase.stalkToBaseFunctionField_mem_stalkSubringOver Sn.center a
  have hbij : Function.Bijective φ := by
    refine ⟨fun _ _ h ↦ stalkToBaseFunctionField_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    have hy' : y ∈ Sn.tower.toBase.stalkSubringOver Sn.center :=
      hn.symm ▸ (hy : y ∈ V.toSubring)
    obtain ⟨a, ha⟩ := Sn.tower.toBase.mem_stalkSubringOver_iff.mp hy'
    exact ⟨a, Subtype.ext ha⟩
  let eS : Sn.scheme.presheaf.stalk Sn.center ≃+* V := RingEquiv.ofBijective φ hbij
  have hDVR := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eS.symm
  have hcoS := Scheme.coheight_eq_one_of_isDiscreteValuationRing (x := Sn.center)
  exact ⟨n, hn, hDVR, hcoS, ord_eq_of_stalkSubringOver_eq f η Sn.tower.toBase eS (fun _ ↦ rfl)⟩

end ZariskisLemma

end TauCeti.AlgebraicGeometry
