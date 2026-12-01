/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom

/-!
# Check: compatibility with the comparison isomorphisms is a real condition

A family `X` of objects indexed by `κ` is a spectral sequence with zero differentials
(`ofZeroDifferentials X`): every page is `X` with zero differentials, and the homology of a page
is identified with `X` through the cycles. A family of morphisms `X pq ⟶ Y pq` is a morphism of
such spectral sequences (`ofZeroDifferentialsMap`). Every position stabilises from the first
page, so the limit page exists everywhere (`hasLimitPageAt_ofZeroDifferentials`).

The Check (roadmap `SpectralSequencesAndConvergence`, §3.3, second Check): take `E` with
`E^{0,0} = ℤ` and every other object zero, on every page, converging weakly in degree `0`
(cohomological assignment, first page `2`) to `H^0 = ℤ` with `F^p = ℤ` for `p ≤ 0` and
`F^p = 0` for `p ≥ 1` (`pointConverging`). The pair of `−1` on every page and the identity of
`H^0` is not a morphism of weakly converging spectral sequences (`not_exists_hom_neg_one_id`):
compatibility with the comparison isomorphism `β` at `(0, 0)` would give `−β = β`, so `2 = 0` on
`E_∞^{0,0} ≅ ℤ`.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject

namespace TauCeti.Examples.ZeroDifferentials

section General

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The complex with objects `X` and zero differentials. -/
noncomputable def zeroDifferentialsComplex (c' : ComplexShape κ) (X : κ → C) :
    HomologicalComplex C c' where
  X := X
  d _ _ := 0

lemma zeroDifferentialsComplex_d (c' : ComplexShape κ) (X : κ → C) (i j : κ) :
    (zeroDifferentialsComplex c' X).d i j = 0 :=
  rfl

/-- The homology of a complex with zero differentials is its object. -/
noncomputable def homologyIsoOfZeroDifferentials (c' : ComplexShape κ) (X : κ → C) (pq : κ) :
    (zeroDifferentialsComplex c' X).homology pq ≅ (zeroDifferentialsComplex c' X).X pq :=
  ((zeroDifferentialsComplex c' X).isoHomologyπ (c'.prev pq) pq rfl
      (zeroDifferentialsComplex_d c' X _ _)).symm ≪≫
    (zeroDifferentialsComplex c' X).iCyclesIso pq (c'.next pq) rfl
      (zeroDifferentialsComplex_d c' X _ _)

variable (c r₀) in
/-- The spectral sequence with every page `X` and zero differentials. -/
noncomputable def ofZeroDifferentials (X : κ → C) : SpectralSequence C c r₀ where
  page r _ := zeroDifferentialsComplex (c r) X
  iso r _ pq _ _ := homologyIsoOfZeroDifferentials (c r) X pq

/-- The morphism of complexes with zero differentials induced by a family of morphisms. -/
noncomputable def zeroDifferentialsComplexMap (c' : ComplexShape κ) {X Y : κ → C}
    (f : ∀ pq, X pq ⟶ Y pq) : zeroDifferentialsComplex c' X ⟶ zeroDifferentialsComplex c' Y where
  f := f
  comm' _ _ _ := comp_zero.trans zero_comp.symm

@[reassoc]
lemma homologyMap_comp_homologyIsoOfZeroDifferentials_hom (c' : ComplexShape κ) {X Y : κ → C}
    (f : ∀ pq, X pq ⟶ Y pq) (pq : κ) :
    HomologicalComplex.homologyMap (zeroDifferentialsComplexMap c' f) pq ≫
        (homologyIsoOfZeroDifferentials c' Y pq).hom =
      (homologyIsoOfZeroDifferentials c' X pq).hom ≫
        (zeroDifferentialsComplexMap c' f).f pq := by
  open HomologicalComplex in
  rw [← cancel_epi ((zeroDifferentialsComplex c' X).homologyπ pq), homologyπ_naturality_assoc,
    homologyIsoOfZeroDifferentials, homologyIsoOfZeroDifferentials, Iso.trans_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, isoHomologyπ_hom_inv_id_assoc, Category.assoc,
    isoHomologyπ_hom_inv_id_assoc, iCyclesIso_hom, iCyclesIso_hom, cyclesMap_i]

variable (c r₀) in
/-- The morphism of spectral sequences with zero differentials induced by a family of
morphisms. -/
noncomputable def ofZeroDifferentialsMap {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) :
    ofZeroDifferentials c r₀ X ⟶ ofZeroDifferentials c r₀ Y where
  hom r _ := zeroDifferentialsComplexMap (c r) f
  comm r _ pq _ _ := homologyMap_comp_homologyIsoOfZeroDifferentials_hom (c r) f pq

@[simp]
lemma ofZeroDifferentialsMap_hom_f {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) (r : ℤ) (hr : r₀ ≤ r)
    (pq : κ) : ((ofZeroDifferentialsMap c r₀ f).hom r hr).f pq = f pq :=
  rfl

lemma dFrom_zeroDifferentialsComplex (c' : ComplexShape κ) (X : κ → C) (pq : κ) :
    (zeroDifferentialsComplex c' X).dFrom pq = 0 := by
  by_cases h : c'.Rel pq (c'.next pq)
  · rw [HomologicalComplex.dFrom_eq _ h, zeroDifferentialsComplex_d]
    exact zero_comp
  · exact HomologicalComplex.dFrom_eq_zero _ h

lemma dTo_zeroDifferentialsComplex (c' : ComplexShape κ) (X : κ → C) (pq : κ) :
    (zeroDifferentialsComplex c' X).dTo pq = 0 := by
  by_cases h : c'.Rel (c'.prev pq) pq
  · rw [HomologicalComplex.dTo_eq _ h, zeroDifferentialsComplex_d]
    exact comp_zero
  · exact HomologicalComplex.dTo_eq_zero _ h

/-- A spectral sequence with zero differentials stabilises at every position from its first
page. -/
lemma stabilisesAt_ofZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).StabilisesAt pq r₀ le_rfl :=
  ((ofZeroDifferentials c r₀ X).stabilisesAt_iff pq r₀ le_rfl).mpr fun r _ ↦
    ⟨dFrom_zeroDifferentialsComplex (c r) X pq, dTo_zeroDifferentialsComplex (c r) X pq⟩

/-- A spectral sequence with zero differentials has a limit page at every position. -/
instance hasLimitPageAt_ofZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).HasLimitPageAt pq :=
  SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq le_rfl
    (stabilisesAt_ofZeroDifferentials X pq)

/-- The limit page of a spectral sequence with zero differentials is its object. -/
noncomputable def limitPageIsoOfZeroDifferentials (X : κ → C) (pq : κ) :
    (ofZeroDifferentials c r₀ X).limitPage pq ≅ X pq :=
  (ofZeroDifferentials c r₀ X).limitPageIsoPageX pq r₀ le_rfl
    (stabilisesAt_ofZeroDifferentials X pq)

/-- Through `limitPageIsoOfZeroDifferentials`, the map induced on limit pages by a family of
morphisms is that family. -/
lemma limitPageMap_ofZeroDifferentialsMap {X Y : κ → C} (f : ∀ pq, X pq ⟶ Y pq) (pq : κ) :
    (ofZeroDifferentialsMap c r₀ f).limitPageMap pq =
      (limitPageIsoOfZeroDifferentials X pq).hom ≫ f pq ≫
        (limitPageIsoOfZeroDifferentials Y pq).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (ofZeroDifferentialsMap c r₀ f).limitPageMap_comp_limitPageIsoPageX_hom pq r₀ le_rfl
    (stabilisesAt_ofZeroDifferentials X pq) (stabilisesAt_ofZeroDifferentials Y pq)

end General

section Check

/-- `ℤ` at the position `(0, 0)` and `0` elsewhere. -/
noncomputable def pointObj (pq : ℤ × ℤ) : ModuleCat.{0} ℤ :=
  if pq = (0, 0) then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

lemma isZero_pointObj {pq : ℤ × ℤ} (h : pq ≠ (0, 0)) : IsZero (pointObj pq) := by
  rw [pointObj, ite_eq_right h]
  exact ModuleCat.isZero_of_subsingleton _

/-- The cohomological spectral sequence, from page `2`, with `ℤ` at `(0, 0)` on every page and
every other object zero. -/
noncomputable abbrev pointSpectralSequence : E₂CohomologicalSpectralSequence (ModuleCat.{0} ℤ) :=
  ofZeroDifferentials _ 2 pointObj

/-- The steps `F^p = ℤ` for `p ≤ 0` and `F^p = 0` for `p ≥ 1`. -/
def pointSteps (p : ℤ) : Submodule ℤ ℤ :=
  if p ≤ 0 then ⊤ else ⊥

lemma antitone_pointSteps : Antitone pointSteps := fun p q hpq ↦ by
  unfold pointSteps
  split_ifs <;> first | exact le_top | exact bot_le | lia

/-- `ℤ` with the filtration `F^p = ℤ` for `p ≤ 0` and `F^p = 0` for `p ≥ 1`. -/
noncomputable abbrev pointFiltration : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  ofAntitone pointSteps antitone_pointSteps

lemma isZero_gr_pointFiltration {p : ℤ} (hp : p ≠ 0) : IsZero ((gr p).obj pointFiltration) := by
  have : Subsingleton (↥(pointSteps p) ⧸ (pointSteps (p + 1)).comap (pointSteps p).subtype) := by
    refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr ?_)
    unfold pointSteps
    split_ifs <;> first | exact le_top | exact bot_le | lia
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _)
    (grIsoOfAntitone _ antitone_pointSteps p)

lemma nonempty_gr_zero_pointFiltration_iso :
    Nonempty ((gr 0).obj pointFiltration ≅ ModuleCat.of ℤ ℤ) := by
  have h₀ : pointSteps 0 = ⊤ := ite_eq_left le_rfl
  have h₁ : (pointSteps (0 + 1)).comap (pointSteps 0).subtype = ⊥ := by
    rw [show pointSteps (0 + 1) = ⊥ from ite_eq_right (by lia), Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨grIsoOfAntitone _ antitone_pointSteps 0 ≪≫ (Submodule.quotEquivOfEqBot _ h₁ ≪≫ₗ
    LinearEquiv.ofEq _ _ h₀ ≪≫ₗ Submodule.topEquiv).toModuleIso⟩

lemma nonempty_limitPage_iso_gr (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 = 0) :
    Nonempty (pointSpectralSequence.limitPage pq ≅ (gr pq.1).obj pointFiltration) := by
  by_cases h : pq = (0, 0)
  · subst h
    obtain ⟨e⟩ := nonempty_gr_zero_pointFiltration_iso
    exact ⟨limitPageIsoOfZeroDifferentials pointObj (0, 0) ≪≫
      eqToIso (ite_eq_left rfl) ≪≫ e.symm⟩
  · have hp : pq.1 ≠ 0 := fun hp ↦ h (Prod.ext hp (by lia))
    exact ⟨IsZero.iso (SpectralSequence.isZero_limitPage_of_isZero_page_X _ pq 2 le_rfl
      (isZero_pointObj h)) (isZero_gr_pointFiltration hp)⟩

/-- `pointSpectralSequence`, converging weakly in degree `0` (cohomological assignment) to
`H^0 = ℤ` with `F^0 = ℤ` and `F^1 = 0`. -/
noncomputable abbrev pointConverging :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) (BidegreeAssignment.cohomological 2) {0}
    where
  E := pointSpectralSequence
  H _ := pointFiltration
  V :=
    { hasLimitPageAt pq _ := inferInstance
      comparison pq h := (nonempty_limitPage_iso_gr pq h).some
      isZero_gr n _ s h := (h ⟨(s, n - s), rfl, by simp⟩).elim }

/-- **The compatibility with `β` is a real condition.** The pair of `−1` on every page and the
identity of `H^0` is not a morphism `pointConverging ⟶ pointConverging`: at `(0, 0)` it would give
`−β = β`, so `−1 = 1` in `ℤ`. -/
theorem not_exists_hom_neg_one_id :
    ¬ ∃ φ : pointConverging ⟶ pointConverging,
      φ.f = ofZeroDifferentialsMap _ 2 (fun pq ↦ -𝟙 (pointObj pq)) ∧ φ.h 0 = 𝟙 _ := by
  rintro ⟨φ, hf, hh⟩
  have : pointConverging.E.HasLimitPageAt (0, 0) := hasLimitPageAt_ofZeroDifferentials _ _
  have hmem : (BidegreeAssignment.cohomological 2).deg (0, 0) ∈ ({0} : Set ℤ) := by simp
  obtain ⟨e⟩ := nonempty_gr_zero_pointFiltration_iso
  let β : pointSpectralSequence.limitPage (0, 0) ≅ (gr 0).obj pointFiltration :=
    pointConverging.V.comparison (0, 0) hmem
  have hc : (ofZeroDifferentialsMap _ 2 (fun pq ↦ -𝟙 (pointObj pq))).limitPageMap (0, 0) ≫
      β.hom = β.hom := by
    have h := φ.comm (0, 0) hmem
    dsimp only at h
    have hh' : φ.h ((BidegreeAssignment.cohomological 2).deg (0, 0)) = 𝟙 _ := hh
    rw [hf, hh', CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  simp only [limitPageMap_ofZeroDifferentialsMap, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, Iso.hom_inv_id] at hc
  have h2 : -e.hom = e.hom := by
    have := congrArg (fun g ↦ β.inv ≫ g ≫ e.hom) hc
    simpa only [Preadditive.neg_comp, Preadditive.comp_neg, Iso.inv_hom_id_assoc] using this
  have h3 := congrArg (fun g ↦ ModuleCat.Hom.hom (e.inv ≫ g) (1 : ℤ)) h2
  simp only [Preadditive.comp_neg, Iso.inv_hom_id, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.neg_apply, LinearMap.id_apply] at h3
  lia

end Check

end TauCeti.Examples.ZeroDifferentials
