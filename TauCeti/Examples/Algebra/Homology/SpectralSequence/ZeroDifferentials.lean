/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials

/-!
# Compatibility with the comparison isomorphisms is a real condition

Take the spectral sequence with zero differentials
(`CategoryTheory.SpectralSequence.ofZeroDifferentials`) with `E^{0,0} = ℤ` and every other object
zero, on every page, converging weakly in degree `0` (cohomological assignment, first page `2`) to
`H^0 = ℤ` with `F^p = ℤ` for `p ≤ 0` and `F^p = 0` for `p ≥ 1` (`pointConverging`). The pair of
`−1` on every page and the identity of `H^0` is not a morphism of weakly converging spectral
sequences (`not_exists_hom_neg_one_id`): compatibility with the comparison isomorphism `β` at
`(0, 0)` would give `−β = β`, so `2 = 0` on `E_∞^{0,0} ≅ ℤ`.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence

namespace TauCeti.Examples.ZeroDifferentials

/-- `ℤ` at the position `(0, 0)` and `0` elsewhere. -/
noncomputable def pointObj (pq : ℤ × ℤ) : ModuleCat.{0} ℤ :=
  if pq = (0, 0) then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

lemma pointObj_zero : pointObj (0, 0) = ModuleCat.of ℤ ℤ := by
  rw [pointObj, ite_eq_left rfl]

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

lemma pointSteps_of_nonpos {p : ℤ} (hp : p ≤ 0) : pointSteps p = ⊤ := ite_eq_left hp

lemma pointSteps_of_pos {p : ℤ} (hp : 0 < p) : pointSteps p = ⊥ := ite_eq_right (by lia)

/-- `pointSteps q ≤ pointSteps p` whenever `q ≤ 0` forces `p ≤ 0`. -/
lemma pointSteps_le_pointSteps {p q : ℤ} (h : q ≤ 0 → p ≤ 0) : pointSteps q ≤ pointSteps p := by
  rcases le_or_gt q 0 with hq | hq
  · rw [pointSteps_of_nonpos hq, pointSteps_of_nonpos (h hq)]
  · rw [pointSteps_of_pos hq]
    exact bot_le

lemma antitone_pointSteps : Antitone pointSteps := fun _ _ hpq ↦
  pointSteps_le_pointSteps fun h ↦ hpq.trans h

/-- `ℤ` with the filtration `F^p = ℤ` for `p ≤ 0` and `F^p = 0` for `p ≥ 1`. -/
noncomputable abbrev pointFiltration : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  ofAntitone pointSteps antitone_pointSteps

lemma isZero_gr_pointFiltration {p : ℤ} (hp : p ≠ 0) : IsZero ((gr p).obj pointFiltration) := by
  have : Subsingleton (↥(pointSteps p) ⧸ (pointSteps (p + 1)).comap (pointSteps p).subtype) := by
    refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr ?_)
    exact pointSteps_le_pointSteps fun h ↦ by lia
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _)
    (grIsoOfAntitone _ antitone_pointSteps p)

lemma nonempty_gr_zero_pointFiltration_iso :
    Nonempty ((gr 0).obj pointFiltration ≅ ModuleCat.of ℤ ℤ) := by
  have h₁ : (pointSteps (0 + 1)).comap (pointSteps 0).subtype = ⊥ := by
    rw [pointSteps_of_pos (p := 0 + 1) (by lia), Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨grIsoOfAntitone _ antitone_pointSteps 0 ≪≫ (Submodule.quotEquivOfEqBot _ h₁ ≪≫ₗ
    LinearEquiv.ofEq _ _ (pointSteps_of_nonpos le_rfl) ≪≫ₗ Submodule.topEquiv).toModuleIso⟩

lemma nonempty_limitPage_iso_gr (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 = 0) :
    Nonempty (pointSpectralSequence.limitPage pq ≅ (gr pq.1).obj pointFiltration) := by
  by_cases h : pq = (0, 0)
  · subst h
    obtain ⟨e⟩ := nonempty_gr_zero_pointFiltration_iso
    exact ⟨limitPageIsoOfZeroDifferentials pointObj (0, 0) ≪≫
      eqToIso pointObj_zero ≪≫ e.symm⟩
  · have hp : pq.1 ≠ 0 := fun hp ↦ h (Prod.ext hp (by lia))
    exact ⟨IsZero.iso (isZero_limitPage_of_isZero_page_X _ pq 2 le_rfl
      (by simpa using isZero_pointObj h)) (isZero_gr_pointFiltration hp)⟩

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
    rw [BidegreeAssignment.cohomological_deg, add_zero] at h
    rw [hf, hh, CategoryTheory.Functor.map_id, Category.comp_id] at h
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

end TauCeti.Examples.ZeroDifferentials
