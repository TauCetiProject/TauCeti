/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence

/-!
# Mathlib's quadrant spectral sequences converge strongly

Let `X` be a spectral object indexed by `EInt` in an abelian category. Besides the spectral
sequence `X.spectralSequence coreE₂Cohomological` on `ℤ × ℤ`, Mathlib builds two spectral
sequences on `ℕ × ℕ` from the same objects `E^n(i₀ ≤ i₁ ≤ i₂ ≤ i₃)`:

* `X.spectralSequence coreE₂CohomologicalNat`, the first-quadrant `E₂` cohomological spectral
  sequence, which exists under Mathlib's class `HasSpectralSequence`, for instance when
  `X.IsFirstQuadrant`; its object at `(p, q)` on page `r` is the object at `(p, q)` on page `r`
  on `ℤ × ℤ`
  (`CategoryTheory.Abelian.SpectralObject.spectralSequenceCohomologicalNatPageXIso`);
* `X.spectralSequence coreE₂HomologicalNat`, the first-quadrant `E₂` homological spectral
  sequence, which exists under `HasSpectralSequence`, for instance when `X.IsThirdQuadrant`; its
  object at `(p, q)` on page `r` is the object at `(-p, -q)` on page `r` on `ℤ × ℤ`
  (`CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologicalNatPageXIso`).

This file proves that both converge strongly in every degree to the filtered abutment
`n ↦ X.filteredAbutment n` of `H^n(⊥ ≤ ⊤)`, whose step `p` in degree `n` is the image of
`H^n(⊥ ≤ n - p + 1)`. The first converges with the bidegree assignment `(p, q) ↦ (p, p + q)`
(`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsFirstQuadrant`). Its filtration in
degree `n` is the whole abutment from step `0` down and zero from step `n + 1` up. The second
converges with the assignment `(p, q) ↦ (-p, -p - q)` in cohomological degrees
(`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsThirdQuadrant`), so that the
position `(p, q)` carries the graded piece `gr^{-p} H^{-p-q}`.

The route goes through the spectral sequence on `ℤ × ℤ`, which converges strongly by
`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasConvergenceBounds`, first- and
third-quadrant spectral objects having convergence bounds in every degree. A position `(p, q)` of
`ℕ × ℕ` stabilises in the spectral sequence on `ℕ × ℕ` from the page `p + q + 2` on, because no
differential of a later page can leave or enter it inside `ℕ × ℕ`, and the corresponding position
of `ℤ × ℤ` stabilises from the same page by the convergence bounds. The two limit pages are
therefore the common object of that page, and the graded pieces of the abutment not reached from
`ℕ × ℕ` vanish by the convergence bounds.

This is the spectral-object form of the Stacks Project, Tag 0BK5, Lemma 24.13, for first- and
third-quadrant spectral sequences.

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsFirstQuadrant`,
  `CategoryTheory.Abelian.SpectralObject.strongConvergenceOfIsThirdQuadrant`: the strong
  convergence structures of the two spectral sequences on `ℕ × ℕ`.
* `CategoryTheory.Abelian.SpectralObject.spectralSequenceCohomologicalNatLimitPageIsoGr`,
  `CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologicalNatLimitPageIsoGr`: their
  comparisons of the limit page with the graded abutment.

## Main results

* `CategoryTheory.Abelian.SpectralObject.filteredAbutment_step_eq_top_of_isFirstQuadrant`,
  `CategoryTheory.Abelian.SpectralObject.filteredAbutment_step_eq_bot_of_isFirstQuadrant`: for a
  first-quadrant spectral object, `F^0 H^n = H^n` and `F^{n+1} H^n = 0`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

section PageX

/-- At a position `(p, q)` of `ℕ × ℕ`, the object of page `r` of the spectral sequence of the
recipe `coreE₂CohomologicalNat` is the object at `(p, q)` of page `r` of the spectral sequence of
`coreE₂Cohomological`: both are `E^{p+q}(q - r + 2 ≤ q ≤ q + 1 ≤ q + r - 1)`. -/
noncomputable def spectralSequenceCohomologicalNatPageXIso
    [X.HasSpectralSequence coreE₂CohomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    ((X.spectralSequence coreE₂CohomologicalNat).page r hr).X pq ≅
      ((X.spectralSequence coreE₂Cohomological).page r hr).X ((pq.1 : ℤ), (pq.2 : ℤ)) :=
  X.spectralSequencePageXIso coreE₂CohomologicalNat r hr pq ((pq.2 - r + 2 : ℤ) : EInt)
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp) ≪≫
    (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((pq.2 - r + 2 : ℤ) : EInt)
      ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).symm

/-- Read through Mathlib's identifications of the two page objects with the same object `E`,
`spectralSequenceCohomologicalNatPageXIso` is the identity. -/
@[reassoc (attr := simp)]
lemma spectralSequenceCohomologicalNatPageXIso_hom_comp
    [X.HasSpectralSequence coreE₂CohomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    (X.spectralSequenceCohomologicalNatPageXIso r hr pq).hom ≫
      (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((pq.2 - r + 2 : ℤ) : EInt)
        ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).hom =
      (X.spectralSequencePageXIso coreE₂CohomologicalNat r hr pq ((pq.2 - r + 2 : ℤ) : EInt)
        ((pq.2 : ℤ) : EInt) ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (by simp)).hom := by
  simp [spectralSequenceCohomologicalNatPageXIso]

/-- At a position `(p, q)` of `ℕ × ℕ`, the object of page `r` of the spectral sequence of the
recipe `coreE₂HomologicalNat` is the object at `(-p, -q)` of page `r` of the spectral sequence of
`coreE₂Cohomological`: both are `E^{-p-q}(-q - r + 2 ≤ -q ≤ -q + 1 ≤ -q + r - 1)`. -/
noncomputable def spectralSequenceHomologicalNatPageXIso
    [X.HasSpectralSequence coreE₂HomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    ((X.spectralSequence coreE₂HomologicalNat).page r hr).X pq ≅
      ((X.spectralSequence coreE₂Cohomological).page r hr).X (-(pq.1 : ℤ), -(pq.2 : ℤ)) :=
  X.spectralSequencePageXIso coreE₂HomologicalNat r hr pq ((-pq.2 - r + 2 : ℤ) : EInt)
      ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp) ≪≫
    (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((-pq.2 - r + 2 : ℤ) : EInt)
      ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
      (by simp) (by simp) (by simp) (by simp)
      (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp; lia)).symm

/-- Read through Mathlib's identifications of the two page objects with the same object `E`,
`spectralSequenceHomologicalNatPageXIso` is the identity. -/
@[reassoc (attr := simp)]
lemma spectralSequenceHomologicalNatPageXIso_hom_comp
    [X.HasSpectralSequence coreE₂HomologicalNat] (r : ℤ) (hr : 2 ≤ r) (pq : ℕ × ℕ) :
    (X.spectralSequenceHomologicalNatPageXIso r hr pq).hom ≫
      (X.spectralSequencePageXIso coreE₂Cohomological r hr _ ((-pq.2 - r + 2 : ℤ) : EInt)
        ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp; lia)).hom =
      (X.spectralSequencePageXIso coreE₂HomologicalNat r hr pq ((-pq.2 - r + 2 : ℤ) : EInt)
        ((-pq.2 : ℤ) : EInt) ((-pq.2 + 1 : ℤ) : EInt) ((-pq.2 + r - 1 : ℤ) : EInt)
        (by simp) (by simp) (by simp) (by simp)
        (-pq.1 - pq.2 - 1) (-pq.1 - pq.2) (-pq.1 - pq.2 + 1) (by simp)).hom := by
  simp [spectralSequenceHomologicalNatPageXIso]

/-- The spectral sequence of the recipe `coreE₂CohomologicalNat` on `ℕ × ℕ` stabilises at
`(p, q)` from page `p + q + 2`. -/
lemma stabilisesAt_spectralSequenceCohomologicalNat
    [X.HasSpectralSequence coreE₂CohomologicalNat] (pq : ℕ × ℕ) :
    (X.spectralSequence coreE₂CohomologicalNat).StabilisesAt pq (pq.1 + pq.2 + 2) (by lia) :=
  SpectralSequence.stabilisesAt_of_cohomologicalNat _ pq _ (by lia) (by lia)

/-- The spectral sequence of the recipe `coreE₂HomologicalNat` on `ℕ × ℕ` stabilises at `(p, q)`
from page `p + q + 2`. -/
lemma stabilisesAt_spectralSequenceHomologicalNat
    [X.HasSpectralSequence coreE₂HomologicalNat] (pq : ℕ × ℕ) :
    (X.spectralSequence coreE₂HomologicalNat).StabilisesAt pq (pq.1 + pq.2 + 2) (by lia) :=
  SpectralSequence.stabilisesAt_of_homologicalNat _ pq _ (by lia) (by lia)

end PageX

section FirstQuadrant

variable [X.IsFirstQuadrant]

/-- The limit page of the first-quadrant spectral sequence on `ℕ × ℕ` at `(p, q)` is the graded
piece `gr^p H^{p+q}` of the filtered abutment. -/
noncomputable def spectralSequenceCohomologicalNatLimitPageIsoGr (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequence coreE₂CohomologicalNat).limitPage pq ≅
      (FilteredObject.gr (pq.1 : ℤ)).obj (X.filteredAbutment (pq.1 + pq.2)) :=
  (X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).limitPageIsoGrOfPageXIso pq
    ((pq.1 : ℤ), (pq.2 : ℤ)) rfl (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatPageXIso _ _ pq)

/-- `spectralSequenceCohomologicalNatLimitPageIsoGr` is the identification of the limit page with
page `p + q + 2`, followed by the comparison of page objects
`spectralSequenceCohomologicalNatPageXIso` and the canonical map from page `p + q + 2` of the
spectral sequence on `ℤ × ℤ` to `X.EInfty`, identified with the graded piece of the abutment. -/
lemma spectralSequenceCohomologicalNatLimitPageIsoGr_hom (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatLimitPageIsoGr pq).hom =
      ((X.spectralSequence coreE₂CohomologicalNat).limitPageIsoPageX pq _ _
        (X.stabilisesAt_spectralSequenceCohomologicalNat pq)).hom ≫
        (X.spectralSequenceCohomologicalNatPageXIso _ _ pq).hom ≫
        X.spectralSequencePageXToEInfty _ (by lia) ((pq.1 : ℤ), (pq.2 : ℤ)) (pq.1 + pq.2) rfl
          ((X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).isZero_H_add_one _
            (by lia)) ≫
        eqToHom (by simp) ≫ (X.EInftyIsoGr _ _).hom :=
  (X.hasConvergenceBounds_of_isFirstQuadrant (pq.1 + pq.2)).limitPageIsoGrOfPageXIso_hom pq
    ((pq.1 : ℤ), (pq.2 : ℤ)) rfl (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
    (X.spectralSequenceCohomologicalNatPageXIso _ _ pq)

/-- **Mathlib's first-quadrant spectral sequence converges strongly.** For a first-quadrant
spectral object `X`, the `E₂` cohomological spectral sequence `X.spectralSequence
coreE₂CohomologicalNat` on `ℕ × ℕ` converges strongly in every degree to the filtered abutment,
with the assignment `(p, q) ↦ (p, p + q)`. -/
noncomputable def strongConvergenceOfIsFirstQuadrant :
    (X.spectralSequence coreE₂CohomologicalNat).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomologicalNat 2) Set.univ X.filteredAbutment :=
  SpectralSequence.WeakConvergence.toStrongConvergence
    { hasLimitPageAt pq _ := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
        (X.stabilisesAt_spectralSequenceCohomologicalNat pq)
      comparison pq _ := X.spectralSequenceCohomologicalNatLimitPageIsoGr pq
      isZero_gr n _ p hp := by
        have h := X.hasConvergenceBounds_of_isFirstQuadrant n
        rcases lt_or_ge p 0 with hp₀ | hp₀
        · exact h.isZero_gr_filteredAbutment_of_le_sub (by lia)
        · refine h.isZero_gr_filteredAbutment_of_sub_lt (lt_min ?_ (by lia))
          by_contra! hpn
          exact hp ⟨(p.toNat, (n - p).toNat), by simp; lia⟩ }
    fun n _ ↦ (X.hasConvergenceBounds_of_isFirstQuadrant n).isFinite_filteredAbutment

@[simp]
lemma strongConvergenceOfIsFirstQuadrant_comparison (pq : ℕ × ℕ) :
    (X.strongConvergenceOfIsFirstQuadrant).comparison pq (Set.mem_univ _) =
      X.spectralSequenceCohomologicalNatLimitPageIsoGr pq := by
  unfold strongConvergenceOfIsFirstQuadrant
  rw [SpectralSequence.WeakConvergence.toWeakConvergence_toStrongConvergence]

/-- The filtration of the abutment of a first-quadrant spectral object is the whole abutment in
every step `p ≤ 0`. -/
lemma filteredAbutment_step_eq_top_of_isFirstQuadrant (n : ℤ) {p : ℤ} (hp : p ≤ 0) :
    (X.filteredAbutment n).step (op p) = ⊤ := by
  rw [FilteredObject.step_eq_top_iff, filteredAbutment_stepι]
  exact (X.hasConvergenceBounds_of_isFirstQuadrant n).isIso_abutmentFiltrationι (by lia)

/-- The filtration of the abutment of a first-quadrant spectral object in degree `n` vanishes in
every step `p > n`. -/
lemma filteredAbutment_step_eq_bot_of_isFirstQuadrant {n p : ℤ} (hp : n < p) :
    (X.filteredAbutment n).step (op p) = ⊥ := by
  rw [FilteredObject.step_eq_bot_iff]
  rcases lt_or_ge n 0 with hn | hn
  · exact IsZero.of_mono ((X.filteredAbutment n).stepι (op p))
      (X.isZero_abutment_of_isFirstQuadrant hn)
  · exact (X.hasConvergenceBounds_of_isFirstQuadrant n).isZero_abutmentFiltration (by lia)

end FirstQuadrant

section ThirdQuadrant

variable [X.IsThirdQuadrant]

/-- The limit page of the homological spectral sequence on `ℕ × ℕ` of a third-quadrant spectral
object at `(p, q)` is the graded piece `gr^{-p} H^{-p-q}` of the filtered abutment. -/
noncomputable def spectralSequenceHomologicalNatLimitPageIsoGr (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequence coreE₂HomologicalNat).limitPage pq ≅
      (FilteredObject.gr (-(pq.1 : ℤ))).obj (X.filteredAbutment (-pq.1 - pq.2)) :=
  (X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).limitPageIsoGrOfPageXIso pq
    (-(pq.1 : ℤ), -(pq.2 : ℤ)) (by dsimp; lia) (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatPageXIso _ _ pq)

/-- `spectralSequenceHomologicalNatLimitPageIsoGr` is the identification of the limit page with
page `p + q + 2`, followed by the comparison of page objects
`spectralSequenceHomologicalNatPageXIso` and the canonical map from page `p + q + 2` of the
spectral sequence on `ℤ × ℤ` to `X.EInfty`, identified with the graded piece of the abutment. -/
lemma spectralSequenceHomologicalNatLimitPageIsoGr_hom (pq : ℕ × ℕ) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
      (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatLimitPageIsoGr pq).hom =
      ((X.spectralSequence coreE₂HomologicalNat).limitPageIsoPageX pq _ _
        (X.stabilisesAt_spectralSequenceHomologicalNat pq)).hom ≫
        (X.spectralSequenceHomologicalNatPageXIso _ _ pq).hom ≫
        X.spectralSequencePageXToEInfty _ (by lia) (-(pq.1 : ℤ), -(pq.2 : ℤ)) (-pq.1 - pq.2)
          (by dsimp; lia)
          ((X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).isZero_H_add_one _
            (by lia)) ≫
        eqToHom (by congr 1; lia) ≫ (X.EInftyIsoGr _ _).hom :=
  (X.hasConvergenceBounds_of_isThirdQuadrant (-pq.1 - pq.2)).limitPageIsoGrOfPageXIso_hom pq
    (-(pq.1 : ℤ), -(pq.2 : ℤ)) (by dsimp; lia) (by lia) (by lia) (by lia)
    (X.stabilisesAt_spectralSequenceHomologicalNat pq)
    (X.spectralSequenceHomologicalNatPageXIso _ _ pq)

/-- **Mathlib's first-quadrant homological spectral sequence converges strongly.** For a
third-quadrant spectral object `X`, the `E₂` homological spectral sequence
`X.spectralSequence coreE₂HomologicalNat` on `ℕ × ℕ` converges strongly in every cohomological
degree to the filtered abutment, with the assignment `(p, q) ↦ (-p, -p - q)`. -/
noncomputable def strongConvergenceOfIsThirdQuadrant :
    (X.spectralSequence coreE₂HomologicalNat).StrongConvergence
      (TauCeti.BidegreeAssignment.homologicalNat 2) Set.univ X.filteredAbutment :=
  SpectralSequence.WeakConvergence.toStrongConvergence
    { hasLimitPageAt pq _ := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq _
        (X.stabilisesAt_spectralSequenceHomologicalNat pq)
      comparison pq _ := X.spectralSequenceHomologicalNatLimitPageIsoGr pq
      isZero_gr n _ p hp := by
        have h := X.hasConvergenceBounds_of_isThirdQuadrant n
        rcases lt_or_ge p n with hpn | hpn
        · exact h.isZero_gr_filteredAbutment_of_le_sub (by lia)
        · refine h.isZero_gr_filteredAbutment_of_sub_lt (lt_min ?_ (by lia))
          by_contra! hp₀
          exact hp ⟨((-p).toNat, (p - n).toNat), by simp; lia⟩ }
    fun n _ ↦ (X.hasConvergenceBounds_of_isThirdQuadrant n).isFinite_filteredAbutment

@[simp]
lemma strongConvergenceOfIsThirdQuadrant_comparison (pq : ℕ × ℕ) :
    (X.strongConvergenceOfIsThirdQuadrant).comparison pq (Set.mem_univ _) =
      X.spectralSequenceHomologicalNatLimitPageIsoGr pq := by
  unfold strongConvergenceOfIsThirdQuadrant
  rw [SpectralSequence.WeakConvergence.toWeakConvergence_toStrongConvergence]

end ThirdQuadrant

end CategoryTheory.Abelian.SpectralObject
