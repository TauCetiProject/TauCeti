/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.CategoryTheory.Filtration.Finite
public import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.Filtration.Concentrated
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Weak convergence with finite abutment filtrations

A finite filtration upgrades weak convergence to strong convergence. In each degree,
the associated graded pieces then detect vanishing and extension-closed object properties.
For convergent spectral sequences, bounded support in one total degree on the initial page
suffices for finiteness of the filtration in that degree.

## Main results

* `Convergence.prop_abutment_of_bounded_support` transfers a Serre property to the abutment.
* `Convergence.isNoetherianObject_abutment_of_lowerBound` treats cohomological sequences
  bounded below in both coordinates.

## References

See the Stacks Project, Tag 012W, Lemma 24.11.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.SpectralSequence.WeakConvergence

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E : SpectralSequence C c r₀} {A : TauCeti.BidegreeAssignment c r₀}
  {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

/-- Weak convergence to finite filtrations is strong convergence in the selected degrees. -/
def toStrongConvergence (V : E.WeakConvergence A I H)
    (h : ∀ n ∈ I, (H n).IsFinite) : E.StrongConvergence A I H where
  toWeakConvergence := V
  isExhaustive n hn := (h n hn).isExhaustive
  isSeparated n hn := (h n hn).isSeparated
  isComplete n hn := (h n hn).isComplete

/-- The upgrade to strong convergence keeps the original limit-page comparison. -/
@[simp]
theorem toWeakConvergence_toStrongConvergence (V : E.WeakConvergence A I H)
    (h : ∀ n ∈ I, (H n).IsFinite) : (V.toStrongConvergence h).toWeakConvergence = V := (rfl)

/-- For a finite filtration in a single convergent degree, extension-closed properties pass
from the limit page to the abutment in that degree. -/
theorem prop_abutment_of_finite (V : E.WeakConvergence A I H) {n : ℤ} (hn : n ∈ I)
    (hF : (H n).IsFinite) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderExtensions]
    (h : ∀ pq (hdeg : A.deg pq = n),
      letI := V.hasLimitPageAt pq (hdeg ▸ hn)
      P (E.limitPage pq)) : P (H n).X := by
  apply hF.prop_of_gr P
  intro p
  by_cases hp : ∃ pq, A.fil pq = p ∧ A.deg pq = n
  · obtain ⟨pq, rfl, rfl⟩ := hp
    exact P.prop_of_iso (V.comparison pq hn) (h pq rfl)
  · exact P.prop_of_isZero (V.isZero_gr n hn p hp)

/-- If the limit page vanishes in a degree with finite abutment filtration, the abutment
vanishes in that degree. -/
theorem isZero_abutment_of_finite (V : E.WeakConvergence A I H) {n : ℤ} (hn : n ∈ I)
    (hF : (H n).IsFinite)
    (h : ∀ pq (hdeg : A.deg pq = n),
      letI := V.hasLimitPageAt pq (hdeg ▸ hn)
      IsZero (E.limitPage pq)) : IsZero (H n).X := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := C)) := ⟨fun e hZ ↦ hZ.of_iso e.symm⟩
  exact V.prop_abutment_of_finite hn hF (IsZero (C := C)) h

/-- It suffices to check the property on a page at which each position in the degree
has stabilized. -/
theorem prop_abutment_of_stabilisesAt (V : E.WeakConvergence A I H) {n : ℤ} (hn : n ∈ I)
    (hF : (H n).IsFinite) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderExtensions] {r : ℤ}
    (hr : r₀ ≤ r) (hstab : ∀ pq, A.deg pq = n → E.StabilisesAt pq r hr)
    (hP : ∀ pq, A.deg pq = n → P ((E.page r hr).X pq)) : P (H n).X := by
  apply V.prop_abutment_of_finite hn hF P
  intro pq hpq
  let := V.hasLimitPageAt pq (hpq ▸ hn)
  exact P.prop_of_iso (E.limitPageIsoPageX pq r hr (hstab pq hpq)).symm (hP pq hpq)

end CategoryTheory.SpectralSequence.WeakConvergence

namespace CategoryTheory.SpectralSequence.Convergence

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E : SpectralSequence C c r₀} {A : TauCeti.BidegreeAssignment c r₀}
  {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

/-- If the initial page in total degree `n` is supported in filtration degrees `[a, b)`,
a Serre property of those terms passes to the abutment in degree `n`. -/
theorem prop_abutment_of_bounded_support (V : E.Convergence A I H) {n : ℤ} (hn : n ∈ I)
    (P : ObjectProperty C) [P.IsSerreClass] {a b : ℤ}
    (hzero : ∀ pq, A.deg pq = n → A.fil pq < a ∨ b ≤ A.fil pq →
      IsZero ((E.page r₀).X pq))
    (hP : ∀ pq, A.deg pq = n → a ≤ A.fil pq → A.fil pq < b → P ((E.page r₀).X pq)) :
    P (H n).X := by
  have hF : (H n).IsFinite := by
    apply FilteredObject.isFinite_of_forall_isZero_gr (V.isExhaustive n hn)
      (V.isSeparated n hn) (a := a) (b := b)
    intro p hp
    by_cases h : ∃ pq, A.fil pq = p ∧ A.deg pq = n
    · obtain ⟨pq, rfl, rfl⟩ := h
      let := V.hasLimitPageAt pq hn
      exact (E.isZero_limitPage_of_isZero_page_X pq r₀ le_rfl (hzero pq rfl hp)).of_iso
        (V.comparison pq hn).symm
    · exact V.isZero_gr n hn p h
  apply V.toWeakConvergence.prop_abutment_of_finite hn hF P
  intro pq hpq
  let := V.hasLimitPageAt pq (hpq ▸ hn)
  by_cases hp : A.fil pq < a ∨ b ≤ A.fil pq
  · exact P.prop_of_isZero (E.isZero_limitPage_of_isZero_page_X pq r₀ le_rfl (hzero pq hpq hp))
  have h := hP pq hpq (by lia) (by lia)
  exact P.prop_of_epi (E.limitPagePresentation pq).π
    (P.prop_of_mono (E.limitPagePresentation pq).Z.arrow h)

/-- For a convergent cohomological spectral sequence supported in `p ≥ 0`, `q ≥ b` on
its initial page, only `0 ≤ p ≤ n - b` can contribute to degree `n`. If the terms on
this diagonal are Noetherian, so is the abutment in degree `n`. -/
theorem isNoetherianObject_abutment_of_lowerBound
    {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) r₀}
    (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological r₀) I H)
    {n : ℤ} (hn : n ∈ I) {b : ℤ}
    (hzero : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → pq.1 < 0 ∨ pq.2 < b →
      IsZero ((E.page r₀).X pq))
    (hN : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → 0 ≤ pq.1 → b ≤ pq.2 →
      IsNoetherianObject ((E.page r₀).X pq)) : IsNoetherianObject (H n).X := by
  apply (isNoetherianObject.is_iff _).mpr
  apply V.prop_abutment_of_bounded_support hn isNoetherianObject (a := 0) (b := n - b + 1)
  · intro pq hpq hp
    exact hzero pq hpq (by
      have hd : pq.1 + pq.2 = n := hpq
      have hs : pq.1 < 0 ∨ n - b + 1 ≤ pq.1 := hp
      lia)
  · intro pq hpq hp h
    apply (isNoetherianObject.is_iff _).mp
    exact hN pq hpq hp (by
      have hd : pq.1 + pq.2 = n := hpq
      have hs : pq.1 < n - b + 1 := h
      lia)

end CategoryTheory.SpectralSequence.Convergence
