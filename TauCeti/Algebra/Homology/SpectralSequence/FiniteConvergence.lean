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

/-!
# Weak convergence with finite abutment filtrations

A finite filtration upgrades weak convergence to strong convergence. In each degree,
the associated graded pieces then detect vanishing and extension-closed object properties.
For convergent spectral sequences, bounded support in one total degree on any page
suffices for finiteness of the filtration in that degree.

## Main results

* `Convergence.isFinite_of_bounded_support` gives a finite filtration in the selected degree.
* `Convergence.prop_abutment_of_bounded_support` transfers a Serre property to the abutment.
* `Convergence.prop_abutment_of_bounded_support_cohomological` uses lower bounds on both
  coordinates of a cohomological spectral sequence.
* `Convergence.isNoetherianObject_abutment_of_bounded_support` gives the Noetherian case.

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

/-- Support in filtration degrees `[a, b)` on page `r` in total degree `n` makes the
abutment filtration in degree `n` finite. -/
theorem isFinite_of_bounded_support (V : E.Convergence A I H) {n r : ℤ} (hn : n ∈ I)
    (hr : r₀ ≤ r) {a b : ℤ}
    (hzero : ∀ pq, A.deg pq = n → A.fil pq < a ∨ b ≤ A.fil pq →
      IsZero ((E.page r hr).X pq)) : (H n).IsFinite := by
  apply FilteredObject.isFinite_of_forall_isZero_gr (V.isExhaustive n hn)
    (V.isSeparated n hn) (a := a) (b := b)
  intro p hp
  apply V.toWeakConvergence.isZero_gr_of_isZero_page hn hr
  intro pq hfil hdeg
  exact hzero pq hdeg (hfil.symm ▸ hp)

/-- If page `r` in total degree `n` is supported in filtration degrees `[a, b)`,
a Serre property of those terms passes to the abutment in degree `n`. -/
theorem prop_abutment_of_bounded_support (V : E.Convergence A I H) {n r : ℤ} (hn : n ∈ I)
    (hr : r₀ ≤ r) (P : ObjectProperty C) [P.IsSerreClass] {a b : ℤ}
    (hzero : ∀ pq, A.deg pq = n → A.fil pq < a ∨ b ≤ A.fil pq →
      IsZero ((E.page r hr).X pq))
    (hP : ∀ pq, A.deg pq = n → a ≤ A.fil pq → A.fil pq < b → P ((E.page r hr).X pq)) :
    P (H n).X := by
  apply V.toWeakConvergence.prop_abutment_of_finite hn (V.isFinite_of_bounded_support hn hr hzero) P
  intro pq hpq
  let := V.hasLimitPageAt pq (hpq ▸ hn)
  apply E.prop_limitPage_of_prop_page_X pq P hr
  by_cases hp : A.fil pq < a ∨ b ≤ A.fil pq
  · exact P.prop_of_isZero (hzero pq hpq hp)
  exact hP pq hpq (by lia) (by lia)

variable {E' : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) r₀}

/-- On the diagonal `p + q = n`, the bounds `p ≥ a` and `q ≥ b` restrict the filtration
degree to `a ≤ p ≤ n - b`. A Serre property on this segment passes to the abutment. -/
theorem prop_abutment_of_bounded_support_cohomological
    (V : E'.Convergence (TauCeti.BidegreeAssignment.cohomological r₀) I H)
    {n r : ℤ} (hn : n ∈ I) (hr : r₀ ≤ r) (P : ObjectProperty C) [P.IsSerreClass] {a b : ℤ}
    (hzero : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → pq.1 < a ∨ pq.2 < b →
      IsZero ((E'.page r hr).X pq))
    (hP : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → a ≤ pq.1 → b ≤ pq.2 → P ((E'.page r hr).X pq)) :
    P (H n).X := by
  apply V.prop_abutment_of_bounded_support hn hr P (a := a) (b := n - b + 1)
  · intro pq hpq hp
    simp only [TauCeti.BidegreeAssignment.cohomological_deg,
      TauCeti.BidegreeAssignment.cohomological_fil] at hpq hp
    exact hzero pq hpq (by lia)
  · intro pq hpq hp h
    simp only [TauCeti.BidegreeAssignment.cohomological_deg,
      TauCeti.BidegreeAssignment.cohomological_fil] at hpq hp h
    exact hP pq hpq hp (by lia)

/-- If the diagonal in degree `n` on page `r` is supported in `p ≥ a`, `q ≥ b` and its
terms there are Noetherian, the abutment in degree `n` is Noetherian. -/
theorem isNoetherianObject_abutment_of_bounded_support
    (V : E'.Convergence (TauCeti.BidegreeAssignment.cohomological r₀) I H)
    {n r : ℤ} (hn : n ∈ I) (hr : r₀ ≤ r) {a b : ℤ}
    (hzero : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → pq.1 < a ∨ pq.2 < b →
      IsZero ((E'.page r hr).X pq))
    (hN : ∀ pq : ℤ × ℤ, pq.1 + pq.2 = n → a ≤ pq.1 → b ≤ pq.2 →
      IsNoetherianObject ((E'.page r hr).X pq)) : IsNoetherianObject (H n).X := by
  apply (isNoetherianObject.is_iff _).mpr
  apply V.prop_abutment_of_bounded_support_cohomological hn hr isNoetherianObject hzero
  exact fun pq hpq hp hq ↦ (isNoetherianObject.is_iff _).mp (hN pq hpq hp hq)

end CategoryTheory.SpectralSequence.Convergence
