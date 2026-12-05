/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.CategoryTheory.Filtration.Finite

/-!
# Weak convergence with finite abutment filtrations

A finite filtration upgrades weak convergence to strong convergence. In each degree,
the associated graded pieces then detect vanishing and extension-closed object properties.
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
