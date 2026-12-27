/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
public import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.Algebra.Homology.HomologicalComplex.Length

/-!
# The length of the pages of a spectral sequence

In an abelian category, the homology of a complex in a degree is at most as long as the term of the
complex (`HomologicalComplex.length_homology_le_length_X`). The lengths of the pages of a spectral
sequence at a fixed position therefore never increase. If one of them is finite, the spectral
sequence stabilises at this position, and it stabilises from a page `r` of finite length exactly
when the limit page is as long as the page `r`.

`TauCeti.Algebra.Homology.SpectralSequence.DimensionCount` deduces the corresponding statements on
dimensions of vector spaces. The length also applies to modules over an Artinian ring.

## Main results

* `CategoryTheory.SpectralSequence.exists_stabilisesAt_of_length_ne_top`: positions of finite length
  stabilise.
* `CategoryTheory.SpectralSequence.length_limitPage_le` and
  `CategoryTheory.SpectralSequence.length_limitPage_eq_iff`: the length of the limit page.
-/

public section

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

namespace CategoryTheory.SpectralSequence

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} (E : SpectralSequence C c r₀)

/-- The lengths of the pages at a fixed position never increase. -/
theorem length_page_X_le_of_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ) (r' : ℤ) (hrr' : r ≤ r') :
    length ((E.page r' (hr.trans hrr')).X pq) ≤ length ((E.page r hr).X pq) := by
  induction r', hrr' using Int.leInduction with
  | base => exact le_rfl
  | succ t hrt ih =>
    rw [← (E.iso t (t + 1) pq rfl (hr.trans hrt)).length_eq]
    exact ((E.page t (hr.trans hrt)).length_homology_le_length_X pq).trans ih

/-- At a position of finite length on the page `r`, a spectral sequence stabilises from the page `r`
exactly when all later pages have the same length at this position. -/
theorem stabilisesAt_iff_forall_length_eq {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : length ((E.page r hr).X pq) ≠ ⊤) :
    E.StabilisesAt pq r hr ↔ ∀ r' (hrr' : r ≤ r'),
      length ((E.page r' (hr.trans hrr')).X pq) = length ((E.page r hr).X pq) := by
  have key (t : ℤ) (hrt : r ≤ t) :
      length ((E.page (t + 1) ((hr.trans hrt).trans (Int.le_add_one le_rfl))).X pq) =
        length ((E.page t (hr.trans hrt)).X pq) ↔
      (E.page t (hr.trans hrt)).dTo pq = 0 ∧ (E.page t (hr.trans hrt)).dFrom pq = 0 := by
    rw [← (E.iso t (t + 1) pq rfl (hr.trans hrt)).length_eq]
    exact (E.page t _).length_homology_eq_length_X_iff pq
      (ne_top_of_le_ne_top h (E.length_page_X_le_of_le hr pq t hrt))
  refine ⟨fun hE r' hrr' ↦ ?_, fun hE ↦ (E.stabilisesAt_iff pq r hr).2 fun t hrt ↦
    ((key t hrt).1 ((hE _ (Int.le_add_one hrt)).trans (hE t hrt).symm)).symm⟩
  induction r', hrr' using Int.leInduction with
  | base => rfl
  | succ t hrt ih => exact ((key t hrt).2 ⟨hE.dTo_eq_zero hrt, hE.dFrom_eq_zero hrt⟩).trans ih

/-- **Positions of finite length stabilise.** If the page `r` has finite length at a position, the
spectral sequence stabilises at this position from some page `s ≥ r`. -/
theorem exists_stabilisesAt_of_length_ne_top {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : length ((E.page r hr).X pq) ≠ ⊤) :
    ∃ s, ∃ hrs : r ≤ s, E.StabilisesAt pq s (hr.trans hrs) := by
  let f (s : {s : ℤ // r ≤ s}) : ℕ∞ := length ((E.page s (hr.trans s.property)).X pq)
  have : Nonempty {s : ℤ // r ≤ s} := ⟨⟨r, le_rfl⟩⟩
  let s := Function.argmin f
  have hs := E.length_page_X_le_of_le hr pq s s.property
  refine ⟨s, s.property, (E.stabilisesAt_iff_forall_length_eq _ (ne_top_of_le_ne_top h hs)).2
    fun t hst ↦ (E.length_page_X_le_of_le _ pq t hst).antisymm ?_⟩
  exact Function.argmin_le f ⟨t, s.property.trans hst⟩

/-- The limit page is at most as long as any page, at a fixed position. -/
theorem length_limitPage_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ) [E.HasLimitPageAt pq] :
    length (E.limitPage pq) ≤ length ((E.page r hr).X pq) := by
  by_cases h : length ((E.page r hr).X pq) = ⊤
  · exact h ▸ le_top
  obtain ⟨s, hrs, hE⟩ := E.exists_stabilisesAt_of_length_ne_top hr h
  rw [(E.limitPageIsoPageX pq s _ hE).length_eq]
  exact E.length_page_X_le_of_le hr pq s hrs

/-- The limit page is as long as a page `r` of finite length exactly when the spectral sequence
stabilises at the position from the page `r`. -/
theorem length_limitPage_eq_iff {r : ℤ} (hr : r₀ ≤ r) {pq : κ} [E.HasLimitPageAt pq]
    (h : length ((E.page r hr).X pq) ≠ ⊤) :
    length (E.limitPage pq) = length ((E.page r hr).X pq) ↔ E.StabilisesAt pq r hr := by
  refine ⟨fun hE ↦ (E.stabilisesAt_iff_forall_length_eq hr h).2 fun t hrt ↦ ?_,
    fun hE ↦ (E.limitPageIsoPageX pq r hr hE).length_eq⟩
  exact (E.length_page_X_le_of_le hr pq t hrt).antisymm
    (hE ▸ E.length_limitPage_le (hr.trans hrt) pq)

end CategoryTheory.SpectralSequence
