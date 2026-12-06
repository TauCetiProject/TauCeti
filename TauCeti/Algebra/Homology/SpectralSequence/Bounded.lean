/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.BidegreeAssignment
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage

/-!
# Bounded spectral sequences are regular, coregular and stabilise

Let `A` be a bidegree assignment for a spectral sequence `E`. If the first page is *bounded below*
(it vanishes at every position `pq` with `β (deg pq) ≤ fil pq`), the differentials leaving each
position vanish from some page on, so `E` is regular at every position
(`CategoryTheory.SpectralSequence.isRegularAt_of_boundedBelow`). Dually, if it is *bounded above*
(it vanishes whenever `fil pq ≤ α (deg pq)`), `E` is coregular at every position
(`CategoryTheory.SpectralSequence.isCoregularAt_of_boundedAbove`). If it is bounded on both sides,
the position `pq` of total degree `n` stabilises from every page `r` with
`r ≥ β (n + 1) - fil pq + e` and `r ≥ fil pq - α (n - 1) + e`
(`CategoryTheory.SpectralSequence.stabilisesAt_of_bounded`), so its limit page exists.

Finiteness of the nonzero positions in the two neighbouring total degrees `n - 1` and `n + 1`
also makes a position of total degree `n` stabilise
(`CategoryTheory.SpectralSequence.exists_stabilisesAt_of_finite`).

For a first-quadrant `E₂` cohomological spectral sequence (the page `2` vanishes unless `p ≥ 0`
and `q ≥ 0`), the position `(p, q)` stabilises from every page `r > max p (q + 1)`
(`CategoryTheory.SpectralSequence.stabilisesAt_of_firstQuadrant`). No differential of a page
`r ≥ 2` leaves the bottom row `q = 0` or enters the left column `p = 0`
(`CategoryTheory.SpectralSequence.page_dFrom_eq_zero_of_firstQuadrant`,
`CategoryTheory.SpectralSequence.page_dTo_eq_zero_of_firstQuadrant`).

## References

* [Stacks, Tag 0BDV](https://stacks.math.columbia.edu/tag/0BDV), Lemma 24.8.
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits TauCeti

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (A : BidegreeAssignment c r₀)

/-- **Bounded below implies regular** (Stacks, Tag 0BDV, Lemma 24.8 (4)): if the first page vanishes
at every position `pq` with `β (deg pq) ≤ fil pq`, then `E` is regular at every position. -/
lemma isRegularAt_of_boundedBelow (β : ℤ → ℤ)
    (hβ : ∀ pq, β (A.deg pq) ≤ A.fil pq → IsZero ((E.page r₀).X pq)) (pq : κ) :
    E.IsRegularAt pq :=
  (E.isRegularAt_iff pq).2 ⟨max r₀ (β (A.deg pq + 1) - A.fil pq + A.e), le_max_left _ _, fun r hsr ↦
    E.page_dFrom_eq_zero_of_boundedBelow A β hβ pq r _ ((le_max_right _ _).trans hsr)⟩

/-- **Bounded above implies coregular** (Stacks, Tag 0BDV, Lemma 24.8 (5)): if the first page
vanishes at every position `pq` with `fil pq ≤ α (deg pq)`, then `E` is coregular at every
position. -/
lemma isCoregularAt_of_boundedAbove (α : ℤ → ℤ)
    (hα : ∀ pq, A.fil pq ≤ α (A.deg pq) → IsZero ((E.page r₀).X pq)) (pq : κ) :
    E.IsCoregularAt pq :=
  (E.isCoregularAt_iff pq).2 ⟨max r₀ (A.fil pq - α (A.deg pq - 1) + A.e), le_max_left _ _,
    fun r hsr ↦ E.page_dTo_eq_zero_of_boundedAbove A α hα pq r _ ((le_max_right _ _).trans hsr)⟩

/-- **Bounded spectral sequences stabilise** (Stacks, Tag 0BDV, Lemma 24.8 (3)): if the first page
is bounded below by `β` and above by `α`, the position `pq` stabilises from every page `r` with
`β (deg pq + 1) - fil pq + e ≤ r` and `fil pq - α (deg pq - 1) + e ≤ r`. -/
lemma stabilisesAt_of_bounded (α β : ℤ → ℤ)
    (hα : ∀ pq, A.fil pq ≤ α (A.deg pq) → IsZero ((E.page r₀).X pq))
    (hβ : ∀ pq, β (A.deg pq) ≤ A.fil pq → IsZero ((E.page r₀).X pq)) (pq : κ) (r : ℤ)
    (hr : r₀ ≤ r) (hrβ : β (A.deg pq + 1) - A.fil pq + A.e ≤ r)
    (hrα : A.fil pq - α (A.deg pq - 1) + A.e ≤ r) : E.StabilisesAt pq r hr :=
  (E.stabilisesAt_iff pq r hr).2 fun t hrt ↦
    ⟨E.page_dFrom_eq_zero_of_boundedBelow A β hβ pq t _ (hrβ.trans hrt),
      E.page_dTo_eq_zero_of_boundedAbove A α hα pq t _ (hrα.trans hrt)⟩

/-- A spectral sequence bounded on both sides has a limit page at every position. -/
lemma hasLimitPageAt_of_bounded (α β : ℤ → ℤ)
    (hα : ∀ pq, A.fil pq ≤ α (A.deg pq) → IsZero ((E.page r₀).X pq))
    (hβ : ∀ pq, β (A.deg pq) ≤ A.fil pq → IsZero ((E.page r₀).X pq)) (pq : κ) :
    E.HasLimitPageAt pq :=
  E.hasLimitPageAt_of_isRegularAt_of_isCoregularAt pq (E.isRegularAt_of_boundedBelow A β hβ pq)
    (E.isCoregularAt_of_boundedAbove A α hα pq)

/-- **Finitely many nonzero neighbours** (Stacks, Tag 0BDV, Lemma 24.8 (3)): if only finitely many
positions of total degrees `deg pq - 1` and `deg pq + 1` are nonzero on the page `s`, then `pq`
stabilises from some page on. -/
lemma exists_stabilisesAt_of_finite {s : ℤ} (hs : r₀ ≤ s) (pq : κ)
    (hfin₁ : {pq' | A.deg pq' = A.deg pq + 1 ∧ ¬IsZero ((E.page s hs).X pq')}.Finite)
    (hfin₀ : {pq' | A.deg pq' = A.deg pq - 1 ∧ ¬IsZero ((E.page s hs).X pq')}.Finite) :
    ∃ (t : ℤ) (ht : r₀ ≤ t), E.StabilisesAt pq t ht := by
  obtain ⟨t₁, ht₁⟩ := E.exists_page_dFrom_eq_zero_of_finite A hs pq hfin₁
  obtain ⟨t₀, ht₀⟩ := E.exists_page_dTo_eq_zero_of_finite A hs pq hfin₀
  exact (E.isRegularAt_and_isCoregularAt_iff_exists_stabilisesAt pq).1
    ⟨(E.isRegularAt_iff pq).2 ⟨max r₀ t₁, le_max_left _ _, fun r hr ↦
        ht₁ r _ ((le_max_right _ _).trans hr)⟩,
      (E.isCoregularAt_iff pq).2 ⟨max r₀ t₀, le_max_left _ _, fun r hr ↦
        ht₀ r _ ((le_max_right _ _).trans hr)⟩⟩

section FirstQuadrant

variable (E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2)

/-- **First-quadrant spectral sequences stabilise**: if the page `2` of a cohomological spectral
sequence vanishes unless `p ≥ 0` and `q ≥ 0`, the position `(p, q)` stabilises from every page
`r > max p (q + 1)`. -/
lemma stabilisesAt_of_firstQuadrant
    (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2).X pq)) (pq : ℤ × ℤ) (r : ℤ)
    (hr : 2 ≤ r) (hpr : max pq.1 (pq.2 + 1) < r) : E.StabilisesAt pq r hr :=
  E.stabilisesAt_of_bounded (BidegreeAssignment.cohomological 2) (fun _ ↦ -1) (fun n ↦ n + 1)
    (fun pq h ↦ hE pq (Or.inl (by simp at h; lia)))
    (fun pq h ↦ hE pq (Or.inr (by simp at h; lia))) pq r hr
    (by simp; lia) (by simp; lia)

/-- In a first-quadrant spectral sequence, no differential of a page `r ≥ 2` leaves the bottom row
`q = 0`: it lands in the row `1 - r < 0`. -/
lemma page_dFrom_eq_zero_of_firstQuadrant
    (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2).X pq)) (p r : ℤ) (hr : 2 ≤ r) :
    (E.page r hr).dFrom (p, 0) = 0 :=
  E.page_dFrom_eq_zero_of_boundedBelow (BidegreeAssignment.cohomological 2) (fun n ↦ n + 1)
    (fun pq h ↦ hE pq (Or.inr (by
      simp only [BidegreeAssignment.cohomological_deg, BidegreeAssignment.cohomological_fil] at h
      lia)))
    (p, 0) r hr (by
      simp only [BidegreeAssignment.cohomological_deg, BidegreeAssignment.cohomological_fil,
        BidegreeAssignment.cohomological_e]
      lia)

/-- In a first-quadrant spectral sequence, no differential of a page `r ≥ 2` enters the left
column `p = 0`: it starts in the column `-r < 0`. -/
lemma page_dTo_eq_zero_of_firstQuadrant
    (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2).X pq)) (q r : ℤ) (hr : 2 ≤ r) :
    (E.page r hr).dTo (0, q) = 0 :=
  E.page_dTo_eq_zero_of_boundedAbove (BidegreeAssignment.cohomological 2) (fun _ ↦ -1)
    (fun pq h ↦ hE pq (Or.inl (by
      simp only [BidegreeAssignment.cohomological_fil] at h
      lia)))
    (0, q) r hr (by
      simp only [BidegreeAssignment.cohomological_fil, BidegreeAssignment.cohomological_e]
      lia)

end FirstQuadrant

end CategoryTheory.SpectralSequence
