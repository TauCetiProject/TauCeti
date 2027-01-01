/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence
public import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
public import TauCeti.Algebra.Homology.SpectralSequence.Tower

/-!
# Vanishing and survival of objects on later pages of a spectral sequence

Each page of a spectral sequence is the homology of the previous one, so its objects are
subquotients of the objects of every earlier page. Hence an object which vanishes on some page
vanishes on every later page (`CategoryTheory.SpectralSequence.isZero_page_X_of_le`).

Conversely, suppose that on the page `r` every object joined to the position `pq` by a
differential of some later page vanishes. Then on every later page both differentials at `pq`
vanish, because their other ends are already zero, so `E` stabilises at `pq` from page `r`
(`CategoryTheory.SpectralSequence.stabilisesAt_of_forall_isZero`), and
`CategoryTheory.SpectralSequence.pageXIsoOfStabilises` identifies the object at `pq` across all
pages `r' ≥ r`. This is how sparseness of an early page, for instance a lacunary pattern of
nonzero total degrees, makes a spectral sequence degenerate: all differentials from the page `r`
on vanish (`CategoryTheory.SpectralSequence.page_d_eq_zero_of_le`).

For a cohomological spectral sequence starting on the page `2`, whose differentials on the page
`r` go from `(p, q)` to `(p + r, q - r + 1)` and so raise the total degree `p + q` by one, this
gives the lacunary degeneration: if of any two positions of the page `2` whose total degrees differ
by one at least one carries the zero object, every differential from the page `2` on vanishes
(`CategoryTheory.SpectralSequence.page_d_eq_zero_of_isZero_or_isZero`), and every object of the
page `2` survives unchanged to every later page
(`CategoryTheory.SpectralSequence.nonempty_page_X_iso_page_two_X_of_isZero_or_isZero`). If instead
the page `2` lives in two adjacent rows, the spectral sequence degenerates at the page `3`
(`CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`), and already at the page `2` as
soon as the differentials of the page `2` between the two rows vanish
(`CategoryTheory.SpectralSequence.degeneratesAt_two_of_isZero_of_d_eq_zero`). If the page `2` lives
in two adjacent columns, it degenerates at the page `2` with no condition on the differentials
(`CategoryTheory.SpectralSequence.degeneratesAt_two_of_twoColumns`): a differential of the page
`r ≥ 2` changes the column by `r`, so one of its ends lies outside the two columns.

For a homological spectral sequence, whose differentials on the page `r` go from `(p, q)` to
`(p - r, q + r - 1)`, a first page living in a single row gives degeneration at the page `2`
(`CategoryTheory.SpectralSequence.degeneratesAt_two_of_oneRow`).

## Main results

* `CategoryTheory.SpectralSequence.isZero_page_X_of_le`: a zero object stays zero on later pages.
* `CategoryTheory.SpectralSequence.isZero_page_X_add_one_of_epi`,
  `CategoryTheory.SpectralSequence.isZero_page_X_add_one_of_mono`: an object reached by an
  epimorphism, or left by a monomorphism, with zero differential at the other end, vanishes on the
  next page.
* `CategoryTheory.SpectralSequence.page_d_eq_zero_of_le`: a differential of a later page between
  positions one of which is zero on an earlier page vanishes.
* `CategoryTheory.SpectralSequence.page_d_eq_zero_of_forall_isZero_page`,
  `CategoryTheory.SpectralSequence.page_d_eq_zero_of_forall_isZero`: the differentials at a
  position whose neighbours vanish are zero on a later page, or on all later pages.
* `CategoryTheory.SpectralSequence.stabilisesAt_of_forall_isZero`: an object whose neighbours
  vanish stabilises from page `r`; `CategoryTheory.SpectralSequence.stabilisesAt_of_isZero`: so
  does an object which itself vanishes on page `r`.
* `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT`: an object whose neighbours
  vanish up to a given page survives unchanged up to that page, with
  `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT_self` and
  `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT_add_one`; the presentation of the
  surviving object is transported along this identification
  (`CategoryTheory.SpectralSequence.pagePresentation_eq_mapIso_pageXIsoOfLEOfIsZeroOfLT`).
* `CategoryTheory.SpectralSequence.page_d_eq_zero_of_isZero_or_isZero` and
  `CategoryTheory.SpectralSequence.nonempty_page_X_iso_page_two_X_of_isZero_or_isZero`: lacunary
  degeneration of a cohomological spectral sequence starting on the page `2`.
* `CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`,
  `CategoryTheory.SpectralSequence.degeneratesAt_two_of_isZero_of_d_eq_zero`: degeneration of a
  cohomological spectral sequence whose page `2` lives in two adjacent rows, at the page `3`, or
  at the page `2` when the differentials of the page `2` between the two rows vanish.
* `CategoryTheory.SpectralSequence.degeneratesAt_two_of_twoColumns`: degeneration of a
  cohomological spectral sequence whose page `2` lives in two adjacent columns.
* `CategoryTheory.SpectralSequence.degeneratesAt_two_of_oneRow`: degeneration at the page `2` of
  a homological spectral sequence whose first page lives in one row.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  §1.2, the objects of later pages as subquotients of those of earlier pages.
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀)

/-- **Zero objects stay zero.** If the object at `pq` vanishes on the page `r`, it vanishes on
every later page `r' ≥ r`, since each page is the homology of the previous one. This is
`CategoryTheory.SpectralSequence.prop_page_X_of_le` for the Serre class of zero objects. -/
lemma isZero_page_X_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (h : IsZero ((E.page r).X pq))
    (r' : ℤ) (hrr' : r ≤ r') : IsZero ((E.page r' (hr.trans hrr')).X pq) :=
  E.prop_page_X_of_le IsZero hr h r' hrr'

/-- **An object hit by an epimorphism vanishes on the next page.** If on the page `r` the
differential into the position `pq` is an epimorphism and the differential out of it is zero, the
object at `pq` vanishes on the page `r + 1`: the homology at `pq` is zero. -/
lemma isZero_page_X_add_one_of_epi {r : ℤ} (hr : r₀ ≤ r) {pq₀ pq pq₁ : κ}
    (h₀ : (c r).prev pq = pq₀) (h₁ : (c r).next pq = pq₁) (hd : (E.page r).d pq pq₁ = 0)
    [Epi ((E.page r).d pq₀ pq)] :
    IsZero ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) :=
  IsZero.of_iso (HomologicalComplex.ExactAt.isZero_homology (((E.page r).exactAt_iff' pq₀ pq pq₁ h₀
    h₁).2 ((ShortComplex.exact_iff_epi _ hd).2 ‹_›))) (E.iso r (r + 1) pq).symm

/-- **An object leaving by a monomorphism vanishes on the next page.** If on the page `r` the
differential out of the position `pq` is a monomorphism and the differential into it is zero, the
object at `pq` vanishes on the page `r + 1`: the homology at `pq` is zero. -/
lemma isZero_page_X_add_one_of_mono {r : ℤ} (hr : r₀ ≤ r) {pq₀ pq pq₁ : κ}
    (h₀ : (c r).prev pq = pq₀) (h₁ : (c r).next pq = pq₁) (hd : (E.page r).d pq₀ pq = 0)
    [Mono ((E.page r).d pq pq₁)] :
    IsZero ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) :=
  IsZero.of_iso (HomologicalComplex.ExactAt.isZero_homology (((E.page r).exactAt_iff' pq₀ pq pq₁ h₀
    h₁).2 ((ShortComplex.exact_iff_mono _ hd).2 ‹_›))) (E.iso r (r + 1) pq).symm

/-- **Differentials into or out of zero objects vanish on later pages.** If the source or the
target of a differential of the page `r' ≥ r` is zero on the page `r`, the differential is zero. -/
lemma page_d_eq_zero_of_le {r : ℤ} (hr : r₀ ≤ r) {pq pq' : κ}
    (h : IsZero ((E.page r).X pq) ∨ IsZero ((E.page r).X pq')) (r' : ℤ) (hrr' : r ≤ r') :
    (E.page r' (hr.trans hrr')).d pq pq' = 0 := by
  rcases h with h | h
  · exact (E.isZero_page_X_of_le hr h r' hrr').eq_of_src _ _
  · exact (E.isZero_page_X_of_le hr h r' hrr').eq_of_tgt _ _

/-- **The differentials of one page at a position with vanishing neighbours vanish.** Suppose that
on the page `r` every object joined to the position `pq` by a differential of the page `s ≥ r` is
zero. Then both differentials of the page `s` at `pq` vanish: either their other end is zero, or
the shape forbids them. -/
lemma page_d_eq_zero_of_forall_isZero_page {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (s : ℤ) (hrs : r ≤ s)
    (h : ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq → IsZero ((E.page r).X pq'))
    {i j : κ} (hij : i = pq ∨ j = pq) :
    (E.page s (hr.trans hrs)).d i j = 0 := by
  by_cases hrel : (c s).Rel i j
  · rcases hij with rfl | rfl
    · exact E.page_d_eq_zero_of_le hr (Or.inr (h j (Or.inl hrel))) s hrs
    · exact E.page_d_eq_zero_of_le hr (Or.inl (h i (Or.inr hrel))) s hrs
  · exact (E.page s (hr.trans hrs)).shape i j hrel

/-- **Differentials at a position with vanishing neighbours vanish.** Suppose that on the page `r`
every object joined to the position `pq` by a differential of some page `s ≥ r` is zero. Then on
every page `s ≥ r` both differentials at `pq` vanish: either their other end is zero, or the shape
forbids them. -/
lemma page_d_eq_zero_of_forall_isZero {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : ∀ s, r ≤ s → ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq → IsZero ((E.page r).X pq'))
    (s : ℤ) (hrs : r ≤ s) {i j : κ} (hij : i = pq ∨ j = pq) :
    (E.page s (hr.trans hrs)).d i j = 0 :=
  E.page_d_eq_zero_of_forall_isZero_page hr s hrs (h s hrs) hij

/-- **Objects with vanishing neighbours survive up to a page.** Suppose that on the page `r` every
object joined to the position `pq` by a differential of a page `s` with `r ≤ s < r'` is zero. Then
the object at `pq` on the page `r'` is isomorphic to the object at `pq` on the page `r`: on each
page in between, both differentials at `pq` vanish
(`CategoryTheory.SpectralSequence.page_d_eq_zero_of_forall_isZero_page`), so the object is its own
homology. Nothing is assumed about the differentials of the page `r'` and the later ones, which may
be nonzero at `pq`. The isomorphism is built page by page, see
`CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT_self` and
`CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT_add_one`. -/
noncomputable def pageXIsoOfLEOfIsZeroOfLT {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (r' : ℤ) (hrr' : r ≤ r')
    (h : ∀ s, r ≤ s → s < r' → ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq →
      IsZero ((E.page r).X pq')) :
    (E.page r' (hr.trans hrr')).X pq ≅ (E.page r).X pq :=
  Int.leInduction (motive := fun r' hrr' ↦ (∀ s, r ≤ s → s < r' → ∀ pq',
      (c s).Rel pq pq' ∨ (c s).Rel pq' pq → IsZero ((E.page r).X pq')) →
      ((E.page r' (hr.trans hrr')).X pq ≅ (E.page r).X pq))
    (fun _ ↦ Iso.refl _)
    (fun s hrs e h ↦ (E.iso s (s + 1) pq rfl (hr.trans hrs)).symm ≪≫
      ((E.page s (hr.trans hrs)).isoHomologyπ _ pq rfl
        (E.page_d_eq_zero_of_forall_isZero_page hr s hrs (h s hrs (by lia))
          (Or.inr rfl))).symm ≪≫
      (E.page s (hr.trans hrs)).iCyclesIso pq _ rfl
        (E.page_d_eq_zero_of_forall_isZero_page hr s hrs (h s hrs (by lia)) (Or.inl rfl)) ≪≫
      e fun t ht hts ↦ h t ht (by lia))
    r' hrr' h

/-- On the page `r` itself, `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT` is the
identity. -/
@[simp]
lemma pageXIsoOfLEOfIsZeroOfLT_self {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : ∀ s, r ≤ s → s < r → ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq →
      IsZero ((E.page r).X pq')) :
    E.pageXIsoOfLEOfIsZeroOfLT hr r le_rfl h = Iso.refl _ := by
  rw [pageXIsoOfLEOfIsZeroOfLT, Int.leInduction_base]

/-- From the page `s` to the page `s + 1`,
`CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT` identifies the object at `pq` with its
homology on the page `s`, which is the object itself since both differentials at `pq` vanish. -/
lemma pageXIsoOfLEOfIsZeroOfLT_add_one {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (s : ℤ) (hrs : r ≤ s)
    (h : ∀ t, r ≤ t → t < s + 1 → ∀ pq', (c t).Rel pq pq' ∨ (c t).Rel pq' pq →
      IsZero ((E.page r).X pq')) :
    E.pageXIsoOfLEOfIsZeroOfLT hr (s + 1) (Int.le_add_one hrs) h =
      (E.iso s (s + 1) pq rfl (hr.trans hrs)).symm ≪≫
        ((E.page s (hr.trans hrs)).isoHomologyπ _ pq rfl
          (E.page_d_eq_zero_of_forall_isZero_page hr s hrs (h s hrs (by lia))
            (Or.inr rfl))).symm ≪≫
        (E.page s (hr.trans hrs)).iCyclesIso pq _ rfl
          (E.page_d_eq_zero_of_forall_isZero_page hr s hrs (h s hrs (by lia)) (Or.inl rfl)) ≪≫
        E.pageXIsoOfLEOfIsZeroOfLT hr s hrs fun t ht hts ↦ h t ht (by lia) := by
  rw [pageXIsoOfLEOfIsZeroOfLT, Int.leInduction_add_one]
  rfl

/-- **The presentation of a surviving object.** Suppose that on the page `r` every object joined
to the position `pq` by a differential of a page `s` with `r ≤ s < r'` is zero. Then the
presentation of the object at `pq` on the page `r'` as a subquotient of the object on the first page
(`CategoryTheory.SpectralSequence.pagePresentation`) is the presentation on the page `r`,
transported along the identification `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT` of
the two objects. -/
lemma pagePresentation_eq_mapIso_pageXIsoOfLEOfIsZeroOfLT {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (r' : ℤ) (hrr' : r ≤ r')
    (h : ∀ s, r ≤ s → s < r' → ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq →
      IsZero ((E.page r).X pq')) :
    E.pagePresentation pq r' (hr.trans hrr') = (E.pagePresentation pq r hr).mapIso
      (E.pageXIsoOfLEOfIsZeroOfLT hr r' hrr' h).symm := by
  induction r', hrr' using Int.leInduction with
  | base => rw [pageXIsoOfLEOfIsZeroOfLT_self, Iso.refl_symm,
      TauCeti.SubquotientPresentation.mapIso_refl]
  | succ t hrt ih =>
    rw [pagePresentation_add_one E pq t (hr.trans hrt), ih fun s hs hst ↦ h s hs (by lia),
      pageXIsoOfLEOfIsZeroOfLT_add_one E hr t hrt,
      ShortComplex.homologyPresentation_eq_refl_mapIso _
        (E.page_d_eq_zero_of_forall_isZero_page hr t hrt (h t hrt (by lia)) (Or.inr rfl))
        (E.page_d_eq_zero_of_forall_isZero_page hr t hrt (h t hrt (by lia)) (Or.inl rfl)),
      ← HomologicalComplex.XIsoHomologyOfDEqZero_eq_shortComplex,
      TauCeti.SubquotientPresentation.trans_mapIso]
    simp only [HomologicalComplex.shortComplexFunctor_obj_X₂,
      TauCeti.SubquotientPresentation.trans_refl, TauCeti.SubquotientPresentation.mapIso_trans]
    congr 1
    ext
    simp

/-- **Objects with vanishing neighbours stabilise.** Suppose that on the page `r` every object
joined to the position `pq` by a differential of some page `s ≥ r` is zero. Then `E` stabilises
at `pq` from page `r` (`CategoryTheory.SpectralSequence.StabilisesAt`), so
`CategoryTheory.SpectralSequence.pageXIsoOfStabilises` identifies `(E.page r).X pq` with
`(E.page r').X pq` for every `r' ≥ r`. -/
lemma stabilisesAt_of_forall_isZero {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : ∀ s, r ≤ s → ∀ pq', (c s).Rel pq pq' ∨ (c s).Rel pq' pq → IsZero ((E.page r).X pq')) :
    E.StabilisesAt pq r hr :=
  (E.stabilisesAt_iff_forall_d_eq_zero pq r hr).mpr fun s hrs _pq' ↦
    ⟨E.page_d_eq_zero_of_forall_isZero hr h s hrs (Or.inl rfl),
     E.page_d_eq_zero_of_forall_isZero hr h s hrs (Or.inr rfl)⟩

/-- **Stabilisation at a zero object.** A spectral sequence stabilises at a position from any page
on which the object there vanishes. -/
lemma stabilisesAt_of_isZero {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (h : IsZero ((E.page r).X pq)) :
    E.StabilisesAt pq r hr :=
  (E.stabilisesAt_iff_forall_d_eq_zero pq r hr).mpr fun s hrs _pq' ↦
    ⟨E.page_d_eq_zero_of_le hr (Or.inl h) s hrs, E.page_d_eq_zero_of_le hr (Or.inr h) s hrs⟩

section Cohomological

variable (E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2)

/-- **Lacunary degeneration.** If of any two positions of the page `2` of a cohomological spectral
sequence whose total degrees differ by one at least one carries the zero object, every
differential on every page `r ≥ 2` vanishes, since a differential raises the total degree by
one. -/
lemma page_d_eq_zero_of_isZero_or_isZero
    (h : ∀ pq pq' : ℤ × ℤ, pq.1 + pq.2 + 1 = pq'.1 + pq'.2 →
      IsZero ((E.page 2).X pq) ∨ IsZero ((E.page 2).X pq'))
    (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ) : (E.page r hr).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · exact E.page_d_eq_zero_of_le le_rfl
      (h pq pq' (Abelian.SpectralObject.coreE₂Cohomological.hc r pq pq' hrel hr)) r hr
  · exact HomologicalComplex.shape _ _ _ hrel

/-- **Survival in the lacunary case.** Let `pq` be a position of the page `2` of a cohomological
spectral sequence. If for every position `pq'` whose total degree differs by one from that of `pq`
the object at `pq` or the object at `pq'` vanishes on the page `2`, then on every page `r ≥ 2` the
object at `pq` is isomorphic to the object at `pq` on the page `2`. -/
lemma nonempty_page_X_iso_page_two_X_of_isZero_or_isZero {pq : ℤ × ℤ}
    (h : ∀ pq' : ℤ × ℤ, pq.1 + pq.2 + 1 = pq'.1 + pq'.2 ∨ pq'.1 + pq'.2 + 1 = pq.1 + pq.2 →
      IsZero ((E.page 2).X pq) ∨ IsZero ((E.page 2).X pq'))
    (r : ℤ) (hr : 2 ≤ r) : Nonempty ((E.page r hr).X pq ≅ (E.page 2).X pq) := by
  by_cases hpq : IsZero ((E.page 2).X pq)
  · exact ⟨(E.isZero_page_X_of_le le_rfl hpq r hr).iso hpq⟩
  -- Otherwise every object joined to `pq` by a differential vanishes, so `pq` survives.
  refine ⟨(E.pageXIsoOfStabilises pq 2 le_rfl (E.stabilisesAt_of_forall_isZero le_rfl
    fun s hs pq' hpq' ↦ (h pq' ?_).resolve_left hpq) r hr).symm⟩
  exact hpq'.imp (fun hrel ↦ Abelian.SpectralObject.coreE₂Cohomological.hc s _ _ hrel hs)
    (fun hrel ↦ Abelian.SpectralObject.coreE₂Cohomological.hc s _ _ hrel hs)

/-- **Degeneration with two rows at the page `3`.** If the page `2` of a cohomological spectral
sequence vanishes outside the rows `q₀` and `q₀ + 1`, the spectral sequence degenerates at the
page `3`: a differential of the page `r ≥ 3` changes the row by `r - 1 ≥ 2`, so one of its ends
lies outside the two rows. -/
lemma degeneratesAt_three_of_twoRows (q₀ : ℤ)
    (h : ∀ pq : ℤ × ℤ, pq.2 ≠ q₀ → pq.2 ≠ q₀ + 1 → IsZero ((E.page 2).X pq)) :
    E.DegeneratesAt 3 := by
  refine (E.degeneratesAt_iff 3).2 fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · obtain ⟨p, q⟩ := pq
    simp only [ComplexShape.up', Prod.mk_add_mk] at hrel
    subst hrel
    refine E.page_d_eq_zero_of_le le_rfl ?_ r (by lia)
    by_cases hq : q = q₀ ∨ q = q₀ + 1
    · exact Or.inr (h _ (by simp only; lia) (by simp only; lia))
    · exact Or.inl (h _ (by simp only; lia) (by simp only; lia))
  · exact HomologicalComplex.shape _ _ _ hrel

/-- **Degeneration with two rows.** If the page `2` of a cohomological spectral sequence vanishes
outside the rows `q₀` and `q₀ + 1`, and its differentials from the row `q₀ + 1` to the row `q₀`
vanish, then the spectral sequence degenerates at the page `2`: the other differentials of the
page `2` have an end outside the two rows, and a differential of a page `r ≥ 3` changes the row
by `r - 1 ≥ 2`. Without the condition on the differentials of the page `2`, the spectral sequence
still degenerates at the page `3`
(`CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`). -/
lemma degeneratesAt_two_of_isZero_of_d_eq_zero (q₀ : ℤ)
    (h : ∀ pq : ℤ × ℤ, pq.2 ≠ q₀ → pq.2 ≠ q₀ + 1 → IsZero ((E.page 2).X pq))
    (hd : ∀ p : ℤ, (E.page 2).d (p, q₀ + 1) (p + 2, q₀) = 0) : E.DegeneratesAt 2 := by
  refine (E.degeneratesAt_iff 2 le_rfl).2 fun r hr pq pq' ↦ ?_
  obtain rfl | hr := hr.eq_or_lt
  · by_cases hrel : (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel pq pq'
    · obtain ⟨p, q⟩ := pq
      simp only [ComplexShape.up', Prod.mk_add_mk] at hrel
      subst hrel
      by_cases hq : q = q₀ + 1
      · subst hq
        rw [show q₀ + 1 + (1 - 2) = q₀ by lia]
        exact hd p
      by_cases hq' : q = q₀
      · exact (h _ (by simp only; lia) (by simp only; lia)).eq_of_tgt _ _
      · exact (h _ hq' hq).eq_of_src _ _
    · exact HomologicalComplex.shape _ _ _ hrel
  · exact (E.degeneratesAt_three_of_twoRows q₀ h).d_eq_zero (by lia) pq pq'

/-- If the page `2` of a cohomological spectral sequence vanishes outside the columns `p₀` and
`p₀ + 1`, the object of the page `2` at any position joined to a position in these columns by a
differential of a page `s ≥ 2` vanishes. -/
private lemma isZero_page_two_X_of_rel_of_twoColumns (p₀ : ℤ)
    (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ p₀ → pq.1 ≠ p₀ + 1 → IsZero ((E.page 2).X pq)) {pq : ℤ × ℤ}
    (hpq : pq.1 = p₀ ∨ pq.1 = p₀ + 1) (s : ℤ) (hs : 2 ≤ s) (pq' : ℤ × ℤ)
    (h : (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq' pq) :
    IsZero ((E.page 2).X pq') := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨p', q'⟩ := pq'
  have hp' : p' = p + s ∨ p = p' + s := by
    rcases h with h | h
    · exact Or.inl (by simpa using (congrArg _root_.Prod.fst h).symm)
    · exact Or.inr (by simpa using (congrArg _root_.Prod.fst h).symm)
  apply hE <;> simp only at hpq ⊢ <;> lia

/-- **Degeneration with two columns.** If the page `2` of a cohomological spectral sequence
vanishes outside the columns `p₀` and `p₀ + 1`, the spectral sequence degenerates at the page `2`:
a differential of the page `r ≥ 2` changes the column by `r`, so one of its ends lies outside the
two columns. -/
lemma degeneratesAt_two_of_twoColumns (p₀ : ℤ)
    (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ p₀ → pq.1 ≠ p₀ + 1 → IsZero ((E.page 2).X pq)) :
    E.DegeneratesAt 2 := by
  refine (E.degeneratesAt_iff 2 le_rfl).2 fun r hr pq pq' ↦ ?_
  by_cases hpq : pq.1 = p₀ ∨ pq.1 = p₀ + 1
  · exact E.page_d_eq_zero_of_forall_isZero le_rfl
      (fun s hs pq' h ↦ E.isZero_page_two_X_of_rel_of_twoColumns p₀ hE hpq s hs pq' h) r hr
      (Or.inl rfl)
  · push Not at hpq
    exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hE pq hpq.1 hpq.2)) r hr

end Cohomological

section Homological

variable (E : SpectralSequence C (fun r ↦ ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) r₀)

/-- **Degeneration with one row.** If the first page `r₀ ≤ 2` of a homological spectral sequence
vanishes outside the row `q₀`, the spectral sequence degenerates at the page `2`: a differential
`d_r : E^r_{p,q} ⟶ E^r_{p-r,q+r-1}` of the page `r ≥ 2` changes the row by `r - 1 ≠ 0`, so one of
its ends lies outside the row. -/
lemma degeneratesAt_two_of_oneRow (hr₀ : r₀ ≤ 2) (q₀ : ℤ)
    (h : ∀ pq : ℤ × ℤ, pq.2 ≠ q₀ → IsZero ((E.page r₀).X pq)) : E.DegeneratesAt 2 hr₀ := by
  refine (E.degeneratesAt_iff 2 hr₀).2 fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel pq pq'
  · obtain ⟨p, q⟩ := pq
    simp only [ComplexShape.up', Prod.mk_add_mk] at hrel
    subst hrel
    refine E.page_d_eq_zero_of_le le_rfl ?_ r (by lia)
    by_cases hq : q = q₀
    · exact Or.inr (h _ (by simp only; lia))
    · exact Or.inl (h _ hq)
  · exact HomologicalComplex.shape _ _ _ hrel

end Homological

end CategoryTheory.SpectralSequence
