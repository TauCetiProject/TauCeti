/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.BidegreeAssignment
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
public import TauCeti.CategoryTheory.Filtration.Decreasing
import TauCeti.CategoryTheory.Filtration.Iso

/-!
# Convergence of spectral sequences

Weak convergence records the comparison between the limit page and the associated graded
of a filtered abutment in a specified set of total degrees. Convergence adds an exhaustive
and separated filtration. Strong convergence further requires completeness.

See Helle and Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg systems*,
Definition 2.7, and the Stacks Project, Tag 012U, for the filtered-complex form.
-/

public section

open Set CategoryTheory Limits

universe v u w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type w}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Weak convergence in degrees `I` identifies the limit page with the graded abutment and
requires the unrepresented graded pieces to vanish. -/
@[ext]
structure WeakConvergence (E : SpectralSequence C c r₀) (A : TauCeti.BidegreeAssignment c r₀)
    (I : Set ℤ) (H : ℤ → FilteredObject C ℤᵒᵖ) where
  /-- The limit page exists at every position in the specified total degrees. -/
  hasLimitPageAt : ∀ pq, A.deg pq ∈ I → E.HasLimitPageAt pq
  /-- The comparison isomorphism with the corresponding associated graded piece. -/
  comparison : ∀ pq (h : A.deg pq ∈ I),
    letI := hasLimitPageAt pq h
    E.limitPage pq ≅ (FilteredObject.gr (A.fil pq)).obj (H (A.deg pq))
  /-- A graded piece whose bidegree has no page position vanishes. -/
  isZero_gr : ∀ n ∈ I, ∀ s, (¬ ∃ pq, A.fil pq = s ∧ A.deg pq = n) →
    IsZero ((FilteredObject.gr s).obj (H n))

/-- Convergence additionally requires exhaustive and separated abutment filtrations. -/
@[ext]
structure Convergence (E : SpectralSequence C c r₀) (A : TauCeti.BidegreeAssignment c r₀)
    (I : Set ℤ) (H : ℤ → FilteredObject C ℤᵒᵖ) extends WeakConvergence E A I H where
  /-- Every abutment filtration in the specified total degrees is exhaustive. -/
  isExhaustive : ∀ n ∈ I, (H n).IsExhaustive
  /-- Every abutment filtration in the specified total degrees is separated. -/
  isSeparated : ∀ n ∈ I, (H n).IsSeparated

/-- Strong convergence additionally requires complete abutment filtrations. -/
@[ext]
structure StrongConvergence (E : SpectralSequence C c r₀) (A : TauCeti.BidegreeAssignment c r₀)
    (I : Set ℤ) (H : ℤ → FilteredObject C ℤᵒᵖ) extends Convergence E A I H where
  /-- Every abutment filtration in the specified total degrees is complete. -/
  isComplete : ∀ n ∈ I, (H n).IsComplete

variable {E E' : SpectralSequence C c r₀} {A : TauCeti.BidegreeAssignment c r₀}
  {I J : Set ℤ} {H H' : ℤ → FilteredObject C ℤᵒᵖ}

namespace WeakConvergence

/-- A property of objects that holds for zero objects holds for a graded piece of the abutment if it
holds for the limit page at every position representing that piece. -/
theorem prop_gr_of_prop_limitPage (V : E.WeakConvergence A I H) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {n p : ℤ} (hn : n ∈ I)
    (h : ∀ pq, A.fil pq = p → ∀ hdeg : A.deg pq = n,
      letI := V.hasLimitPageAt pq (hdeg ▸ hn)
      P (E.limitPage pq)) :
    P ((FilteredObject.gr p).obj (H n)) := by
  by_cases hp : ∃ pq, A.fil pq = p ∧ A.deg pq = n
  · obtain ⟨pq, rfl, rfl⟩ := hp
    exact P.prop_of_iso (V.comparison pq hn) (h pq rfl rfl)
  · exact P.prop_of_isZero (V.isZero_gr n hn p hp)

/-- A property of objects that holds for zero objects and passes to subobjects and quotients holds
for a graded piece of the abutment if it holds on one page at every position representing that
piece. -/
theorem prop_gr_of_prop_page (V : E.WeakConvergence A I H) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] {n p r : ℤ}
    (hn : n ∈ I) (hr : r₀ ≤ r)
    (h : ∀ pq, A.fil pq = p → A.deg pq = n → P ((E.page r hr).X pq)) :
    P ((FilteredObject.gr p).obj (H n)) :=
  V.prop_gr_of_prop_limitPage P hn fun pq hfil hdeg ↦
    have := V.hasLimitPageAt pq (hdeg ▸ hn)
    E.prop_limitPage_of_prop_page_X pq P hr (h pq hfil hdeg)

/-- A graded piece vanishes if every position representing it vanishes on one page.
This also covers a bidegree with no representing position. -/
theorem isZero_gr_of_isZero_page (V : E.WeakConvergence A I H) {n p r : ℤ} (hn : n ∈ I)
    (hr : r₀ ≤ r) (h : ∀ pq, A.fil pq = p → A.deg pq = n → IsZero ((E.page r hr).X pq)) :
    IsZero ((FilteredObject.gr p).obj (H n)) :=
  V.prop_gr_of_prop_page (IsZero (C := C)) hn hr h

/-- A weak convergence structure restricts to any subset of its total degrees. -/
def restrict (V : E.WeakConvergence A I H) (h : J ⊆ I) : E.WeakConvergence A J H where
  hasLimitPageAt pq hp := V.hasLimitPageAt pq (h hp)
  comparison pq hp := V.comparison pq (h hp)
  isZero_gr n hn := V.isZero_gr n (h hn)

/-- There are no weak convergence conditions in the empty set of degrees. -/
def empty : E.WeakConvergence A ∅ H where
  hasLimitPageAt _ h := h.elim
  comparison _ h := h.elim
  isZero_gr _ h := h.elim

/-- The zero spectral sequence converges weakly, in degrees `I`, to any family of filtered objects
whose graded pieces vanish in the degrees of `I`. -/
noncomputable def zero (hH : ∀ n ∈ I, ∀ s, IsZero ((FilteredObject.gr s).obj (H n))) :
    (SpectralSequence.zero C c r₀).WeakConvergence A I H where
  hasLimitPageAt pq _ := hasLimitPageAt_zero pq
  comparison pq h :=
    letI := hasLimitPageAt_zero (C := C) (c := c) (r₀ := r₀) pq
    IsZero.iso (isZero_limitPage_of_isZero_page_X _ pq r₀ le_rfl
      (isZero_zero_page_X r₀ le_rfl pq)) (hH _ h _)
  isZero_gr n hn s _ := hH n hn s

/-- Weak convergence transports along an isomorphism of spectral sequences. -/
noncomputable def ofIso (V : E.WeakConvergence A I H) (e : E ≅ E') :
    E'.WeakConvergence A I H where
  hasLimitPageAt pq hp := (hasLimitPageAt_iff_of_iso e pq).1 (V.hasLimitPageAt pq hp)
  comparison pq hp := by
    letI := V.hasLimitPageAt pq hp
    letI := (hasLimitPageAt_iff_of_iso e pq).1 (V.hasLimitPageAt pq hp)
    exact (limitPageIsoOfIso e pq).symm ≪≫ V.comparison pq hp
  isZero_gr := V.isZero_gr

/-- Weak convergence transports along degreewise filtered isomorphisms on the selected degrees. -/
noncomputable def ofAbutmentIso (V : E.WeakConvergence A I H) (e : ∀ n ∈ I, H n ≅ H' n) :
    E.WeakConvergence A I H' where
  hasLimitPageAt := V.hasLimitPageAt
  comparison pq hp := V.comparison pq hp ≪≫ (FilteredObject.gr (A.fil pq)).mapIso (e _ hp)
  isZero_gr n hn s hs := (V.isZero_gr n hn s hs).of_iso ((FilteredObject.gr s).mapIso (e n hn)).symm

/-- Changing an abutment outside the specified total degrees preserves weak convergence. -/
noncomputable def congrAbutment (V : E.WeakConvergence A I H) (h : ∀ n ∈ I, H n = H' n) :
    E.WeakConvergence A I H' :=
  V.ofAbutmentIso fun n hn ↦ eqToIso (h n hn)

/-- Weak convergence is preserved by rebasing the spectral sequence to a later initial page. -/
noncomputable def fromPage (V : E.WeakConvergence A I H) (s : ℤ) (hs : r₀ ≤ s) :
    (E.fromPage s hs).WeakConvergence
      (A.fromPage s hs) I H where
  hasLimitPageAt pq hp := (E.hasLimitPageAt_fromPage_iff pq s hs).2 (V.hasLimitPageAt pq hp)
  comparison pq hp := by
    letI := V.hasLimitPageAt pq hp
    letI := (E.hasLimitPageAt_fromPage_iff pq s hs).2 (V.hasLimitPageAt pq hp)
    exact (E.limitPageIsoFromPage pq s hs).symm ≪≫ V.comparison pq hp
  isZero_gr := V.isZero_gr

/-- A weak convergence structure after rebasing also gives one for the original sequence. -/
noncomputable def ofFromPage (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).WeakConvergence (A.fromPage s hs) I H) :
    E.WeakConvergence A I H where
  hasLimitPageAt pq hp := (E.hasLimitPageAt_fromPage_iff pq s hs).1 (V.hasLimitPageAt pq hp)
  comparison pq hp := by
    letI := V.hasLimitPageAt pq hp
    letI := (E.hasLimitPageAt_fromPage_iff pq s hs).1 (V.hasLimitPageAt pq hp)
    exact E.limitPageIsoFromPage pq s hs ≪≫ V.comparison pq hp
  isZero_gr := V.isZero_gr

@[simp]
theorem restrict_comparison (V : E.WeakConvergence A I H) (h : J ⊆ I)
    (pq : κ) (hp : A.deg pq ∈ J) :
    (V.restrict h).comparison pq hp =
      V.comparison pq (h hp) := (rfl)

@[simp]
theorem ofIso_comparison (V : E.WeakConvergence A I H) (e : E ≅ E')
    (pq : κ) (hp : A.deg pq ∈ I) :
    let := V.hasLimitPageAt pq hp
    let := (hasLimitPageAt_iff_of_iso e pq).1 (V.hasLimitPageAt pq hp)
    (V.ofIso e).comparison pq hp = (limitPageIsoOfIso e pq).symm ≪≫ V.comparison pq hp := (rfl)

@[simp]
theorem ofAbutmentIso_comparison (V : E.WeakConvergence A I H) (e : ∀ n ∈ I, H n ≅ H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.ofAbutmentIso e).comparison pq hp =
      V.comparison pq hp ≪≫ (FilteredObject.gr (A.fil pq)).mapIso (e _ hp) := (rfl)

@[simp]
theorem congrAbutment_comparison (V : E.WeakConvergence A I H) (h : ∀ n ∈ I, H n = H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.congrAbutment h).comparison pq hp =
      V.comparison pq hp ≪≫ (FilteredObject.gr (A.fil pq)).mapIso (eqToIso (h _ hp)) := (rfl)

@[simp]
theorem fromPage_comparison (V : E.WeakConvergence A I H) (s : ℤ) (hs : r₀ ≤ s)
    (pq : κ) (hp : A.deg pq ∈ I) :
    let := V.hasLimitPageAt pq hp
    let := (E.hasLimitPageAt_fromPage_iff pq s hs).2 (V.hasLimitPageAt pq hp)
    (V.fromPage s hs).comparison pq hp =
      (E.limitPageIsoFromPage pq s hs).symm ≪≫ V.comparison pq hp := (rfl)

@[simp]
theorem ofFromPage_comparison (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).WeakConvergence (A.fromPage s hs) I H)
    (pq : κ) (hp : A.deg pq ∈ I) :
    let := V.hasLimitPageAt pq hp
    let := (E.hasLimitPageAt_fromPage_iff pq s hs).1 (V.hasLimitPageAt pq hp)
    (ofFromPage s hs V).comparison pq hp =
      E.limitPageIsoFromPage pq s hs ≪≫ V.comparison pq hp := (rfl)

/-- If the spectral sequence stabilises at `pq` from the page `r`, for instance because it
degenerates at the page `r`, the associated graded piece of the abutment at `pq` is the object at
`pq` of the page `r`. -/
noncomputable def grIsoPageXOfStabilisesAt (V : E.WeakConvergence A I H) (pq : κ)
    (hp : A.deg pq ∈ I) (r : ℤ) (hr : r₀ ≤ r) (hs : E.StabilisesAt pq r hr) :
    (FilteredObject.gr (A.fil pq)).obj (H (A.deg pq)) ≅ (E.page r hr).X pq :=
  letI := V.hasLimitPageAt pq hp
  (V.comparison pq hp).symm ≪≫ E.limitPageIsoPageX pq r hr hs

theorem grIsoPageXOfStabilisesAt_def (V : E.WeakConvergence A I H) (pq : κ)
    (hp : A.deg pq ∈ I) (r : ℤ) (hr : r₀ ≤ r) (hs : E.StabilisesAt pq r hr) :
    let := V.hasLimitPageAt pq hp
    V.grIsoPageXOfStabilisesAt pq hp r hr hs =
      (V.comparison pq hp).symm ≪≫ E.limitPageIsoPageX pq r hr hs := (rfl)

end WeakConvergence

namespace Convergence

/-- A convergence structure restricts to any subset of its total degrees. -/
def restrict (V : E.Convergence A I H) (h : J ⊆ I) : E.Convergence A J H where
  toWeakConvergence := V.toWeakConvergence.restrict h
  isExhaustive n hn := V.isExhaustive n (h hn)
  isSeparated n hn := V.isSeparated n (h hn)

/-- There are no convergence conditions in the empty set of degrees. -/
def empty : E.Convergence A ∅ H where
  toWeakConvergence := WeakConvergence.empty
  isExhaustive _ h := h.elim
  isSeparated _ h := h.elim

/-- Convergence transports along an isomorphism of spectral sequences. -/
noncomputable def ofIso (V : E.Convergence A I H) (e : E ≅ E') : E'.Convergence A I H where
  toWeakConvergence := V.toWeakConvergence.ofIso e
  isExhaustive := V.isExhaustive
  isSeparated := V.isSeparated

/-- Convergence is preserved by rebasing the spectral sequence to a later initial page. -/
noncomputable def fromPage (V : E.Convergence A I H) (s : ℤ) (hs : r₀ ≤ s) :
    (E.fromPage s hs).Convergence
      (A.fromPage s hs) I H where
  toWeakConvergence := V.toWeakConvergence.fromPage s hs
  isExhaustive := V.isExhaustive
  isSeparated := V.isSeparated

/-- Convergence transports along degreewise filtered isomorphisms on the selected degrees. -/
noncomputable def ofAbutmentIso (V : E.Convergence A I H) (e : ∀ n ∈ I, H n ≅ H' n) :
    E.Convergence A I H' where
  toWeakConvergence := V.toWeakConvergence.ofAbutmentIso e
  isExhaustive n hn := (V.isExhaustive n hn).of_iso (e n hn)
  isSeparated n hn := (V.isSeparated n hn).of_iso (e n hn)

/-- Changing an abutment outside the specified total degrees preserves convergence. -/
noncomputable def congrAbutment (V : E.Convergence A I H) (h : ∀ n ∈ I, H n = H' n) :
    E.Convergence A I H' :=
  V.ofAbutmentIso fun n hn ↦ eqToIso (h n hn)

/-- A convergence structure after rebasing also gives one for the original sequence. -/
noncomputable def ofFromPage (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).Convergence (A.fromPage s hs) I H) :
    E.Convergence A I H where
  toWeakConvergence := WeakConvergence.ofFromPage s hs V.toWeakConvergence
  isExhaustive := V.isExhaustive
  isSeparated := V.isSeparated

@[simp]
theorem restrict_toWeakConvergence (V : E.Convergence A I H) (h : J ⊆ I) :
    (V.restrict h).toWeakConvergence = V.toWeakConvergence.restrict h := (rfl)

@[simp]
theorem ofIso_toWeakConvergence (V : E.Convergence A I H) (e : E ≅ E') :
    (V.ofIso e).toWeakConvergence = V.toWeakConvergence.ofIso e := (rfl)

@[simp]
theorem ofAbutmentIso_toWeakConvergence (V : E.Convergence A I H) (e : ∀ n ∈ I, H n ≅ H' n) :
    (V.ofAbutmentIso e).toWeakConvergence = V.toWeakConvergence.ofAbutmentIso e := (rfl)

@[simp]
theorem congrAbutment_toWeakConvergence (V : E.Convergence A I H) (h : ∀ n ∈ I, H n = H' n) :
    (V.congrAbutment h).toWeakConvergence = V.toWeakConvergence.congrAbutment h := (rfl)

@[simp]
theorem fromPage_toWeakConvergence (V : E.Convergence A I H) (s : ℤ) (hs : r₀ ≤ s) :
    (V.fromPage s hs).toWeakConvergence = V.toWeakConvergence.fromPage s hs := (rfl)

@[simp]
theorem ofFromPage_toWeakConvergence (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).Convergence (A.fromPage s hs) I H) :
    (ofFromPage s hs V).toWeakConvergence =
      WeakConvergence.ofFromPage s hs V.toWeakConvergence := (rfl)

@[simp]
theorem restrict_comparison (V : E.Convergence A I H) (h : J ⊆ I)
    (pq : κ) (hp : A.deg pq ∈ J) :
    (V.restrict h).comparison pq hp =
      (V.toWeakConvergence.restrict h).comparison pq hp := (rfl)

@[simp]
theorem ofIso_comparison (V : E.Convergence A I H) (e : E ≅ E')
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.ofIso e).comparison pq hp =
      (V.toWeakConvergence.ofIso e).comparison pq hp := (rfl)

@[simp]
theorem ofAbutmentIso_comparison (V : E.Convergence A I H) (e : ∀ n ∈ I, H n ≅ H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.ofAbutmentIso e).comparison pq hp =
      (V.toWeakConvergence.ofAbutmentIso e).comparison pq hp := (rfl)

@[simp]
theorem congrAbutment_comparison (V : E.Convergence A I H) (h : ∀ n ∈ I, H n = H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.congrAbutment h).comparison pq hp =
      (V.toWeakConvergence.congrAbutment h).comparison pq hp := (rfl)

@[simp]
theorem fromPage_comparison (V : E.Convergence A I H) (s : ℤ) (hs : r₀ ≤ s)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.fromPage s hs).comparison pq hp =
      (V.toWeakConvergence.fromPage s hs).comparison pq hp := (rfl)

@[simp]
theorem ofFromPage_comparison (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).Convergence (A.fromPage s hs) I H)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (ofFromPage s hs V).comparison pq hp =
      (WeakConvergence.ofFromPage s hs V.toWeakConvergence).comparison pq hp := (rfl)

end Convergence

namespace StrongConvergence

/-- A strong convergence structure restricts to any subset of its total degrees. -/
def restrict (V : E.StrongConvergence A I H) (h : J ⊆ I) : E.StrongConvergence A J H where
  toConvergence := V.toConvergence.restrict h
  isComplete n hn := V.isComplete n (h hn)

/-- There are no strong convergence conditions in the empty set of degrees. -/
def empty : E.StrongConvergence A ∅ H where
  toConvergence := Convergence.empty
  isComplete _ h := h.elim

/-- Strong convergence transports along an isomorphism of spectral sequences. -/
noncomputable def ofIso (V : E.StrongConvergence A I H) (e : E ≅ E') :
    E'.StrongConvergence A I H where
  toConvergence := V.toConvergence.ofIso e
  isComplete := V.isComplete

/-- Strong convergence is preserved by rebasing the spectral sequence to a later initial page. -/
noncomputable def fromPage (V : E.StrongConvergence A I H) (s : ℤ) (hs : r₀ ≤ s) :
    (E.fromPage s hs).StrongConvergence
      (A.fromPage s hs) I H where
  toConvergence := V.toConvergence.fromPage s hs
  isComplete := V.isComplete

/-- Strong convergence transports along degreewise filtered isomorphisms on the selected
degrees. -/
noncomputable def ofAbutmentIso (V : E.StrongConvergence A I H) (e : ∀ n ∈ I, H n ≅ H' n) :
    E.StrongConvergence A I H' where
  toConvergence := V.toConvergence.ofAbutmentIso e
  isComplete n hn := (V.isComplete n hn).of_iso (e n hn)

/-- Changing an abutment outside the specified total degrees preserves strong convergence. -/
noncomputable def congrAbutment (V : E.StrongConvergence A I H) (h : ∀ n ∈ I, H n = H' n) :
    E.StrongConvergence A I H' :=
  V.ofAbutmentIso fun n hn ↦ eqToIso (h n hn)

/-- A strong convergence structure after rebasing also gives one for the original sequence. -/
noncomputable def ofFromPage (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).StrongConvergence (A.fromPage s hs) I H) :
    E.StrongConvergence A I H where
  toConvergence := Convergence.ofFromPage s hs V.toConvergence
  isComplete := V.isComplete

@[simp]
theorem restrict_toConvergence (V : E.StrongConvergence A I H) (h : J ⊆ I) :
    (V.restrict h).toConvergence = V.toConvergence.restrict h := (rfl)

@[simp]
theorem ofIso_toConvergence (V : E.StrongConvergence A I H) (e : E ≅ E') :
    (V.ofIso e).toConvergence = V.toConvergence.ofIso e := (rfl)

@[simp]
theorem ofAbutmentIso_toConvergence (V : E.StrongConvergence A I H) (e : ∀ n ∈ I, H n ≅ H' n) :
    (V.ofAbutmentIso e).toConvergence = V.toConvergence.ofAbutmentIso e := (rfl)

@[simp]
theorem congrAbutment_toConvergence (V : E.StrongConvergence A I H) (h : ∀ n ∈ I, H n = H' n) :
    (V.congrAbutment h).toConvergence = V.toConvergence.congrAbutment h := (rfl)

@[simp]
theorem fromPage_toConvergence (V : E.StrongConvergence A I H) (s : ℤ) (hs : r₀ ≤ s) :
    (V.fromPage s hs).toConvergence = V.toConvergence.fromPage s hs := (rfl)

@[simp]
theorem ofFromPage_toConvergence (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).StrongConvergence (A.fromPage s hs) I H) :
    (ofFromPage s hs V).toConvergence = Convergence.ofFromPage s hs V.toConvergence := (rfl)

@[simp]
theorem restrict_comparison (V : E.StrongConvergence A I H) (h : J ⊆ I)
    (pq : κ) (hp : A.deg pq ∈ J) :
    (V.restrict h).comparison pq hp =
      (V.toWeakConvergence.restrict h).comparison pq hp := (rfl)

@[simp]
theorem ofIso_comparison (V : E.StrongConvergence A I H) (e : E ≅ E')
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.ofIso e).comparison pq hp =
      (V.toWeakConvergence.ofIso e).comparison pq hp := (rfl)

@[simp]
theorem ofAbutmentIso_comparison (V : E.StrongConvergence A I H) (e : ∀ n ∈ I, H n ≅ H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.ofAbutmentIso e).comparison pq hp =
      (V.toWeakConvergence.ofAbutmentIso e).comparison pq hp := (rfl)

@[simp]
theorem congrAbutment_comparison (V : E.StrongConvergence A I H) (h : ∀ n ∈ I, H n = H' n)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.congrAbutment h).comparison pq hp =
      (V.toWeakConvergence.congrAbutment h).comparison pq hp := (rfl)

@[simp]
theorem fromPage_comparison (V : E.StrongConvergence A I H) (s : ℤ) (hs : r₀ ≤ s)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (V.fromPage s hs).comparison pq hp =
      (V.toWeakConvergence.fromPage s hs).comparison pq hp := (rfl)

@[simp]
theorem ofFromPage_comparison (s : ℤ) (hs : r₀ ≤ s)
    (V : (E.fromPage s hs).StrongConvergence (A.fromPage s hs) I H)
    (pq : κ) (hp : A.deg pq ∈ I) :
    (ofFromPage s hs V).comparison pq hp =
      (WeakConvergence.ofFromPage s hs V.toWeakConvergence).comparison pq hp := (rfl)

end StrongConvergence

end CategoryTheory.SpectralSequence
