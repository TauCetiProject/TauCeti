/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Finrank
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
import TauCeti.Algebra.Homology.SpectralSequence.ModuleCat

/-!
# The dimension count for spectral sequences of vector spaces

Let `K` be a division ring. Each page of a spectral sequence in `ModuleCat K` is the homology of the
previous one, and the homology of a complex of vector spaces in a degree with finite-dimensional
term has dimension at most that of the term (`HomologicalComplex.finrank_homology_le_finrank_X`),
with equality exactly when both differentials at that degree vanish
(`HomologicalComplex.finrank_homology_eq_finrank_X_iff`). So at a position `pq` whose object
on the page `r` is finite-dimensional, the dimensions on the pages `r' ≥ r` decrease, and the page
of least dimension is one from which `E` stabilises at `pq`
(`CategoryTheory.SpectralSequence.exists_stabilisesAt_of_module_finite`). Hence the limit page has
dimension at most that of the page `r`, with equality exactly when `E` stabilises at `pq` from the
page `r`, that is, when every differential of every page `r' ≥ r` leaving or entering `pq`
vanishes (`CategoryTheory.SpectralSequence.finrank_limitPage_le`,
`CategoryTheory.SpectralSequence.finrank_limitPage_eq_iff`).

Consider a spectral sequence converging in degree `n` for a bidegree assignment `A`, with every
`E_r^{pq}` of total degree `A.deg pq = n` finite-dimensional and zero outside a finite set `t`.
The graded pieces of `H^n` are then those of the limit page, so the dimension of a finitely
filtered vector space (`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`)
gives the dimension count `dim H^n = Σ_{pq ∈ t} dim E_∞^{pq} ≤ Σ_{pq ∈ t} dim E_r^{pq}`
(`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_eq_sum_finrank_gr`,
`CategoryTheory.SpectralSequence.Convergence.finrank_gr_eq_finrank_limitPage`,
`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_le_sum`), with equality exactly when
every differential of every page `r' ≥ r` leaving or entering a position of total degree `n`
vanishes (`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_eq_sum_iff`). For a
cohomological spectral sequence (`TauCeti.BidegreeAssignment.cohomological`) the positions of total
degree `n` are the `(p, n - p)`, and this is
`dim H^n = Σ_p dim E_∞^{p,n-p} ≤ Σ_p dim E_r^{p,n-p}`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2.
-/

public section

open CategoryTheory Limits Opposite Module

universe v u

variable {K : Type u} [DivisionRing K]

namespace CategoryTheory.SpectralSequence

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence (ModuleCat.{v} K) c r₀)

/-- Passing to the next page does not increase the dimension of a finite-dimensional object. -/
lemma finrank_page_X_add_one_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) ≤
      finrank K ((E.page r hr).X pq) := by
  rw [← (E.iso r (r + 1) pq rfl hr).toLinearEquiv.finrank_eq]
  exact (E.page r hr).finrank_homology_le_finrank_X pq

/-- A finite-dimensional object keeps its dimension on the next page exactly when both
differentials of the page at its position vanish. -/
lemma finrank_page_X_add_one_eq_iff {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) =
        finrank K ((E.page r hr).X pq) ↔
      (E.page r hr).dTo pq = 0 ∧ (E.page r hr).dFrom pq = 0 := by
  rw [← (E.iso r (r + 1) pq rfl hr).toLinearEquiv.finrank_eq]
  exact (E.page r hr).finrank_homology_eq_finrank_X_iff pq

/-- On the pages after a page with a finite-dimensional object, the dimension of the object at the
same position does not increase. -/
lemma finrank_page_X_le_of_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] (r' : ℤ) (hrr' : r ≤ r') :
    finrank K ((E.page r' (hr.trans hrr')).X pq) ≤ finrank K ((E.page r hr).X pq) := by
  induction r', hrr' using Int.leInduction with
  | base => exact le_rfl
  | succ t hrt ih =>
    have := E.finite_page_X_of_le hr ‹_› t hrt
    exact (E.finrank_page_X_add_one_le (hr.trans hrt) pq).trans ih

/-- If from the page `s` on the dimension at `pq` does not change, `E` stabilises at `pq` from the
page `s`. -/
private lemma stabilisesAt_of_forall_finrank_eq {s : ℤ} (hs : r₀ ≤ s) (pq : κ)
    [Module.Finite K ((E.page s hs).X pq)]
    (h : ∀ t (hst : s ≤ t), finrank K ((E.page t (hs.trans hst)).X pq) =
      finrank K ((E.page s hs).X pq)) :
    E.StabilisesAt pq s hs := by
  refine (E.stabilisesAt_iff pq s hs).2 fun t hst ↦ ?_
  have := E.finite_page_X_of_le hs ‹_› t hst
  have h' := (h (t + 1) (by lia)).trans (h t hst).symm
  exact ((E.finrank_page_X_add_one_eq_iff (hs.trans hst) pq).1 h').symm

/-- **Finite-dimensional positions stabilise.** If the object at `pq` of the page `r` is
finite-dimensional, there is a page `s ≥ r` of least dimension at `pq` among the pages `t ≥ r`, and
`E` stabilises at `pq` from the page `s`. -/
theorem exists_stabilisesAt_of_module_finite {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    ∃ s, ∃ hrs : r ≤ s, E.StabilisesAt pq s (hr.trans hrs) ∧
      ∀ t (hrt : r ≤ t), finrank K ((E.page s (hr.trans hrs)).X pq) ≤
        finrank K ((E.page t (hr.trans hrt)).X pq) := by
  let S : Set ℕ := {d | ∃ t, ∃ h : r ≤ t, finrank K ((E.page t (hr.trans h)).X pq) = d}
  obtain ⟨s, hrs, hs⟩ := Nat.sInf_mem (s := S) ⟨_, r, le_rfl, rfl⟩
  have hmin (t : ℤ) (hrt : r ≤ t) : finrank K ((E.page s (hr.trans hrs)).X pq) ≤
      finrank K ((E.page t (hr.trans hrt)).X pq) :=
    hs ▸ Nat.sInf_le ⟨t, hrt, rfl⟩
  have := E.finite_page_X_of_le hr ‹_› s hrs
  refine ⟨s, hrs, E.stabilisesAt_of_forall_finrank_eq _ pq fun t hst ↦ ?_, hmin⟩
  exact le_antisymm (E.finrank_page_X_le_of_le _ pq t hst) (hmin t (hrs.trans hst))

/-- The limit page at a position whose object on the page `r` is finite-dimensional is
finite-dimensional. -/
theorem finite_limitPage {r : ℤ} (hr : r₀ ≤ r) (pq : κ) [Module.Finite K ((E.page r hr).X pq)] :
    Module.Finite K (E.limitPage pq) := by
  obtain ⟨s, hrs, hstab, -⟩ := E.exists_stabilisesAt_of_module_finite hr pq
  have := E.finite_page_X_of_le hr ‹_› s hrs
  exact Module.Finite.equiv (E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.symm

/-- **The limit page is no larger than any page.** At a position whose object on the page `r` is
finite-dimensional, the limit page has dimension at most that of the page `r`. -/
theorem finrank_limitPage_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ) [Module.Finite K ((E.page r hr).X pq)] :
    finrank K (E.limitPage pq) ≤ finrank K ((E.page r hr).X pq) := by
  obtain ⟨s, hrs, hstab, -⟩ := E.exists_stabilisesAt_of_module_finite hr pq
  rw [(E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.finrank_eq]
  exact E.finrank_page_X_le_of_le hr pq s hrs

/-- At a position whose object on the page `r` is finite-dimensional, the limit page has the
dimension of the page `r` exactly when `E` stabilises at the position from the page `r`, that is,
when every differential of every page `r' ≥ r` leaving or entering it vanishes. -/
theorem finrank_limitPage_eq_iff {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K (E.limitPage pq) = finrank K ((E.page r hr).X pq) ↔ E.StabilisesAt pq r hr := by
  refine ⟨fun h ↦ ?_, fun h ↦ (E.limitPageIsoPageX pq r hr h).toLinearEquiv.finrank_eq⟩
  obtain ⟨s, hrs, hstab, hmin⟩ := E.exists_stabilisesAt_of_module_finite hr pq
  rw [(E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.finrank_eq] at h
  exact E.stabilisesAt_of_forall_finrank_eq hr pq fun t hrt ↦
    le_antisymm (E.finrank_page_X_le_of_le hr pq t hrt) (h ▸ hmin t hrt)

end CategoryTheory.SpectralSequence

namespace CategoryTheory.SpectralSequence.Convergence

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E : SpectralSequence (ModuleCat.{v} K) c r₀} {A : TauCeti.BidegreeAssignment c r₀}
  {I : Set ℤ} {H : ℤ → FilteredObject (ModuleCat.{v} K) ℤᵒᵖ}
  (V : E.Convergence A I H) {n : ℤ} (hn : n ∈ I)

include V hn

/-- The comparison of `gr^{A.fil pq} H^n` with the limit page at a position `pq` of total degree
`n`. -/
private noncomputable def grIsoLimitPage {pq : κ} (hpq : A.deg pq = n) :
    (FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n) ≅ E.limitPage pq :=
  (FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).mapIso (eqToIso (congrArg H hpq.symm)) ≪≫
    (V.comparison pq (show A.deg pq ∈ I from hpq ▸ hn)).symm

/-- **The graded pieces of the abutment are the limit page.** For a spectral sequence of vector
spaces converging in degree `n`, at a position `pq` of total degree `n` the graded piece
`gr^{A.fil pq} H^n` has the dimension of `E_∞^{pq}`. -/
theorem finrank_gr_eq_finrank_limitPage {pq : κ} (hpq : A.deg pq = n) :
    finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n)) =
      finrank K (E.limitPage pq) :=
  (V.grIsoLimitPage hn hpq).toLinearEquiv.finrank_eq

variable {r : ℤ} (hr : r₀ ≤ r) (t : Finset κ) (ht : ∀ pq ∈ t, A.deg pq = n)
  (hfin : ∀ pq ∈ t, Module.Finite K ((E.page r hr).X pq))
  (hzero : ∀ pq, A.deg pq = n → pq ∉ t → IsZero ((E.page r hr).X pq))

include hfin hzero

omit V hn in
/-- Every `E_r^{pq}` of total degree `n` is finite-dimensional. -/
private lemma finite_page {pq : κ} (hpq : A.deg pq = n) :
    Module.Finite K ((E.page r hr).X pq) := by
  by_cases hpt : pq ∈ t
  · exact hfin pq hpt
  · exact ModuleCat.finite_of_isZero (hzero pq hpq hpt)

/-- The graded pieces `gr^{A.fil pq} H^n` with `A.deg pq = n` are finite-dimensional. -/
private lemma finite_gr {pq : κ} (hpq : A.deg pq = n) :
    Module.Finite K ((FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n)) := by
  have := finite_page hr t hfin hzero hpq
  have := E.finite_limitPage hr pq
  exact Module.Finite.equiv (V.grIsoLimitPage hn hpq).toLinearEquiv.symm

omit hfin in
/-- The graded pieces `gr^p H^n` with `p` not the filtration degree of a position of `t` vanish. -/
private lemma isZero_gr_of_notMem (p : ℤ) (hp : p ∉ t.image A.fil) :
    IsZero ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) := by
  by_cases h : ∃ pq, A.fil pq = p ∧ A.deg pq = n
  · obtain ⟨pq, rfl, hpq⟩ := h
    have hpt : pq ∉ t := fun hpt ↦ hp (Finset.mem_image_of_mem _ hpt)
    exact (E.isZero_limitPage_of_isZero_page_X pq r hr (hzero pq hpq hpt)).of_iso
      (V.grIsoLimitPage hn hpq)
  · exact V.isZero_gr n hn p h

include ht

/-- The abutment `H^n` is finite-dimensional, of dimension `Σ_{pq ∈ t} dim gr^{A.fil pq} H^n`. -/
private lemma finite_and_finrank_abutment :
    Module.Finite K (H n).X ∧
      finrank K (H n).X =
        ∑ pq ∈ t, finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n)) := by
  -- distinct positions of `t` have the same total degree `n`, so distinct filtration degrees
  have hinj : Set.InjOn A.fil t := fun pq hpq pq' hpq' h ↦
    A.injective (Prod.ext h ((ht pq hpq).trans (ht pq' hpq').symm))
  have hfin' (p : ℤ) (hp : p ∈ t.image A.fil) :
      Module.Finite K ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) := by
    obtain ⟨pq, hpt, rfl⟩ := Finset.mem_image.1 hp
    exact V.finite_gr hn hr t hfin hzero (ht pq hpt)
  obtain ⟨hfinH, hrank⟩ := (H n).finite_and_finrank_eq_sum_finrank_gr (t.image A.fil)
    (V.isZero_gr_of_notMem hn hr t hzero) hfin' (V.isExhaustive n hn) (V.isSeparated n hn)
  exact ⟨hfinH, hrank.trans (Finset.sum_image hinj)⟩

/-- **Dimension of the abutment.** For a spectral sequence of vector spaces converging in degree
`n`, with every `E_r^{pq}` of total degree `n` finite-dimensional and zero for `pq ∉ t`, the
abutment `H^n` is finite-dimensional. -/
theorem finite_abutment : Module.Finite K (H n).X :=
  (V.finite_and_finrank_abutment hn hr t ht hfin hzero).1

/-- **Dimension count, the limit page.** For a spectral sequence of vector spaces converging in
degree `n`, with every `E_r^{pq}` of total degree `n` finite-dimensional and zero for `pq ∉ t`,
`dim H^n = Σ_{pq ∈ t} dim gr^{A.fil pq} H^n`, and `dim gr^{A.fil pq} H^n = dim E_∞^{pq}`
(`finrank_gr_eq_finrank_limitPage`). -/
theorem finrank_abutment_eq_sum_finrank_gr :
    finrank K (H n).X =
      ∑ pq ∈ t, finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n)) :=
  (V.finite_and_finrank_abutment hn hr t ht hfin hzero).2

omit ht in
/-- `dim gr^{A.fil pq} H^n ≤ dim E_r^{pq}` at a position `pq` of total degree `n`. -/
private lemma finrank_gr_le {pq : κ} (hpq : A.deg pq = n) :
    finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) (A.fil pq)).obj (H n)) ≤
      finrank K ((E.page r hr).X pq) := by
  have := finite_page hr t hfin hzero hpq
  rw [V.finrank_gr_eq_finrank_limitPage hn hpq]
  exact E.finrank_limitPage_le hr pq

/-- **Dimension count, the inequality.** For a spectral sequence of vector spaces converging in
degree `n`, with every `E_r^{pq}` of total degree `n` finite-dimensional and zero for `pq ∉ t`,
`dim H^n ≤ Σ_{pq ∈ t} dim E_r^{pq}`. -/
theorem finrank_abutment_le_sum :
    finrank K (H n).X ≤ ∑ pq ∈ t, finrank K ((E.page r hr).X pq) := by
  rw [V.finrank_abutment_eq_sum_finrank_gr hn hr t ht hfin hzero]
  exact Finset.sum_le_sum fun pq hpt ↦ V.finrank_gr_le hn hr t hfin hzero (ht pq hpt)

/-- **Dimension count, the equality case.** For a spectral sequence of vector spaces converging in
degree `n`, with every `E_r^{pq}` of total degree `n` finite-dimensional and zero for `pq ∉ t`,
`dim H^n = Σ_{pq ∈ t} dim E_r^{pq}` exactly when `E` stabilises from the page `r` at every
position of total degree `n`, that is, when every differential of every page `r' ≥ r` leaving or
entering a position of total degree `n` vanishes. -/
theorem finrank_abutment_eq_sum_iff :
    finrank K (H n).X = ∑ pq ∈ t, finrank K ((E.page r hr).X pq) ↔
      ∀ pq, A.deg pq = n → E.StabilisesAt pq r hr := by
  rw [V.finrank_abutment_eq_sum_finrank_gr hn hr t ht hfin hzero,
    Finset.sum_eq_sum_iff_of_le fun pq hpt ↦ V.finrank_gr_le hn hr t hfin hzero (ht pq hpt)]
  refine ⟨fun h pq hpq ↦ ?_, fun h pq hpt ↦ ?_⟩
  · have := finite_page hr t hfin hzero hpq
    by_cases hpt : pq ∈ t
    · rw [← E.finrank_limitPage_eq_iff hr, ← V.finrank_gr_eq_finrank_limitPage hn hpq]
      exact h pq hpt
    · refine (E.stabilisesAt_iff _ r hr).2 fun r' hrr' ↦ ?_
      have hz := E.isZero_page_X_of_le hr (hzero pq hpq hpt) r' hrr'
      exact ⟨hz.eq_of_src _ _, hz.eq_of_tgt _ _⟩
  · have := finite_page hr t hfin hzero (ht pq hpt)
    rw [V.finrank_gr_eq_finrank_limitPage hn (ht pq hpt), E.finrank_limitPage_eq_iff hr]
    exact h pq (ht pq hpt)

end CategoryTheory.SpectralSequence.Convergence
