/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
public import TauCeti.CategoryTheory.Filtration.Concentrated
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
(`CategoryTheory.SpectralSequence.exists_stabilisesAt_of_finite`). Hence the limit page has
dimension at most that of the page `r`, with equality exactly when `E` stabilises at `pq` from the
page `r`, that is, when every differential of every page `r' ≥ r` leaving or entering `pq`
vanishes (`CategoryTheory.SpectralSequence.finrank_limitPage_le`,
`CategoryTheory.SpectralSequence.finrank_limitPage_eq_iff`).

An exhaustive separated filtration of a vector space whose graded pieces are finite-dimensional and
vanish outside a finite set `s` is finite, the space is finite-dimensional and its dimension is the
sum of those of the graded pieces
(`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`).

For a cohomological spectral sequence converging in degree `n`, with every `E_r^{p,n-p}`
finite-dimensional and zero for `p ∉ s`, this gives the dimension count of
`H^n = Σ_p dim E_∞^{p,n-p} ≤ Σ_p dim E_r^{p,n-p}`
(`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_eq_sum_finrank_gr`,
`CategoryTheory.SpectralSequence.Convergence.finrank_gr_eq_finrank_limitPage`,
`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_le_sum`), with equality exactly when
every differential of every page `r' ≥ r` leaving or entering a position of total degree `n`
vanishes (`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_eq_sum_iff`).

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2.
-/

public section

open CategoryTheory Limits Opposite Module

universe v u

variable {K : Type u} [DivisionRing K]

namespace HomologicalComplex

/-- In a homological complex of vector spaces, the homology in degree `i` has the dimension of the
finite-dimensional term `C.X i` exactly when the differentials into and out of degree `i`
vanish. -/
theorem finrank_homology_eq_finrank_X_iff {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{v} K) c) (i : ι) [Module.Finite K (C.X i)] :
    finrank K (C.homology i) = finrank K (C.X i) ↔ C.dTo i = 0 ∧ C.dFrom i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.finrank_homology_eq_finrank_X_of_d_eq_zero i h.1 h.2⟩
  have hX := C.finrank_X_eq_finrank_range_add_finrank_homology_add rfl rfl (j := i)
  have h₁ : LinearMap.range (C.d (c.prev i) i).hom = ⊥ := Submodule.finrank_eq_zero.1 (by lia)
  have h₂ : LinearMap.range (C.d i (c.next i)).hom = ⊥ := Submodule.finrank_eq_zero.1 (by lia)
  exact ⟨ModuleCat.hom_ext (LinearMap.range_eq_bot.1 h₁),
    ModuleCat.hom_ext (LinearMap.range_eq_bot.1 h₂)⟩

end HomologicalComplex

namespace CategoryTheory.SpectralSequence

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence (ModuleCat.{v} K) c r₀)

/-- Passing to the next page does not increase the dimension of a finite-dimensional object. -/
lemma finrank_page_add_one_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) ≤
      finrank K ((E.page r hr).X pq) := by
  rw [← (E.iso r (r + 1) pq rfl hr).toLinearEquiv.finrank_eq]
  exact (E.page r hr).finrank_homology_le_finrank_X pq

/-- A finite-dimensional object keeps its dimension on the next page exactly when both
differentials of the page at its position vanish. -/
lemma finrank_page_add_one_eq_iff {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K ((E.page (r + 1) (hr.trans (Int.le_add_one le_rfl))).X pq) =
        finrank K ((E.page r hr).X pq) ↔
      (E.page r hr).dTo pq = 0 ∧ (E.page r hr).dFrom pq = 0 := by
  rw [← (E.iso r (r + 1) pq rfl hr).toLinearEquiv.finrank_eq]
  exact (E.page r hr).finrank_homology_eq_finrank_X_iff pq

/-- On the pages after a page with a finite-dimensional object, the dimension of the object at the
same position does not increase. -/
lemma finrank_page_le_of_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] (r' : ℤ) (hrr' : r ≤ r') :
    finrank K ((E.page r' (hr.trans hrr')).X pq) ≤ finrank K ((E.page r hr).X pq) := by
  induction r', hrr' using Int.leInduction with
  | base => exact le_rfl
  | succ t hrt ih =>
    have := E.finite_page_X_of_le hr ‹_› t hrt
    exact (E.finrank_page_add_one_le (hr.trans hrt) pq).trans ih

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
  exact ((E.finrank_page_add_one_eq_iff (hs.trans hst) pq).1 h').symm

/-- **Finite-dimensional positions stabilise.** If the object at `pq` of the page `r` is
finite-dimensional, there is a page `s ≥ r` of least dimension at `pq` among the pages `t ≥ r`, and
`E` stabilises at `pq` from the page `s`. -/
theorem exists_stabilisesAt_of_finite {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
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
  exact le_antisymm (E.finrank_page_le_of_le _ pq t hst) (hmin t (hrs.trans hst))

/-- The limit page at a position whose object on the page `r` is finite-dimensional is
finite-dimensional. -/
theorem finite_limitPage {r : ℤ} (hr : r₀ ≤ r) (pq : κ) [Module.Finite K ((E.page r hr).X pq)] :
    Module.Finite K (E.limitPage pq) := by
  obtain ⟨s, hrs, hstab, -⟩ := E.exists_stabilisesAt_of_finite hr pq
  have := E.finite_page_X_of_le hr ‹_› s hrs
  exact Module.Finite.equiv (E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.symm

/-- **The limit page is no larger than any page.** At a position whose object on the page `r` is
finite-dimensional, the limit page has dimension at most that of the page `r`. -/
theorem finrank_limitPage_le {r : ℤ} (hr : r₀ ≤ r) (pq : κ) [Module.Finite K ((E.page r hr).X pq)] :
    finrank K (E.limitPage pq) ≤ finrank K ((E.page r hr).X pq) := by
  obtain ⟨s, hrs, hstab, -⟩ := E.exists_stabilisesAt_of_finite hr pq
  rw [(E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.finrank_eq]
  exact E.finrank_page_le_of_le hr pq s hrs

/-- At a position whose object on the page `r` is finite-dimensional, the limit page has the
dimension of the page `r` exactly when `E` stabilises at the position from the page `r`, that is,
when every differential of every page `r' ≥ r` leaving or entering it vanishes. -/
theorem finrank_limitPage_eq_iff {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    [Module.Finite K ((E.page r hr).X pq)] :
    finrank K (E.limitPage pq) = finrank K ((E.page r hr).X pq) ↔ E.StabilisesAt pq r hr := by
  refine ⟨fun h ↦ ?_, fun h ↦ (E.limitPageIsoPageX pq r hr h).toLinearEquiv.finrank_eq⟩
  obtain ⟨s, hrs, hstab, hmin⟩ := E.exists_stabilisesAt_of_finite hr pq
  rw [(E.limitPageIsoPageX pq s _ hstab).toLinearEquiv.finrank_eq] at h
  exact E.stabilisesAt_of_forall_finrank_eq hr pq fun t hrt ↦
    le_antisymm (E.finrank_page_le_of_le hr pq t hrt) (h ▸ hmin t hrt)

end CategoryTheory.SpectralSequence

namespace CategoryTheory.FilteredObject

variable (F : FilteredObject (ModuleCat.{v} K) ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr (C := ModuleCat.{v} K) p).obj F))
  (hfin : ∀ p ∈ s, Module.Finite K ((gr (C := ModuleCat.{v} K) p).obj F))

include hzero hfin

/-- The steps `F^p` below a zero step are finite-dimensional, of dimension the sum of the
dimensions of the graded pieces `gr^q` with `q ≥ p`. -/
private lemma finite_and_finrank_step {b : ℤ} (hb : F.step (op b) = ⊥) (p : ℤ) (hpb : p ≤ b) :
    Module.Finite K (F.filtration.obj (op p)) ∧
      finrank K (F.filtration.obj (op p)) =
        ∑ q ∈ s, if p ≤ q then finrank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
  have hgr (q : ℤ) : Module.Finite K ((gr (C := ModuleCat.{v} K) q).obj F) := by
    by_cases hq : q ∈ s
    · exact hfin q hq
    · have := ModuleCat.subsingleton_of_isZero (hzero q hq)
      infer_instance
  induction p, hpb using Int.leInductionDown with
  | base =>
    have hz := (F.step_eq_bot_iff _).1 hb
    have := ModuleCat.subsingleton_of_isZero hz
    refine ⟨inferInstance, ?_⟩
    rw [finrank_zero_of_subsingleton]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
    by_cases hbq : b ≤ q
    · simp only [hbq, ↓reduceIte]
      exact ModuleCat.finrank_eq_zero_of_isZero
        (@IsZero.of_epi _ _ _ _ _ ((grShortComplex q).obj F).g
          (F.shortExact_grShortComplex q).epi_g
          ((F.step_eq_bot_iff _).1 (F.step_eq_bot_of_le hbq hb)))
    · simp only [hbq, ↓reduceIte]
  | pred p _ ih =>
    obtain ⟨hfin', hrank⟩ := ih
    have hS := F.shortExact_grShortComplex (p - 1)
    have h₁ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₁ := by
      change Module.Finite K (F.filtration.obj (op (p - 1 + 1)))
      rwa [sub_add_cancel]
    have h₃ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₃ := hgr (p - 1)
    have h₂ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₂ := by
      rw [← Module.rank_lt_aleph0_iff, hS.moduleCat_rank_eq_add]
      exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 K _) (Module.rank_lt_aleph0 K _)
    refine ⟨h₂, ?_⟩
    have hadd := hS.moduleCat_finrank_eq_add
    have hX₁ : finrank K ((grShortComplex (p - 1)).obj F).X₁ =
        finrank K (F.filtration.obj (op p)) := by
      change finrank K (F.filtration.obj (op (p - 1 + 1))) = _
      rw [sub_add_cancel]
    change finrank K ((grShortComplex (p - 1)).obj F).X₂ = _
    rw [hadd, hX₁, hrank]
    change _ + finrank K ((gr (C := ModuleCat.{v} K) (p - 1)).obj F) = _
    have hgr' : finrank K ((gr (C := ModuleCat.{v} K) (p - 1)).obj F) =
        ∑ q ∈ s, if q = p - 1 then finrank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs with hp
      · rfl
      · exact ModuleCat.finrank_eq_zero_of_isZero (hzero _ hp)
    rw [hgr', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> lia

/-- **Dimension of a finitely filtered vector space.** An exhaustive separated filtration of a
vector space whose graded pieces `gr^p` are finite-dimensional and vanish for `p ∉ s` has a
finite-dimensional underlying space, of dimension the sum of the dimensions of the graded
pieces. -/
theorem finite_and_finrank_eq_sum_finrank_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    Module.Finite K F.X ∧
      finrank K F.X = ∑ p ∈ s, finrank K ((gr (C := ModuleCat.{v} K) p).obj F) := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  -- a lower bound of `s` at most `b + 1`
  set a := min a₀ (b + 1)
  have ha : a ∈ lowerBounds (s : Set ℤ) := fun q hq ↦ (min_le_left _ _).trans (ha₀ hq)
  have hle : a ≤ b + 1 := min_le_right _ _
  have htop : F.step (op a) = ⊤ := hE.step_eq_top_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := ha hps; lia
  have hbot : F.step (op (b + 1)) = ⊥ := hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := hb hps; lia
  obtain ⟨hfa, hra⟩ := F.finite_and_finrank_step s hzero hfin hbot a hle
  have := (F.step_eq_top_iff _).1 htop
  let e := (asIso (F.stepι (op a))).toLinearEquiv
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, hra]
  exact Finset.sum_congr rfl fun q hq ↦ by simp only [ha hq, ↓reduceIte]

end CategoryTheory.FilteredObject

namespace CategoryTheory.SpectralSequence.Convergence

variable {r₀ : ℤ}
  {E : SpectralSequence (ModuleCat.{v} K) (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) r₀}
  {I : Set ℤ} {H : ℤ → FilteredObject (ModuleCat.{v} K) ℤᵒᵖ}
  (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological r₀) I H) {n : ℤ} (hn : n ∈ I)

include V hn

/-- The comparison of `gr^p H^n` with the limit page `E_∞^{p,n-p}`. -/
private noncomputable def grIsoLimitPage (p : ℤ) :
    (FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n) ≅ E.limitPage (p, n - p) :=
  (FilteredObject.gr (C := ModuleCat.{v} K) p).mapIso (eqToIso (by
      simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
    (V.comparison (p, n - p)
      (show p + (n - p) ∈ I from (add_sub_cancel p n).symm ▸ hn)).symm

/-- **The graded pieces of the abutment are the limit page.** For a cohomological spectral
sequence of vector spaces converging in degree `n`, `gr^p H^n` has the dimension of
`E_∞^{p,n-p}`. -/
theorem finrank_gr_eq_finrank_limitPage (p : ℤ) :
    finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) =
      finrank K (E.limitPage (p, n - p)) :=
  (V.grIsoLimitPage hn p).toLinearEquiv.finrank_eq

variable {r : ℤ} (hr : r₀ ≤ r) (s : Finset ℤ)
  (hfin : ∀ p ∈ s, Module.Finite K ((E.page r hr).X (p, n - p)))
  (hzero : ∀ p ∉ s, IsZero ((E.page r hr).X (p, n - p)))

include hfin hzero

omit V hn in
/-- Every `E_r^{p,n-p}` is finite-dimensional. -/
private lemma finite_page (p : ℤ) : Module.Finite K ((E.page r hr).X (p, n - p)) := by
  by_cases hp : p ∈ s
  · exact hfin p hp
  · have := ModuleCat.subsingleton_of_isZero (hzero p hp)
    infer_instance

/-- The graded pieces `gr^p H^n` are finite-dimensional. -/
private lemma finite_gr (p : ℤ) :
    Module.Finite K ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) := by
  have := finite_page (n := n) hr s hfin hzero p
  have := E.finite_limitPage hr (p, n - p)
  exact Module.Finite.equiv (V.grIsoLimitPage hn p).toLinearEquiv.symm

omit hfin in
/-- The graded pieces `gr^p H^n` with `p ∉ s` vanish. -/
private lemma isZero_gr_of_notMem (p : ℤ) (hp : p ∉ s) :
    IsZero ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) :=
  (E.isZero_limitPage_of_isZero_page_X (p, n - p) r hr (hzero p hp)).of_iso
    (V.grIsoLimitPage hn p)

/-- **Dimension of the abutment.** For a cohomological spectral sequence of vector spaces
converging in degree `n`, with every `E_r^{p,n-p}` finite-dimensional and zero for `p ∉ s`, the
abutment `H^n` is finite-dimensional. -/
theorem finite_abutment : Module.Finite K (H n).X :=
  ((H n).finite_and_finrank_eq_sum_finrank_gr s
    (fun p hp ↦ V.isZero_gr_of_notMem hn hr s hzero p hp)
    (fun p _ ↦ V.finite_gr hn hr s hfin hzero p) (V.isExhaustive n hn) (V.isSeparated n hn)).1

/-- **Dimension count, the limit page.** For a cohomological spectral sequence of vector spaces
converging in degree `n`, with every `E_r^{p,n-p}` finite-dimensional and zero for `p ∉ s`,
`dim H^n = Σ_{p ∈ s} dim gr^p H^n`, and `dim gr^p H^n = dim E_∞^{p,n-p}`
(`finrank_gr_eq_finrank_limitPage`). -/
theorem finrank_abutment_eq_sum_finrank_gr :
    finrank K (H n).X =
      ∑ p ∈ s, finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) :=
  ((H n).finite_and_finrank_eq_sum_finrank_gr s
    (fun p hp ↦ V.isZero_gr_of_notMem hn hr s hzero p hp)
    (fun p _ ↦ V.finite_gr hn hr s hfin hzero p) (V.isExhaustive n hn) (V.isSeparated n hn)).2

/-- `dim gr^p H^n ≤ dim E_r^{p,n-p}`. -/
private lemma finrank_gr_le (p : ℤ) :
    finrank K ((FilteredObject.gr (C := ModuleCat.{v} K) p).obj (H n)) ≤
      finrank K ((E.page r hr).X (p, n - p)) := by
  have := finite_page (n := n) hr s hfin hzero p
  rw [V.finrank_gr_eq_finrank_limitPage hn p]
  exact E.finrank_limitPage_le hr (p, n - p)

/-- **Dimension count, the inequality.** For a cohomological spectral sequence of vector spaces
converging in degree `n`, with every `E_r^{p,n-p}` finite-dimensional and zero for `p ∉ s`,
`dim H^n ≤ Σ_{p ∈ s} dim E_r^{p,n-p}`. -/
theorem finrank_abutment_le_sum :
    finrank K (H n).X ≤ ∑ p ∈ s, finrank K ((E.page r hr).X (p, n - p)) := by
  rw [V.finrank_abutment_eq_sum_finrank_gr hn hr s hfin hzero]
  exact Finset.sum_le_sum fun p _ ↦ V.finrank_gr_le hn hr s hfin hzero p

/-- **Dimension count, the equality case.** For a cohomological spectral sequence of vector spaces
converging in degree `n`, with every `E_r^{p,n-p}` finite-dimensional and zero for `p ∉ s`,
`dim H^n = Σ_{p ∈ s} dim E_r^{p,n-p}` exactly when `E` stabilises from the page `r` at every
position `(p, n - p)` of total degree `n`, that is, when every differential of every page
`r' ≥ r` leaving or entering a position of total degree `n` vanishes. -/
theorem finrank_abutment_eq_sum_iff :
    finrank K (H n).X = ∑ p ∈ s, finrank K ((E.page r hr).X (p, n - p)) ↔
      ∀ p, E.StabilisesAt (p, n - p) r hr := by
  rw [V.finrank_abutment_eq_sum_finrank_gr hn hr s hfin hzero,
    Finset.sum_eq_sum_iff_of_le fun p _ ↦ V.finrank_gr_le hn hr s hfin hzero p]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ ?_⟩ <;>
    have := finite_page (n := n) hr s hfin hzero p
  · by_cases hp : p ∈ s
    · rw [← E.finrank_limitPage_eq_iff hr, ← V.finrank_gr_eq_finrank_limitPage hn p]
      exact h p hp
    · refine (E.stabilisesAt_iff _ r hr).2 fun t hrt ↦ ?_
      have hz := E.isZero_page_X_of_le hr (hzero p hp) t hrt
      exact ⟨hz.eq_of_src _ _, hz.eq_of_tgt _ _⟩
  · rw [V.finrank_gr_eq_finrank_limitPage hn p, E.finrank_limitPage_eq_iff hr]
    exact h p

end CategoryTheory.SpectralSequence.Convergence
