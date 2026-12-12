/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.Basic
public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.TransverseSimplex

/-!
# Detecting polyhedral cochains on a finite complex

At each relative interior point of a cell, there is an arbitrarily small transverse simplex
meeting that cell alone among cells of its codimension. It reads the signed coefficient of the
cell, the coefficient in the chosen orientation minus the coefficient in the reverse orientation.
Consequently these local tests detect equality of cochains presented on a common complex, even
when a presentation uses both orientations of a cell.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/{Separation,NormalForm}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open TauCeti.FinitePolyhedralComplex (mem_cellsOfCodimension)

noncomputable section

open Set Module

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

namespace OrientedCell

/-- A relative interior point of a cell in a finite complex admits arbitrarily
small transverse simplex tests isolating it from every other cell of the same
codimension. The intersection lies in the relative interior of the test itself. -/
theorem exists_small_isolating_transverse_simplex (σ : OrientedCell h k)
    (C : FinitePolyhedralComplex h) (hσ : σ.carrier ∈ C.cells)
    {p : V} (hp : p ∈ intrinsicInterior ℝ σ.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Affine.Simplex ℝ V k,
      σ.IsTransverse s.points ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ σ.carrier = {p} ∧
      ∀ Q ∈ C.cellsOfCodimension k, Q ≠ σ.carrier →
        Disjoint (convexHull ℝ (range s.points)) Q := by
  have := h.finiteDimensional
  obtain ⟨r, hr, _, hfront, hother, _⟩ := C.exists_ball_inter_support_codimensionGE_eq
    (mem_cellsOfCodimension.mpr ⟨hσ, σ.finrank_direction_add⟩) hp
  obtain ⟨s, hcompl, hball, hinter, hpint⟩ :=
    (affineSpan ℝ σ.carrier).exists_small_transverse_simplex σ.finrank_quotient_direction
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hp)) (lt_min hr hε)
  have hsmall : convexHull ℝ (range s.points) ⊆ Metric.ball p r :=
    hball.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hmeet : convexHull ℝ (range s.points) ∩ σ.carrier = {p} := by
    refine Set.Subset.antisymm
      ((inter_subset_inter_right _ (subset_affineSpan ℝ _)).trans hinter.le) ?_
    rintro y (rfl : y = p)
    exact ⟨intrinsicInterior_subset hpint, intrinsicInterior_subset hp⟩
  refine ⟨s, σ.isTransverse_of_isCompl hcompl (hfront.mono_left hsmall) ?_,
    hball.trans (Metric.ball_subset_ball (min_le_right _ _)), hmeet,
    fun Q hQ hne =>
      (hother Q (C.cellsOfCodimension_subset_cells_codimensionGE k hQ) hne).mono_left hsmall⟩
  intro j
  apply Set.disjoint_left.mpr
  intro y hy hyσ
  have he : y = p := by
    apply Set.mem_singleton_iff.mp
    rw [← hmeet]
    exact ⟨convexHull_mono (range_comp_subset_range _ _) hy, hyσ⟩
  subst y
  rw [Set.range_comp, Fin.range_succAbove] at hy
  exact (by simp : ({j}ᶜ : Set (Fin (k + 1))) ≠ univ)
    (s.independent.eq_univ_of_mem_intrinsicInterior_convexHull hpint hy)

end OrientedCell

namespace PolyhedralCochain

variable (C : FinitePolyhedralComplex h)
  (σ : C.cellsOfCodimension k → OrientedCell h k)
  (hσ : ∀ Q, (σ Q).carrier = (Q : Set V))

section

variable {E : Type*} [AddCommMonoid E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

/-- A presentation on a complex splits into its two oriented coefficients on
each geometric cell. In particular no incidence multiplicity is discarded. -/
private theorem eq_sum_single_add_single_reverse :
    f = ∑ Q ∈ (C.cellsOfCodimension k).attach, (Finsupp.single (σ Q) (f (σ Q)) +
      Finsupp.single (σ Q).reverse (f (σ Q).reverse)) := by
  classical
  ext τ
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply]
  by_cases hτ : τ.carrier ∈ C.cells
  · let Q : C.cellsOfCodimension k :=
      ⟨τ.carrier, mem_cellsOfCodimension.mpr ⟨hτ, τ.finrank_direction_add⟩⟩
    rw [Finset.sum_eq_single Q]
    · rcases τ.eq_or_eq_reverse_of_carrier_eq (σ Q) (hσ Q).symm with he | he
      · rw [he]
        simp [OrientedCell.reverse_ne_self]
      · rw [he]
        simp [OrientedCell.reverse_ne_self]
    · intro P _ hPQ
      have hne : τ ≠ σ P := by
        intro he
        apply hPQ
        apply Subtype.ext
        exact (hσ P).symm.trans (congrArg OrientedCell.carrier he).symm
      have hnerev : τ ≠ (σ P).reverse := by
        intro he
        apply hPQ
        apply Subtype.ext
        exact (hσ P).symm.trans
          ((congrArg OrientedCell.carrier he).trans (σ P).reverse_carrier).symm
      simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnerev]
    · simp
  · have hz : f τ = 0 := by
      by_contra hne
      exact hτ (hf τ (Finsupp.mem_support_iff.mpr hne))
    rw [hz, eq_comm]
    apply Finset.sum_eq_zero
    intro Q _
    have hne : τ ≠ σ Q := fun he => hτ (he ▸ hσ Q ▸
      (mem_cellsOfCodimension.mp Q.property).1)
    have hnerev : τ ≠ (σ Q).reverse := fun he => hτ (by
      rw [he, OrientedCell.reverse_carrier, hσ Q]
      exact (mem_cellsOfCodimension.mp Q.property).1)
    simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnerev]

end

section

variable {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

/-- For a presentation on a complex, pairing sums the signed coefficients against the
intersection index of each chosen orientation. -/
theorem intersectionPairing_eq_sum_sub_reverse (v : Fin (k + 1) → V) :
    OrientedCell.intersectionPairing (R := R) v f =
      ∑ Q ∈ (C.cellsOfCodimension k).attach,
        (σ Q).intersectionIndex v • (f (σ Q) - f (σ Q).reverse) := by
  conv_lhs => rw [eq_sum_single_add_single_reverse C σ hσ f hf]
  simp only [map_sum, map_add, OrientedCell.intersectionPairing_single,
    OrientedCell.intersectionIndex_reverse, neg_smul, sub_eq_add_neg, smul_add, smul_neg]

/-- At each codimension-`k` cell there are arbitrarily small tests on which the pairing
is the signed coefficient of that cell, up to the test's orientation sign. -/
theorem exists_intersectionPairing_eq_sub_reverse_or_neg (Q : C.cellsOfCodimension k)
    {p : V} (hp : p ∈ intrinsicInterior ℝ (Q : Set V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Affine.Simplex ℝ V k,
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      (∀ τ : OrientedCell h k, τ.carrier ∈ C.cells → τ.IsTransverse s.points) ∧
      (OrientedCell.intersectionPairing (R := R) s.points f =
          f (σ Q) - f (σ Q).reverse ∨
        OrientedCell.intersectionPairing (R := R) s.points f =
          -(f (σ Q) - f (σ Q).reverse)) := by
  classical
  have hQC := (mem_cellsOfCodimension.mp Q.property).1
  obtain ⟨s, htrans, hball, hmeet, hother⟩ := (σ Q).exists_small_isolating_transverse_simplex C
    (by simpa only [hσ Q] using hQC) (by simpa only [hσ Q] using hp) hε
  have hdisj (P : C.cellsOfCodimension k) (hne : P ≠ Q) :
      Disjoint (convexHull ℝ (range s.points)) (σ P).carrier := by
    rw [hσ P]
    exact hother P P.property (by rw [hσ Q]; exact Subtype.coe_ne_coe.mpr hne)
  refine ⟨s, hball, ?_, ?_⟩
  · intro τ hτ
    let P : C.cellsOfCodimension k :=
      ⟨τ.carrier, mem_cellsOfCodimension.mpr ⟨hτ, τ.finrank_direction_add⟩⟩
    by_cases hPQ : P = Q
    · have hc : τ.carrier = (σ Q).carrier :=
        (congrArg Subtype.val hPQ).trans (hσ Q).symm
      rcases τ.eq_or_eq_reverse_of_carrier_eq (σ Q) hc with he | he
      · exact he ▸ htrans
      · rwa [he, OrientedCell.isTransverse_reverse_iff]
    · apply τ.isTransverse_of_disjoint
      simpa only [hσ P] using hdisj P hPQ
  · rw [intersectionPairing_eq_sum_sub_reverse C σ hσ f hf,
      Finset.sum_eq_single Q (fun P _ hPQ => by
        rw [OrientedCell.intersectionIndex_of_disjoint (hdisj P hPQ), zero_smul])
        (by simp)]
    rcases htrans.toIsWeaklyTransverse.intersectionIndex_eq_one_or_neg_one
      (hmeet ▸ singleton_nonempty p) with hi | hi
    · left
      simp only [hi, one_smul]
    · right
      simp only [hi, neg_smul, one_smul]

end

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  (f : OrientedCell h k →₀ E)
  (hf : ∀ τ ∈ f.support, τ.carrier ∈ C.cells)

include hσ hf

/-- On a fixed complex the signed coefficient is the coefficient of the chosen
orientation minus that of its reverse. These coefficients give a canonical
presentation of the cochain. -/
theorem ofFinsupp_eq_sum_sub_reverse :
    ofFinsupp (R := R) f =
      ∑ Q ∈ (C.cellsOfCodimension k).attach, mk (σ Q) (f (σ Q) - f (σ Q).reverse) := by
  conv_lhs => rw [eq_sum_single_add_single_reverse C σ hσ f hf]
  simp only [map_sum, map_add, ofFinsupp_single, mk_reverse, sub_eq_add_neg, map_neg]

omit σ hσ in
/-- Two presentations on one complex give the same cochain exactly when all small tests
transverse to both presentations have equal pairings. -/
theorem ofFinsupp_eq_iff_intersectionPairing_eq (g : OrientedCell h k →₀ E)
    (hg : ∀ τ ∈ g.support, τ.carrier ∈ C.cells) {ε : ℝ} (hε : 0 < ε) :
    ofFinsupp (R := R) f = ofFinsupp g ↔
      ∀ (p : V) (s : Affine.Simplex ℝ V k),
        convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
        (∀ τ ∈ f.support, τ.IsTransverse s.points) →
        (∀ τ ∈ g.support, τ.IsTransverse s.points) →
        OrientedCell.intersectionPairing (R := R) s.points f =
          OrientedCell.intersectionPairing (R := R) s.points g := by
  classical
  have := h.finiteDimensional
  constructor
  · intro he _ s _ ht htg
    exact intersectionPairing_eq_of_ofFinsupp_eq he
      (fun τ hτ => (ht τ hτ).toIsWeaklyTransverse)
      (fun τ hτ => (htg τ hτ).toIsWeaklyTransverse)
  · intro htest
    have hfg : ∀ τ ∈ (f - g).support, τ.carrier ∈ C.cells := by
      intro τ hτ
      rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with hτ | hτ
      · exact hf τ hτ
      · exact hg τ hτ
    have hex (Q : C.cellsOfCodimension k) :
        ∃ τ : OrientedCell h k, τ.carrier = (Q : Set V) := by
      obtain ⟨hQC, hdim⟩ := mem_cellsOfCodimension.mp Q.property
      exact (C.rational Q hQC).exists_orientedCell (C.nonempty Q hQC) hdim
    choose σ hσ using hex
    rw [← sub_eq_zero, ← map_sub, ofFinsupp_eq_sum_sub_reverse C σ hσ (f - g) hfg]
    apply Finset.sum_eq_zero
    intro Q _
    have hQC := (mem_cellsOfCodimension.mp Q.property).1
    obtain ⟨p, hp⟩ := (C.nonempty Q hQC).intrinsicInterior (C.isConvexPolyhedron hQC).convex
    obtain ⟨s, hb, ht, hvalue⟩ :=
      exists_intersectionPairing_eq_sub_reverse_or_neg (R := R) C σ hσ (f - g) hfg Q hp hε
    have he := htest p s hb (fun τ hτ => ht τ (hf τ hτ)) (fun τ hτ => ht τ (hg τ hτ))
    have hz : OrientedCell.intersectionPairing (R := R) s.points (f - g) = 0 := by
      rw [map_sub, sub_eq_zero, he]
    rcases hvalue with hvalue | hvalue <;> rw [hz] at hvalue
    · rw [← hvalue, map_zero]
    · rw [neg_eq_zero.mp hvalue.symm, map_zero]

omit σ hσ in
/-- A presentation on a finite complex represents zero exactly when its pairing vanishes
on all transverse simplex tests of any prescribed positive radius. -/
theorem ofFinsupp_eq_zero_iff_intersectionPairing_eq_zero {ε : ℝ} (hε : 0 < ε) :
    ofFinsupp (R := R) f = 0 ↔
      ∀ (p : V) (s : Affine.Simplex ℝ V k),
        convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
        (∀ τ ∈ f.support, τ.IsTransverse s.points) →
        OrientedCell.intersectionPairing (R := R) s.points f = 0 := by
  simpa using ofFinsupp_eq_iff_intersectionPairing_eq (R := R) C f hf 0 (by simp) hε

end PolyhedralCochain

end TauCeti
