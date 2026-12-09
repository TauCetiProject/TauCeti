/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.PairExchange.Basic

import TauCeti.Algebra.Cluster.Seed.Homogeneous
import TauCeti.Algebra.Cluster.Seed.Replacement
import TauCeti.Algebra.Cluster.TwoExchange

/-!
# The local chart intersection for interacting exchanges

For two distinct mutable directions with nonzero matrix entries between them, the initial
chart and its two adjacent charts intersect in the four-generator subalgebra generated over
the common coefficient algebra by the original and exchanged coordinates at those two
directions. All the chart algebras here invert every frozen coordinate.

In the positive-entry case, the first exchange product has a unit constant term in the
skew polynomial ring of the second coordinate, and the second exchange product lies in the
skew polynomial ring of the first coordinate. The subring intersection theorem
`Subring.inf_closure_insert_inv_eq_of_interacting_exchange` then recovers the four-generator
subalgebra, and the negative-entry case transports through the opposite seed.

Over a division ring, polynomial replacement preserves this four-generator algebra under
mutation in either direction, giving the three-chart inclusion into the doubly mutated chart.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Proposition 5.7 and Lemma 5.8.
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and
  double Bruhat cells*, Duke Mathematical Journal 126 (2005), Proposition 4.3.
* T. Nakanishi, *Structure of seeds in generalized cluster algebras*, Pacific Journal
  of Mathematics 277 (2015), §2.
-/

public section

namespace TauCeti.Seed

open Finsupp

section Ring

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [Ring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t v : Seed c row u B} {i j k l : K}

private theorem mem_subring_of_mem_grade_nonneg
    (s : Seed c row u B) {k l : K} {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L)
    (hx : (s.chart.monomial (single (row k) 1) : B) ∈ L)
    (hz : (s.chart.monomial (single (row l) 1) : B) ∈ L)
    (hzinv : (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) ∈ L)
    {m : ℤ} (hm : 0 ≤ m) {b : B}
    (hb : b ∈ s.chart.grade (Finsupp.applyAddHom (row k)) m) :
    b ∈ L := by
  let A : Subalgebra R B :=
    { L.toSubsemiring with
      algebraMap_mem' := fun r ↦ hCL ((s.pairCoefficientAlgebra k l).algebraMap_mem r) }
  have hA {y : B} : y ∈ A ↔ y ∈ L := Iff.rfl
  rw [← hA]
  rw [BasedChart.grade_def] at hb
  refine Submodule.span_induction ?_ A.zero_mem (fun _ _ _ _ ↦ A.add_mem)
    (fun r x _ hxA ↦ A.smul_mem hxA r) hb
  rintro _ ⟨a, ha : a (row k) = m, rfl⟩
  refine s.chart.monomial_mem_of_coordinate_mem s.isAlt A ?_ ?_
  · intro j _
    rw [hA]
    by_cases hjk : j = row k
    · simpa only [hjk] using hx
    by_cases hjl : j = row l
    · simpa only [hjl] using hz
    exact hCL (s.monomial_mem_pairCoefficientAlgebra
      (Finsupp.single_eq_of_ne (Ne.symm hjk)) (Finsupp.single_eq_of_ne (Ne.symm hjl)))
  · intro j hj
    rw [hA]
    have hjk : j ≠ row k := fun he ↦ not_lt_of_ge (ha.symm ▸ hm) (he ▸ hj)
    by_cases hjl : j = row l
    · simpa only [hjl] using hzinv
    rw [s.chart.monomial_inv s.isAlt]
    exact hCL (s.monomial_mem_pairCoefficientAlgebra
      (by simp [Finsupp.single_eq_of_ne (Ne.symm hjk)])
      (by simp [Finsupp.single_eq_of_ne (Ne.symm hjl)]))

private theorem one_exchange_inf_le [DecidableEq K] (h : s.IsMutation k t) (hkl : k ≠ l)
    {P : Subring B}
    (hCP : (s.pairCoefficientAlgebra k l).toSubring ≤ P)
    (hxP : (s.chart.monomial (single (row k) 1) : B) ∈ P)
    (hzP : (s.chart.monomial (single (row l) 1) : B) ∈ P) :
    (s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ).toSubring ≤
      Subring.closure (insert (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B)
        (Subring.closure (insert (s.exchangeElement k) (P : Set B)) : Set B)) := by
  set L := Subring.closure (insert (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B)
    (Subring.closure (insert (s.exchangeElement k) (P : Set B)) : Set B))
  have hPL : P ≤ L := fun _ ha ↦ Subring.subset_closure
    (Set.mem_insert_of_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ ha)))
  have hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L := hCP.trans hPL
  have hxL : (s.chart.monomial (single (row k) 1) : B) ∈ L := hPL hxP
  have hzL : (s.chart.monomial (single (row l) 1) : B) ∈ L := hPL hzP
  have hyL : s.exchangeElement k ∈ L :=
    Subring.subset_closure (Set.mem_insert_of_mem _ (Subring.subset_closure (Set.mem_insert _ _)))
  have hzinvL : (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) ∈ L :=
    Subring.subset_closure (Set.mem_insert _ _)
  intro b hb
  obtain ⟨hbs, hbt⟩ := Algebra.mem_inf.mp hb
  rw [chartAlgebra_univ_eq_range] at hbs hbt
  obtain ⟨A, f, hf, hA, hsum⟩ := s.chart.exists_sum_grade (Finsupp.applyAddHom (row k)) hbs
  have hdeg : (t.chart.monomial (single (row k) 1) : B) ∈
      s.chart.grade (Finsupp.applyAddHom (row k))
        (-(Finsupp.applyAddHom (row k)) (single (row k) 1)) := by
    rw [h.coordinate_eq]
    exact s.exchangeElement_mem_grade k (Finsupp.applyAddHom (row k)) _ fun l _ ↦ by simp
  have htf := h.mem_adjacent_grade_of_sum (AddMonoidHom.id ℤ)
    (d := Finsupp.applyAddHom (row k)) (d' := -Finsupp.applyAddHom (row k))
    (fun a ↦ by simp) (fun a ha ↦ by simp [ha]) rfl hdeg hf hA (hsum.symm ▸ hbt)
  rw [← hsum]
  refine L.sum_mem fun m _ ↦ ?_
  by_cases hm : 0 ≤ m
  · exact mem_subring_of_mem_grade_nonneg s hCL hxL hzL hzinvL hm (hf m)
  · have htm : f m ∈ t.chart.grade (Finsupp.applyAddHom (row k)) (-m) := by
      simpa only [BasedChart.grade_def, AddMonoidHom.neg_apply, neg_eq_iff_eq_neg] using htf m
    exact mem_subring_of_mem_grade_nonneg t (h.pairCoefficientAlgebra_eq l ▸ hCL)
      (h.coordinate_eq.symm ▸ hyL)
      (h.coordinate_eq_of_ne _ (row.injective.ne hkl.symm) ▸ hzL)
      (congrArg (fun x : Bˣ ↦ ((x⁻¹ : Bˣ) : B))
        (h.coordinate_eq_of_ne (row l) (row.injective.ne hkl.symm)) ▸ hzinvL)
      (by omega) htm

private theorem exchangeElement_mul_coordinate_mem_closure_of_matrix_row_pos
    (s : Seed c row u B) (hp : 0 < s.state.exchange.matrix (row i) j) :
    s.exchangeElement j * (s.chart.monomial (single (row j) 1) : B) ∈
      Subring.closure (insert (s.chart.monomial (single (row i) 1) : B)
        ((s.pairCoefficientAlgebra i j).toSubring : Set B)) := by
  have hji : j ≠ i := (s.state.exchange.ne_of_matrix_row_ne_zero hp.ne').symm
  rw [s.pairCoefficientAlgebra_comm i j, s.pairCoefficientAlgebra_eq_subalgebra_pairLattice,
    Subalgebra.coe_toSubring,
    ← s.chart.subalgebra_pairHalfspace_toSubring_eq_closure s.isAlt (row.injective.ne hji),
    Subalgebra.mem_toSubring, s.exchangeElement_def, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun l _ ↦ ?_
  simpa only [BasedChart.monomial_zero, Units.val_one, one_mul] using
    s.monomial_mul_exchangeTerm_mul_monomial_mem_subalgebra j l
      (N := pairHalfspace (row j) (row i)) (a := 0) (b := single (row j) 1)
      (mem_pairHalfspace.mpr ⟨by simp, by
        simpa [row.injective.ne hji.symm] using
          s.state.exchangeExponent_nonneg_of_ne j l (row.injective.ne hji.symm)⟩)

private theorem exists_mul_coordinate_eq_coordinate_mul (s : Seed c row u B) (k l : K) :
    ∀ a ∈ (s.pairCoefficientAlgebra k l).toSubring,
      ∃ b ∈ (s.pairCoefficientAlgebra k l).toSubring,
        a * (s.chart.monomial (single (row l) 1) : B) =
          (s.chart.monomial (single (row l) 1) : B) * b := by
  intro a ha
  refine ⟨(((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) * a *
      (s.chart.monomial (single (row l) 1) : B), ?_, by simp [mul_assoc]⟩
  rw [Subalgebra.mem_toSubring] at ha ⊢
  rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice] at ha ⊢
  exact s.chart.monomial_inv_mul_mul_mem_subalgebra (single (row l) 1) ha

private noncomputable def pairCoefficientAlgebraUnit (s : Seed c row u B) (i j : K)
    (r : Rˣ) {a : I →₀ ℤ} (ha : a ∈ pairLattice (row i) (row j)) :
    ((s.pairCoefficientAlgebra i j).toSubring)ˣ :=
  (s.pairCoefficientAlgebra i j).toSubmonoid.unitsEquivUnitsType
    ⟨Units.map (algebraMap R B).toMonoidHom r * s.chart.monomial a, by
      rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice]
      exact s.chart.smul_monomial_mem_subalgebra_units s.isAlt r ha⟩

private theorem coe_pairCoefficientAlgebraUnit (s : Seed c row u B) (i j : K)
    (r : Rˣ) {a : I →₀ ℤ} (ha : a ∈ pairLattice (row i) (row j)) :
    ((pairCoefficientAlgebraUnit s i j r ha : (s.pairCoefficientAlgebra i j).toSubring) : B) =
      algebraMap R B (r : R) * (s.chart.monomial a : B) := by
  -- The equivalence restricts the ambient unit and keeps its value.
  exact congrArg Units.val (rfl :
    Units.map (algebraMap R B).toMonoidHom r * s.chart.monomial a = _)

private theorem sum_inv_mul_coordinate_mul_exchangeTerm_mem_closure
    (s : Seed c row u B) (hp : 0 < s.state.exchange.matrix (row i) j) :
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    ∑ l ∈ Finset.range (s.state.polynomial i).degree,
        (((z⁻¹ : Bˣ) : B) * ((x : B) * (c.toScalar ((s.state.polynomial i).coeff l) •
          (s.chart.monomial (s.state.exchangeExponent i l) : B)))) ∈
      Subring.closure (insert (z : B) ((s.pairCoefficientAlgebra i j).toSubring : Set B)) := by
  have hp' := (s.state.dividedColumn_pos_iff j (row i)).mpr hp
  have hij := s.state.exchange.ne_of_matrix_row_ne_zero hp.ne'
  have hneg : s.state.dividedColumn i (row j) < 0 := (s.state.dividedColumn_row_pos_iff j i).mp hp'
  dsimp only
  rw [s.pairCoefficientAlgebra_eq_subalgebra_pairLattice, Subalgebra.coe_toSubring,
    ← s.chart.subalgebra_pairHalfspace_toSubring_eq_closure s.isAlt (row.injective.ne hij),
    Subalgebra.mem_toSubring]
  refine Subalgebra.sum_mem _ fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hmem : -(single (row j) 1) + (single (row i) 1 + s.state.exchangeExponent i l) ∈
      pairHalfspace (row i) (row j) := by
    refine mem_pairHalfspace.mpr ⟨by simp [row.injective.ne hij], ?_⟩
    simpa [row.injective.ne hij.symm, neg_add_eq_sub, sub_nonneg] using
      s.state.one_le_exchangeExponent_apply_of_dividedColumn_neg hneg hl
  simp only [mul_smul_comm, s.chart.monomial_inv s.isAlt, s.chart.val_monomial_mul]
  exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (s.chart.monomial_mem_subalgebra hmem) _) _) _

private theorem coordinate_mul_exchangeElement_mem_unitConstantTerms_of_matrix_row_pos
    (s : Seed c row u B) (hp : 0 < s.state.exchange.matrix (row i) j)
    (hz : ∀ a ∈ (s.pairCoefficientAlgebra i j).toSubring,
      ∃ b ∈ (s.pairCoefficientAlgebra i j).toSubring,
        a * (s.chart.monomial (single (row j) 1) : B) =
          (s.chart.monomial (single (row j) 1) : B) * b) :
    (s.chart.monomial (single (row i) 1) : B) * s.exchangeElement i ∈
      (s.pairCoefficientAlgebra i j).toSubring.unitConstantTerms
        (s.chart.monomial (single (row j) 1) : B) hz := by
  let x := s.chart.monomial (single (row i) 1)
  let z := s.chart.monomial (single (row j) 1)
  let C := (s.pairCoefficientAlgebra i j).toSubring
  have hp' := (s.state.dividedColumn_pos_iff j (row i)).mpr hp
  have hij := s.state.exchange.ne_of_matrix_row_ne_zero hp.ne'
  have hneg : s.state.dividedColumn i (row j) < 0 := (s.state.dividedColumn_row_pos_iff j i).mp hp'
  let r := (s.state.polynomial i).degree
  have hsplit : (x : B) * s.exchangeElement i =
      (x : B) * (c.toScalar ((s.state.polynomial i).coeff r) •
        (s.chart.monomial (s.state.exchangeExponent i r) : B)) +
      (z : B) * ∑ l ∈ Finset.range r,
        (((z⁻¹ : Bˣ) : B) * ((x : B) * (c.toScalar ((s.state.polynomial i).coeff l) •
          (s.chart.monomial (s.state.exchangeExponent i l) : B)))) := by
    rw [s.exchangeElement_def, Finset.sum_range_succ, add_comm, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ ↦ by simp)
  rw [hsplit]
  have hlead_exp :
      single (row i) 1 + s.state.exchangeExponent i r ∈ pairLattice (row i) (row j) := by
    simp [mem_pairLattice, row.injective.ne hij.symm,
      s.state.exchangeExponent_apply_of_ne i r (row.injective.ne hij.symm),
      posPart_eq_zero.mpr hneg.le, r]
  let u_coeff := ((s.state.polynomial i).isUnit_coeff_degree.map c.toScalar).unit *
    u ^ (s.form (single (row i) 1) (s.state.exchangeExponent i r))
  let lead := pairCoefficientAlgebraUnit s i j u_coeff hlead_exp
  have hlead_eq : (x : B) * (c.toScalar ((s.state.polynomial i).coeff r) •
      (s.chart.monomial (s.state.exchangeExponent i r) : B)) = ((lead : C) : B) := by
    dsimp only [x]
    rw [coe_pairCoefficientAlgebraUnit, mul_smul_comm, s.chart.val_monomial_mul, smul_smul,
      Algebra.smul_def]
    simp only [u_coeff, Units.val_mul, IsUnit.unit_spec, r]
  rw [hlead_eq]
  exact C.coe_unit_add_mul_mem_unitConstantTerms hz lead
    (sum_inv_mul_coordinate_mul_exchangeTerm_mem_closure s hp)

private theorem exists_semiconjBy_pairSubring (s : Seed c row u B) (i j : K) :
    let C := (s.pairCoefficientAlgebra i j).toSubring
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    let P := Subring.closure (insert (x : B) (insert (z : B) (C : Set B)))
    (∀ a ∈ P, ∃ b ∈ P, a * (z : B) = (z : B) * b) ∧
    (∀ a ∈ P, ∃ b ∈ P, a * (x : B) = (x : B) * b) := by
  dsimp only
  set C := (s.pairCoefficientAlgebra i j).toSubring
  set x := s.chart.monomial (single (row i) 1)
  set z := s.chart.monomial (single (row j) 1)
  set P := Subring.closure (insert (x : B) (insert (z : B) (C : Set B)))
  have hCP : C ≤ P := fun _ ha ↦
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))
  refine ⟨fun _ ha ↦ TauCeti.Subring.exists_mul_eq_mul_of_mem_closure ?_ ha,
    fun _ ha ↦ TauCeti.Subring.exists_mul_eq_mul_of_mem_closure ?_ ha⟩
  · rintro _ (rfl | rfl | ha)
    · refine ⟨((u ^ (2 * s.form (single (row i) 1) (single (row j) 1)) : Rˣ) : R) • (x : B),
        ?_, ?_⟩
      · rw [Algebra.smul_def]
        exact P.mul_mem (hCP ((s.pairCoefficientAlgebra i j).algebraMap_mem _))
          (Subring.subset_closure (Set.mem_insert _ _))
      · rw [s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt, mul_smul_comm]
    · exact ⟨z, Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), rfl⟩
    · obtain ⟨b, hb, hbz⟩ := exists_mul_coordinate_eq_coordinate_mul s i j _ ha
      exact ⟨b, hCP hb, hbz⟩
  · rintro _ (rfl | rfl | ha)
    · exact ⟨x, Subring.subset_closure (Set.mem_insert _ _), rfl⟩
    · refine ⟨((u ^ (2 * s.form (single (row j) 1) (single (row i) 1)) : Rˣ) : R) • (z : B),
        ?_, ?_⟩
      · rw [Algebra.smul_def]
        exact P.mul_mem (hCP ((s.pairCoefficientAlgebra i j).algebraMap_mem _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt, mul_smul_comm]
    · have hC : C = (s.pairCoefficientAlgebra j i).toSubring :=
        congrArg Subalgebra.toSubring (s.pairCoefficientAlgebra_comm i j)
      obtain ⟨b, hb, hbx⟩ := exists_mul_coordinate_eq_coordinate_mul s j i _ (hC ▸ ha)
      exact ⟨b, hCP (hC.symm ▸ hb), hbx⟩

private theorem exists_semiconjBy_pairSubring_extension (s : Seed c row u B)
    (P : Subring B) (hCP : (s.pairCoefficientAlgebra i j).toSubring ≤ P)
    (y : B) {z : B}
    (hP : ∀ a ∈ P, ∃ b ∈ P, a * z = z * b)
    (hmul : ∃ r : R, y * z = r • (z * y)) :
    let S := Subring.closure (insert y (P : Set B))
    ∀ a ∈ S, ∃ b ∈ S, a * z = z * b := by
  dsimp only
  set S := Subring.closure (insert y (P : Set B))
  have hPS : P ≤ S := fun _ ha ↦ Subring.subset_closure (Set.mem_insert_of_mem _ ha)
  intro _ ha
  refine TauCeti.Subring.exists_mul_eq_mul_of_mem_closure ?_ ha
  rintro a (rfl | ha)
  · obtain ⟨r, hr⟩ := hmul
    refine ⟨r • a, ?_, by rw [hr, mul_smul_comm]⟩
    rw [Algebra.smul_def]
    exact S.mul_mem (hPS (hCP ((s.pairCoefficientAlgebra i j).algebraMap_mem _)))
      (Subring.subset_closure (Set.mem_insert _ _))
  · obtain ⟨b, hb, hbz⟩ := hP _ ha
    exact ⟨b, hPS hb, hbz⟩

private theorem exists_smul_exchangeElement_mul_coordinate [DecidableEq K]
    (h : s.IsMutation k t) (hkl : k ≠ l) :
    ∃ r : R, s.exchangeElement k * (s.chart.monomial (single (row l) 1) : B) =
      r • ((s.chart.monomial (single (row l) 1) : B) * s.exchangeElement k) := by
  rw [← h.coordinate_eq, ← h.coordinate_eq_of_ne (row l) (row.injective.ne hkl.symm),
    t.chart.val_monomial_mul_monomial_eq_smul_mul t.isAlt]
  exact ⟨_, rfl⟩

private theorem pairExchange_sup_le_pairExchangeAlgebra (s : Seed c row u B) (i j : K) :
    let C := (s.pairCoefficientAlgebra i j).toSubring
    let x := (s.chart.monomial (single (row i) 1) : B)
    let z := (s.chart.monomial (single (row j) 1) : B)
    let P := Subring.closure (insert x (insert z (C : Set B)))
    Subring.closure (insert (s.exchangeElement i) (P : Set B)) ⊔
      Subring.closure (insert (s.exchangeElement j) (P : Set B)) ≤
      (s.pairExchangeAlgebra i j).toSubring := by
  intro C x z P
  have hP : P ≤ (s.pairExchangeAlgebra i j).toSubring :=
    Subring.closure_le.mpr (Set.insert_subset_iff.mpr
      ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl), Set.insert_subset_iff.mpr
        ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl),
          s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j⟩⟩)
  refine sup_le ?_ ?_ <;> refine Subring.closure_le.mpr (Set.insert_subset_iff.mpr ⟨?_, hP⟩)
  · exact s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · exact s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl)

/-- When the matrix entry at `(row i, j)` is positive, the intersection of the initial chart
and its adjacent charts in directions `i` and `j`, all with frozen coordinates inverted,
is the two-exchange algebra. -/
private theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hp : 0 < s.state.exchange.matrix (row i) j) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hne := s.state.exchange.ne_of_matrix_row_ne_zero hp.ne'
  refine le_antisymm ?_ (le_inf (le_inf (s.pairExchangeAlgebra_le_chartAlgebra i j)
    hi.pairExchangeAlgebra_le_chartAlgebra)
    (s.pairExchangeAlgebra_comm i j ▸ hj.pairExchangeAlgebra_le_chartAlgebra))
  let C := (s.pairCoefficientAlgebra i j).toSubring
  let x := s.chart.monomial (single (row i) 1)
  let z := s.chart.monomial (single (row j) 1)
  let P := Subring.closure (insert (x : B) (insert (z : B) (C : Set B)))
  have hz : ∀ a ∈ C, ∃ b ∈ C, a * (z : B) = (z : B) * b :=
    exists_mul_coordinate_eq_coordinate_mul s i j
  have hx : ∀ a ∈ C, (x : B) * a * (↑x⁻¹ : B) ∈ C := fun a ha ↦ by
    rw [Subalgebra.mem_toSubring, pairCoefficientAlgebra_eq_subalgebra_pairLattice] at ha ⊢
    exact s.chart.monomial_mul_mul_inv_mem_subalgebra (single (row i) 1) ha
  have hxz : ∃ b ∈ Subring.closure (insert (z : B) (C : Set B)),
      (x : B) * (z : B) * (↑x⁻¹ : B) = (z : B) * b :=
    ⟨algebraMap R B ((u ^ (2 * s.form (single (row i) 1) (single (row j) 1)) : Rˣ) : R),
      Subring.subset_closure
        (Set.mem_insert_of_mem _ ((s.pairCoefficientAlgebra i j).algebraMap_mem _)),
      by rw [s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt, smul_mul_assoc, mul_assoc,
          Units.mul_inv, mul_one, Algebra.smul_def, Algebra.commutes]⟩
  obtain ⟨hzP, hxP⟩ := exists_semiconjBy_pairSubring s i j
  have hCP : C ≤ P := fun _ ha ↦
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))
  have hring := Subring.inf_closure_insert_inv_eq_of_interacting_exchange C x z
    (s.exchangeElement i) (s.exchangeElement j) hz hx hxz
    (coordinate_mul_exchangeElement_mem_unitConstantTerms_of_matrix_row_pos s hp hz)
    (exchangeElement_mul_coordinate_mem_closure_of_matrix_row_pos s hp)
    (exists_semiconjBy_pairSubring_extension s P hCP _ hzP
      (exists_smul_exchangeElement_mul_coordinate hi hne))
    (exists_semiconjBy_pairSubring_extension s P hCP _ hxP
      (exists_smul_exchangeElement_mul_coordinate hj hne.symm))
  have hxP' : (x : B) ∈ P := Subring.subset_closure (Set.mem_insert _ _)
  have hzP' : (z : B) ∈ P := Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h1 := one_exchange_inf_le hi hne hCP hxP' hzP'
  have h2 := one_exchange_inf_le hj hne.symm (s.pairCoefficientAlgebra_comm j i ▸ hCP) hzP' hxP'
  intro b hb
  exact pairExchange_sup_le_pairExchangeAlgebra s i j
    (hring ▸ ⟨h1 ⟨hb.1.1, hb.1.2⟩, h2 ⟨hb.1.1, hb.2⟩⟩)

/-- When the matrix entry at `(row i, j)` is negative, the intersection of the initial chart
and its adjacent charts in directions `i` and `j`, all with frozen coordinates inverted,
is the two-exchange algebra. -/
private theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_neg [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hn : s.state.exchange.matrix (row i) j < 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hp : 0 < s.op.state.exchange.matrix (row i) j := by
    rw [op_state, ExchangeData.opposite_matrix, Matrix.neg_apply]
    exact neg_pos.mpr hn
  have hop := chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos hi.op hj.op hp
  simp only [chartAlgebra_op, IsMutation.chartAlgebra_opTarget, pairExchangeAlgebra_op] at hop
  ext b
  simpa using SetLike.ext_iff.mp hop (MulOpposite.op b)

/-- When the matrix entry at `(row i, j)` is nonzero, the intersection of the initial chart
and its adjacent charts in directions `i` and `j`, all with frozen coordinates inverted,
is the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_ne_zero [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_neg hi hj hn
  · exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos hi hj hp

private theorem IsMutation.matrix_apply_row_eq_neg [DecidableEq K] (h : s.IsMutation i t) :
    t.state.exchange.matrix (row i) j = -s.state.exchange.matrix (row i) j := by
  rw [h.state_eq, ExchangeData.mutation_exchange, ExchangeMatrix.mutation_matrix,
    matrixMutation_apply_row]

end Ring

section DivisionRing

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private theorem IsMutation.pairExchangeAlgebra_le_of_matrix_row_pos_trivial
    {s t : Seed (CoefficientSystem.trivial R) row u D} {i j : K}
    (hi : s.IsMutation i t) (hp : 0 < s.state.exchange.matrix (row i) j) :
    t.pairExchangeAlgebra i j ≤ s.pairExchangeAlgebra i j := by
  have hne := s.state.exchange.ne_of_matrix_row_ne_zero hp.ne'
  refine (t.pairExchangeAlgebra_le_iff i j _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hi.pairCoefficientAlgebra_eq j]
    exact s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j
  · rw [hi.coordinate_eq]
    exact s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · rw [hi.coordinate_eq_of_ne _ (row.injective.ne hne.symm)]
    exact s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl)
  · rw [hi.exchangeElement_eq_coordinate]
    exact s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · refine hi.exchangeElement_mem_of_matrix_row_pos hp (s.pairExchangeAlgebra i j)
      (fun a ha hb ↦ s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j
        (s.monomial_mem_pairCoefficientAlgebra ha hb))
      (s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl))
      (s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl))
      (s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl))

private theorem IsMutation.pairExchangeAlgebra_ge_of_matrix_row_pos_trivial
    {s t : Seed (CoefficientSystem.trivial R) row u D} {i j : K}
    (hi : s.IsMutation i t) (hp : 0 < s.state.exchange.matrix (row i) j) :
    s.pairExchangeAlgebra i j ≤ t.pairExchangeAlgebra i j := by
  have hne := s.state.exchange.ne_of_matrix_row_ne_zero hp.ne'
  refine (s.pairExchangeAlgebra_le_iff i j _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hi.pairCoefficientAlgebra_eq j]
    exact t.pairCoefficientAlgebra_le_pairExchangeAlgebra i j
  · rw [← hi.exchangeElement_eq_coordinate]
    exact t.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · rw [← hi.coordinate_eq_of_ne _ (row.injective.ne hne.symm)]
    exact t.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl)
  · rw [← hi.coordinate_eq]
    exact t.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · have hp' : 0 < t.op.state.exchange.matrix (row i) j := by
      rw [op_state, ExchangeData.opposite_matrix, Matrix.neg_apply, hi.matrix_apply_row_eq_neg,
        neg_neg]
      exact hp
    have hop := hi.symm.op.exchangeElement_mem_of_matrix_row_pos hp'
      (t.pairExchangeAlgebra i j).op
      (fun a ha hb ↦ by
        rw [← pairExchangeAlgebra_op]
        exact t.op.pairCoefficientAlgebra_le_pairExchangeAlgebra i j
          (t.op.monomial_mem_pairCoefficientAlgebra ha hb))
      (by rw [← pairExchangeAlgebra_op]
          exact t.op.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl))
      (by rw [← pairExchangeAlgebra_op]
          exact t.op.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl))
      (by rw [← pairExchangeAlgebra_op]
          exact t.op.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl))
    rw [hi.symm.exchangeElement_opTarget_of_ne hne.symm, Subalgebra.mem_op] at hop
    rw [← Subalgebra.mem_toSubmodule]
    simpa only [hi.symm.opTarget_state, MulOpposite.unop_smul, MulOpposite.unop_op] using
      ((t.pairExchangeAlgebra i j).toSubmodule.smul_mem_iff_of_isUnit
        (t.state.reversalUnit i j).isUnit).mp hop

private theorem IsMutation.pairExchangeAlgebra_eq_of_matrix_row_pos_trivial
    {s t : Seed (CoefficientSystem.trivial R) row u D} {i j : K}
    (hi : s.IsMutation i t) (hp : 0 < s.state.exchange.matrix (row i) j) :
    t.pairExchangeAlgebra i j = s.pairExchangeAlgebra i j :=
  le_antisymm (hi.pairExchangeAlgebra_le_of_matrix_row_pos_trivial hp)
    (hi.pairExchangeAlgebra_ge_of_matrix_row_pos_trivial hp)

/-- Mutating in the first direction preserves the two-exchange algebra when the matrix
entry at `(row i, j)` is nonzero. -/
theorem IsMutation.pairExchangeAlgebra_eq_of_matrix_row_ne_zero
    {s t : Seed c row u D} {i j : K} (hi : s.IsMutation i t)
    (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    t.pairExchangeAlgebra i j = s.pairExchangeAlgebra i j := by
  obtain ⟨t₁, hi₁, hg₁⟩ := s.gaugeEquivalent_toScalarSeed.exists_isMutation hi
  rw [← (gaugeEquivalent_toScalarSeed s).pairExchangeAlgebra_eq i j,
    ← hg₁.pairExchangeAlgebra_eq i j]
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hp' : 0 < t₁.state.exchange.matrix (row i) j := by
      rw [hi₁.matrix_apply_row_eq_neg]
      simpa only [toScalarSeed_state, ExchangeData.map_exchange] using neg_pos.mpr hn
    exact (hi₁.symm.pairExchangeAlgebra_eq_of_matrix_row_pos_trivial hp').symm
  · exact hi₁.pairExchangeAlgebra_eq_of_matrix_row_pos_trivial (by simpa using hp)

/-- For an interacting pair, the two-exchange algebra lies in the doubly mutated chart
with all frozen coordinates inverted. -/
theorem IsMutation.pairExchangeAlgebra_le_chartAlgebra_of_matrix_row_ne_zero
    {s t w : Seed c row u D} {i j : K} (hi : s.IsMutation i t) (hj : t.IsMutation j w)
    (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.pairExchangeAlgebra i j ≤ w.chartAlgebra Set.univ := by
  rw [← hi.pairExchangeAlgebra_eq_of_matrix_row_ne_zero hne, t.pairExchangeAlgebra_comm i j]
  exact hj.pairExchangeAlgebra_le_chartAlgebra

/-- The three-chart inclusion for two interacting directions over a division ring,
with all frozen coordinates inverted. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_matrix_row_ne_zero
    {s t v w : Seed c row u D} {i j : K} (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hj' : t.IsMutation j w) (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  rw [chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_ne_zero hi hj hne]
  exact hi.pairExchangeAlgebra_le_chartAlgebra_of_matrix_row_ne_zero hj' hne

end DivisionRing

end TauCeti.Seed
