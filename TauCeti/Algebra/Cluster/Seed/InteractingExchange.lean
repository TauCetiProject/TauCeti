/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.CommutingExchange

import TauCeti.Algebra.Cluster.Seed.Gauge
import TauCeti.Algebra.Cluster.Seed.Homogeneous
import TauCeti.Algebra.Cluster.Seed.Opposite
import TauCeti.Algebra.Cluster.Seed.Replacement
import TauCeti.Algebra.Cluster.TwoExchange

/-!
# The local chart intersection for interacting exchanges

For two distinct mutable directions with nonzero matrix entries between them, the initial
chart and its two adjacent charts intersect in the four-generator subalgebra generated over
the common coefficient algebra by the original and exchanged coordinates at those two
directions.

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

section Semiring

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- The pair coefficient algebra is the chart subalgebra on the pair lattice. -/
theorem pairCoefficientAlgebra_eq_subalgebra_pairLattice (s : Seed c row u B) (i j : K) :
    s.pairCoefficientAlgebra i j = s.chart.subalgebra (pairLattice (row i) (row j)) := by
  have hset : {a : I →₀ ℤ | a (row i) = 0 ∧ a (row j) = 0} =
      (pairLattice (row i) (row j) : Set (I →₀ ℤ)) := by
    ext a
    simp [mem_pairLattice]
  ext b
  rw [mem_pairCoefficientAlgebra_iff, BasedChart.mem_subalgebra_iff, hset]

end Semiring

section Ring

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [Ring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t v : Seed c row u B} {i j k l : K}

private theorem algebraMap_mem_closure_of_pairCoefficientAlgebra_le
    (s : Seed c row u B) (k l : K) {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L) (r : R) :
    algebraMap R B r ∈ L :=
  hCL ((s.pairCoefficientAlgebra k l).algebraMap_mem r)

private theorem mem_closure_of_unit_smul_mem (s : Seed c row u B) (k l : K) {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L) (r : Rˣ) {b : B}
    (hb : ((r : R) • b) ∈ L) : b ∈ L := by
  have h : b = algebraMap R B (r⁻¹ : Rˣ) * ((r : R) • b) := by
    rw [← Algebra.smul_def, ← Units.smul_def, ← Units.smul_def, inv_smul_smul]
  rw [h]
  exact L.mul_mem (algebraMap_mem_closure_of_pairCoefficientAlgebra_le s k l hCL _) hb

private theorem monomial_mem_closure_of_apply_eq_zero
    (s : Seed c row u B) {k l : K} (hkl : k ≠ l) {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L)
    (hz : (s.chart.monomial (single (row l) 1) : B) ∈ L)
    (hzinv : (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) ∈ L)
    {a : I →₀ ℤ} (ha : a (row k) = 0) :
    (s.chart.monomial a : B) ∈ L := by
  let z := s.chart.monomial (single (row l) 1)
  let a₀ := a.erase (row l)
  have ha₀ : a₀ ∈ pairLattice (row k) (row l) := by
    simp [a₀, mem_pairLattice, Finsupp.erase_ne (row.injective.ne hkl), ha]
  have hm₀ : (s.chart.monomial a₀ : B) ∈ L :=
    hCL ((s.pairCoefficientAlgebra_eq_subalgebra_pairLattice k l).symm ▸
      s.chart.monomial_mem_subalgebra ha₀)
  have hsplit : a₀ + a (row l) • single (row l) 1 = a := by
    simp [a₀, Finsupp.smul_single, ← Finsupp.update_eq_erase_add_single]
  have hzpow : (↑(z ^ a (row l) : Bˣ) : B) ∈ L := by
    cases a (row l) with
    | ofNat m => simpa [zpow_natCast] using L.pow_mem hz m
    | negSucc m => simpa [zpow_negSucc] using L.pow_mem hzinv (m + 1)
  have hmul := s.chart.val_monomial_mul a₀ (a (row l) • single (row l) 1)
  rw [hsplit, ← s.chart.monomial_zpow s.isAlt] at hmul
  refine mem_closure_of_unit_smul_mem s k l hCL
    (u ^ (s.form a₀ (a (row l) • single (row l) 1))) ?_
  rw [← hmul]
  exact L.mul_mem hm₀ hzpow

private theorem mem_closure_of_mem_grade_nonneg
    (s : Seed c row u B) {k l : K} (hkl : k ≠ l) {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L)
    (hx : (s.chart.monomial (single (row k) 1) : B) ∈ L)
    (hz : (s.chart.monomial (single (row l) 1) : B) ∈ L)
    (hzinv : (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) ∈ L)
    {m : ℤ} (hm : 0 ≤ m) {b : B}
    (hb : b ∈ s.chart.grade (Finsupp.applyAddHom (row k)) m) :
    b ∈ L := by
  rw [BasedChart.grade_def] at hb
  refine Submodule.span_induction ?_ (L.zero_mem) (fun _ _ _ _ ↦ L.add_mem)
    (fun r x _ hxL ↦ ?_) hb
  · rintro _ ⟨a, ha : a (row k) = m, rfl⟩
    dsimp only
    let a₀ := a.erase (row k)
    have hsplit : (m.toNat : ℤ) • single (row k) 1 + a₀ = a := by
      rw [Int.toNat_of_nonneg hm, ← ha]
      simp [a₀, Finsupp.smul_single, ← Finsupp.update_eq_erase_add_single, add_comm]
    have hmul := s.chart.val_monomial_mul ((m.toNat : ℤ) • single (row k) 1) a₀
    rw [hsplit, ← s.chart.monomial_zpow s.isAlt, zpow_natCast, Units.val_pow_eq_pow_val] at hmul
    refine mem_closure_of_unit_smul_mem s k l hCL
      (u ^ (s.form ((m.toNat : ℤ) • single (row k) 1) a₀)) ?_
    rw [← hmul]
    exact L.mul_mem (L.pow_mem hx _)
      (monomial_mem_closure_of_apply_eq_zero s hkl hCL hz hzinv Finsupp.erase_same)
  · rw [Algebra.smul_def]
    exact L.mul_mem (algebraMap_mem_closure_of_pairCoefficientAlgebra_le s k l hCL r) hxL

private theorem mem_closure_of_mem_adjacent_grade_neg [DecidableEq K]
    (h : s.IsMutation k t) (hkl : k ≠ l) {L : Subring B}
    (hCL : (s.pairCoefficientAlgebra k l).toSubring ≤ L)
    (hy : s.exchangeElement k ∈ L)
    (hz : (s.chart.monomial (single (row l) 1) : B) ∈ L)
    (hzinv : (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B) ∈ L)
    {m : ℤ} (hm : m < 0) {b : B}
    (hb : b ∈ t.chart.grade (-Finsupp.applyAddHom (row k)) m) :
    b ∈ L := by
  rw [BasedChart.grade_def] at hb
  refine Submodule.span_induction ?_ (L.zero_mem) (fun _ _ _ _ ↦ L.add_mem)
    (fun r x _ hxL ↦ ?_) hb
  · rintro _ ⟨a, ha : -(a (row k)) = m, rfl⟩
    dsimp only
    let a₀ := a.erase (row k)
    have hsplit : ((-m).toNat : ℤ) • single (row k) 1 + a₀ = a := by
      have hak : a (row k) = -m := by omega
      rw [Int.toNat_of_nonneg (by omega), ← hak]
      simp [a₀, Finsupp.smul_single, ← Finsupp.update_eq_erase_add_single, add_comm]
    have hmul := t.chart.val_monomial_mul (((-m).toNat : ℤ) • single (row k) 1) a₀
    rw [hsplit, ← t.chart.monomial_zpow t.isAlt, zpow_natCast, Units.val_pow_eq_pow_val,
      h.coordinate_eq, h.monomial_eq_of_apply_eq_zero Finsupp.erase_same] at hmul
    refine mem_closure_of_unit_smul_mem s k l hCL
      (u ^ (t.form (((-m).toNat : ℤ) • single (row k) 1) a₀)) ?_
    rw [← hmul]
    exact L.mul_mem (L.pow_mem hy _)
      (monomial_mem_closure_of_apply_eq_zero s hkl hCL hz hzinv Finsupp.erase_same)
  · rw [Algebra.smul_def]
    exact L.mul_mem (algebraMap_mem_closure_of_pairCoefficientAlgebra_le s k l hCL r) hxL

private theorem one_exchange_inf_le [DecidableEq K] (h : s.IsMutation k t) (hkl : k ≠ l) :
    let C := (s.pairCoefficientAlgebra k l).toSubring
    let x := (s.chart.monomial (single (row k) 1) : B)
    let z := (s.chart.monomial (single (row l) 1) : B)
    let zinv := (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B)
    let P := Subring.closure (insert x (insert z (C : Set B)))
    let S := Subring.closure (insert (s.exchangeElement k) (P : Set B))
    (s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ).toSubring ≤
      Subring.closure (insert zinv (S : Set B)) := by
  dsimp only
  set C := (s.pairCoefficientAlgebra k l).toSubring
  set x := (s.chart.monomial (single (row k) 1) : B)
  set z := (s.chart.monomial (single (row l) 1) : B)
  set zinv := (((s.chart.monomial (single (row l) 1))⁻¹ : Bˣ) : B)
  set P := Subring.closure (insert x (insert z (C : Set B)))
  set S := Subring.closure (insert (s.exchangeElement k) (P : Set B))
  set L := Subring.closure (insert zinv (S : Set B))
  have hPL : P ≤ L := fun _ ha ↦ Subring.subset_closure
    (Set.mem_insert_of_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ ha)))
  have hCL : C ≤ L := fun _ ha ↦
    hPL (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)))
  have hxL : x ∈ L := hPL (Subring.subset_closure (Set.mem_insert _ _))
  have hzL : z ∈ L := hPL (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hyL : s.exchangeElement k ∈ L :=
    Subring.subset_closure (Set.mem_insert_of_mem _ (Subring.subset_closure (Set.mem_insert _ _)))
  have hzinvL : zinv ∈ L := Subring.subset_closure (Set.mem_insert _ _)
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
  · exact mem_closure_of_mem_grade_nonneg s hkl hCL hxL hzL hzinvL hm (hf m)
  · exact mem_closure_of_mem_adjacent_grade_neg h hkl hCL hyL hzL hzinvL (not_le.mp hm) (htf m)

private theorem pairHalfspace_toSubring_le_closure (s : Seed c row u B) {k l : K} (hkl : k ≠ l) :
    (s.chart.subalgebra (pairHalfspace (row k) (row l))).toSubring ≤
      Subring.closure (insert (s.chart.monomial (single (row l) 1) : B)
        ((s.pairCoefficientAlgebra k l).toSubring : Set B)) := by
  rw [s.chart.subalgebra_pairHalfspace_eq_adjoin s.isAlt (row.injective.ne hkl),
    ← s.pairCoefficientAlgebra_eq_subalgebra_pairLattice k l, Algebra.adjoin_eq_ring_closure]
  refine Subring.closure_mono ?_
  rintro _ (⟨r, rfl⟩ | rfl | ha)
  · exact Set.mem_insert_of_mem _ ((s.pairCoefficientAlgebra k l).algebraMap_mem r)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ha

private theorem exchangeElement_mul_coordinate_mem_closure_of_matrix_row_pos
    (s : Seed c row u B) (hp : 0 < s.state.exchange.matrix (row i) j) :
    s.exchangeElement j * (s.chart.monomial (single (row j) 1) : B) ∈
      Subring.closure (insert (s.chart.monomial (single (row i) 1) : B)
        ((s.pairCoefficientAlgebra i j).toSubring : Set B)) := by
  have hji : j ≠ i :=
    s.state.ne_of_dividedColumn_row_ne_zero ((s.state.dividedColumn_pos_iff j (row i)).mpr hp).ne'
  rw [s.pairCoefficientAlgebra_comm i j]
  refine pairHalfspace_toSubring_le_closure s hji ?_
  rw [s.exchangeElement_def, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun l _ ↦ ?_
  rw [smul_mul_assoc, s.chart.val_monomial_mul]
  refine Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (s.chart.monomial_mem_subalgebra ?_) _) _
  have hp' := (s.state.dividedColumn_pos_iff j (row i)).mpr hp
  have hnonneg : 0 ≤ s.state.exchangeExponent j l (row i) := by
    rw [s.state.exchangeExponent_apply_of_ne j l (row.injective.ne hji.symm),
      posPart_eq_self.mpr hp'.le, negPart_eq_zero.mpr hp'.le]
    positivity
  simpa [mem_pairHalfspace, row.injective.ne hji.symm] using hnonneg

private theorem exists_mul_eq_mul_of_mem_closure {H : Subring B} (sSet : Set B) (z : B)
    (hs : ∀ g ∈ sSet, ∃ b ∈ H, g * z = z * b) :
    ∀ a ∈ Subring.closure sSet, ∃ b ∈ H, a * z = z * b := by
  let R₀ : Subring B :=
    { carrier := {a | ∃ b ∈ H, a * z = z * b}
      zero_mem' := ⟨0, H.zero_mem, by simp⟩
      one_mem' := ⟨1, H.one_mem, by simp⟩
      add_mem' := fun ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
        ⟨b₁ + b₂, H.add_mem hb₁ hb₂, by rw [add_mul, h₁, h₂, mul_add]⟩
      neg_mem' := fun ⟨b, hb, h⟩ ↦ ⟨-b, H.neg_mem hb, by rw [neg_mul, h, mul_neg]⟩
      mul_mem' := fun ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
        ⟨b₁ * b₂, H.mul_mem hb₁ hb₂, by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]⟩ }
  have hle : Subring.closure sSet ≤ R₀ := Subring.closure_le.mpr hs
  exact fun a ha ↦ hle ha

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
    ((s.pairCoefficientAlgebra i j).toSubring)ˣ where
  val := ⟨(r : R) • (s.chart.monomial a : B), (s.pairCoefficientAlgebra i j).smul_mem
    (s.pairCoefficientAlgebra_eq_subalgebra_pairLattice i j ▸
      s.chart.monomial_mem_subalgebra ha) _⟩
  inv := ⟨((r⁻¹ : Rˣ) : R) • (((s.chart.monomial a)⁻¹ : Bˣ) : B),
    (s.pairCoefficientAlgebra i j).smul_mem (by
      rw [s.chart.monomial_inv s.isAlt, s.pairCoefficientAlgebra_eq_subalgebra_pairLattice]
      exact s.chart.monomial_mem_subalgebra (neg_mem ha)) _⟩
  val_inv := Subtype.ext <| by
    simp only [Subring.coe_mul, Algebra.smul_def]
    rw [mul_assoc, ← mul_assoc (s.chart.monomial a : B), ← Algebra.commutes, mul_assoc,
      Units.mul_inv, mul_one, ← map_mul, Units.mul_inv, map_one]
    rfl
  inv_val := Subtype.ext <| by
    simp only [Subring.coe_mul, Algebra.smul_def]
    rw [mul_assoc, ← mul_assoc _ (algebraMap R B _), ← Algebra.commutes, mul_assoc,
      Units.inv_mul, mul_one, ← map_mul, Units.inv_mul, map_one]
    rfl

private theorem sum_inv_mul_coordinate_mul_exchangeTerm_mem_closure
    (s : Seed c row u B) (hp : 0 < s.state.exchange.matrix (row i) j) :
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    ∑ l ∈ Finset.range (s.state.polynomial i).degree,
        (((z⁻¹ : Bˣ) : B) * ((x : B) * (c.toScalar ((s.state.polynomial i).coeff l) •
          (s.chart.monomial (s.state.exchangeExponent i l) : B)))) ∈
      Subring.closure (insert (z : B) ((s.pairCoefficientAlgebra i j).toSubring : Set B)) := by
  have hp' := (s.state.dividedColumn_pos_iff j (row i)).mpr hp
  have hij : i ≠ j := (s.state.ne_of_dividedColumn_row_ne_zero hp'.ne').symm
  have hneg : s.state.dividedColumn i (row j) < 0 := (s.state.dividedColumn_row_pos_iff j i).mp hp'
  refine Subring.sum_mem _ fun l hl ↦ pairHalfspace_toSubring_le_closure s hij ?_
  rw [Finset.mem_range] at hl
  rw [mul_smul_comm, mul_smul_comm, s.chart.val_monomial_mul, mul_smul_comm,
    s.chart.monomial_inv s.isAlt, s.chart.val_monomial_mul, smul_smul, smul_smul]
  refine Subalgebra.smul_mem _ (s.chart.monomial_mem_subalgebra (mem_pairHalfspace.mpr ?_)) _
  have h1 : (1 : ℤ) ≤ (((s.state.polynomial i).degree - l : ℕ) : ℤ) *
      (s.state.dividedColumn i (row j))⁻ := by
    rw [negPart_eq_neg.mpr hneg.le]
    exact Int.add_one_le_of_lt
      (mul_pos (Int.natCast_pos.mpr (Nat.sub_pos_of_lt hl)) (neg_pos.mpr hneg))
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply,
    row.injective.ne hij, row.injective.ne hij.symm, ↓reduceIte,
    s.state.exchangeExponent_apply_row_self, s.state.exchangeExponent_apply_of_ne i l
      (row.injective.ne hij.symm),
    posPart_eq_zero.mpr hneg.le, mul_zero, zero_add]
  exact ⟨by ring, by omega⟩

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
  have hij : i ≠ j := (s.state.ne_of_dividedColumn_row_ne_zero hp'.ne').symm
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
    simp only [lead, pairCoefficientAlgebraUnit, u_coeff, mul_smul_comm, s.chart.val_monomial_mul,
      smul_smul, Units.val_mul, IsUnit.unit_spec, x, r]
  rw [hlead_eq]
  exact C.coe_unit_add_mul_mem_unitConstantTerms hz lead
    (sum_inv_mul_coordinate_mul_exchangeTerm_mem_closure s hp)

private theorem isConj_pairSubring_P (s : Seed c row u B) (i j : K) :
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
  refine ⟨exists_mul_eq_mul_of_mem_closure _ _ ?_, exists_mul_eq_mul_of_mem_closure _ _ ?_⟩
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
    · have ha' : _ ∈ s.pairCoefficientAlgebra i j := ha
      rw [s.pairCoefficientAlgebra_comm] at ha'
      obtain ⟨b, hb, hbx⟩ := exists_mul_coordinate_eq_coordinate_mul s j i _ ha'
      have hb' : b ∈ s.pairCoefficientAlgebra i j :=
        (s.pairCoefficientAlgebra_comm i j) ▸ (hb : b ∈ s.pairCoefficientAlgebra j i)
      exact ⟨b, hCP hb', hbx⟩

private theorem isConj_pairSubring_extension (s : Seed c row u B)
    (P : Subring B) (hCP : (s.pairCoefficientAlgebra i j).toSubring ≤ P)
    (y : B) {z : B}
    (hP : ∀ a ∈ P, ∃ b ∈ P, a * z = z * b)
    (hmul : ∃ r : R, y * z = r • (z * y)) :
    let S := Subring.closure (insert y (P : Set B))
    ∀ a ∈ S, ∃ b ∈ S, a * z = z * b := by
  dsimp only
  set S := Subring.closure (insert y (P : Set B))
  have hPS : P ≤ S := fun _ ha ↦ Subring.subset_closure (Set.mem_insert_of_mem _ ha)
  refine exists_mul_eq_mul_of_mem_closure _ _ ?_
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
  refine sup_le ?_ ?_ <;> refine Subring.closure_le.mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
  · exact s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)
  · exact Subring.closure_le.mpr (Set.insert_subset_iff.mpr
      ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl), Set.insert_subset_iff.mpr
        ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl),
          s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j⟩⟩)
  · exact s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl)
  · exact Subring.closure_le.mpr (Set.insert_subset_iff.mpr
      ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl), Set.insert_subset_iff.mpr
        ⟨s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl),
          s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j⟩⟩)

/-- When the matrix entry at `(row i, j)` is positive, the intersection of the initial chart
and its two adjacent charts in directions `i` and `j` is the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hp : 0 < s.state.exchange.matrix (row i) j) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hne : i ≠ j := (s.state.ne_of_dividedColumn_row_ne_zero
    ((s.state.dividedColumn_pos_iff j (row i)).mpr hp).ne').symm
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
  obtain ⟨hzP, hxP⟩ := isConj_pairSubring_P s i j
  have hCP : C ≤ P := fun _ ha ↦
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))
  have hring := Subring.inf_closure_insert_inv_eq_of_interacting_exchange C x z
    (s.exchangeElement i) (s.exchangeElement j) hz hx hxz
    (coordinate_mul_exchangeElement_mem_unitConstantTerms_of_matrix_row_pos s hp hz)
    (exchangeElement_mul_coordinate_mem_closure_of_matrix_row_pos s hp)
    (isConj_pairSubring_extension s P hCP _ hzP (exists_smul_exchangeElement_mul_coordinate hi hne))
    (isConj_pairSubring_extension s P hCP _ hxP
      (exists_smul_exchangeElement_mul_coordinate hj hne.symm))
  have h1 := one_exchange_inf_le hi hne
  have h2 := one_exchange_inf_le hj hne.symm
  dsimp only at h1 h2
  rw [show Subring.closure (insert (s.exchangeElement j) (Subring.closure (insert (z : B)
      (insert (x : B) ((s.pairCoefficientAlgebra j i).toSubring : Set B))) : Set B)) =
      Subring.closure (insert (s.exchangeElement j) (P : Set B)) by
    simp only [P, C, s.pairCoefficientAlgebra_comm j i, Set.insert_comm (z : B) (x : B)]] at h2
  intro b hb
  exact pairExchange_sup_le_pairExchangeAlgebra s i j
    (hring ▸ ⟨h1 ⟨hb.1.1, hb.1.2⟩, h2 ⟨hb.1.1, hb.2⟩⟩)

private theorem pairCoefficientAlgebra_op (s : Seed c row u B) (i j : K) :
    s.op.pairCoefficientAlgebra i j = (s.pairCoefficientAlgebra i j).op := by
  rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice,
    pairCoefficientAlgebra_eq_subalgebra_pairLattice, BasedChart.subalgebra_eq_adjoin,
    BasedChart.subalgebra_eq_adjoin, Subalgebra.op_adjoin]
  congr 1
  ext b
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    apply MulOpposite.unop_injective
    simpa using h

private theorem pairExchangeAlgebra_op (s : Seed c row u B) (i j : K) :
    s.op.pairExchangeAlgebra i j = (s.pairExchangeAlgebra i j).op := by
  rw [pairExchangeAlgebra_def, pairExchangeAlgebra_def, Subalgebra.op_adjoin,
    pairCoefficientAlgebra_op]
  congr 1
  ext b
  simp only [Set.mem_preimage, Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff,
    Set.mem_singleton_iff, op_monomial, exchangeElement_op, Units.coe_opEquiv_symm,
    MulOpposite.unop_op]
  constructor
  · rintro (h | rfl | rfl | rfl | rfl)
    · exact Or.inl h
    · simp
    · simp
    · simp
    · simp
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (MulOpposite.unop_injective (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inl (MulOpposite.unop_injective (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (MulOpposite.unop_injective (by simpa using h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (MulOpposite.unop_injective (by simpa using h)))))

/-- When the matrix entry at `(row i, j)` is negative, the intersection of the initial chart
and its two adjacent charts in directions `i` and `j` is the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_neg [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hn : s.state.exchange.matrix (row i) j < 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hp : 0 < s.op.state.exchange.matrix (row i) j := by simpa using neg_pos.mpr hn
  have hop := chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos hi.op hj.op hp
  simp only [chartAlgebra_op, IsMutation.chartAlgebra_opTarget, pairExchangeAlgebra_op] at hop
  ext b
  simpa using SetLike.ext_iff.mp hop (MulOpposite.op b)

/-- When the matrix entry at `(row i, j)` is nonzero, the intersection of the initial chart
and its two adjacent charts in directions `i` and `j` is the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_ne_zero [DecidableEq K]
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_neg hi hj hn
  · exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_pos hi hj hp

end Ring

section Gauge

variable {𝕂 𝕂' R I K B : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  [CommSemiring R] [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} {row : K ↪ I} {u : Rˣ}

private theorem GaugeEquivalent.pairExchangeAlgebra_le
    {s : Seed c row u B} {t : Seed c' row u B} (h : GaugeEquivalent s t) (i j : K) :
    t.pairExchangeAlgebra i j ≤ s.pairExchangeAlgebra i j := by
  obtain ⟨χ, _, hM, _⟩ := h.exists_rescaling
  refine (t.pairExchangeAlgebra_le_iff i j _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice, BasedChart.subalgebra_eq_adjoin,
      Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [hM, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def]
    exact (s.pairExchangeAlgebra i j).smul_mem
      (s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j
        (s.pairCoefficientAlgebra_eq_subalgebra_pairLattice i j ▸
          s.chart.monomial_mem_subalgebra ha)) _
  · rw [hM, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def]
    exact (s.pairExchangeAlgebra i j).smul_mem
      (s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl)) _
  · rw [hM, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def]
    exact (s.pairExchangeAlgebra i j).smul_mem
      (s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl)) _
  · obtain ⟨d, hd⟩ := h.exists_exchangeElement_eq_smul i
    exact hd ▸ (s.pairExchangeAlgebra i j).smul_mem
      (s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)) _
  · obtain ⟨d, hd⟩ := h.exists_exchangeElement_eq_smul j
    exact hd ▸ (s.pairExchangeAlgebra i j).smul_mem
      (s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl)) _

private theorem GaugeEquivalent.pairExchangeAlgebra_eq
    {s : Seed c row u B} {t : Seed c' row u B} (h : GaugeEquivalent s t) (i j : K) :
    t.pairExchangeAlgebra i j = s.pairExchangeAlgebra i j :=
  le_antisymm (h.pairExchangeAlgebra_le i j) (h.symm.pairExchangeAlgebra_le i j)

end Gauge

section DivisionRing

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private theorem IsMutation.pairExchangeAlgebra_le_of_matrix_row_pos_trivial
    {s t : Seed (CoefficientSystem.trivial R) row u D} {i j : K}
    (hi : s.IsMutation i t) (hp : 0 < s.state.exchange.matrix (row i) j) :
    t.pairExchangeAlgebra i j ≤ s.pairExchangeAlgebra i j := by
  have hne : i ≠ j :=
    (s.state.ne_of_dividedColumn_row_ne_zero
      ((s.state.dividedColumn_pos_iff j (row i)).mpr hp).ne').symm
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
  have hne : i ≠ j :=
    (s.state.ne_of_dividedColumn_row_ne_zero
      ((s.state.dividedColumn_pos_iff j (row i)).mpr hp).ne').symm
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
      simpa [hi.state_eq] using hp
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
      simpa [hi₁.state_eq] using neg_pos.mpr hn
    exact (hi₁.symm.pairExchangeAlgebra_eq_of_matrix_row_pos_trivial hp').symm
  · exact hi₁.pairExchangeAlgebra_eq_of_matrix_row_pos_trivial (by simpa using hp)

/-- For an interacting pair, the two-exchange algebra lies in the doubly mutated chart. -/
theorem IsMutation.pairExchangeAlgebra_le_chartAlgebra_of_matrix_row_ne_zero
    {s t w : Seed c row u D} {i j : K} (hi : s.IsMutation i t) (hj : t.IsMutation j w)
    (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.pairExchangeAlgebra i j ≤ w.chartAlgebra Set.univ := by
  rw [← hi.pairExchangeAlgebra_eq_of_matrix_row_ne_zero hne, t.pairExchangeAlgebra_comm i j]
  exact hj.pairExchangeAlgebra_le_chartAlgebra

/-- The three-chart inclusion for two interacting directions over a division ring. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_matrix_row_ne_zero
    {s t v w : Seed c row u D} {i j : K} (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hj' : t.IsMutation j w) (hne : s.state.exchange.matrix (row i) j ≠ 0) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  rw [chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_matrix_row_ne_zero hi hj hne]
  exact hi.pairExchangeAlgebra_le_chartAlgebra_of_matrix_row_ne_zero hj' hne

end DivisionRing

end TauCeti.Seed
