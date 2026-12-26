/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HillmanGrassl.Inverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.ReversePlanePartition
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The Hillman–Grassl correspondence

The Hillman–Grassl map is a bijection from the reverse plane partitions of a Young diagram `μ` onto
the functions `a` from the cells of `μ` to the natural numbers. Its inverse inserts the cells `u` of
`μ`, each `a u` times, into the zero filling, columns from right to left and, within a column, from
top to bottom.

Injectivity comes from the inverse construction, which recovers every reverse plane partition from
its image. Surjectivity is obtained here by counting. The map turns the size into
`∑ u, a u * h u`, where `h u` is the hook length of `u`, and for every `n` there are as many reverse
plane partitions of size `n` as functions `a` with `∑ u, a u * h u = n`, because both numbers have
the generating function `∏ u, (1 - q ^ h u)⁻¹`. For the reverse plane partitions this is the hook
generating function, whose proof in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.ReversePlanePartition` goes through Schur
functions and does not use the Hillman–Grassl map.

## Main definitions

* `TauCeti.ReversePlanePartition.hillmanGrasslEquiv`: the correspondence as an equivalence.

## Main results

* `TauCeti.ReversePlanePartition.hillmanGrassl_bijective`: the Hillman–Grassl map is a bijection.
* `TauCeti.ReversePlanePartition.coe_hillmanGrasslEquiv_symm`: its inverse is the insertion
  procedure `TauCeti.ReversePlanePartition.hillmanGrasslInv`.
* `TauCeti.ReversePlanePartition.exists_hgStep_eq`: inserting a cell that may be recorded before
  those of `ρ` gives a reverse plane partition, whose first step leaves `ρ` and records that cell.

## References

* A. P. Hillman and R. M. Grassl, *Reverse plane partitions and tableau hook numbers*,
  J. Combin. Theory Ser. A 21 (1976), 216–221.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 7.22.1 and the construction after it.
* A. H. Morales, I. Pak and G. Panova, *Hook formulas for skew shapes I. q-analogues and
  bijections*, J. Combin. Theory Ser. A 154 (2018), 350–405, §5.1.
-/

public section

namespace TauCeti

namespace ReversePlanePartition

variable {μ : YoungDiagram}

/-- For every `n` there are as many reverse plane partitions of shape `μ` and size `n` as functions
`a` on the cells of `μ` with `∑ u, a u * h u = n`, where `h u` is the hook length of `u`. -/
private theorem natCard_size_eq_natCard_weight (μ : YoungDiagram) (n : ℕ) :
    Nat.card {π : ReversePlanePartition μ // π.size = n} =
      Nat.card {a : μ.cells →₀ ℕ // Finsupp.weight (fun u => μ.hookLength u.val) a = n} := by
  have h₁ := μ.powerSeriesMk_natCard_reversePlanePartition_mul_prod_hookLength ℤ
  have h₂ := PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow (R := ℤ)
    (d := fun u : μ.cells => μ.hookLength u.val) fun u => (μ.hookLength_pos u.val).ne'
  rw [Finset.prod_coe_sort μ.cells fun c => 1 - PowerSeries.X ^ μ.hookLength c] at h₂
  simpa using congrArg (PowerSeries.coeff n)
    (left_inv_eq_right_inv h₁ ((mul_comm _ _).trans h₂))

/-- **The Hillman–Grassl correspondence**: the Hillman–Grassl map is a bijection from the reverse
plane partitions of shape `μ` onto the functions from the cells of `μ` to the natural numbers. -/
theorem hillmanGrassl_bijective : Function.Bijective (hillmanGrassl (μ := μ)) := by
  refine ⟨hillmanGrassl_injective, fun a => ?_⟩
  let w := Finsupp.weight (R := ℕ) fun u : μ.cells => μ.hookLength u.val
  have hw (π : ReversePlanePartition μ) :
      w (Finsupp.equivFunOnFinite.symm π.hillmanGrassl) = π.size := by
    simp [w, Finsupp.weight_eq_sum, size_eq_sum_hillmanGrassl]
  let n := w (Finsupp.equivFunOnFinite.symm a)
  -- the map on the reverse plane partitions of size `n`, a finite set
  let F (π : {π : ReversePlanePartition μ // π.size = n}) : {b : μ.cells →₀ ℕ // w b = n} :=
    ⟨Finsupp.equivFunOnFinite.symm π.val.hillmanGrassl, (hw _).trans π.property⟩
  have hF : Function.Injective F := fun π ρ h => Subtype.ext <| hillmanGrassl_injective <|
    Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val h)
  have := (Finsupp.finite_of_nat_weight_eq (fun u : μ.cells => μ.hookLength u.val)
    (fun u => (μ.hookLength_pos u.val).ne') n).to_subtype
  obtain ⟨π, hπ⟩ := (hF.bijective_of_nat_card_le (natCard_size_eq_natCard_weight μ n).ge).2
    ⟨Finsupp.equivFunOnFinite.symm a, rfl⟩
  exact ⟨π.val, Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val hπ)⟩

/-- The Hillman–Grassl correspondence as an equivalence, with inverse `hillmanGrasslInv`. -/
noncomputable def hillmanGrasslEquiv (μ : YoungDiagram) :
    ReversePlanePartition μ ≃ (μ.cells → ℕ) :=
  Equiv.ofBijective hillmanGrassl hillmanGrassl_bijective

@[simp] theorem hillmanGrasslEquiv_apply (π : ReversePlanePartition μ) :
    hillmanGrasslEquiv μ π = π.hillmanGrassl := (rfl)

@[simp] theorem hillmanGrassl_hillmanGrasslEquiv_symm (a : μ.cells → ℕ) :
    ((hillmanGrasslEquiv μ).symm a).hillmanGrassl = a :=
  (hillmanGrasslEquiv μ).apply_symm_apply a

@[simp] theorem hillmanGrasslEquiv_symm_hillmanGrassl (π : ReversePlanePartition μ) :
    (hillmanGrasslEquiv μ).symm π.hillmanGrassl = π :=
  (hillmanGrasslEquiv μ).symm_apply_apply π

/-- Inserting the cells `u` of `μ`, each `a u` times, gives the reverse plane partition with image
`a`. -/
@[simp] theorem coe_hillmanGrasslEquiv_symm (a : μ.cells → ℕ) :
    ⇑((hillmanGrasslEquiv μ).symm a) = hillmanGrasslInv a := by
  rw [← hillmanGrasslInv_hillmanGrassl, hillmanGrassl_hillmanGrasslEquiv_symm]

/-- Let `u` be a cell of `μ` such that no cell recorded for `ρ` lies in a column to the left of `u`,
or in the column of `u` below `u`. Then inserting `u` into `ρ` gives a nonzero reverse plane
partition, and its first step leaves `ρ` and records `u`. -/
theorem exists_hgStep_eq (ρ : ReversePlanePartition μ) {u : ℕ × ℕ} (hu : u ∈ μ)
    (h : ∀ v ∈ ρ.hgRecord, u.2 < v.2 ∨ u.2 = v.2 ∧ v.1 ≤ u.1) :
    ∃ π : ReversePlanePartition μ, ⇑π = μ.hgInsert ρ u ∧ π ≠ 0 ∧ π.hgStep = ρ ∧ π.hgCell = u := by
  obtain ⟨π, hπ⟩ := hillmanGrassl_bijective.2
    (ρ.hillmanGrassl + Pi.single ⟨u, (YoungDiagram.mem_cells u).mpr hu⟩ 1)
  have hr : π.hgRecord = u :: ρ.hgRecord := by
    refine hgRecord_eq_of_pairwise (List.pairwise_cons.mpr ⟨h, ρ.pairwise_hgRecord⟩)
      (List.forall_mem_cons.mpr ⟨hu, fun _ => mem_of_mem_hgRecord⟩) fun v => ?_
    rw [hπ]
    simp only [List.count_cons, Pi.add_apply, Pi.single_apply, hillmanGrassl_apply,
      Subtype.ext_iff, beq_iff_eq, eq_comm (a := v.val)]
  have h0 : π ≠ 0 := by rintro rfl; simp at hr
  rw [hgRecord_of_ne_zero h0, List.cons.injEq] at hr
  have hs : π.hgStep = ρ := hillmanGrassl_injective <| by
    ext v; rw [hillmanGrassl_apply, hr.2, hillmanGrassl_apply]
  exact ⟨π, by rw [← hs, ← hr.1, hgInsert_hgStep h0], h0, hs, hr.1⟩

end ReversePlanePartition

end TauCeti
