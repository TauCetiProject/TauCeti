/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Equidistribution.Linear
public import TauCeti.NumberTheory.Equidistribution.VanDerCorput
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Group.PolynomialSequence
import TauCeti.Analysis.Fourier.Monomial

/-!
# Weyl's polynomial equidistribution theorem

Equidistribution and total equidistribution for Haar probability (on `ℕ` and `ℤ`) of polynomial
sequences `n ↦ ∑ j ∈ range (s + 1), n ^ j • α j` in `UnitAddTorus d`: `TauCeti.weyl_polynomial`,
`TauCeti.weyl_polynomial_unitAddCircle`,
`TauCeti.asympEquidistributed_poly_comp_affine_unitAddCircle`,
`TauCeti.polynomial_equidistribution_tfae`, `TauCeti.polynomial_equidistribution_iff`,
`TauCeti.polynomial_total_equidistribution_iff`, and
`TauCeti.polynomial_total_equidistributionInt_iff`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, §1.1.1 (Cor. 1.1.9, Ex. 1.1.5–1.1.6).
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

/-- **Weyl's polynomial equidistribution theorem**: if `s ≥ 1` and `TorusIrrational (α s)`, then
`n ↦ ∑ j ∈ range (s + 1), n ^ j • α j` is Haar-equidistributed on `UnitAddTorus d`. -/
theorem weyl_polynomial {d : Type*} [Fintype d] (s : ℕ) (hs : 1 ≤ s) (α : ℕ → UnitAddTorus d)
    (hα : TorusIrrational (α s)) :
    AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
      (volume : Measure (UnitAddTorus d)).toProbabilityMeasure := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs; clear hs
  induction m generalizing α with
  | zero =>
    rw [(funext fun n ↦ by simp [sum_range_succ, add_comm] :
      (fun n : ℕ ↦ ∑ j ∈ range 2, n ^ j • α j) = fun n : ℕ ↦ n • α 1 + α 0)]
    exact (((α 1).linear_equidistribution_tfae (α 0)).out 3 1).mp hα
  | succ m ih =>
    refine vanDerCorput_difference fun h hh ↦ ?_
    let β := fun r ↦ ∑ j ∈ Ico (r + 1) (m + 3), (h ^ (j - r) * j.choose r) • α j
    have hdiff : (fun n : ℕ ↦
        (∑ j ∈ range (m + 3), (n + h) ^ j • α j) - ∑ j ∈ range (m + 3), n ^ j • α j) =
        fun n : ℕ ↦ ∑ r ∈ range (m + 2), n ^ r • β r :=
      funext fun n ↦ by simpa [fwdDiff] using fwdDiff_sum_range_pow_nsmul (m + 2) h α n
    rw [hdiff]
    exact ih β ((by simp [β, Nat.choose_succ_self_right] : β (m + 1) = (h * (m + 2)) • α (m + 2))
      ▸ hα.nsmul (Nat.mul_ne_zero hh.ne' (Nat.succ_ne_zero _)))

/-- **Weyl's polynomial equidistribution theorem on `UnitAddCircle`**: if `s ≥ 1` and `c s` has
infinite additive order, then `n ↦ ∑ j ∈ range (s + 1), n ^ j • c j` is Haar-equidistributed. -/
theorem weyl_polynomial_unitAddCircle (s : ℕ) (hs : 1 ≤ s) (c : ℕ → UnitAddCircle)
    (hc : addOrderOf (c s) = 0) :
    AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • c j)
      AddCircle.haarAddCircle.toProbabilityMeasure := by
  simpa [Fintype.sum_unique] using
    (asympEquidistributed_volume_iff_forall_pairing.mp (weyl_polynomial (d := Unit) s hs
      (fun j _ ↦ c j) (torusIrrational_unique_iff.mpr hc))) (fun _ ↦ 1) (by simp [funext_iff])

/-- 1D polynomial sequences with an infinite-order non-constant coefficient are equidistributed
for Haar probability on `UnitAddCircle` along every affine progression `Q * n + R` (`Q ≠ 0`). -/
theorem asympEquidistributed_poly_comp_affine_unitAddCircle {s : ℕ} (c : ℕ → UnitAddCircle)
    (hex : ∃ j ∈ Icc 1 s, addOrderOf (c j) = 0) {Q : ℤ} (hQ : Q ≠ 0) (R : ℤ) :
    AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), (Q * (n : ℤ) + R) ^ j • c j)
      AddCircle.haarAddCircle.toProbabilityMeasure := by
  let S : Finset ℕ := (Icc 1 s).filter (fun j ↦ addOrderOf (c j) = 0)
  have hSne : S.Nonempty := let ⟨j, hj, h0⟩ := hex; ⟨j, mem_filter.mpr ⟨hj, h0⟩⟩
  set j₀ : ℕ := S.max' hSne; have hj₀_mem := mem_filter.mp (max'_mem S hSne)
  have hj₀_ge : 1 ≤ j₀ := (mem_Icc.mp hj₀_mem.1).1
  have hfin : IsOfFinAddOrder (fun j : Ioc j₀ s ↦ c j.val) :=
    IsOfFinAddOrder.pi fun j ↦ addOrderOf_pos_iff.mp <| Nat.pos_of_ne_zero fun h0 ↦
      not_le_of_gt (mem_Ioc.mp j.property).1 <| le_max' S j.val <| mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp j.property).1; omega, (mem_Ioc.mp j.property).2⟩, h0⟩
  obtain ⟨D, hDpos, hD⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine asympEquidistributed_of_forall_mod hDpos fun r _ ↦ ?_
  obtain ⟨γ, hγ_lead, hγ_eq⟩ :=
    exists_sum_range_mul_add_pow_zsmul_eq_of_forall_zsmul_eq_zero hj₀_ge (mem_Icc.mp hj₀_mem.1).2 c
      (q := Q * (D : ℤ)) (fun j hj ↦ by
        have hDj : D • c j = 0 := congrFun hD ⟨j, hj⟩
        rw [mul_zsmul, natCast_zsmul, hDj, smul_zero]) (Q * (r : ℤ) + R)
  rw [(funext fun n ↦ by
    have heq : Q * ((D * n + r : ℕ) : ℤ) + R = (Q * (D : ℤ)) * (n : ℤ) + (Q * (r : ℤ) + R) := by
      push_cast; ring
    simp_rw [heq, hγ_eq (n : ℤ), ← Int.natCast_pow, natCast_zsmul] :
    (fun n : ℕ ↦ ∑ j ∈ range (s + 1), (Q * ((D * n + r : ℕ) : ℤ) + R) ^ j • c j) =
      fun n : ℕ ↦ ∑ t ∈ range (j₀ + 1), n ^ t • γ t)]
  exact weyl_polynomial_unitAddCircle j₀ hj₀_ge γ <| by
    rw [hγ_lead, ← torusIrrational_unique_iff (d := Unit) (α := fun _ ↦ (Q * (D : ℤ)) ^ j₀ • c j₀)]
    exact ((torusIrrational_unique_iff (d := Unit) (α := fun _ ↦ c j₀)).mpr hj₀_mem.2).zsmul
      (pow_ne_zero j₀ (mul_ne_zero hQ (Int.natCast_ne_zero.mpr hDpos.ne')))

/-- Sufficient condition for total two-sided equidistribution of a polynomial sequence for Haar
probability on `UnitAddTorus d`. -/
private theorem totallyAsympEquidistributedInt_poly_of_forall_exists_addOrderOf_eq_zero
    {d : Type*} [Fintype d] (s : ℕ) (α : ℕ → UnitAddTorus d)
    (h6 : ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, addOrderOf (∑ i, k i • α j i) = 0) :
    TotallyAsympEquidistributedInt (fun n : ℤ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
      (volume : Measure (UnitAddTorus d)).toProbabilityMeasure :=
  totallyAsympEquidistributedInt_iff_forall_affine.mpr fun Q hQ R ↦
    asympEquidistributed_volume_iff_forall_pairing.mpr fun k hk ↦ by
      simp_rw [(fun n : ℕ ↦ (by
        rw [← TauCeti.UnitAddTorus.pairing_apply, map_sum]
        simp_rw [map_zsmul, TauCeti.UnitAddTorus.pairing_apply] :
        ∑ i, k i • (∑ j ∈ range (s + 1), (Q * (n : ℤ) + R) ^ j • α j) i =
          ∑ j ∈ range (s + 1), (Q * (n : ℤ) + R) ^ j • ∑ i, k i • α j i))]
      exact asympEquidistributed_poly_comp_affine_unitAddCircle _ (h6 k hk) hQ R

/-- Necessary non-annihilation condition for equidistribution of a polynomial sequence for Haar
probability on `UnitAddTorus d`. -/
private theorem forall_exists_pairing_ne_zero_of_asympEquidistributed_poly
    {d : Type*} [Fintype d] (s : ℕ) (α : ℕ → UnitAddTorus d)
    (h1 : AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
      (volume : Measure (UnitAddTorus d)).toProbabilityMeasure) :
    ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, ∑ i, k i • α j i ≠ 0 := by
  intro k hk; by_contra hnone; push Not at hnone
  have hconst_term (n : ℕ) : UnitAddTorus.mFourier k (∑ j ∈ range (s + 1), n ^ j • α j) =
      UnitAddTorus.mFourier k (α 0) := by
    rw [UnitAddTorus.mFourier_eq_fourier_sum, UnitAddTorus.mFourier_eq_fourier_sum]; congr 1
    rw [← TauCeti.UnitAddTorus.pairing_apply,
      ← TauCeti.UnitAddTorus.pairing_apply (k := k) (α := α 0), map_sum, sum_range_succ', pow_zero,
      one_nsmul, sum_eq_zero fun j hj ↦ by
        rw [map_nsmul, TauCeti.UnitAddTorus.pairing_apply,
          hnone (j + 1) (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩), smul_zero],
      zero_add]
  exact not_asympEquidistributed_volume_of_mFourier_const hk
    (norm_ne_zero_iff.mp <| by rw [UnitAddTorus.norm_mFourier_apply k (α 0)]; exact one_ne_zero)
    hconst_term h1

/-- If no nonzero integer frequency annihilates all points of a finite family `α` over `S`, then
every nonzero frequency produces an infinite-order pairing at some `j ∈ S`. -/
private theorem forall_exists_addOrderOf_eq_zero_of_forall_exists_pairing_ne_zero {d ι : Type*}
    [Fintype d] (S : Finset ι) (α : ι → UnitAddTorus d)
    (h : ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ S, ∑ i, k i • α j i ≠ 0) :
    ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ S, addOrderOf (∑ i, k i • α j i) = 0 := by
  intro k hk; by_contra hfin; push Not at hfin
  have hpi : IsOfFinAddOrder (fun j : S ↦ ∑ i, k i • α j.val i) :=
    IsOfFinAddOrder.pi fun j ↦ addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero (hfin j.val j.property))
  obtain ⟨M, hMpos, hM⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hpi
  obtain ⟨j, hj, hne⟩ := h ((M : ℤ) • k) (smul_ne_zero (Int.natCast_ne_zero.mpr hMpos.ne') hk)
  refine hne ?_
  rw [← TauCeti.UnitAddTorus.pairing_apply, map_zsmul, AddMonoidHom.zsmul_apply,
    TauCeti.UnitAddTorus.pairing_apply, natCast_zsmul]
  exact congrFun hM ⟨j, hj⟩

/-- **Full equidistribution criterion for polynomial sequences on `UnitAddTorus d`**: equivalence
of equidistribution and total equidistribution for Haar probability on `UnitAddTorus d` (on `ℕ`
and `ℤ`), the condition that no single nonzero frequency annihilates every nonconstant coefficient
`α 1, …, α s`, and the condition that every nonzero integer frequency pairs to infinite additive
order with at least one nonconstant coefficient `α j` (`1 ≤ j ≤ s`). -/
theorem polynomial_equidistribution_tfae {d : Type*} [Fintype d] (s : ℕ) (α : ℕ → UnitAddTorus d) :
    List.TFAE [
      AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure,
      TotallyAsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure,
      AsympEquidistributedInt (fun n : ℤ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure,
      TotallyAsympEquidistributedInt (fun n : ℤ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure,
      ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, ∑ i, k i • α j i ≠ 0,
      ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, addOrderOf (∑ i, k i • α j i) = 0] := by
  have hcast (n : ℕ) :
      ∑ j ∈ range (s + 1), ((n : ℤ) ^ j) • α j = ∑ j ∈ range (s + 1), n ^ j • α j :=
    sum_congr rfl fun j _ ↦ by rw [← Int.natCast_pow, natCast_zsmul]
  tfae_have 6 → 4 := totallyAsympEquidistributedInt_poly_of_forall_exists_addOrderOf_eq_zero s α
  tfae_have 4 → 3 := TotallyAsympEquidistributedInt.asympEquidistributedInt
  tfae_have 4 → 2 := fun h ↦ by simpa only [hcast] using h.totallyAsympEquidistributed_natCast
  tfae_have 3 → 1 := fun h ↦ by simpa only [hcast] using h.natCast
  tfae_have 2 → 1 := TotallyAsympEquidistributed.asympEquidistributed
  tfae_have 1 → 5 := forall_exists_pairing_ne_zero_of_asympEquidistributed_poly s α
  tfae_have 5 → 6 := forall_exists_addOrderOf_eq_zero_of_forall_exists_pairing_ne_zero (Icc 1 s) α
  tfae_finish

/-- A polynomial sequence in `UnitAddTorus d` is Haar-equidistributed iff no nonzero frequency
annihilates all of `α 1, …, α s`. -/
theorem polynomial_equidistribution_iff {d : Type*} [Fintype d] (s : ℕ) (α : ℕ → UnitAddTorus d) :
    AsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, ∑ i, k i • α j i ≠ 0 :=
  (polynomial_equidistribution_tfae s α).out 1 5

/-- A polynomial sequence in `UnitAddTorus d` is totally Haar-equidistributed iff no nonzero
frequency annihilates all of `α 1, …, α s`. -/
theorem polynomial_total_equidistribution_iff {d : Type*} [Fintype d] (s : ℕ)
    (α : ℕ → UnitAddTorus d) :
    TotallyAsympEquidistributed (fun n : ℕ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, ∑ i, k i • α j i ≠ 0 :=
  (polynomial_equidistribution_tfae s α).out 2 5

/-- A doubly infinite polynomial sequence in `UnitAddTorus d` is totally two-sided equidistributed
for Haar probability on `UnitAddTorus d` iff no nonzero frequency annihilates all of
`α 1, …, α s`. -/
theorem polynomial_total_equidistributionInt_iff {d : Type*} [Fintype d] (s : ℕ)
    (α : ℕ → UnitAddTorus d) :
    TotallyAsympEquidistributedInt (fun n : ℤ ↦ ∑ j ∈ range (s + 1), n ^ j • α j)
        (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → ∃ j ∈ Icc 1 s, ∑ i, k i • α j i ≠ 0 :=
  (polynomial_equidistribution_tfae s α).out 4 5

end TauCeti
