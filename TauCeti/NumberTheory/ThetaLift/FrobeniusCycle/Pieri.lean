/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.PieriCone.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic

/-!
# Frobenius-cycle defects in Pieri coordinates

The cyclic step map turns the defect functionals on exponent vectors into the linear
inequalities defining the Pieri cone. The only extra term in the cyclic sum is at the
reference letter, where the power of `P` wraps around. This relates the exponent region used
for lattice counting to the region with a known proportion of each degree slab.

The identity is `New.FrobeniusCycle.defectWeight_dotProduct_permStep` in `lsernau/grh-lean`,
`grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean` at revision `72fead1`.
-/

public section

open Finset

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k : ℕ}

private theorem pow_prev_letter (T : FrobeniusCycle W R N) (i s : ZMod N) :
    (T.P : ℝ) ^ (1 + (s - 1 - i).val) = (T.P : ℝ) ^ (s - i).val +
      if s = i then (T.q : ℝ) - 1 else 0 := by
  let := T.neZero
  by_cases h : s = i
  · subst s
    have hval : 1 + (-1 : ZMod N).val = N := by
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => simp [ZMod.val_neg_one, Nat.add_comm]
    rw [ite_eq_left rfl, sub_self, ZMod.val_zero, pow_zero, q_def, Nat.cast_pow]
    rw [show i - 1 - i = -1 by abel, hval]
    ring
  · have hc : ((1 + (s - 1 - i).val : ℕ) : ZMod N) = s - i := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      abel
    have hl : 1 + (s - 1 - i).val < N := by
      have hb := ZMod.val_lt (s - 1 - i)
      by_contra! hn
      have he : 1 + (s - 1 - i).val = N := by omega
      rw [he, ZMod.natCast_self] at hc
      exact h (sub_eq_zero.mp hc.symm)
    rw [ite_eq_right h, add_zero, ← hc, ZMod.val_natCast_of_lt hl]

private theorem sum_cyclic_steps (T : FrobeniusCycle W R N) [NeZero N]
    (i : ZMod N) (z : ZMod N → ℝ) :
    (∑ s, (T.P : ℝ) ^ (s - i).val * ((T.P : ℝ) * z (s + 1) - z s)) =
      ((T.q : ℝ) - 1) * z i := by
  have hshift : (∑ s, (T.P : ℝ) ^ (1 + (s - i).val) * z (s + 1)) =
      ∑ s, ((T.P : ℝ) ^ (s - i).val + if s = i then (T.q : ℝ) - 1 else 0) * z s := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun s ↦ ?_
    have hs := T.pow_prev_letter i (s + 1)
    rw [add_sub_cancel_right] at hs
    exact congrArg (· * z (s + 1)) hs
  simp only [mul_sub, ← mul_assoc, ← pow_succ, Nat.add_comm _ 1, sum_sub_distrib, hshift,
    add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    add_sub_cancel_left]

/-- The defect of the step vector at a simple root is the difference of the two sides of
Pieri's inequality at that root and letter. The formula holds for any distinct pair of rows. -/
theorem defectWeight_dotProduct_pieriStepMap (T : FrobeniusCycle W R N) [NeZero N]
    {a a' : Fin k} (ha : a ≠ a') (i : ZMod N) (ν : Fin k × ZMod N → ℝ) :
    T.defectWeight a a' i ⬝ᵥ pieriStepMap T.isEven T.P 1 ν =
      if T.isEven i then (T.P : ℝ) * ν (a', i + 1) - ν (a, i)
      else ν (a', i) - (T.P : ℝ) * ν (a, i + 1) := by
  let β := pieriStepMap T.isEven T.P 1 ν
  let z (s : ZMod N) := ν (a', s) - ν (a, s)
  let q₁ := (T.q : ℝ) - 1
  have hq : q₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast T.one_lt_q.ne')
  have hβ (s : ZMod N) : β (T.posIndex a a' s, s) - β (T.negIndex a a' s, s) =
      (T.P : ℝ) * z (s + 1) - z s := by
    cases hs : T.isEven s <;> simp [β, z, hs] <;> ring
  have hterm (s : ZMod N) :
      (∑ b, T.defectWeight a a' i (b, s) * β (b, s)) =
        ((T.P : ℝ) ^ (s - i).val * ((T.P : ℝ) * z (s + 1) - z s) +
          if s = i then q₁ * β (T.posIndex a a' i, i) else 0) / q₁ := by
    classical
    have hne : T.posIndex a a' s ≠ T.negIndex a a' s := fun h ↦
      ha (T.negIndex_eq_posIndex_iff.mp h.symm)
    have hpair : (∑ b ∈ {T.posIndex a a' s, T.negIndex a a' s},
        T.defectWeight a a' i (b, s) * β (b, s)) =
          ∑ b, T.defectWeight a a' i (b, s) * β (b, s) := by
      refine sum_subset (subset_univ _) fun b _ hb ↦ ?_
      simp only [mem_insert, mem_singleton, not_or] at hb
      rw [T.defectWeight_of_ne hb.1 hb.2, zero_mul]
    rw [← hpair, sum_pair hne, T.defectWeight_posIndex, T.defectWeight_negIndex ha,
      T.pow_prev_letter, ← hβ]
    by_cases hs : s = i <;> simp [hs, q₁] <;> ring
  simp only [← show β = pieriStepMap T.isEven T.P 1 ν from rfl, dotProduct,
    Fintype.sum_prod_type_right, hterm, ← sum_div, sum_add_distrib, T.sum_cyclic_steps,
    sum_ite_eq', mem_univ, ite_true]
  rw [← mul_add, mul_div_cancel_left₀ _ hq]
  cases hi : T.isEven i <;> simp [β, z, hi]

/-- The region of nonpositive defects at all adjacent rows, expressed in exponent coordinates,
is the step-image of the Pieri cone. -/
theorem mem_image_pieriStepMap_pieriCone_iff (T : FrobeniusCycle W R N) [NeZero N]
    (β : Fin k × ZMod N → ℝ) :
    β ∈ pieriStepMap T.isEven T.P 1 '' pieriCone T.isEven T.P ↔
      ∀ (i : ZMod N) (a a' : Fin k), a.val + 1 = a'.val → T.defectWeight a a' i ⬝ᵥ β ≤ 0 := by
  have hstep (ν : Fin k × ZMod N → ℝ) :
      ν ∈ pieriCone T.isEven T.P ↔ ∀ (i : ZMod N) (a a' : Fin k),
        a.val + 1 = a'.val → T.defectWeight a a' i ⬝ᵥ pieriStepMap T.isEven T.P 1 ν ≤ 0 := by
    rw [mem_pieriCone]
    refine forall_congr' fun i ↦ forall_congr' fun a ↦ forall_congr' fun a' ↦
      imp_congr_right fun h ↦ ?_
    have hne : a ≠ a' := by rintro rfl; omega
    rw [T.defectWeight_dotProduct_pieriStepMap hne]
    cases T.isEven i <;> simp
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact (hstep ν).mp hν
  · intro h
    let f := pieriStepMap (k := k) T.isEven T.P 1
    have hP : (1 : ℝ) < T.P := by exact_mod_cast (show 1 < T.P by have := T.five_le_P; omega)
    have hu : IsUnit (LinearMap.det f) := isUnit_iff_ne_zero.mpr
      (det_pieriStepMap_ne_zero _ (by rw [abs_of_pos (zero_lt_one.trans hP)]; exact hP.ne') 1)
    obtain ⟨ν, hν⟩ := (f.equivOfIsUnitDet hu).surjective β
    rw [LinearMap.equivOfIsUnitDet_apply] at hν
    exact ⟨ν, (hstep ν).mpr (hν ▸ h), hν⟩

end TauCeti.FrobeniusCycle
