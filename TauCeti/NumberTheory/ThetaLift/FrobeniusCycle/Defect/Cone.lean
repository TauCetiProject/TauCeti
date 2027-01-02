/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.FlagVolume

import Mathlib.Analysis.Convex.Basic
import TauCeti.Data.ZMod.Periodic

/-!
# The cone of Pieri's inequalities in defect coordinates

Let `T` be a Frobenius cycle with `N` letters. The defect of a real vector `β`, indexed by the
variables `(b, s) : Fin k × ZMod N`, at the letter `i` along the root `(b, b')` is its weighted
degree `T.defectWeight b b' i ⬝ᵥ β` for the defect weights. The *defect cone*
`T.defectCone a h` consists of the vectors whose defect at every letter is at most `h` along the
simple root `(a, a + 1)` and at most `0` along every other simple root `(b, b + 1)`;
nonnegativity is not part of it, since it comes with the degree slab.

Along the step map `pieriStepMap T.isEven T.P 1`, which sends `ν` to
`± (P · ν (b, s + 1) - ν (b, s))`, the defect of the image is a telescoping sum: all but one
letter cancel, and what is left is the entry of the image at the root variable minus the
difference of the two entries of `ν` at the reference letter
(`defectWeight_dotProduct_pieriStepMap`). Hence the step map pulls the defect cone with bound `0`
back to the cone of Pieri's inequalities, and, being bijective, carries that cone onto it. The
Pieri share formula of `TauCeti.FrobeniusCycle.index_iwahori_mul_volume_real_inter_degreeSlab`
therefore reads: the defect cone fills the reciprocal of the complete flag index of every degree
slab.

This formula is about the bound `0`. To use it for a bound `h ≥ 0`, take a vector `σ ≥ 0` in
`T.defectCone a (-1)`: adding `h • σ` lowers the defect along `(a, a + 1)` by at least `h`, so it
moves `T.defectCone a h` into `T.defectCone a 0`. The degree in each letter goes up by the degree of
`h • σ`, which is at most `h * (P ^ (2 * (a + 1)) - 1)` for the `σ` constructed here. So the formula
for a slab of larger degree also controls the cone with bound `h`.

## Main definitions

* `TauCeti.FrobeniusCycle.defectCone`: the real vectors of bounded defect along the simple roots.

## Main results

* `TauCeti.FrobeniusCycle.defectWeight_dotProduct_pieriStepMap`: the defect of a step image.
* `TauCeti.FrobeniusCycle.pieriStepMap_mem_defectCone_iff`,
  `TauCeti.FrobeniusCycle.image_pieriCone_eq_defectCone`: the defect cone with bound `0` is the
  image of the Pieri cone under the step map.
* `TauCeti.FrobeniusCycle.index_iwahori_mul_volume_real_defectCone_inter_degreeSlab`: the
  complete flag index times the volume of the defect cone in a degree slab is the volume of the
  slab.
* `TauCeti.FrobeniusCycle.convex_defectCone`: the defect cone is convex.
* `TauCeti.FrobeniusCycle.isClosed_defectCone`: the defect cone is closed.
* `TauCeti.FrobeniusCycle.exists_mem_defectCone_sum_le` and
  `TauCeti.FrobeniusCycle.smul_add_mem_defectCone_inter_degreeSlab`: existence of an integral
  nonnegative shift vector in `T.defectCone a (-1)` of degree at most `P ^ (2 * (a + 1)) - 1`
  per letter, and shifting `T.defectCone a h` into `T.defectCone a 0`.

## References

* The formal proof whose route this follows: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  `New/UpperBound/ElementaryDivisors/DefectCount.lean` (Apache 2.0, Copyright 2026 Anthropic,
  PBC); the declarations here correspond to `New.FrobeniusCycle.defectCone`,
  `New.FrobeniusCycle.defectWeight_dotProduct_permStep`,
  `New.FrobeniusCycle.permStep_mem_defectCone_iff`,
  `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab`,
  `New.FrobeniusCycle.convex_defectCone_inter_degreeSlab`,
  `New.FrobeniusCycle.exists_mem_defectCone_sum_le`, and
  `New.FrobeniusCycle.smul_add_mem_defectCone_inter_degreeSlab` there.
-/

public section

open Finset Matrix MeasureTheory Set

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N k : ℕ}
  (T : FrobeniusCycle W R N)

/-- The defect cone `T.defectCone a h`: the real vectors `β` indexed by the variables
`(b, s) : Fin k × ZMod N` whose defect `T.defectWeight b b' i ⬝ᵥ β`, at every letter `i`, is at
most `h` along the simple root `(a, a + 1)` and at most `0` along every other simple root
`(b, b + 1)`. For `h = 0` these are Pieri's inequalities in the image coordinates
(`pieriStepMap_mem_defectCone_iff`). The condition `β ≥ 0` is not part of this set; it comes with
the degree slab. -/
def defectCone (a : Fin k) (h : ℝ) : Set (Fin k × ZMod N → ℝ) :=
  letI := T.neZero
  {β | ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b'.val →
    T.defectWeight b b' i ⬝ᵥ β ≤ if b = a then h else 0}

/-- Membership in the defect cone: the bounds on the defects along the simple roots. -/
@[simp]
theorem mem_defectCone {a : Fin k} {h : ℝ} {β : Fin k × ZMod N → ℝ} :
    letI := T.neZero
    β ∈ T.defectCone a h ↔ ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b'.val →
      T.defectWeight b b' i ⬝ᵥ β ≤ if b = a then h else 0 :=
  Iff.rfl

/-- The contribution of one letter `s` to the defect of a step image, at the letter `i` along
`(a, a')`. Only the two weighted variables contribute. At every letter the contribution contains
the difference of two consecutive terms of the telescoping family
`s ↦ P ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (q - 1)`. At `s ≠ i`, where the two
weights have equal magnitude and opposite signs, that is all; at `s = i` there is in addition the
entry of the image at the root variable minus `ν (a, i) - ν (a', i)`. The indices must differ: for
`a = a'` the variable carries only the positive weight (`defectWeight`), and the two terms no
longer cancel. -/
private theorem sum_defectWeight_mul_pieriStepMap {a a' : Fin k} (hne : a ≠ a') (i s : ZMod N)
    (ν : Fin k × ZMod N → ℝ) :
    ∑ b : Fin k, T.defectWeight a a' i (b, s) * pieriStepMap T.isEven (T.P : ℝ) 1 ν (b, s) =
      (T.P : ℝ) ^ (if s = i then N else (s - i).val) * (ν (a, s) - ν (a', s)) / (T.q - 1) -
          (T.P : ℝ) ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (T.q - 1) +
        if s = i then
          pieriStepMap T.isEven (T.P : ℝ) 1 ν (T.posIndex a a' i, i) - (ν (a, i) - ν (a', i))
        else 0 := by
  have := T.neZero
  have hq : (T.q : ℝ) - 1 ≠ 0 := T.q_sub_one_pos.ne'
  have hidx : T.posIndex a a' s ≠ T.negIndex a a' s := fun h ↦ hne (by simpa using h.symm)
  have hreduce : ∑ b : Fin k, T.defectWeight a a' i (b, s) *
      pieriStepMap T.isEven (T.P : ℝ) 1 ν (b, s) =
        T.defectWeight a a' i (T.posIndex a a' s, s) *
            pieriStepMap T.isEven (T.P : ℝ) 1 ν (T.posIndex a a' s, s) +
          T.defectWeight a a' i (T.negIndex a a' s, s) *
            pieriStepMap T.isEven (T.P : ℝ) 1 ν (T.negIndex a a' s, s) :=
    Fintype.sum_eq_add _ _ hidx fun b hb ↦ by simp [T.defectWeight_of_ne hb.1 hb.2]
  rw [T.natCast_q] at hq
  rw [hreduce, T.defectWeight_posIndex, T.defectWeight_negIndex hne,
    sub_right_comm s 1 i, ZMod.one_add_val_sub_one, T.natCast_q]
  simp only [sub_eq_zero]
  rcases eq_or_ne s i with rfl | hs
  · by_cases hev : T.isEven s = true <;>
      simp only [pieriStepMap_apply, T.posIndex_of_isEven, T.posIndex_of_not_isEven,
        T.negIndex_of_isEven, T.negIndex_of_not_isEven, hev,
        Bool.false_eq_true, reduceIte, Equiv.Perm.coe_one, id_eq, Pi.one_apply, sub_self,
        ZMod.val_zero, pow_zero] <;>
      field_simp <;> ring
  · by_cases hev : T.isEven s = true <;>
      simp only [pieriStepMap_apply, T.posIndex_of_isEven, T.posIndex_of_not_isEven,
        T.negIndex_of_isEven, T.negIndex_of_not_isEven, hev, hs,
        Bool.false_eq_true, reduceIte, Equiv.Perm.coe_one, id_eq, Pi.one_apply, pow_add,
        pow_one] <;>
      field_simp <;> ring

/-- The defect of a step image telescopes. Let `β = pieriStepMap T.isEven T.P 1 ν` be the vector
`± (P * ν (b, s + 1) - ν (b, s))`, with the sign `+` at the even letters. Then the defect of `β`
at the letter `i` along the root `(a, a')`, with `a ≠ a'`, is the entry of `β` at the variable
`(T.posIndex a a' i, i)` of positive weight, less `ν (a, i) - ν (a', i)`. The two indices must
differ: when they coincide the variable carries only the positive weight and the telescoping
terms no longer cancel. -/
theorem defectWeight_dotProduct_pieriStepMap {a a' : Fin k} (hne : a ≠ a') (i : ZMod N)
    (ν : Fin k × ZMod N → ℝ) :
    letI := T.neZero
    T.defectWeight a a' i ⬝ᵥ pieriStepMap T.isEven (T.P : ℝ) 1 ν =
      pieriStepMap T.isEven (T.P : ℝ) 1 ν (T.posIndex a a' i, i) - (ν (a, i) - ν (a', i)) := by
  have := T.neZero
  set tel : ZMod N → ℝ := fun s ↦
    (T.P : ℝ) ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (T.q - 1) with htel
  have h_prev (s : ZMod N) : tel (s - 1) =
      (T.P : ℝ) ^ (if s = i then N else (s - i).val) * (ν (a, s) - ν (a', s)) / (T.q - 1) := by
    simp only [htel, sub_add_cancel, sub_right_comm s 1 i, ZMod.one_add_val_sub_one, sub_eq_zero]
  have h_circle : ∑ s : ZMod N, tel (s - 1) = ∑ s : ZMod N, tel s :=
    (Equiv.subRight (1 : ZMod N)).sum_comp tel
  simp only [dotProduct]
  rw [Fintype.sum_prod_type_right,
    Finset.sum_congr rfl fun s _ ↦ T.sum_defectWeight_mul_pieriStepMap hne i s ν]
  simp only [← h_prev]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h_circle, sub_self, zero_add,
    Finset.sum_ite_eq' univ i]
  simp

/-- The step map pulls the defect cone with bound `0` back to the cone of Pieri's inequalities:
the image `pieriStepMap T.isEven T.P 1 ν` has nonpositive defect along every simple root at every
letter exactly when `ν` satisfies Pieri's inequalities. The distinguished index of the cone does
not matter, the bound being `0` at every root. -/
theorem pieriStepMap_mem_defectCone_iff (a : Fin k) (ν : Fin k × ZMod N → ℝ) :
    pieriStepMap T.isEven (T.P : ℝ) 1 ν ∈ T.defectCone a 0 ↔
      ν ∈ pieriCone T.isEven (T.P : ℝ) := by
  have := T.neZero
  simp only [mem_defectCone, ite_self, mem_pieriCone]
  refine forall₄_congr fun i b b' hb ↦ ?_
  have hne : b ≠ b' := fun h ↦ by simp [h] at hb
  rw [T.defectWeight_dotProduct_pieriStepMap hne, sub_nonpos, posIndex_eq_ite]
  by_cases hev : T.isEven i = true <;>
    simp only [pieriStepMap_apply, hev, Equiv.Perm.coe_one, id_eq, Pi.one_apply, ite_true,
      ite_false, Bool.false_eq_true, one_mul, neg_mul] <;>
    constructor <;> intro h <;> linarith

/-- The step map carries the cone of Pieri's inequalities onto the defect cone with bound `0`:
it is bijective, and that cone is the preimage of this one. -/
theorem image_pieriCone_eq_defectCone (a : Fin k) :
    pieriStepMap T.isEven (T.P : ℝ) 1 '' pieriCone T.isEven (T.P : ℝ) = T.defectCone a 0 := by
  have := T.neZero
  have hPabs : |(T.P : ℝ)| ≠ 1 := by
    rw [Nat.abs_cast]
    exact mod_cast (T.five_le_P.trans_lt' (by decide)).ne'
  have hsurj : Function.Surjective (pieriStepMap (k := k) T.isEven (T.P : ℝ) 1) :=
    (pieriStepMap_bijective T.isEven hPabs 1).surjective
  have hpre : pieriCone T.isEven (T.P : ℝ) =
      pieriStepMap T.isEven (T.P : ℝ) 1 ⁻¹' T.defectCone a 0 :=
    Set.ext fun ν ↦ (T.pieriStepMap_mem_defectCone_iff a ν).symm
  rw [hpre, Set.image_preimage_eq _ hsurj]

/-- Multiplying the volume of the defect cone with bound `0` in a degree slab by the index of the
lower-triangular Iwahori subgroup, the number of complete flags, recovers the volume of the full
slab. -/
theorem index_iwahori_mul_volume_real_defectCone_inter_degreeSlab (a : Fin k)
    (D : ZMod N → ℝ) :
    letI := T.neZero
    ((iwahori (Fin k)ᵒᵈ W).index : ℝ) *
        volume.real (T.defectCone a 0 ∩ degreeSlab k D) = volume.real (degreeSlab k D) := by
  have := T.neZero
  rw [← T.image_pieriCone_eq_defectCone a]
  exact T.index_iwahori_mul_volume_real_inter_degreeSlab D

/-- The defect cone is convex: it is cut out by upper bounds on linear forms. -/
theorem convex_defectCone (a : Fin k) (h : ℝ) : Convex ℝ (T.defectCone a h) := by
  let := T.neZero
  intro x hx y hy s t hs ht hst
  rw [mem_defectCone] at hx hy ⊢
  intro i b b' hb
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact convex_Iic (if b = a then h else 0) (hx i b b' hb) (hy i b b' hb) hs ht hst

/-- The defect cone `T.defectCone a h` is closed in `Fin k × ZMod N → ℝ`, being a finite
intersection of closed half-spaces. -/
theorem isClosed_defectCone (a : Fin k) (h : ℝ) : IsClosed (T.defectCone a h) := by
  let := T.neZero
  have heq : T.defectCone a h =
      ⋂ (i : ZMod N) (b : Fin k) (b' : Fin k) (_ : b.val + 1 = b'.val),
        {β | T.defectWeight b b' i ⬝ᵥ β ≤ if b = a then h else 0} := by
    ext β
    simp [T.mem_defectCone]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun b ↦ isClosed_iInter fun b' ↦
    isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
  unfold dotProduct
  fun_prop

/-- The weight `(P ^ 2) ^ (a - b)` at `b ≤ a`, and `0` at `b > a`. Applying the step map to it
(with an extra factor `P` at the odd letters) gives the vector of
`exists_mem_defectCone_sum_le`. -/
private def stepWeight (P : ℝ) (a b : Fin k) : ℝ :=
  if b ≤ a then (P ^ 2) ^ (a.val - b.val) else 0

private theorem stepWeight_nonneg (P : ℝ) (a b : Fin k) : 0 ≤ stepWeight P a b :=
  ite_nonneg (by positivity) le_rfl

/-- The weights sum to the geometric sum `∑_{j ≤ a} (P ^ 2) ^ j`. -/
private theorem sum_stepWeight (P : ℝ) (a : Fin k) :
    ∑ b : Fin k, stepWeight P a b = ∑ j ∈ Finset.range (a.val + 1), (P ^ 2) ^ j := by
  simp only [stepWeight, Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range
    fun j : ℕ ↦ if j ≤ a.val then (P ^ 2) ^ (a.val - j) else 0, ← Finset.sum_filter]
  have hfilt : (Finset.range k).filter (· ≤ a.val) = Finset.range (a.val + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  exact Finset.sum_range_reflect (fun j : ℕ ↦ (P ^ 2) ^ j) (a.val + 1)

/-- Along a simple root `(b, b')` the weight drops by the factor `P ^ 2`, except for an extra `1`
at `b = a`. -/
private theorem stepWeight_succ (P : ℝ) {a b b' : Fin k} (hb : b.val + 1 = b'.val) :
    stepWeight P a b = P ^ 2 * stepWeight P a b' + if b = a then 1 else 0 := by
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · have hle : b' ≤ a := by rw [Fin.le_def]; omega
    have hsub : a.val - b.val = (a.val - b'.val) + 1 := by
      have := Fin.lt_def.mp hlt; omega
    simp only [stepWeight, ite_eq_left hlt.le, ite_eq_left hle, ite_eq_right hlt.ne, hsub,
      pow_succ]
    ring
  · have hnot : ¬b' ≤ b := by rw [Fin.le_def]; omega
    simp [stepWeight, hnot]
  · have hnot : ¬b' ≤ a := by rw [Fin.le_def]; have := Fin.lt_def.mp hgt; omega
    simp [stepWeight, hgt.ne', hnot, hgt.not_ge]

/-- There is an integral nonnegative vector `σ ∈ T.defectCone a (-1)` whose degree in each letter
`s` is at most `P ^ (2 * (a + 1)) - 1`: its defect is at most `-1` along `(a, a + 1)` and at most
`0` along every other simple root `(b, b + 1)`. -/
theorem exists_mem_defectCone_sum_le (a : Fin k) :
    ∃ σ ∈ T.defectCone a (-1),
      0 ≤ σ ∧
      (∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) ∧
      ∀ s : ZMod N, ∑ b : Fin k, σ (b, s) ≤ ((T.P : ℝ) ^ (2 * (a.val + 1)) - 1) := by
  let := T.neZero
  -- 1. The preimage `ν` of `σ` under the step map is built from `stepWeight`.
  have hP1 : (1 : ℝ) ≤ T.P := by exact_mod_cast (lt_of_lt_of_le (by decide) T.five_le_P).le
  have hP_sq : (0 : ℝ) ≤ (T.P : ℝ) ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hP1)
  let ν (x : Fin k × ZMod N) : ℝ :=
    (if T.isEven x.2 then (1 : ℝ) else T.P) * stepWeight (T.P : ℝ) a x.1
  -- 2. Compute the image `σ` of `ν`.
  have hσ (b : Fin k) (i : ZMod N) :
      pieriStepMap T.isEven (T.P : ℝ) 1 ν (b, i) =
        if T.isEven i then ((T.P : ℝ) ^ 2 - 1) * stepWeight (T.P : ℝ) a b else 0 := by
    cases hev : T.isEven i
    · have hev' : T.isEven (i + 1) = true := by simpa [hev] using T.isEven_add_one i
      simp [pieriStepMap_apply, ν, hev, hev']
    · have hev' : T.isEven (i + 1) = false := by simpa [hev] using T.isEven_add_one i
      simp [pieriStepMap_apply, ν, hev, hev']; ring
  -- 3. Verify defect-cone membership, nonnegativity, integrality, and the per-letter sum bound.
  refine ⟨pieriStepMap T.isEven (T.P : ℝ) 1 ν, T.mem_defectCone.mpr fun i b b' hb ↦ ?_,
    fun ⟨b, i⟩ ↦ ?_, fun ⟨b, i⟩ ↦ ?_, fun s ↦ ?_⟩
  · have hne : b ≠ b' := fun h ↦ by simp [h] at hb
    have hgap : 0 ≤ ((T.P : ℝ) ^ 2 - 1) * stepWeight (T.P : ℝ) a b' :=
      mul_nonneg hP_sq (stepWeight_nonneg _ a b')
    rw [T.defectWeight_dotProduct_pieriStepMap hne, posIndex_eq_ite]
    cases hev : T.isEven i
    · simp only [hev, Bool.false_eq_true, ↓reduceIte, hσ, ν, stepWeight_succ (T.P : ℝ) (a := a) hb]
      split_ifs <;> nlinarith
    · simp only [hev, ↓reduceIte, hσ, ν, stepWeight_succ (T.P : ℝ) (a := a) hb]
      split_ifs <;> linarith
  · rw [hσ]; exact ite_nonneg (mul_nonneg hP_sq (stepWeight_nonneg _ a b)) le_rfl
  · refine ⟨if T.isEven i ∧ b ≤ a then ((T.P : ℤ) ^ 2 - 1) * ((T.P : ℤ) ^ 2) ^ (a.val - b.val)
      else 0, ?_⟩
    rw [hσ]
    cases hev : T.isEven i <;> by_cases hb : b ≤ a <;> simp [stepWeight, hb]
  · simp only [hσ]
    split_ifs
    · rw [← Finset.mul_sum, sum_stepWeight, mul_geom_sum, pow_mul]
    · rw [Finset.sum_const_zero]; exact sub_nonneg.mpr (one_le_pow₀ hP1)

/-- Adding `h • σ` (with `h ≥ 0` and `σ ≥ 0` in `T.defectCone a (-1)`) shifts
`T.defectCone a h ∩ degreeSlab k D` into `T.defectCone a 0` in the degree slab whose degree in
each letter `s` is raised by the degree `∑ b, (h • σ) (b, s)` of `h • σ`. -/
theorem smul_add_mem_defectCone_inter_degreeSlab {a : Fin k} {σ β : Fin k × ZMod N → ℝ}
    {h : ℝ} {D : ZMod N → ℝ} (hh : 0 ≤ h) (hσ_cone : σ ∈ T.defectCone a (-1))
    (hσ_nonneg : 0 ≤ σ) (hβ : β ∈ T.defectCone a h ∩ degreeSlab k D) :
    h • σ + β ∈
      T.defectCone a 0 ∩ degreeSlab k fun s : ZMod N ↦ D s + ∑ b : Fin k, (h • σ) (b, s) := by
  let := T.neZero
  obtain ⟨hcone, hslab⟩ := hβ
  rw [mem_defectCone] at hcone hσ_cone
  rw [mem_degreeSlab] at hslab
  refine ⟨T.mem_defectCone.mpr fun i b b' hb ↦ ?_, mem_degreeSlab.mpr
    ⟨add_nonneg (smul_nonneg hh hσ_nonneg) hslab.1, fun s ↦ ?_⟩⟩
  · have hβ_le : T.defectWeight b b' i ⬝ᵥ β ≤ if b = a then h else 0 := hcone i b b' hb
    have hσ_le : h * (T.defectWeight b b' i ⬝ᵥ σ) ≤ h * if b = a then -1 else 0 :=
      mul_le_mul_of_nonneg_left (hσ_cone i b b' hb) hh
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ite_self]
    split_ifs at hβ_le hσ_le <;> linarith
  · obtain ⟨hlow, hup⟩ := hslab.2 s
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    constructor <;> linarith

end TauCeti.FrobeniusCycle
