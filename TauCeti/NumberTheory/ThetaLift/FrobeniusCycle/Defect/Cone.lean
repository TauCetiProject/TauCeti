/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.FlagVolume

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

## References

* The formal proof whose route this follows: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  `New/UpperBound/ElementaryDivisors/DefectCount.lean` (Apache 2.0, Copyright 2026 Anthropic,
  PBC); the declarations here correspond to `New.FrobeniusCycle.defectCone`,
  `New.FrobeniusCycle.defectWeight_dotProduct_permStep`,
  `New.FrobeniusCycle.permStep_mem_defectCone_iff` and
  `New.FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab` there.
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
`(a, a')`. Only the two weighted variables contribute; at `s ≠ i` their weights agree, so the
contribution is a difference of two consecutive terms of the telescoping family
`s ↦ P ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (q - 1)`, and the letter `i`
contributes the entry of the image at the root variable in addition. The indices must differ: for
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
            pieriStepMap T.isEven (T.P : ℝ) 1 ν (T.negIndex a a' s, s) := by
    rw [← Finset.sum_subset (Finset.subset_univ {T.posIndex a a' s, T.negIndex a a' s}),
      Finset.sum_pair hidx]
    intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [T.defectWeight_of_ne hb.1 hb.2]
  have hqP : (T.q : ℝ) = (T.P : ℝ) ^ N := by rw [T.q_def]; push_cast; ring
  rw [hqP] at hq
  rw [hreduce, T.defectWeight_posIndex, T.defectWeight_negIndex hne,
    ZMod.one_add_val_sub_one_sub s i, hqP]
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
    simp only [htel, sub_add_cancel, ZMod.one_add_val_sub_one_sub]
  have h_circle : ∑ s : ZMod N, tel (s - 1) = ∑ s : ZMod N, tel s :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun _ ↦ rfl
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
  have hP : (1 : ℝ) < (T.P : ℝ) := mod_cast lt_of_lt_of_le (by decide) T.five_le_P
  have hPabs : |(T.P : ℝ)| ≠ 1 := by simpa only [abs_of_pos (zero_lt_one.trans hP)] using hP.ne'
  have hsurj : Function.Surjective (pieriStepMap (k := k) T.isEven (T.P : ℝ) 1) :=
    (bijective_pieriStepMap T.isEven hPabs 1).surjective
  rw [show pieriCone (k := k) T.isEven (T.P : ℝ) =
      pieriStepMap T.isEven (T.P : ℝ) 1 ⁻¹' T.defectCone a 0 from
        Set.ext fun ν ↦ (T.pieriStepMap_mem_defectCone_iff a ν).symm,
    Set.image_preimage_eq _ hsurj]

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

end TauCeti.FrobeniusCycle
