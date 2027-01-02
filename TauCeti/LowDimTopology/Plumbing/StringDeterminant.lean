/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.LinearAlgebra.FreeModule.Int
public import TauCeti.LowDimTopology.Plumbing.SpinC
public import TauCeti.LowDimTopology.Plumbing.String

/-!
# Determinant and cokernel of a string plumbing

This file computes the intersection lattice of the linear plumbing with weights
`-b₁, …, -bₛ`. Its determinant is the signed numerator of the Hirzebruch--Jung continued
fraction, and its cokernel is cyclic of that order.

## References

* P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291 (1972), Lemma 1,
  pp. 26--27.
-/

public section

open scoped Matrix

namespace TauCeti

open HirzebruchJung

/-- Deleting the first sphere from a nonempty string leaves the tail string matrix. -/
private lemma intersectionMatrix_cons_submatrix_succ (b : ℕ) (L : List ℕ) :
    (stringPlumbing (b :: L)).intersectionMatrix.submatrix Fin.succ Fin.succ =
      (stringPlumbing L).intersectionMatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, stringPlumbing_intersectionMatrix_apply,
    Fin.succ_inj, Fin.val_succ]
  congr 1
  split_ifs <;> first | rfl | omega

private lemma det_intersectionMatrix_cons_cons_minor (b c : ℕ) (L : List ℕ) :
    ((stringPlumbing (b :: c :: L)).intersectionMatrix.submatrix Fin.succ
      (Fin.succ 0).succAbove).det = (stringPlumbing L).intersectionMatrix.det := by
  let M := (stringPlumbing (b :: c :: L)).intersectionMatrix.submatrix Fin.succ
    (Fin.succ 0).succAbove
  have hcol0 : (Fin.succ (0 : Fin (L.length + 1))).succAbove
      (0 : Fin (L.length + 1)) = (0 : Fin (L.length + 2)) := by
    apply Fin.ext
    simp
  have h00 : M 0 0 = 1 := by
    change (stringPlumbing (b :: c :: L)).intersectionMatrix 1
      ((Fin.succ 0).succAbove 0) = 1
    rw [hcol0, stringPlumbing_intersectionMatrix_apply]
    simp
  have hi0 (i : Fin L.length) : M i.succ 0 = 0 := by
    change (stringPlumbing (b :: c :: L)).intersectionMatrix (Fin.succ i.succ)
      ((Fin.succ 0).succAbove 0) = 0
    rw [hcol0, stringPlumbing_intersectionMatrix_apply]
    simp [Fin.ext_iff]
  have hminor : M.submatrix (Fin.succAbove 0) Fin.succ =
      (stringPlumbing L).intersectionMatrix := by
    ext i j
    have hrow : Fin.succ (Fin.succAbove 0 i) = i.succ.succ := by
      apply Fin.ext
      simp
    have hcol : (Fin.succ 0).succAbove (Fin.succ j) = j.succ.succ := by
      apply Fin.ext
      simp
    simp only [M, Matrix.submatrix_apply, hrow, hcol]
    rw [stringPlumbing_intersectionMatrix_apply,
      stringPlumbing_intersectionMatrix_apply]
    simp [Fin.ext_iff]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  rw [show (stringPlumbing (b :: c :: L)).intersectionMatrix.submatrix Fin.succ
    (Fin.succ 0).succAbove = M by rfl, h00, hminor]
  simp [hi0]

/-- Continuant recursion for the determinant after deleting the first vertex. -/
lemma det_stringPlumbing_cons_cons (b c : ℕ) (L : List ℕ) :
    (stringPlumbing (b :: c :: L)).intersectionMatrix.det =
      -(b : ℤ) * (stringPlumbing (c :: L)).intersectionMatrix.det -
        (stringPlumbing L).intersectionMatrix.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsuccAboveZero : Fin.succAbove (0 : Fin (L.length + 2)) = Fin.succ := by
    funext i
    apply Fin.ext
    simp
  rw [hsuccAboveZero, intersectionMatrix_cons_submatrix_succ]
  rw [Finset.sum_eq_single 0]
  · rw [det_intersectionMatrix_cons_cons_minor]
    have h01 : (stringPlumbing (b :: c :: L)).intersectionMatrix 0
        (Fin.succ (0 : Fin (L.length + 1))) = 1 := by
      rw [stringPlumbing_intersectionMatrix_apply]
      simp
    rw [h01]
    simp
    ring
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h0i : (stringPlumbing (b :: c :: L)).intersectionMatrix 0 i.succ = 0 := by
      rw [stringPlumbing_intersectionMatrix_apply]
      simp [Fin.ext_iff, hi0]
    simp [h0i]
  · simp

/-- The determinant of a string plumbing is the signed numerator of its Hirzebruch--Jung
matrix. -/
theorem det_stringPlumbing_intersectionMatrix (L : List ℕ) :
    (stringPlumbing L).intersectionMatrix.det =
      (-1 : ℤ) ^ L.length * hjMatrix L 0 0 := by
  cases L with
  | nil => simp
  | cons b L =>
    cases L with
    | nil => simp
    | cons c L =>
      rw [det_stringPlumbing_cons_cons,
        det_stringPlumbing_intersectionMatrix (c :: L),
        det_stringPlumbing_intersectionMatrix L]
      conv_rhs => rw [hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero]
      have h10 : hjMatrix (c :: L) 1 0 = hjMatrix L 0 0 := by
        rw [hjMatrix_cons, hjStepMatrix_mul_apply_one_zero]
      rw [h10]
      simp only [List.length_cons, pow_succ]
      ring
termination_by L.length
decreasing_by
  all_goals simp_all

/-! ### The cyclic cokernel -/

/-- The class of the first basis sphere; for the empty string this is the zero class. -/
def stringFirstSphereClass (L : List ℕ) : (stringPlumbing L).intersectionCokernel :=
  Submodule.Quotient.mk fun i => if (i : ℕ) = 0 then 1 else 0

/-- The class of the last basis sphere; for the empty string this is the zero class. -/
def stringLastSphereClass (L : List ℕ) : (stringPlumbing L).intersectionCokernel :=
  Submodule.Quotient.mk fun i => if (i : ℕ) + 1 = L.length then 1 else 0

/-- The class of a basis sphere in the intersection cokernel. -/
def stringSphereClass (L : List ℕ) (i : Fin L.length) :
    (stringPlumbing L).intersectionCokernel :=
  Submodule.Quotient.mk (Pi.single i 1)

@[simp]
theorem stringFirstSphereClass_cons (b : ℕ) (L : List ℕ) :
    stringFirstSphereClass (b :: L) = stringSphereClass (b :: L) 0 := by
  apply congrArg Submodule.Quotient.mk
  ext i
  rw [Pi.single_apply]
  by_cases hi : (i : ℕ) = 0
  · have hei : i = 0 := Fin.ext hi
    subst i
    rfl
  · have hne : (0 : Fin (b :: L).length) ≠ i :=
      fun h => hi (congrArg Fin.val h).symm
    rw [ite_eq_right hi, ite_eq_right (Ne.symm hne)]

@[simp]
theorem stringLastSphereClass_cons (b : ℕ) (L : List ℕ) :
    stringLastSphereClass (b :: L) =
      stringSphereClass (b :: L) ⟨L.length, by simp⟩ := by
  apply congrArg Submodule.Quotient.mk
  ext i
  rw [Pi.single_apply]
  by_cases hi : (i : ℕ) = L.length
  · have hei : i = ⟨L.length, by simp⟩ := Fin.ext hi
    subst i
    simp
  · have hcond : ¬(i : ℕ) + 1 = (b :: L).length := by simp; omega
    have hne : i ≠ (⟨L.length, by simp⟩ : Fin (b :: L).length) :=
      fun h => hi (congrArg Fin.val h)
    rw [ite_eq_right hcond, ite_eq_right hne]

private lemma stringSphereClass_one (b c : ℕ) (L : List ℕ) :
    stringSphereClass (b :: c :: L) 1 =
      b • stringSphereClass (b :: c :: L) 0 := by
  change Submodule.Quotient.mk (Pi.single 1 1) =
    Submodule.Quotient.mk (b • Pi.single 0 1)
  rw [PlumbingGraph.mk_eq_mk_iff_exists_eq_add_mulVec]
  refine ⟨Pi.single 0 1, ?_⟩
  ext j
  simp only [Pi.smul_apply, Pi.single_apply, Matrix.mulVec_single_one, Pi.add_apply]
  change (if j = 1 then 1 else 0) =
    b • (if j = 0 then 1 else 0) + (stringPlumbing (b :: c :: L)).intersectionMatrix j 0
  cases j using Fin.cases with
  | zero =>
    rw [stringPlumbing_intersectionMatrix_apply]
    simp
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [stringPlumbing_intersectionMatrix_apply]
      simp
    | succ j =>
      rw [stringPlumbing_intersectionMatrix_apply]
      simp [Fin.ext_iff]

private lemma stringSphereClass_add_two (L : List ℕ) (n : ℕ) (h : n + 2 < L.length) :
    stringSphereClass L ⟨n + 2, h⟩ =
      L[n + 1] • stringSphereClass L ⟨n + 1, by omega⟩ -
        stringSphereClass L ⟨n, by omega⟩ := by
  change Submodule.Quotient.mk (Pi.single (⟨n + 2, h⟩ : Fin L.length) 1) =
    Submodule.Quotient.mk
      (L[n + 1] • Pi.single (⟨n + 1, by omega⟩ : Fin L.length) 1 -
        Pi.single (⟨n, by omega⟩ : Fin L.length) 1)
  rw [PlumbingGraph.mk_eq_mk_iff_exists_eq_add_mulVec]
  refine ⟨Pi.single (⟨n + 1, by omega⟩ : Fin L.length) 1, ?_⟩
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, Matrix.mulVec_single_one,
    Pi.add_apply]
  change (if j = ⟨n + 2, h⟩ then 1 else 0) =
    L[n + 1] • (if j = ⟨n + 1, by omega⟩ then 1 else 0) -
      (if j = ⟨n, by omega⟩ then 1 else 0) +
        (stringPlumbing L).intersectionMatrix j ⟨n + 1, by omega⟩
  rw [stringPlumbing_intersectionMatrix_apply]
  have hdiag :
      (if j = (⟨n + 1, by omega⟩ : Fin L.length) then -(L[j] : ℤ) else 0) =
        if j = (⟨n + 1, by omega⟩ : Fin L.length) then -(L[n + 1] : ℤ) else 0 := by
    split_ifs with hj
    · subst j
      rfl
    · rfl
  rw [hdiag]
  clear hdiag
  simp only [nsmul_eq_mul]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

private lemma stringSphereClass_penultimate (L : List ℕ) (n : ℕ)
    (hlen : L.length = n + 2) :
    stringSphereClass L ⟨n, by omega⟩ =
      L[n + 1] • stringSphereClass L ⟨n + 1, by omega⟩ := by
  change Submodule.Quotient.mk (Pi.single (⟨n, by omega⟩ : Fin L.length) 1) =
    Submodule.Quotient.mk
      (L[n + 1] • Pi.single (⟨n + 1, by omega⟩ : Fin L.length) 1)
  rw [PlumbingGraph.mk_eq_mk_iff_exists_eq_add_mulVec]
  refine ⟨Pi.single (⟨n + 1, by omega⟩ : Fin L.length) 1, ?_⟩
  ext j
  simp only [Pi.smul_apply, Pi.single_apply, Matrix.mulVec_single_one, Pi.add_apply]
  change (if j = ⟨n, by omega⟩ then 1 else 0) =
    L[n + 1] • (if j = ⟨n + 1, by omega⟩ then 1 else 0) +
      (stringPlumbing L).intersectionMatrix j ⟨n + 1, by omega⟩
  rw [stringPlumbing_intersectionMatrix_apply]
  have hdiag :
      (if j = (⟨n + 1, by omega⟩ : Fin L.length) then -(L[j] : ℤ) else 0) =
        if j = (⟨n + 1, by omega⟩ : Fin L.length) then -(L[n + 1] : ℤ) else 0 := by
    split_ifs with hj
    · subst j
      rfl
    · rfl
  rw [hdiag]
  clear hdiag
  simp only [nsmul_eq_mul, Fin.ext_iff]
  split_ifs <;> omega

private theorem stringSphereClass_mem_zmultiples_first (b : ℕ) (L : List ℕ)
    (i : Fin (b :: L).length) :
    stringSphereClass (b :: L) i ∈ AddSubgroup.zmultiples (stringFirstSphereClass (b :: L)) := by
  rw [stringFirstSphereClass_cons]
  induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
  | ind n ih =>
      rcases n with _ | _ | n
      · rw [show i = 0 by apply Fin.ext; exact hi]
        exact AddSubgroup.mem_zmultiples _
      · cases L with
        | nil => simp_all
        | cons c L =>
          rw [show i = (1 : Fin (b :: c :: L).length) by apply Fin.ext; exact hi,
            stringSphereClass_one]
          exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) b
      · rw [show i = ⟨n + 2, by omega⟩ by apply Fin.ext; exact hi,
          stringSphereClass_add_two]
        exact (AddSubgroup.zmultiples _).sub_mem
          ((AddSubgroup.zmultiples _).nsmul_mem
            (ih (n + 1) (by omega) ⟨n + 1, by omega⟩ rfl) (b :: L)[n + 1])
          (ih n (by omega) ⟨n, by omega⟩ rfl)

private theorem stringSphereClass_mem_zmultiples_last (b : ℕ) (L : List ℕ)
    (i : Fin (b :: L).length) :
    stringSphereClass (b :: L) i ∈ AddSubgroup.zmultiples (stringLastSphereClass (b :: L)) := by
  rw [stringLastSphereClass_cons]
  induction hd : (b :: L).length - 1 - (i : ℕ) using Nat.strong_induction_on generalizing i with
  | ind d ih =>
      rcases d with _ | _ | d
      · have hi : i = (⟨L.length, by simp⟩ : Fin (b :: L).length) := by
          apply Fin.ext
          have := i.isLt
          simp at *
          omega
        rw [hi]
        exact AddSubgroup.mem_zmultiples _
      · have hlen : (b :: L).length = (i : ℕ) + 2 := by
          have := i.isLt
          omega
        have hp := stringSphereClass_penultimate (b :: L) (i : ℕ) hlen
        have hi : i = (⟨i, by omega⟩ : Fin (b :: L).length) := Fin.ext rfl
        have hlast : (⟨(i : ℕ) + 1, by omega⟩ : Fin (b :: L).length) =
            ⟨L.length, by simp⟩ := by
          apply Fin.ext
          simp at hlen ⊢
          omega
        rw [hi, hp, hlast]
        exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _)
          (b :: L)[(i : ℕ) + 1]
      · have hi2 : (i : ℕ) + 2 < (b :: L).length := by
          have := i.isLt
          omega
        have hrel := stringSphereClass_add_two (b :: L) (i : ℕ) hi2
        have hrearr : stringSphereClass (b :: L) i =
            (b :: L)[(i : ℕ) + 1] •
                stringSphereClass (b :: L) ⟨(i : ℕ) + 1, by omega⟩ -
              stringSphereClass (b :: L) ⟨(i : ℕ) + 2, hi2⟩ := by
          have hbase : stringSphereClass (b :: L) ⟨(i : ℕ), i.isLt⟩ =
              stringSphereClass (b :: L) i := by
            congr 1
          rw [hbase] at hrel
          rw [hrel]
          abel
        have hd1 : (b :: L).length - 1 - ((i : ℕ) + 1) = d + 1 := by
          omega
        have hd2 : (b :: L).length - 1 - ((i : ℕ) + 2) = d := by
          omega
        rw [hrearr]
        exact (AddSubgroup.zmultiples _).sub_mem
          ((AddSubgroup.zmultiples _).nsmul_mem
            (ih (d + 1) (by omega) ⟨(i : ℕ) + 1, by omega⟩ hd1)
              (b :: L)[(i : ℕ) + 1])
          (ih d (by omega) ⟨(i : ℕ) + 2, hi2⟩ hd2)

/-- Every class in a string-plumbing cokernel is an integral multiple of the first sphere. -/
theorem mem_zmultiples_stringFirstSphereClass (L : List ℕ)
    (x : (stringPlumbing L).intersectionCokernel) :
    x ∈ AddSubgroup.zmultiples (stringFirstSphereClass L) := by
  cases L with
  | nil =>
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x = 0 := by
        funext i
        exact Fin.elim0 i
      rw [hx]
      simpa only [Submodule.Quotient.mk_zero] using
        (AddSubgroup.zero_mem (AddSubgroup.zmultiples (stringFirstSphereClass [])))
  | cons b L =>
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
        ext j
        simp [Pi.single_apply]
      have hmk : (Submodule.Quotient.mk x :
          (stringPlumbing (b :: L)).intersectionCokernel) =
          ∑ i, x i • stringSphereClass (b :: L) i := by
        conv_lhs => rw [hx]
        let S := LinearMap.range (stringPlumbing (b :: L)).intersectionMatrix.mulVecLin
        change S.mkQ (∑ i, x i • Pi.single i (1 : ℤ)) =
          ∑ i, x i • S.mkQ (Pi.single i 1)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact map_zsmul S.mkQ (x i) (Pi.single i 1)
      rw [hmk]
      exact AddSubgroup.sum_mem _ fun i _ =>
        (AddSubgroup.zmultiples _).zsmul_mem
          (stringSphereClass_mem_zmultiples_first b L i) (x i)

/-- Every class in a string-plumbing cokernel is an integral multiple of the last sphere. -/
theorem mem_zmultiples_stringLastSphereClass (L : List ℕ)
    (x : (stringPlumbing L).intersectionCokernel) :
    x ∈ AddSubgroup.zmultiples (stringLastSphereClass L) := by
  cases L with
  | nil =>
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x = 0 := by
        funext i
        exact Fin.elim0 i
      rw [hx]
      simpa only [Submodule.Quotient.mk_zero] using
        (AddSubgroup.zero_mem (AddSubgroup.zmultiples (stringLastSphereClass [])))
  | cons b L =>
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
        ext j
        simp [Pi.single_apply]
      have hmk : (Submodule.Quotient.mk x :
          (stringPlumbing (b :: L)).intersectionCokernel) =
          ∑ i, x i • stringSphereClass (b :: L) i := by
        conv_lhs => rw [hx]
        let S := LinearMap.range (stringPlumbing (b :: L)).intersectionMatrix.mulVecLin
        change S.mkQ (∑ i, x i • Pi.single i (1 : ℤ)) =
          ∑ i, x i • S.mkQ (Pi.single i 1)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact map_zsmul S.mkQ (x i) (Pi.single i 1)
      rw [hmk]
      exact AddSubgroup.sum_mem _ fun i _ =>
        (AddSubgroup.zmultiples _).zsmul_mem
          (stringSphereClass_mem_zmultiples_last b L i) (x i)

/-- The cardinality of the string-plumbing cokernel is the unsigned HJ numerator. -/
theorem natCard_stringPlumbing_intersectionCokernel (L : List ℕ) :
    Nat.card (stringPlumbing L).intersectionCokernel = (hjMatrix L 0 0).natAbs := by
  rw [Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det,
    det_stringPlumbing_intersectionMatrix]
  rw [Int.natAbs_mul, Int.natAbs_pow]
  norm_num

/-- The intersection cokernel of a string is the cyclic group whose order is its HJ numerator.
For determinant zero this reads `ZMod 0 = ℤ`; for the empty string it is the trivial group
`ZMod 1`. -/
noncomputable def stringPlumbingIntersectionCokernelEquivZMod (L : List ℕ) :
    (stringPlumbing L).intersectionCokernel ≃+ ZMod (hjMatrix L 0 0).natAbs :=
  (zmodAddEquivOfGenerator (mem_zmultiples_stringFirstSphereClass L)
    (natCard_stringPlumbing_intersectionCokernel L)).symm

/-- Reindex the cyclic cokernel equivalence along an explicitly proved value of its order. -/
noncomputable def stringPlumbingIntersectionCokernelEquivZModOfOrder (L : List ℕ) (n : ℕ)
    (h : (hjMatrix L 0 0).natAbs = n) :
    (stringPlumbing L).intersectionCokernel ≃+ ZMod n :=
  (stringPlumbingIntersectionCokernelEquivZMod L).trans (ZMod.ringEquivCongr h).toAddEquiv

/-- The cyclic cokernel equivalence sends the first sphere to `1`. -/
@[simp]
theorem stringPlumbingIntersectionCokernelEquivZMod_first (L : List ℕ) :
    stringPlumbingIntersectionCokernelEquivZMod L (stringFirstSphereClass L) = 1 :=
  zmodAddEquivOfGenerator_symm_apply_generator _
    (natCard_stringPlumbing_intersectionCokernel L)

/-! ### Strings with all digits at least two -/

/-- The HJ numerator of a nonempty string with digits at least two is greater than one. -/
theorem one_lt_hjMatrix_zero_zero {L : List ℕ} (hL : L ≠ [])
    (hb : ∀ b ∈ L, 2 ≤ b) : 1 < hjMatrix L 0 0 := by
  obtain ⟨h10, h10_00, -, -, -, -⟩ := hjMatrix_entries hL hb
  omega

/-- For a nonempty string with digits at least two, the unsigned determinant is its positive HJ
numerator, which is greater than one. -/
theorem natAbs_det_stringPlumbing_of_two_le {L : List ℕ} (hL : L ≠ [])
    (hb : ∀ b ∈ L, 2 ≤ b) :
    (stringPlumbing L).intersectionMatrix.det.natAbs = (hjMatrix L 0 0).natAbs ∧
      1 < hjMatrix L 0 0 := by
  refine ⟨?_, one_lt_hjMatrix_zero_zero hL hb⟩
  rw [det_stringPlumbing_intersectionMatrix, Int.natAbs_mul, Int.natAbs_pow]
  norm_num

/-- Under the standard digit hypotheses, the absolute determinant, cast back to `ℤ`, is exactly
the positive HJ numerator. -/
theorem natCast_natAbs_det_stringPlumbing_of_two_le {L : List ℕ} (hL : L ≠ [])
    (hb : ∀ b ∈ L, 2 ≤ b) :
    ((stringPlumbing L).intersectionMatrix.det.natAbs : ℤ) = hjMatrix L 0 0 := by
  rw [(natAbs_det_stringPlumbing_of_two_le hL hb).1]
  exact Int.natAbs_of_nonneg
    ((show (0 : ℤ) < 1 by norm_num).trans (one_lt_hjMatrix_zero_zero hL hb)).le

/-- The cokernel of a nonempty string with all digits at least two is finite. -/
theorem finite_stringPlumbing_intersectionCokernel_of_two_le {L : List ℕ} (hL : L ≠ [])
    (hb : ∀ b ∈ L, 2 ≤ b) : Finite (stringPlumbing L).intersectionCokernel := by
  apply Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
  rw [det_stringPlumbing_intersectionMatrix]
  have hpos : (0 : ℤ) < hjMatrix L 0 0 :=
    (show (0 : ℤ) < 1 by norm_num).trans (one_lt_hjMatrix_zero_zero hL hb)
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Int.ne_of_gt hpos)

/-- Evaluation of a nonempty HJ string is the ratio of the entries in the first column of its HJ
matrix. -/
theorem hjEval_eq_hjMatrix_zero_zero_div_one_zero {L : List ℕ} (hL : L ≠ [])
    (hb : ∀ b ∈ L, 2 ≤ b) :
    hjEval L = (hjMatrix L 0 0 : ℚ) / hjMatrix L 1 0 := by
  obtain ⟨h10, h10_00, -, -, -, -⟩ := hjMatrix_entries hL hb
  let p : ℤ := hjMatrix L 0 0
  let q : ℤ := hjMatrix L 1 0
  change 0 < q at h10
  change q < p at h10_00
  have hp : 0 < p := h10.trans h10_00
  have hexp := hjExpansion_hjMatrix hb
  change hjExpansion p.natAbs q.natAbs = L at hexp
  have hqpNat : q.natAbs < p.natAbs := by
    exact_mod_cast (show (q.natAbs : ℤ) < (p.natAbs : ℤ) by
      rw [Int.natAbs_of_nonneg h10.le, Int.natAbs_of_nonneg hp.le]
      exact h10_00)
  have heval := hjEval_hjExpansion hqpNat
  rw [hexp] at heval
  have hpQ : (p.natAbs : ℚ) = (p : ℚ) := by
    simpa using congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hp.le)
  have hqQ : (q.natAbs : ℚ) = (q : ℚ) := by
    simpa using congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg h10.le)
  change hjEval L = (p : ℚ) / q
  rw [heval, hpQ, hqQ]

/-- The first column of the HJ matrix for a string of `n` digits equal to two is `(n + 1, n)`.
-/
theorem hjMatrix_replicate_two_col_zero (n : ℕ) :
    hjMatrix (List.replicate n 2) 0 0 = (n + 1 : ℤ) ∧
      hjMatrix (List.replicate n 2) 1 0 = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero,
      hjStepMatrix_mul_apply_one_zero, ih.1, ih.2]
    constructor <;> push_cast <;> omega

/-- The HJ numerator of a two-digit string is `b₁b₂ - 1`. -/
theorem hjMatrix_pair_zero_zero (b₁ b₂ : ℕ) :
    hjMatrix [b₁, b₂] 0 0 = (b₁ : ℤ) * b₂ - 1 := by
  have h00 : hjMatrix [b₂] 0 0 = (b₂ : ℤ) := by
    rw [hjMatrix_cons, hjMatrix_nil, mul_one, hjStepMatrix_zero_zero]
  have h10 : hjMatrix [b₂] 1 0 = 1 := by
    rw [hjMatrix_cons, hjStepMatrix_mul_apply_one_zero, hjMatrix_nil]
    rfl
  rw [hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero, h00, h10]

end TauCeti
