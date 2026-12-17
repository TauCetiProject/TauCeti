/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.SiegelTransvection
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# Maps that survive unipotent twists of a graded space

Let `R` be a commutative ring with an involution `star` in which `2` is invertible, `J` and `J'`
the graded Gram matrices of `X ⊕ Fin (s + 1)` and `X' ⊕ Fin s` for a self-adjoint `N`, and
`T = TauCeti.stringMap X X' s N c` the string map. Given an additive character `ψ : AddChar R M`,
a skew-adjoint left-regular `j : R`, and target weights `D : X' ⊕ Fin s → ℤ`, a matrix
`w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R` **survives the unipotent twists**
(`TauCeti.SurvivesUnipotentTwists`) if
`ψ (⅟2 * j * tr (T† * (T * u))) = ψ (⅟2 * j * tr (w† * (w * u)))` for every `u` in the second
filtration subgroup `TauCeti.gradedUnipotentFiltration X (s + 1) N 2` such that `w * (u - 1)`
raises the grade (from `gradedGrade X (s + 1)` to `D`) by at least `1`.

When `ψ` is `star`-invariant and nondegenerate, testing with the Eichler (Siegel) transvections of
`Graded/SiegelTransvection.lean` shows that `((T† * T) *ᵥ v) k = ((w† * w) *ᵥ v) k` for every
vector `v` and index `k` meeting the grade support conditions
(`TauCeti.SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq`).

## Main definitions

* `TauCeti.SurvivesUnipotentTwists`: survival of a matrix `w` under unipotent twists for target
  weights `D`.

## Main results

* `TauCeti.SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq`: equality of
  `(T† * T) *ᵥ v` and `(w† * w) *ᵥ v` at coordinate `k` under support conditions.

## Provenance

Adapted from `New.Grading.Survives` and
`New.Grading.formAdjoint_mul_self_mulVec_apply_eq_of_survives` in
`grh/src/Lib/Weil/Periods/BesselIntegral.lean` of lsernau/grh-lean (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from adelic matrices over a CM field with `stdAddChar` to any commutative star-ring with invertible
`2` and any `star`-invariant nondegenerate additive character.
-/

public section

open Matrix

namespace TauCeti

section CommRing

variable {R M : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] [Monoid M]
  {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {N c j : R} {ψ : AddChar R M} {D : X' ⊕ Fin s → ℤ}

variable (X X' s N c j ψ D) in
/-- A matrix `w` from `X ⊕ Fin (s + 1)` to `X' ⊕ Fin s` **survives the unipotent twists** for
target weights `D`, skew scalar `j`, and additive character `ψ` if
`ψ (⅟2 * j * tr (T† * (T * u))) = ψ (⅟2 * j * tr (w† * (w * u)))` for every `u` in
`gradedUnipotentFiltration X (s + 1) N 2` such that `w * (u - 1)` raises the grade from
`gradedGrade X (s + 1)` to `D` by at least `1`. -/
def SurvivesUnipotentTwists (w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) : Prop :=
  ∀ u ∈ gradedUnipotentFiltration X (s + 1) N 2,
    (∀ k l, D k < gradedGrade X (s + 1) l + 1 →
      (w * (((u : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) - 1) :
        Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) k l = 0) →
    ψ (⅟2 * j * (formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) (stringMap X X' s N c) *
        (stringMap X X' s N c *
          ((u : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R))).trace) =
      ψ (⅟2 * j * (formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) w *
        (w * ((u : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R))).trace)

/-- Unfolding `TauCeti.SurvivesUnipotentTwists`. -/
theorem survivesUnipotentTwists_iff {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} :
    SurvivesUnipotentTwists X X' s N c j ψ D w ↔
      ∀ u ∈ gradedUnipotentFiltration X (s + 1) N 2,
        (∀ k l, D k < gradedGrade X (s + 1) l + 1 →
          (w * (((u : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) - 1) :
            Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) k l = 0) →
        ψ (⅟2 * j * (formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N)
            (stringMap X X' s N c) * (stringMap X X' s N c *
              ((u : GL (X ⊕ Fin (s + 1)) R) :
                Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R))).trace) =
          ψ (⅟2 * j * (formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) w *
            (w * ((u : GL (X ⊕ Fin (s + 1)) R) :
              Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R))).trace) :=
  Iff.rfl

/-- The string map survives unipotent twists trivially. -/
@[simp]
theorem survivesUnipotentTwists_stringMap :
    SurvivesUnipotentTwists X X' s N c j ψ D (stringMap X X' s N c) :=
  fun _ _ _ ↦ rfl

/-- For Hermitian `J` (invertible) and `J'`, skew-adjoint `j`, and the Eichler map
`u = S(v, -x, -⅟2 * ⟨x, J x⟩)`, the `star`-invariant character `ψ` evaluates
`⅟2 * j * tr (y† * (y * u))` to `ψ (j * ⟨x, yᴴ J' y v⟩)`. -/
private theorem map_half_mul_trace_formAdjoint_siegelTransvection
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n R} {J' : Matrix m m R} (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) (hjs : star j = -j) (hψ_star : ∀ z, ψ (star z) = ψ z)
    (y : Matrix m n R) (v x : n → R) :
    ψ (⅟2 * j * (formAdjoint J J' y *
        (y * J.siegelTransvection (starRingEnd R) 1 v (-x)
          (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))))).trace) =
      ψ (j * (star x ⬝ᵥ (yᴴ * J' * y) *ᵥ v)) := by
  refine AddChar.map_eq_of_add_star_eq R ψ hψ_star ?_
  set H : Matrix n n R := yᴴ * J' * y with hH_def
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul y hJ'
  have hstar2 : star (⅟2 : R) = ⅟2 := by simpa using star_invOf (2 : R)
  have h_star_tr : star (J⁻¹ * H).trace = (J⁻¹ * H).trace := by
    rw [hH.star_trace_mul J⁻¹, hJ.inv.eq]
  have hfa : formAdjoint J J' y * (y * J.siegelTransvection (starRingEnd R) 1 v (-x)
      (-(⅟2 * (star x ⬝ᵥ J *ᵥ x)))) =
      J⁻¹ * H * J.siegelTransvection (starRingEnd R) 1 v (-x) (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))) := by
    simp only [formAdjoint_def, hH_def, Matrix.mul_assoc]
  rw [hfa, trace_inv_mul_mul_siegelTransvection hJu]
  simp only [starRingEnd_comp_eq_star, star_neg, neg_dotProduct, mulVec_add, mulVec_neg,
    mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, one_mul,
    star_mul', star_add, star_sub, star_neg, hstar2, hjs, h_star_tr,
    hH.star_dotProduct_mulVec_comm, hJ.star_dotProduct_mulVec_comm]
  linear_combination (star x ⬝ᵥ H *ᵥ v - star v ⬝ᵥ H *ᵥ x) * j *
    invOf_two_add_invOf_two (R := R)

omit [Invertible (2 : R)] [Fintype X'] [DecidableEq X'] in
/-- Under `hv`, `hwv`, and `hw_col`, `w * (S(v, -x, -ς) - 1)` raises the grade to `D` by `1`. -/
private theorem mul_siegelTransvection_sub_one_apply_eq_zero
    {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} {v : X ⊕ Fin (s + 1) → R}
    {k : X ⊕ Fin (s + 1)} {a ς : R}
    (hv : ∀ p, gradedGrade X (s + 1) p < max 1 (2 + gradedGrade X (s + 1) k) → v p = 0)
    (hwv : ∀ p, D p ≤ max (gradedGrade X (s + 1) k) (-1) → (w *ᵥ v) p = 0)
    (hw_col : ∀ p q, D p + gradedGrade X (s + 1) q ≤ 0 →
      w p (Sum.map id Fin.rev k) = 0 ∨ v q = 0)
    {p : X' ⊕ Fin s} {l : X ⊕ Fin (s + 1)} (hpl : D p < gradedGrade X (s + 1) l + 1) :
    ((w * ((gradedGram X (s + 1) N).siegelTransvection (starRingEnd R) 1 v
      (-(Pi.single (M := fun _ ↦ R) (Sum.map id Fin.rev k) a)) (-ς) - 1) :
        Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R)) p l = 0 := by
  set x : X ⊕ Fin (s + 1) → R := Pi.single (Sum.map id Fin.rev k) a
  have hU : (gradedGram X (s + 1) N).siegelTransvection (starRingEnd R) 1 v (-x) (-ς) - 1 =
      vecMulVec (-x + (-ς) • v) (star v ᵥ* gradedGram X (s + 1) N) +
        vecMulVec v (star x ᵥ* gradedGram X (s + 1) N) := by
    rw [siegelTransvection_def, one_smul, add_sub_assoc, add_sub_cancel_left,
      starRingEnd_comp_eq_star, starRingEnd_comp_eq_star, star_neg, neg_vecMul, vecMulVec_neg,
      sub_neg_eq_add]
  rw [hU, Matrix.mul_add, Matrix.add_apply, mul_vecMulVec, mul_vecMulVec, vecMulVec_apply,
    vecMulVec_apply]
  have h1 : (w *ᵥ (-x + (-ς) • v)) p * (star v ᵥ* gradedGram X (s + 1) N) l = 0 := by
    by_cases hl : (star v ᵥ* gradedGram X (s + 1) N) l = 0
    · rw [hl, mul_zero]
    · have hvl : v (Sum.map id Fin.rev l) ≠ 0 := fun h ↦ by
        rw [vecMul_gradedGram_apply_sumMap_rev] at hl; exact hl (by simp [h])
      have hge := not_lt.1 (mt (hv _) hvl)
      rw [gradedGrade_sumMap_rev] at hge
      have hwcol : w p (Sum.map id Fin.rev k) = 0 :=
        (hw_col p (Sum.map id Fin.rev l) (by rw [gradedGrade_sumMap_rev]; omega)).resolve_right hvl
      have hwx : (w *ᵥ x) p = 0 := by simp [x, mulVec_single, hwcol]
      simp [mulVec_add, mulVec_neg, mulVec_smul, hwx, hwv p (by omega)]
  have h2 : (w *ᵥ v) p * (star x ᵥ* gradedGram X (s + 1) N) l = 0 := by
    by_cases hl : (star x ᵥ* gradedGram X (s + 1) N) l = 0
    · rw [hl, mul_zero]
    · rw [vecMul_gradedGram_apply_sumMap_rev] at hl
      have hxl : x (Sum.map id Fin.rev l) ≠ 0 := fun h ↦ hl (by simp [h])
      have hlk : l = k := (Function.injective_id.sumMap Fin.rev_injective)
        (by_contra fun h ↦ hxl (Pi.single_eq_of_ne h _))
      subst hlk; rw [hwv p (by omega), zero_mul]
  rw [h1, h2, add_zero]

/-- **Action of `w† * w` on vectors supported in high grades.** If `w` survives the unipotent twists
for target weights `D`, a `star`-invariant nondegenerate additive character `ψ`, a self-adjoint `N`,
and a skew-adjoint left-regular `j`, then `((T† * T) *ᵥ v) k = ((w† * w) *ᵥ v) k` for every `v` and
`k` satisfying the three grade-support conditions `hv`, `hwv`, and `hw_col`. -/
theorem SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq
    {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hsurv : SurvivesUnipotentTwists X X' s N c j ψ D w)
    (hNs : star N = N) (hj : IsLeftRegular j) (hjs : star j = -j)
    (hψ_star : ∀ z, ψ (star z) = ψ z) (hψ_nd : ∀ z, (∀ t, ψ (t * z) = 1) → z = 0)
    (v : X ⊕ Fin (s + 1) → R) (k : X ⊕ Fin (s + 1))
    (hv : ∀ p, gradedGrade X (s + 1) p < max 1 (2 + gradedGrade X (s + 1) k) → v p = 0)
    (hwv : ∀ p, D p ≤ max (gradedGrade X (s + 1) k) (-1) → (w *ᵥ v) p = 0)
    (hw_col : ∀ p q, D p + gradedGrade X (s + 1) q ≤ 0 →
      w p (Sum.map id Fin.rev k) = 0 ∨ v q = 0) :
    ((formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) (stringMap X X' s N c) *
        stringMap X X' s N c) *ᵥ v) k =
      ((formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) w * w) *ᵥ v) k := by
  set J := gradedGram X (s + 1) N
  set J' := gradedGram X' s N
  by_cases hJu : IsUnit J.det
  · have hJ : J.IsHermitian := isHermitian_gradedGram hNs
    have hJ' : J'.IsHermitian := isHermitian_gradedGram hNs
    have hJ_unit : IsUnit (J (Sum.map id Fin.rev k) k) := by
      have h1 : (J⁻¹ * J) k k = 1 := by rw [Matrix.nonsing_inv_mul J hJu, Matrix.one_apply_eq]
      have h2 : (J⁻¹ * J) k k = J⁻¹ k (Sum.map id Fin.rev k) * J (Sum.map id Fin.rev k) k :=
        vecMul_gradedGram_apply_sumMap_rev N (J⁻¹ k) k
      exact isUnit_of_mul_isUnit_right ((h2.symm.trans h1) ▸ isUnit_one)
    have hmul_eq : j * J (Sum.map id Fin.rev k) k *
        (((formAdjoint J J' (stringMap X X' s N c) * stringMap X X' s N c) *ᵥ v) k -
          ((formAdjoint J J' w * w) *ᵥ v) k) = 0 := by
      refine hψ_nd _ fun t ↦ ?_
      let x : X ⊕ Fin (s + 1) → R := Pi.single (Sum.map id Fin.rev k) (star t)
      have hx_grade : ∀ q, gradedGrade X (s + 1) q < -gradedGrade X (s + 1) k → x q = 0 := by
        intro q hq
        refine Pi.single_eq_of_ne (fun hqk ↦ ?_) _
        have := gradedGrade_sumMap_rev k; rw [← hqk] at this; omega
      obtain ⟨u, hu_mem, hu_val⟩ := exists_mem_gradedUnipotent_val_eq_siegelTransvection hJ
        (le_max_left 0 (gradedGrade X (s + 1) k)) (fun p hp ↦ hv p (by omega))
        (fun q hq ↦ hx_grade q (by omega))
      have hu_deg2 := raisesDegree_siegelTransvection_sub_one_of_le (N := N) (w := -x)
        (starRingEnd R) 1 (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))) (r := 2)
        (a := max 1 (2 + gradedGrade X (s + 1) k)) (b := -gradedGrade X (s + 1) k)
        (by omega) (by omega) hv (fun q hq ↦ by rw [Pi.neg_apply, hx_grade q hq, neg_zero])
      have hu_filt : u ∈ gradedUnipotentFiltration X (s + 1) N 2 :=
        mem_gradedUnipotentFiltration_iff.2 ⟨hu_mem, hu_val ▸ hu_deg2⟩
      have hphase := hsurv u hu_filt fun p l hpl ↦
        hu_val ▸ mul_siegelTransvection_sub_one_apply_eq_zero hv hwv hw_col hpl
      rw [hu_val, map_half_mul_trace_formAdjoint_siegelTransvection hJ hJu hJ' hjs hψ_star,
        map_half_mul_trace_formAdjoint_siegelTransvection hJ hJu hJ' hjs hψ_star] at hphase
      have heval (y : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) :
          j * (star x ⬝ᵥ (yᴴ * J' * y) *ᵥ v) =
            t * (j * J (Sum.map id Fin.rev k) k * ((formAdjoint J J' y * y) *ᵥ v) k) := by
        have hmul : yᴴ * J' * y = J * (formAdjoint J J' y * y) := by
          rw [← Matrix.mul_assoc, ← mul_formAdjoint hJu]
        have hrev : Sum.map id Fin.rev (Sum.map id Fin.rev k) = k := by rcases k with x | a <;> simp
        rw [hmul, ← mulVec_mulVec, ← Pi.single_star, star_star, single_dotProduct,
          gradedGram_mulVec_apply_sumMap_rev, hrev]
        ring
      rw [heval, heval] at hphase
      rw [mul_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, hphase,
        ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact sub_eq_zero.mp (hJ_unit.mul_right_eq_zero.mp (hj.mul_left_eq_zero_iff.mp
      (by rwa [mul_assoc] at hmul_eq)))
  · simp [formAdjoint_def, nonsing_inv_apply_not_isUnit J hJu]

end CommRing

end TauCeti
