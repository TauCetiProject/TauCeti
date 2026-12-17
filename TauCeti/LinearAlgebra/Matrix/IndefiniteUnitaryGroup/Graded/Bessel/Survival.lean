/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.SiegelTransvection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Star.Pi
import TauCeti.Data.Sum.Basic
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

When `ψ` is `star`-invariant and primitive, testing with the Eichler (Siegel) transvections of
`Graded/SiegelTransvection.lean` shows that `((T† * T) *ᵥ v) k = ((w† * w) *ᵥ v) k` for every
vector `v` and index `k` meeting the grade support conditions
(`TauCeti.SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq`).

## Main definitions

* `TauCeti.SurvivesUnipotentTwists`: survival of a matrix `w` under unipotent twists for target
  weights `D`.

## Main results

* `Matrix.map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection`: for invertible `2`,
  Hermitian `J` with unit `det J`, Hermitian `J'`, skew-adjoint `j`, and `star`-invariant `ψ`,
  evaluates `ψ (⅟2 * j * tr (y† * (y * S(v, -x, -⅟2 * ⟨x, J x⟩))))` as
  `ψ (j * ⟨x, yᴴ J' y v⟩)`.
* `TauCeti.SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq`: for a `star`-invariant
  primitive additive character `ψ`, equality of `(T† * T) *ᵥ v` and `(w† * w) *ᵥ v` at coordinate
  `k` under support conditions.

## Provenance

Adapted from `New.Grading.Survives` and
`New.Grading.formAdjoint_mul_self_mulVec_apply_eq_of_survives` in
`grh/src/Lib/Weil/Periods/BesselIntegral.lean` of lsernau/grh-lean (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from adelic matrices over a CM field with `stdAddChar` to any commutative star-ring with invertible
`2` and any `star`-invariant primitive additive character.
-/

public section

namespace Matrix

/-- For Hermitian `J` (invertible) and `J'`, skew-adjoint `j`, and the Eichler map
`u = S(v, -x, -⅟2 * ⟨x, J x⟩)`, a `star`-invariant additive character `ψ` evaluates
`⅟2 * j * tr (y† * (y * u))` to `ψ (j * ⟨x, yᴴ J' y v⟩)`. -/
theorem map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection {R M n m : Type*}
    [CommRing R] [StarRing R] [Invertible (2 : R)] [Monoid M]
    [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n R} {J' : Matrix m m R} (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) {j : R} (hjs : star j = -j) {ψ : AddChar R M}
    (hψ_star : ∀ z, ψ (star z) = ψ z) (y : Matrix m n R) (v x : n → R) :
    ψ (⅟2 * j * (formAdjoint J J' y *
        (y * J.siegelTransvection (starRingEnd R) 1 v (-x)
          (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))))).trace) =
      ψ (j * (star x ⬝ᵥ (yᴴ * J' * y) *ᵥ v)) := by
  refine AddChar.map_eq_of_add_star_eq R ψ hψ_star ?_
  set H : Matrix n n R := yᴴ * J' * y with hH_def
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul y hJ'
  have hstar2 : star (⅟2 : R) = ⅟2 := by simpa using star_invOf (2 : R)
  have hJA : J * (formAdjoint J J' y * y) = H := by
    rw [← Matrix.mul_assoc, mul_formAdjoint hJu, hH_def]
  have h_star_tr : star (formAdjoint J J' y * y).trace = (formAdjoint J J' y * y).trace := by
    rw [formAdjoint_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, ← hH_def,
      hH.star_trace_mul J⁻¹, hJ.inv.eq]
  rw [← Matrix.mul_assoc, trace_mul_siegelTransvection, hJA]
  simp only [TauCeti.starRingEnd_comp_eq_star, star_neg, neg_dotProduct, mulVec_add, mulVec_neg,
    mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, one_mul,
    star_mul', star_add, star_sub, star_neg, hstar2, hjs, h_star_tr,
    hH.star_dotProduct_mulVec_comm, hJ.star_dotProduct_mulVec_comm]
  linear_combination (star x ⬝ᵥ H *ᵥ v - star v ⬝ᵥ H *ᵥ x) * j *
    invOf_two_add_invOf_two (R := R)

end Matrix

open Matrix

namespace TauCeti

section CommRing

variable {R M : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] [CommMonoid M]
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
    rw [siegelTransvection_def]
    simp [starRingEnd_comp_eq_star, vecMulVec_neg, neg_vecMul]
    abel
  rw [hU]
  simp only [Matrix.mul_add, Matrix.add_apply, mul_vecMulVec, vecMulVec_apply]
  have h1 : (w *ᵥ (-x + (-ς) • v)) p * (star v ᵥ* gradedGram X (s + 1) N) l = 0 := by
    by_cases hl : (star v ᵥ* gradedGram X (s + 1) N) l = 0
    · rw [hl, mul_zero]
    · have hvl : v (Sum.map id Fin.rev l) ≠ 0 := fun h ↦ by
        rw [vecMul_gradedGram_apply] at hl; exact hl (by simp [h])
      have hge := not_lt.1 (mt (hv _) hvl)
      rw [gradedGrade_sumMap_rev] at hge
      have hwcol : w p (Sum.map id Fin.rev k) = 0 :=
        (hw_col p (Sum.map id Fin.rev l) (by rw [gradedGrade_sumMap_rev]; omega)).resolve_right hvl
      have hwx : (w *ᵥ x) p = 0 := by simp [x, mulVec_single, hwcol]
      simp [mulVec_add, mulVec_neg, mulVec_smul, hwx, hwv p (by omega)]
  have h2 : (w *ᵥ v) p * (star x ᵥ* gradedGram X (s + 1) N) l = 0 := by
    by_cases hl : (star x ᵥ* gradedGram X (s + 1) N) l = 0
    · rw [hl, mul_zero]
    · rw [vecMul_gradedGram_apply] at hl
      have hxl : x (Sum.map id Fin.rev l) ≠ 0 := fun h ↦ hl (by simp [h])
      have hlk : l = k := (Function.Involutive.sumMap (fun _ ↦ rfl) Fin.rev_involutive).injective
        (by_contra fun h ↦ hxl (Pi.single_eq_of_ne h _))
      subst hlk; rw [hwv p (by omega), zero_mul]
  rw [h1, h2, add_zero]

omit [Invertible (2 : R)] in
/-- Evaluating `j * ⟨e_{rev k} * star t, (yᴴ * J' * y) v⟩` via `J * (y† * y)` extracts coordinate
`k` of `(y† * y) *ᵥ v` scaled by `t * j * J (rev k) k`. -/
private theorem mul_star_single_dotProduct_conjTranspose_mul_mul_mulVec
    (hJu : IsUnit (gradedGram X (s + 1) N).det) (y : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R)
    (v : X ⊕ Fin (s + 1) → R) (k : X ⊕ Fin (s + 1)) (t : R) :
    j * (star (Pi.single (Sum.map id Fin.rev k) (star t)) ⬝ᵥ
        (yᴴ * gradedGram X' s N * y) *ᵥ v) =
      t * (j * gradedGram X (s + 1) N (Sum.map id Fin.rev k) k *
        ((formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) y * y) *ᵥ v) k) := by
  have hmul : yᴴ * gradedGram X' s N * y =
      gradedGram X (s + 1) N *
        (formAdjoint (gradedGram X (s + 1) N) (gradedGram X' s N) y * y) := by
    rw [← Matrix.mul_assoc, ← mul_formAdjoint hJu]
  rw [hmul]
  simp [← mulVec_mulVec, gradedGram_mulVec_apply, Fin.rev_involutive.comp_self]
  ring

/-- **Action of `w† * w` on vectors supported in high grades.** If `w` survives the unipotent twists
for target weights `D`, a `star`-invariant primitive additive character `ψ`, a self-adjoint `N`,
and a skew-adjoint left-regular `j`, then `((T† * T) *ᵥ v) k = ((w† * w) *ᵥ v) k` for every `v` and
`k` satisfying the three grade-support conditions `hv`, `hwv`, and `hw_col`. -/
theorem SurvivesUnipotentTwists.formAdjoint_mul_self_mulVec_apply_eq
    {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hsurv : SurvivesUnipotentTwists X X' s N c j ψ D w)
    (hNs : star N = N) (hj : IsLeftRegular j) (hjs : star j = -j)
    (hψ_star : ∀ z, ψ (star z) = ψ z) (hψ : ψ.IsPrimitive)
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
  -- Split on whether `J` is invertible; when `J` is singular, `J⁻¹ = 0` so both sides vanish.
  by_cases hJu : IsUnit J.det
  · have hJ : J.IsHermitian := isHermitian_gradedGram hNs
    have hJ' : J'.IsHermitian := isHermitian_gradedGram hNs
    have hJ_unit : IsUnit (J (Sum.map id Fin.rev k) k) :=
      isUnit_gradedGram_apply_sumMap_rev hJu k
    -- By primitivity of `ψ`, it suffices to show `ψ (t * Δ) = 1` for every `t : R`.
    have hmul_eq : j * J (Sum.map id Fin.rev k) k *
        (((formAdjoint J J' (stringMap X X' s N c) * stringMap X X' s N c) *ᵥ v) k -
          ((formAdjoint J J' w * w) *ᵥ v) k) = 0 := by
      by_contra hne
      refine hψ hne (DFunLike.ext _ _ fun t ↦ ?_)
      rw [AddChar.mulShift_apply, one_apply, mul_comm]
      let x : X ⊕ Fin (s + 1) → R := Pi.single (Sum.map id Fin.rev k) (star t)
      have hx_grade : ∀ q, gradedGrade X (s + 1) q < -gradedGrade X (s + 1) k → x q = 0 := by
        intro q hq
        refine Pi.single_eq_of_ne (fun hqk ↦ ?_) _
        have := gradedGrade_sumMap_rev k; rw [← hqk] at this; omega
      -- Build the Eichler twist in `U^{≥2}` and evaluate both sides of `hsurv` on it.
      obtain ⟨u, hu_filt, hu_val⟩ := exists_mem_gradedUnipotentFiltration_val_eq_siegelTransvection
        hJ (r := 2) (a := max 1 (2 + gradedGrade X (s + 1) k)) (b := -gradedGrade X (s + 1) k)
        (by omega) (by omega) hv hx_grade
      have hphase := hsurv u hu_filt fun p l hpl ↦
        hu_val ▸ mul_siegelTransvection_sub_one_apply_eq_zero hv hwv hw_col hpl
      rw [hu_val, map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection hJ hJu hJ' hjs hψ_star,
        map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection hJ hJu hJ' hjs hψ_star] at hphase
      rw [mul_star_single_dotProduct_conjTranspose_mul_mul_mulVec hJu,
        mul_star_single_dotProduct_conjTranspose_mul_mul_mulVec hJu] at hphase
      rw [mul_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, hphase]
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    -- Cancel the left-regular factor `j` and the unit entry `J (rev k) k`.
    exact sub_eq_zero.mp (hJ_unit.mul_right_eq_zero.mp (hj.mul_left_eq_zero_iff.mp
      (by rwa [mul_assoc] at hmul_eq)))
  · simp [formAdjoint_def, nonsing_inv_apply_not_isUnit J hJu]

end CommRing

end TauCeti
