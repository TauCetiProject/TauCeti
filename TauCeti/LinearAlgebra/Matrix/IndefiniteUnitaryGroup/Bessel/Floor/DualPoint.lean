/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Affine parametrization of vectors dual to `e_a` on a floor

For a floor `a : Fin ϱ` and a semiring `R`, `TauCeti.dualPoint a (c, v)` sends
`(c, v) : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)` to the vector
`e*_a + v + c e_a` in `SplitIndex ϱ μ → R` (where `v` is extended by zero off floors strictly above
`a`). Over a star semiring `R`, its pairing with itself under `TauCeti.splitGram ϱ T` is
`c + star c + h(v, v)` (`TauCeti.star_dualPoint_dotProduct_splitGram_mulVec`).

## Main definitions and results

* `TauCeti.dualPoint`, `TauCeti.dualPoint_def`, `TauCeti.dualPoint_inl_self`,
  `TauCeti.dualPoint_eStar_self`, `TauCeti.dualPoint_of_le`, `TauCeti.dualPoint_of_lt`:
  affine parametrization `(c, v) ↦ e*_a + v + c e_a` and its coordinate evaluations.
* `TauCeti.star_dualPoint_dotProduct_splitGram_mulVec`: split-form pairing
  `h(e*_a + v + c e_a, e*_a + v + c e_a) = c + star c + h(v, v)`.

## Provenance

Adapted from `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` (`New.Floors.leFibreMeasure_dualVector`),
generalized to an arbitrary semiring `R` and arbitrary middle block `T` on `SplitIndex ϱ μ`.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Semiring R] {ϱ : ℕ} {μ : Type*} [DecidableEq μ]

/-- Affine parametrization `(c, v) ↦ e*_a + v + c e_a` of vectors in `SplitIndex ϱ μ → R` with
`e*_a`-coordinate `1`, where `v` is supported on floors strictly above `a`. -/
noncomputable def dualPoint (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) : SplitIndex ϱ μ → R :=
  Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 + p.1 • Pi.single (.inl a) 1

/-- Unfolding lemma for `TauCeti.dualPoint`. -/
theorem dualPoint_def (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p =
      Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 +
        p.1 • Pi.single (.inl a) 1 := (rfl)

/-- The `e_a`-coordinate of `dualPoint a (c, v)` is `c`. -/
@[simp]
theorem dualPoint_inl_self (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p (.inl a) = p.1 := by
  simp [dualPoint]

/-- The `e*_a`-coordinate of `dualPoint a (c, v)` is `1`. -/
@[simp]
theorem dualPoint_eStar_self (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R)) :
    dualPoint a p (.inr (.inr a)) = 1 := by
  simp [dualPoint]

/-- On floors strictly above `a`, `dualPoint a (c, v)` agrees with `v`. -/
@[simp]
theorem dualPoint_of_le (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R))
    {i : SplitIndex ϱ μ} (hi : a + 1 ≤ splitFloor i) :
    dualPoint a p i = p.2 ⟨i, hi⟩ := by
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hi,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- On floors strictly below `a`, `dualPoint a (c, v)` vanishes. -/
@[simp]
theorem dualPoint_of_lt (a : Fin ϱ)
    (p : R × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R))
    {i : SplitIndex ϱ μ} (hi : splitFloor i < a) :
    dualPoint a p i = 0 := by
  have hnot : ¬(a + 1 ≤ splitFloor i) := by omega
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply' (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hnot,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- The split-form pairing of `e*_a + v + c e_a` with itself is `c + star c + h(v, v)`. -/
theorem star_dualPoint_dotProduct_splitGram_mulVec [StarRing R] [Fintype μ]
    {T : Matrix μ μ R} (a : Fin ϱ)
    (c : R) (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R) :
    star (dualPoint a (c, v)) ⬝ᵥ splitGram ϱ T *ᵥ dualPoint a (c, v) =
      c + star c +
        star (Function.extend Subtype.val v 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 := by
  have hsingle : c • (Pi.single (.inl a) (1 : R) : SplitIndex ϱ μ → R) = Pi.single (.inl a) c := by
    ext i; by_cases hi : i = .inl a <;> simp [hi]
  have h1 : star (Pi.single (.inl a) c : SplitIndex ϱ μ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 = 0 := by
    rw [Pi.star_single, single_dotProduct, splitGram_mulVec_apply_inl,
      extend_floor_apply_eStar, mul_zero]
  have h2 : star (Pi.single (.inr (.inr a)) (1 : R) : SplitIndex ϱ μ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 = 0 := by
    rw [star_single_eStar_dotProduct_splitGram_mulVec, extend_floor_apply_e]
  have h3 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) c = 0 := by
    rw [dotProduct_mulVec, dotProduct_single, vecMul_splitGram_apply_inl, Pi.star_apply,
      extend_floor_apply_eStar, star_zero, zero_mul]
  have h4 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) (1 : R) = 0 := by
    rw [dotProduct_mulVec, dotProduct_single_one, vecMul_splitGram_apply_eStar, Pi.star_apply,
      extend_floor_apply_e, star_zero]
  have h5 : star (Pi.single (.inl a) c : SplitIndex ϱ μ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) (1 : R) = star c := by
    rw [Pi.star_single, single_dotProduct, splitGram_mulVec_apply_inl, Pi.single_eq_same, mul_one]
  have h6 : star (Pi.single (.inr (.inr a)) (1 : R) : SplitIndex ϱ μ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) c = c := by
    rw [star_single_eStar_dotProduct_splitGram_mulVec, Pi.single_eq_same]
  have h7 : star (Pi.single (.inl a) c : SplitIndex ϱ μ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) c = 0 := by
    rw [Pi.star_single, single_dotProduct, splitGram_mulVec_apply_inl,
      Pi.single_eq_of_ne Sum.inr_ne_inl, mul_zero]
  simp only [dualPoint, hsingle, star_add, add_dotProduct, mulVec_add, dotProduct_add,
    h1, h2, h3, h4, h5, h6, h7, star_single_eStar_dotProduct_splitGram_mulVec,
    Pi.single_eq_of_ne Sum.inl_ne_inr, add_zero, zero_add]
  ac_rfl

end TauCeti
