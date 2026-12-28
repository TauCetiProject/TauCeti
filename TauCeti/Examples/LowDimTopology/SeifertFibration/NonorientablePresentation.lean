/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.SeifertFibration.NonorientablePresentation
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Marked examples for the nonorientable Seifert presentation

The examples calculate with the images of the original cross-cap, exceptional, and fibre
generators. In particular, the presentation in the roadmap's real-projective-space connected
sum check has abelianization of order four even when its Euler number is zero.
-/

public section

open Group TauCeti.NonorientableSeifert

namespace TauCeti.Examples.NonorientableSeifert

private noncomputable def noExceptionalEvenMap (b : ℤ) (hb : Even b) :
    Residual (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b →ₗ[ℤ] ZMod 2 × ZMod 2 := by
  let f : Generator 1 0 → ZMod 2 × ZMod 2
    | .crosscap _ => (1, 0)
    | .fibre => (0, 1)
    | .exceptional j => j.elim0
  refine liftMarks f (liftMarks_conditions f (fun _ => by decide) (fun j => j.elim0) ?_)
  have hz : (b : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mpr
    (by simpa using even_iff_two_dvd.mp hb)
  rw [Fin.sum_univ_one]
  change (0, 0) + (2 : ℤ) • ((1, 0) : ZMod 2 × ZMod 2) - b • (0, 1) = 0
  apply Prod.ext
  · simpa [zsmul_eq_mul] using (show (2 : ZMod 2) = 0 by decide)
  · simp [zsmul_eq_mul, hz]

/-- With one cross-cap, no exceptional fibres, and even obstruction, the cross-cap and fibre
give the two factors of order two. -/
noncomputable def noExceptionalEven (b : ℤ) (hb : Even b) :
    Additive (Group.Abelianization (Presented 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b)) ≃ₗ[ℤ]
      ZMod 2 × ZMod 2 := by
  let f := noExceptionalEvenMap b hb
  letI := finite_residual (α := (Fin.elim0 : Fin 0 → ℤ)) (β := (Fin.elim0 : Fin 0 → ℤ)) (b := b)
    (fun j => j.elim0)
  refine (abelianizationEquiv 1 _ _ b).trans (LinearEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨?_, ?_⟩))
  · rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨u • mark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b (.crosscap 0) +
      v • mark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b .fibre, ?_⟩
    simp [f, noExceptionalEvenMap, Prod.smul_mk, zsmul_eq_mul]
  · rw [natCard_residual, Nat.card_prod, Nat.card_zmod]
    simp

example :
    noExceptionalEven 0 (by decide)
      (abelianMark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0 (.crosscap 0)) = (1, 0) := by
  simp [noExceptionalEven, noExceptionalEvenMap]

example :
    noExceptionalEven 0 (by decide)
      (abelianMark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0 .fibre) = (0, 1) := by
  simp [noExceptionalEven, noExceptionalEvenMap]

private noncomputable def noExceptionalOddMap (b : ℤ) (hb : Odd b) :
    Residual (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b →ₗ[ℤ] ZMod 4 := by
  let f : Generator 1 0 → ZMod 4
    | .crosscap _ => 1
    | .fibre => 2
    | .exceptional j => j.elim0
  refine liftMarks f (liftMarks_conditions f (fun _ => by decide) (fun j => j.elim0) ?_)
  have hz : (b : ZMod 4) * 2 = 2 := by
    obtain ⟨t, ht⟩ := hb
    rw [ht]
    push_cast
    have h : (4 : ZMod 4) = 0 := by decide
    linear_combination (t : ZMod 4) * h
  rw [Fin.sum_univ_one]
  simpa [f, zsmul_eq_mul] using (sub_eq_zero.mpr hz.symm :
    (2 : ZMod 4) - (b : ZMod 4) * 2 = 0)

/-- With one cross-cap, no exceptional fibres, and odd obstruction, the cross-cap
maps to one and the fibre maps to two in the cyclic group of order four. -/
noncomputable def noExceptionalOdd (b : ℤ) (hb : Odd b) :
    Additive (Group.Abelianization (Presented 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b)) ≃ₗ[ℤ]
      ZMod 4 := by
  let f := noExceptionalOddMap b hb
  letI := finite_residual (α := (Fin.elim0 : Fin 0 → ℤ)) (β := (Fin.elim0 : Fin 0 → ℤ)) (b := b)
    (fun j => j.elim0)
  refine (abelianizationEquiv 1 _ _ b).trans (LinearEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨?_, ?_⟩))
  · intro x
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨u • mark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b (.crosscap 0),
      by simp [f, noExceptionalOddMap, zsmul_eq_mul]⟩
  · rw [natCard_residual, Nat.card_zmod]
    simp

example :
    noExceptionalOdd 1 (by decide)
      (abelianMark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 1 (.crosscap 0)) = 1 := by
  simp [noExceptionalOdd, noExceptionalOddMap]

example :
    noExceptionalOdd 1 (by decide)
      (abelianMark 1 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 1 .fibre) = 2 := by
  simp [noExceptionalOdd, noExceptionalOddMap]

private noncomputable def eightMap :
    Residual (n := 1) (fun _ => 2) (fun _ => 1) 0 →ₗ[ℤ] ZMod 8 := by
  let f : Generator 1 1 → ZMod 8
    | .crosscap _ => 1
    | .exceptional _ => 6
    | .fibre => 4
  refine liftMarks f (liftMarks_conditions f (fun _ => by decide) (fun _ => ?_) ?_)
  · change (2 : ℤ) • (6 : ZMod 8) + (1 : ℤ) • (4 : ZMod 8) = 0
    decide
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]
    decide

/-- The single pair (2,1) with one cross-cap and obstruction zero gives order eight,
with the cross-cap, exceptional, and fibre marks equal to one, six, and four. -/
noncomputable def orderEight :
    Additive (Group.Abelianization (Presented (n := 1) 1 (fun _ => 2) (fun _ => 1) 0)) ≃ₗ[ℤ]
      ZMod 8 := by
  letI := finite_residual (α := fun _ : Fin 1 => 2) (β := fun _ => 1) (b := 0)
    (fun _ => by decide)
  refine (abelianizationEquiv 1 _ _ 0).trans (LinearEquiv.ofBijective eightMap
    ((Nat.bijective_iff_surjective_and_card eightMap).mpr ⟨?_, ?_⟩))
  · intro x
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨u • mark 1 (fun _ => 2) (fun _ => 1) 0 (.crosscap 0),
      by simp [eightMap, zsmul_eq_mul]⟩
  · rw [natCard_residual, Nat.card_zmod]
    norm_num [Fin.sum_univ_one, Fin.prod_univ_one]

example :
    orderEight (abelianMark 1 (fun _ : Fin 1 => 2) (fun _ => 1) 0 (.crosscap 0)) = 1 := by
  simp [orderEight, eightMap]

example :
    orderEight (abelianMark 1 (fun _ : Fin 1 => 2) (fun _ => 1) 0 (.exceptional 0)) = 6 := by
  simp [orderEight, eightMap]

example :
    orderEight (abelianMark 1 (fun _ : Fin 1 => 2) (fun _ => 1) 0 .fibre) = 4 := by
  simp [orderEight, eightMap]

/-- With two cross-caps the free generator is the second cross-cap. For even obstruction,
the sum of the two cross-caps and the fibre give the two order-two factors. -/
noncomputable def twoCrosscapsEven (b : ℤ) (hb : Even b) :
    Additive (Group.Abelianization (Presented 2 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b)) ≃ₗ[ℤ]
      ℤ × (ZMod 2 × ZMod 2) :=
  (abelianizationEquivProd 1 Fin.elim0 Fin.elim0 b).trans
    ((Finsupp.uniqueLinearEquiv ℤ ℤ (0 : Fin 1)).prodCongr
      ((abelianizationEquiv 1 Fin.elim0 Fin.elim0 b).symm.trans (noExceptionalEven b hb)))

/-- With two cross-caps and odd obstruction, the residual factor is cyclic of order four. -/
noncomputable def twoCrosscapsOdd (b : ℤ) (hb : Odd b) :
    Additive (Group.Abelianization (Presented 2 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 b)) ≃ₗ[ℤ]
      ℤ × ZMod 4 :=
  (abelianizationEquivProd 1 Fin.elim0 Fin.elim0 b).trans
    ((Finsupp.uniqueLinearEquiv ℤ ℤ (0 : Fin 1)).prodCongr
      ((abelianizationEquiv 1 Fin.elim0 Fin.elim0 b).symm.trans (noExceptionalOdd b hb)))

example :
    twoCrosscapsEven 0 (by decide)
      (abelianMark 2 Fin.elim0 Fin.elim0 0 (.crosscap (0 : Fin 1).succ)) = (1, 0, 0) := by
  unfold twoCrosscapsEven
  rw [LinearEquiv.trans_apply, abelianizationEquivProd_succ]
  simp [Finsupp.uniqueLinearEquiv]
  rfl

example :
    twoCrosscapsOdd 1 (by decide) (abelianMark 2 Fin.elim0 Fin.elim0 1 .fibre) = (0, 2) := by
  simp [twoCrosscapsOdd, noExceptionalOdd, noExceptionalOddMap]

example : Module.finrank ℤ
    (Additive (Group.Abelianization (Presented 2 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0))) = 1 :=
  finrank_abelianization 1 fun j => j.elim0

example : Nat.card (Residual (n := 1) (fun _ => -2) (fun _ => 1) 0) = 8 := by
  rw [natCard_residual]
  norm_num [Fin.prod_univ_one]

example : Infinite (Residual (n := 1) (fun _ => 0) (fun _ => 0) 0) :=
  infinite_residual ⟨0, rfl⟩


private noncomputable def zeroGenusToInt :
    Homology 0 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0 →ₗ[ℤ] ℤ := by
  let f : Generator 0 0 → ℤ
    | .crosscap i => i.elim0
    | .exceptional j => j.elim0
    | .fibre => 1
  exact liftMarks f (liftMarks_conditions f (fun i => i.elim0) (fun j => j.elim0) (by simp))

-- Without a cross-cap, the source-shaped relations impose no fibre torsion.
example : Infinite (Group.Abelianization (Presented 0 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0)) := by
  have h : Function.Surjective zeroGenusToInt := by
    intro z
    refine ⟨z • mark 0 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0 .fibre, ?_⟩
    simp [zeroGenusToInt]
  let : Infinite (Homology 0 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0) := Infinite.of_surjective _ h
  exact Infinite.of_injective _
    (abelianizationEquiv 0 (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 0).symm.injective

-- If fibre torsion is imposed separately in that rank-one integral presentation,
-- the quotient has order two, outside the positive-genus matrix formula.
example : Nat.card (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) = 2 := by
  rw [Nat.card_congr (Int.quotientSpanEquivZMod (2 : ℤ)).toEquiv, Nat.card_zmod]
  rfl

-- A signed section shift and the preserved exceptional mark.
example :
    sectionShiftAbelianization (g := 1) (α := fun _ : Fin 1 => -2) (β := fun _ => 1) (b := 0)
      (fun _ => 1) (abelianMark 1 (fun _ => -2) (fun _ => 1 + -2 * 1)
        (0 - ∑ _ : Fin 1, 1) (.exceptional 0)) =
      abelianMark 1 (fun _ : Fin 1 => -2) (fun _ => 1) 0 (.exceptional 0) -
        abelianMark 1 (fun _ => -2) (fun _ => 1) 0 .fibre := by
  rw [sectionShiftAbelianization_of]
  exact congrArg (_ - ·) (one_smul ℤ _)

-- Inserting a regular pair forces its new mark to vanish.
example :
    regularPairAbelianization (α := (Fin.elim0 : Fin 0 → ℤ)) (β := Fin.elim0) (b := 1) 1
      (abelianMark 1 (Fin.cons 1 Fin.elim0) (Fin.cons 0 Fin.elim0) 1 (.exceptional 0)) = 0 := by
  simp

-- Orientation reversal acts on the exceptional mark, including its fibre correction.
example :
    orientationReverseAbelianization (α := fun _ : Fin 1 => 2) (β := fun _ => 1) (b := 0) 1
      (abelianMark 1 (fun _ => 2) (fun _ => 2 - 1) (-0 - (1 : ℕ)) (.exceptional 0)) =
      -abelianMark 1 (fun _ : Fin 1 => 2) (fun _ => 1) 0 (.exceptional 0) -
        abelianMark 1 (fun _ => 2) (fun _ => 1) 0 .fibre := by
  rw [orientationReverseAbelianization_of, reversedMarks_exceptional]

-- A nontrivial cross-cap enumeration acts on the corresponding native mark.
example :
    reindexAbelianization (α := (Fin.elim0 : Fin 0 → ℤ)) (β := Fin.elim0) (b := 0)
      (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin 0))
      (abelianMark 2 Fin.elim0 Fin.elim0 0 (.crosscap 0)) =
        abelianMark 2 Fin.elim0 Fin.elim0 0 (.crosscap 1) := by
  rw [reindexAbelianization_of, reindexGenerator_crosscap, Equiv.swap_apply_left]
  rfl

end TauCeti.Examples.NonorientableSeifert
