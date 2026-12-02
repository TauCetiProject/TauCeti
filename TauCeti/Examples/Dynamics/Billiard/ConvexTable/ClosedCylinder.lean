/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder

/-!
# The billiard ball map on the closed cylinder: checks

Checks for `TauCeti.ConvexTable.closedBilliardLift` and
`TauCeti.ConvexTable.closedBilliardHomeomorph`:

* on the circle of radius `R` the extended lift is `(s, δ) ↦ (s + 2Rδ, δ)` on `[0, π]`, the
  identity at `δ = 0` and the translation by `2πR = ℓ` at `δ = π`;
* the billiard lift itself is junk on `δ = π`: the defining set is empty there, so `s₁` is the
  junk value `0` rather than `s + ℓ`;
* in the coordinate `v = cos δ` of the underlying strictly convex billiard table the two boundary
  circles are `v = 1` (identity) and `v = −1` (translation by `ℓ`).
-/

public section

noncomputable section

open Set Complex TauCeti ConvexTable
open scoped ComplexConjugate

namespace TauCeti.Examples.ConvexTableClosedCylinder

attribute [local instance] Complex.finrank_real_complex_fact

/-- On the circle of radius `R` the extended lift is `(s, δ) ↦ (s + 2Rδ, δ)` on all of
`[0, π]`. -/
example (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ) (δ : Icc 0 Real.pi) :
    (circle R).closedBilliardLift (s, δ) = (s + 2 * R * δ, δ) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [closedBilliardLift_apply_fst, exitParam_circle R s δ.property]
  · rcases eq_or_lt_of_le δ.property.1 with h0 | h0
    · have hδ : δ = ⟨0, le_rfl, Real.pi_pos.le⟩ := Subtype.ext h0.symm
      subst hδ
      simp
    rcases eq_or_lt_of_le δ.property.2 with hπ | hπ
    · have hδ : δ = ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ := Subtype.ext hπ
      subst hδ
      simp
    have h := congrArg Prod.snd ((circle R).closedBilliardLift_of_mem_Ioo s (δ := δ) ⟨h0, hπ⟩)
    rw [billiardLift_circle R s ⟨h0, hπ⟩] at h
    exact h

/-- On the circle the extended lift at `δ = π` is the translation by the perimeter `2πR`. -/
example (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ) :
    ((circle R).closedBilliardLift (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩)).1 =
      s + 2 * Real.pi * R := by
  simp

/-- The billiard lift is junk on `δ = π`: no point of the curve lies on or to the left of the
line through `γ(s)` in the direction `−τ(s)`, so the infimum is `sInf ∅ = 0`, not `s + ℓ`. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (s : ℝ) :
    (T.billiardLift (s, Real.pi)).1 = 0 := by
  have hset : {t | t ∈ Ioo s (s + ℓ) ∧
      0 ≤ (conj (exp (Real.pi * I) * deriv T s) * (T t - T s)).im} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ⟨ht, h⟩ => ?_
    have hne : (s : AddCircle ℓ) ≠ t := fun h' =>
      ht.1.ne (T.injOn_Ico s ⟨le_rfl, lt_add_of_pos_right s Fact.out⟩ ⟨ht.1.le, ht.2⟩
        ((T.apply_eq_apply_iff).2 h'))
    have hpos := T.im_conj_deriv_mul_sub_pos hne
    rw [exp_pi_mul_I] at h
    simp only [map_neg, neg_mul, neg_im, one_mul] at h
    linarith
  rw [billiardLift_def]
  simp only
  rw [hset, Real.sInf_empty]

/-- In the coordinate `v = cos δ` the boundary circle `v = 1` is fixed. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (s : ℝ) :
    T.toStrictConvexBilliardTable.closedNextParam s 1 = s :=
  T.toStrictConvexBilliardTable.closedNextParam_one s

/-- In the coordinate `v = cos δ` the boundary circle `v = −1` is translated by `ℓ`. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (s : ℝ) :
    T.toStrictConvexBilliardTable.closedNextParam s (-1) = s + ℓ := by
  rw [StrictConvexBilliardTable.closedNextParam_neg_one, toStrictConvexBilliardTable_period]

end TauCeti.Examples.ConvexTableClosedCylinder
