/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.Billiard.GeneratingFunction
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.Deriv.Norm.Sub
import TauCeti.Topology.Order.OrderClosed

/-!
# The chord length of a convex table

Let `γ` be a convex table of perimeter `ℓ` and billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`). The chord length `L(s, s₁) = |γ(s₁) − γ(s)|`
(`TauCeti.ConvexTable.chordLength`) is minus the generating function `S` of the underlying strictly
convex billiard table (`TauCeti.StrictConvexBilliardTable.generatingFunction`), and on the open set
`s < s₁ < s + ℓ`:

* its ends are distinct points (`TauCeti.ConvexTable.apply_ne_of_mem_Ioo`), so it is positive
  (`TauCeti.ConvexTable.chordLength_pos`) and of class `C^k`
  (`TauCeti.ConvexTable.contDiffOn_chordLength`), in particular differentiable
  (`TauCeti.ConvexTable.differentiableAt_chordLength`), and invariant under the diagonal
  translation (`TauCeti.ConvexTable.chordLength_add_period`) and under translating either argument
  alone (`TauCeti.ConvexTable.chordLength_add_period_left`,
  `TauCeti.ConvexTable.chordLength_add_period_right`);
* with `u` the unit vector along the chord (`TauCeti.ConvexTable.chordDir`) and `τ` the unit
  tangent, `∂L/∂s = −⟨τ(s), u⟩` and `∂L/∂s₁ = ⟨τ(s₁), u⟩`
  (`TauCeti.ConvexTable.hasDerivAt_chordLength_left_of_ne`,
  `TauCeti.ConvexTable.hasDerivAt_chordLength_right_of_ne`), so
  `dL = ⟨τ(s₁), u⟩ ds₁ − ⟨τ(s), u⟩ ds` (`TauCeti.ConvexTable.hasFDerivAt_chordLength`);
* along the graph of the lift, `∂L/∂s = −cos δ` and `∂L/∂s₁ = cos δ₁`
  (`TauCeti.ConvexTable.hasDerivAt_chordLength_left`,
  `TauCeti.ConvexTable.hasDerivAt_chordLength_right`), the identity
  `cos δ₁ ds₁ − cos δ ds = dL`;
* the mixed derivative is `∂_{s₁}∂_s L = sin δ sin δ₁ / L > 0`
  (`TauCeti.ConvexTable.hasDerivAt_deriv_chordLength_left`,
  `TauCeti.ConvexTable.sin_mul_sin_div_chordLength_pos`); it exists for every table of class
  `C¹`, since `∂_s L(s, s₁) = −⟨τ(s), u⟩` with `u` the unit chord needs only one derivative of
  `γ` at `s₁`.

The angle `δ ∈ (0, π)` from the tangent at `γ(s)` to the chord from `γ(s)` to `γ(s₁)`
(`TauCeti.ConvexTable.chordAngle`) inverts the first component of the lift: `F₁(s, δ) = s₁`
(`TauCeti.ConvexTable.billiardLift_chordAngle`).

The chord length is continuous on all of `ℝ × ℝ` (`TauCeti.ConvexTable.continuous_chordLength`).
At the boundary of the domain, `L` vanishes on the lines `s₁ = s` and `s₁ = s + ℓ`
(`TauCeti.ConvexTable.chordLength_self`, `TauCeti.ConvexTable.chordLength_self_add_period`),
where it is not differentiable in `s₁` (`TauCeti.ConvexTable.not_differentiableAt_chordLength_self`,
`TauCeti.ConvexTable.not_differentiableAt_chordLength_self_add_period`): by unit speed, its
one-sided derivatives in `s₁` there are `+1` from the right and `−1` from the left
(`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Ici`,
`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Iic`,
`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Ici_add_period`,
`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Iic_add_period`). So where a collapsed chord
meets a nondegenerate one, moving their common vertex off the collapsed position changes the sum
of the two lengths at a nonzero one-sided rate
(`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_add_chordLength_Ici`,
`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_add_chordLength_Iic`).

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The **chord length** `L(s, s₁) = |γ(s₁) − γ(s)|` of a convex table. -/
def chordLength (s s₁ : ℝ) : ℝ := ‖T s₁ - T s‖

theorem chordLength_def (s s₁ : ℝ) : T.chordLength s s₁ = ‖T s₁ - T s‖ :=
  (rfl)

/-- The chord length is minus the generating function of the underlying strictly convex billiard
table. -/
theorem chordLength_eq_neg_generatingFunction (s s₁ : ℝ) :
    T.chordLength s s₁ = -T.toStrictConvexBilliardTable.generatingFunction s s₁ := by
  rw [StrictConvexBilliardTable.generatingFunction_def, neg_neg, coe_toStrictConvexBilliardTable,
    chordLength_def]

/-- The chord length is invariant under translating its two arguments by any integer multiples of
the period. -/
@[simp]
theorem chordLength_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordLength (s + m * ℓ) (t + n * ℓ) = T.chordLength s t := by
  rw [chordLength_def, chordLength_def, T.periodic.int_mul m s, T.periodic.int_mul n t]

theorem chordLength_nonneg (s s₁ : ℝ) : 0 ≤ T.chordLength s s₁ := norm_nonneg _

theorem chordLength_comm (s s₁ : ℝ) : T.chordLength s₁ s = T.chordLength s s₁ := by
  rw [chordLength_def, chordLength_def, ← neg_sub, norm_neg]

/-- The chord length is invariant under translating its first argument by the period. -/
@[simp]
theorem chordLength_add_period_left (s s₁ : ℝ) :
    T.chordLength (s + ℓ) s₁ = T.chordLength s s₁ := by
  simpa only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] using
    T.chordLength_add_int_mul s s₁ 1 0

/-- The chord length is invariant under translating its second argument by the period. -/
@[simp]
theorem chordLength_add_period_right (s s₁ : ℝ) :
    T.chordLength s (s₁ + ℓ) = T.chordLength s s₁ := by
  simpa only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] using
    T.chordLength_add_int_mul s s₁ 0 1

/-- The chord length is invariant under the diagonal translation by the period. -/
theorem chordLength_add_period (s s₁ : ℝ) :
    T.chordLength (s + ℓ) (s₁ + ℓ) = T.chordLength s s₁ := by
  rw [chordLength_add_period_left, chordLength_add_period_right]

@[simp]
theorem chordLength_self (s : ℝ) : T.chordLength s s = 0 := by
  simp [chordLength_def]

theorem chordLength_self_add_period (s : ℝ) : T.chordLength s (s + ℓ) = 0 := by
  rw [chordLength_add_period_right, chordLength_self]

/-- The chord length is continuous on all of `ℝ × ℝ`, including the lines `s₁ = s` and
`s₁ = s + ℓ` where it vanishes. -/
theorem continuous_chordLength : Continuous fun p : ℝ × ℝ => T.chordLength p.1 p.2 := by
  simp only [chordLength_def]
  have hT := T.contDiff.continuous
  fun_prop

/-- The ends of a chord with `s < s₁ < s + ℓ` are distinct points of the table. -/
theorem apply_ne_of_mem_Ioo {s s₁ : ℝ} (h : s₁ ∈ Ioo s (s + ℓ)) : T s₁ ≠ T s := by
  rw [← T.toStrictConvexBilliardTable_period] at h
  exact T.toStrictConvexBilliardTable.apply_ne_of_mem_Ioo h

/-- The chord length is positive on its domain `s < s₁ < s + ℓ`. -/
theorem chordLength_pos {s s₁ : ℝ} (h : s₁ ∈ Ioo s (s + ℓ)) : 0 < T.chordLength s s₁ := by
  simpa [chordLength_def, sub_eq_zero] using T.apply_ne_of_mem_Ioo h

/-- **The chord length is of class `C^k`** on its domain `{(s, s₁) : s < s₁ < s + ℓ}`. -/
theorem contDiffOn_chordLength :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => T.chordLength p.1 p.2) {p | p.2 ∈ Ioo p.1 (p.1 + ℓ)} := by
  intro p hp
  refine ((contDiffAt_billiardGeneratingFunction T.contDiff.contDiffAt T.contDiff.contDiffAt
    (T.apply_ne_of_mem_Ioo hp)).neg.congr_of_eventuallyEq (.of_forall fun q => ?_)).contDiffWithinAt
  simp only [chordLength_def, billiardGeneratingFunction_def, neg_neg]

/-- The chord length is differentiable, as a function of both endpoints, at every chord
`(s, s₁)` with `s < s₁ < s + ℓ`. -/
theorem differentiableAt_chordLength {p : ℝ × ℝ} (hp : p.2 ∈ Ioo p.1 (p.1 + ℓ)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) p :=
  (T.contDiffOn_chordLength.contDiffAt ((isOpen_setOf_mem_Ioo_add ℓ).mem_nhds hp))
    |>.differentiableAt (by exact_mod_cast (zero_lt_one.trans_le T.one_le).ne')

/-! ### The direction of a chord and the derivatives of its length -/

/-- The unit vector along the chord from `γ(s)` to `γ(t)`; it is `0` when the two points
coincide. -/
def chordDir (s t : ℝ) : ℂ := T.toStrictConvexBilliardTable.chordDir s t

/-- The chord direction of the underlying strictly convex billiard table. -/
@[simp]
theorem chordDir_toStrictConvexBilliardTable (s t : ℝ) :
    T.toStrictConvexBilliardTable.chordDir s t = T.chordDir s t :=
  (rfl)

theorem chordDir_def (s t : ℝ) : T.chordDir s t = NormedSpace.normalize (T t - T s) :=
  T.toStrictConvexBilliardTable.chordDir_def s t

/-- The chord direction written out: `γ(t) - γ(s)` scaled by the inverse of its length. -/
theorem chordDir_eq_inv_norm_smul (s t : ℝ) : T.chordDir s t = ‖T t - T s‖⁻¹ • (T t - T s) :=
  T.toStrictConvexBilliardTable.chordDir_eq_inv_norm_smul s t

/-- The chord direction vanishes exactly when the two boundary points coincide. -/
@[simp]
theorem chordDir_eq_zero_iff {s t : ℝ} : T.chordDir s t = 0 ↔ T t = T s :=
  T.toStrictConvexBilliardTable.chordDir_eq_zero_iff

/-- Reversing a chord reverses its direction. -/
theorem chordDir_swap (s t : ℝ) : T.chordDir t s = -T.chordDir s t :=
  T.toStrictConvexBilliardTable.chordDir_swap s t

/-- The chord direction between distinct boundary points is a unit vector. -/
theorem norm_chordDir {s t : ℝ} (h : T t ≠ T s) : ‖T.chordDir s t‖ = 1 :=
  T.toStrictConvexBilliardTable.norm_chordDir h

/-- The chord direction is invariant under translating both parameters by multiples of `ℓ`. -/
@[simp]
theorem chordDir_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordDir (s + m * ℓ) (t + n * ℓ) = T.chordDir s t := by
  simpa only [chordDir_toStrictConvexBilliardTable, toStrictConvexBilliardTable_period] using
    T.toStrictConvexBilliardTable.chordDir_add_int_mul s t m n

/-- The component of the chord direction along the tangent at its start is less than `1` in absolute
value: no chord is tangent to the table. -/
theorem inner_deriv_chordDir_left_mem_Ioo (s t : ℝ) :
    ⟪deriv T s, T.chordDir s t⟫ ∈ Ioo (-1) 1 :=
  T.toStrictConvexBilliardTable.inner_deriv_chordDir_mem_Ioo s t

/-- **`∂L/∂s = -⟨τ(s), u⟩`**, with `u` the unit vector along the chord from `γ(s)` to `γ(t)`. -/
theorem hasDerivAt_chordLength_left_of_ne {s t : ℝ} (h : T t ≠ T s) :
    HasDerivAt (fun s' => T.chordLength s' t) (-⟪deriv T s, T.chordDir s t⟫) s :=
  (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_left h).neg.congr_of_eventuallyEq
    (.of_forall fun _ => T.chordLength_eq_neg_generatingFunction _ _)

/-- **`∂L/∂t = ⟨τ(t), u⟩`**, with `u` the unit vector along the chord from `γ(s)` to `γ(t)`. -/
theorem hasDerivAt_chordLength_right_of_ne {s t : ℝ} (h : T t ≠ T s) :
    HasDerivAt (T.chordLength s) ⟪deriv T t, T.chordDir s t⟫ t := by
  have h' := (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_right h).neg
  rw [neg_neg] at h'
  exact h'.congr_of_eventuallyEq (.of_forall fun _ => T.chordLength_eq_neg_generatingFunction _ _)

/-- **The differential of the chord length** at a nondegenerate chord:
`dL = ⟨τ(t), u⟩ dt - ⟨τ(s), u⟩ ds`, with `u` the unit vector along the chord from `γ(s)` to
`γ(t)`. -/
theorem hasFDerivAt_chordLength {s t : ℝ} (h : T t ≠ T s) :
    HasFDerivAt (fun q : ℝ × ℝ => T.chordLength q.1 q.2)
      (⟪deriv T t, T.chordDir s t⟫ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        ⟪deriv T s, T.chordDir s t⟫ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
  refine ((hasFDerivAt_billiardGeneratingFunction (T.hasDerivAt s) (T.hasDerivAt t)
    h).neg.congr_of_eventuallyEq (.of_forall fun q => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun x => ?_)
  · simp only [chordLength_def, Pi.neg_apply, billiardGeneratingFunction_def, neg_neg]
  · rw [chordDir_eq_inv_norm_smul, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (T t - T s), real_inner_comm (T t - T s)]
    simp
    ring

/-- The derivative of the length `L(a(x), b(x))` of a moving nondegenerate chord. -/
theorem hasFDerivAt_chordLength_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : StrongDual ℝ E} {x : E} (ha : HasFDerivAt a a' x)
    (hb : HasFDerivAt b b' x) (h : T (b x) ≠ T (a x)) :
    HasFDerivAt (fun y => T.chordLength (a y) (b y))
      (⟪deriv T (b x), T.chordDir (a x) (b x)⟫ • b' -
        ⟪deriv T (a x), T.chordDir (a x) (b x)⟫ • a') x := by
  refine ((T.hasFDerivAt_chordLength h).comp x (ha.prodMk hb)).congr_fderiv ?_
  ext v
  simp

/-! ### First and mixed derivatives along the graph of the lift -/

/-- The chord leaving `γ(s)` at the angle `δ` makes the angle `δ` with the tangent at `γ(s)`. -/
theorem inner_deriv_chordDir_billiardLift_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    ⟪deriv T s, T.chordDir s (T.billiardLift (s, δ)).1⟫ = Real.cos δ := by
  rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ, ← chordDir_toStrictConvexBilliardTable,
    ← coe_toStrictConvexBilliardTable,
    T.toStrictConvexBilliardTable.inner_deriv_chordDir_nextParam (Real.mapsTo_cos_Ioo hδ)]

/-- The chord leaving `γ(s)` at the angle `δ` makes the angle `δ₁ = F₂(s, δ)` with the tangent at
its other end `γ(s₁)`, `s₁ = F₁(s, δ)`. -/
theorem inner_deriv_chordDir_billiardLift_right {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    ⟪deriv T (T.billiardLift (s, δ)).1, T.chordDir s (T.billiardLift (s, δ)).1⟫ =
      Real.cos (T.billiardLift (s, δ)).2 := by
  rw [T.cos_billiardLift_snd hδ, T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ,
    ← chordDir_toStrictConvexBilliardTable, ← coe_toStrictConvexBilliardTable,
    T.toStrictConvexBilliardTable.chordDir_nextParam (Real.mapsTo_cos_Ioo hδ),
    StrictConvexBilliardTable.nextTangential_def, real_inner_comm]

/-- **`∂L/∂s = −cos δ`** along the graph of the lift: at `s₁ = F₁(s, δ)`. -/
theorem hasDerivAt_chordLength_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.chordLength s' (T.billiardLift (s, δ)).1) (-Real.cos δ) s := by
  rw [← T.inner_deriv_chordDir_billiardLift_left hδ]
  exact T.hasDerivAt_chordLength_left_of_ne (T.apply_ne_of_mem_Ioo (T.billiardLift_fst_mem_Ioo hδ))

/-- **`∂L/∂s₁ = cos δ₁`** along the graph of the lift: at `s₁ = F₁(s, δ)`, with
`δ₁ = F₂(s, δ)`. -/
theorem hasDerivAt_chordLength_right {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (T.chordLength s) (Real.cos (T.billiardLift (s, δ)).2)
      (T.billiardLift (s, δ)).1 := by
  rw [← T.inner_deriv_chordDir_billiardLift_right hδ]
  exact T.hasDerivAt_chordLength_right_of_ne (T.apply_ne_of_mem_Ioo (T.billiardLift_fst_mem_Ioo hδ))

/-- **The mixed derivative of the chord length** along the graph of the lift:
`∂_{s₁}∂_s L = sin δ sin δ₁ / L` at `s₁ = F₁(s, δ)`, with `δ₁ = F₂(s, δ)` and
`L = L(s, s₁)`. -/
theorem hasDerivAt_deriv_chordLength_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t => deriv (fun s' => T.chordLength s' t) s)
      (Real.sin δ * Real.sin (T.billiardLift (s, δ)).2 /
        T.chordLength s (T.billiardLift (s, δ)).1) (T.billiardLift (s, δ)).1 := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_deriv_generatingFunction_left_nextParam
    (s := s) hv).neg
  have he : (fun t => deriv (fun s' => T.chordLength s' t) s) =
      fun t => -deriv (fun s' => T.toStrictConvexBilliardTable.generatingFunction s' t) s := by
    funext t
    simp only [chordLength_eq_neg_generatingFunction, deriv.fun_neg]
  have hpt : (T.billiardLift (s, δ)).1 = T.toStrictConvexBilliardTable.nextParam s (Real.cos δ) :=
    by rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  rw [he, hpt]
  convert h using 1
  rw [neg_neg, Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le,
    Real.sin_eq_sqrt_one_sub_cos_sq hδ₁.1.le hδ₁.2.le, T.cos_billiardLift_snd hδ, chordLength_def,
    coe_toStrictConvexBilliardTable, mul_div_assoc]

/-- The mixed derivative of the chord length is positive along the graph of the lift. -/
theorem sin_mul_sin_div_chordLength_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < Real.sin δ * Real.sin (T.billiardLift (s, δ)).2 /
      T.chordLength s (T.billiardLift (s, δ)).1 := by
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2)
    (Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2)) (T.chordLength_pos (T.billiardLift_fst_mem_Ioo hδ))

/-! ### The angle of a chord -/

/-- The angle in `(0, π)` from the unit tangent at `γ(s)` to the chord from `γ(s)` to `γ(t)`. If
the two points coincide there is no chord: then `chordDir` is `0` and the value is `π/2`. -/
def chordAngle (s t : ℝ) : ℝ := Real.arccos ⟪deriv T s, T.chordDir s t⟫

theorem chordAngle_def (s t : ℝ) :
    T.chordAngle s t = Real.arccos ⟪deriv T s, T.chordDir s t⟫ :=
  (rfl)

/-- The cosine of the angle of a chord is the tangential component of its direction. -/
theorem cos_chordAngle (s t : ℝ) :
    Real.cos (T.chordAngle s t) = ⟪deriv T s, T.chordDir s t⟫ :=
  have h := T.inner_deriv_chordDir_left_mem_Ioo s t
  Real.cos_arccos h.1.le h.2.le

/-- The angle of a chord lies in `(0, π)`: no chord is tangent to the table. -/
theorem chordAngle_mem_Ioo (s t : ℝ) : T.chordAngle s t ∈ Ioo 0 Real.pi :=
  have h := T.inner_deriv_chordDir_left_mem_Ioo s t
  ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

/-- The angle of a chord is invariant under translating both parameters by multiples of `ℓ`. -/
@[simp]
theorem chordAngle_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordAngle (s + m * ℓ) (t + n * ℓ) = T.chordAngle s t := by
  rw [chordAngle_def, chordAngle_def, chordDir_add_int_mul, T.periodic_deriv.int_mul m s]

/-- The chord leaving `γ(s)` towards `γ(t)` exits at `γ(t)`. -/
theorem exitParam_chordAngle {s t : ℝ} (ht : t ∈ Ioo s (s + ℓ)) :
    T.exitParam s (T.chordAngle s t) = t := by
  rw [← T.toStrictConvexBilliardTable_period] at ht
  rw [exitParam_eq_nextParam T (T.chordAngle_mem_Ioo s t), cos_chordAngle,
    ← chordDir_toStrictConvexBilliardTable, ← coe_toStrictConvexBilliardTable]
  exact T.toStrictConvexBilliardTable.nextParam_inner_deriv_chordDir ht

/-- **The billiard lift along a chord**: the state at `γ(s)` pointing to `γ(t)` is sent to the state
at `γ(t)` whose tangential component is that of the incoming chord. -/
theorem billiardLift_chordAngle {s t : ℝ} (ht : t ∈ Ioo s (s + ℓ)) :
    T.billiardLift (s, T.chordAngle s t) = (t, Real.arccos ⟪deriv T t, T.chordDir s t⟫) := by
  have hδ := T.chordAngle_mem_Ioo s t
  have h₁ : (T.billiardLift (s, T.chordAngle s t)).1 = t := by
    rw [T.billiardLift_fst hδ, T.exitParam_chordAngle ht]
  have h₂ := T.hasDerivAt_chordLength_right (s := s) hδ
  rw [h₁] at h₂
  have hmem := T.billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext h₁ ?_
  rw [← h₂.unique (T.hasDerivAt_chordLength_right_of_ne (T.apply_ne_of_mem_Ioo ht)),
    Real.arccos_cos hmem.1.le hmem.2.le]

/-! ### Collapsed chords -/

/-- On the diagonal `s₁ = s` the one-sided derivative of `L(s, ·)` from the right is `+1`. -/
theorem hasDerivWithinAt_chordLength_Ici (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) 1 (Ici s) s := by
  have h := (T.hasDerivAt s).hasDerivWithinAt.hasDerivWithinAt_norm_sub_Ici
  rw [norm_deriv] at h
  exact h.congr (fun t _ => T.chordLength_def s t) (T.chordLength_def s s)

/-- On the diagonal `s₁ = s` the one-sided derivative of `L(s, ·)` from the left is `−1`. -/
theorem hasDerivWithinAt_chordLength_Iic (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic s) s := by
  have h := (T.hasDerivAt s).hasDerivWithinAt.hasDerivWithinAt_norm_sub_Iic
  rw [norm_deriv] at h
  exact h.congr (fun t _ => T.chordLength_def s t) (T.chordLength_def s s)

/-- On the line `s₁ = s + ℓ` the one-sided derivative of `L(s, ·)` from the right is `+1`. -/
theorem hasDerivWithinAt_chordLength_Ici_add_period (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) 1 (Ici (s + ℓ)) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.hasDerivWithinAt_chordLength_Ici (s + ℓ)

/-- On the line `s₁ = s + ℓ` the one-sided derivative of `L(s, ·)` from the left is `−1`. -/
theorem hasDerivWithinAt_chordLength_Iic_add_period (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic (s + ℓ)) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.hasDerivWithinAt_chordLength_Iic (s + ℓ)

/-- **The run-end variation at the start of a collapsed chord.** For a nondegenerate chord from
`γ(a)` to `γ(t)`, moving the common vertex `r` of the collapsed chord from `γ(a)` to `γ(r)` and the
chord from `γ(r)` to `γ(t)` to the right of `r = a` changes `L(a, r) + L(r, t)` at the one-sided
rate `1 - ⟪τ(a), u⟫`, where `u` is the unit vector along the chord from `γ(a)` to `γ(t)`. This rate
is positive by `TauCeti.ConvexTable.inner_deriv_chordDir_left_mem_Ioo`. -/
theorem hasDerivWithinAt_chordLength_add_chordLength_Ici {a t : ℝ} (ht : T t ≠ T a) :
    HasDerivWithinAt (fun r => T.chordLength a r + T.chordLength r t)
      (1 - ⟪deriv T a, T.chordDir a t⟫) (Ici a) a :=
  ((T.hasDerivWithinAt_chordLength_Ici a).add
    (T.hasDerivAt_chordLength_left_of_ne ht).hasDerivWithinAt).congr_deriv
    (sub_eq_add_neg _ _).symm

/-- **The run-end variation at the end of a collapsed chord.** For a nondegenerate chord from
`γ(a + ℓ)` to `γ(t)`, moving the common vertex `r` of the collapsed chord from `γ(a)` to `γ(r)` and
the chord from `γ(r)` to `γ(t)` to the left of `r = a + ℓ` changes `L(a, r) + L(r, t)` at the
one-sided rate `-1 - ⟪τ(a + ℓ), u⟫`, where `u` is the unit vector along the chord from `γ(a + ℓ)`
to `γ(t)`. This rate is negative by `TauCeti.ConvexTable.inner_deriv_chordDir_left_mem_Ioo`. -/
theorem hasDerivWithinAt_chordLength_add_chordLength_Iic {a t : ℝ} (ht : T t ≠ T (a + ℓ)) :
    HasDerivWithinAt (fun r => T.chordLength a r + T.chordLength r t)
      (-1 - ⟪deriv T (a + ℓ), T.chordDir (a + ℓ) t⟫) (Iic (a + ℓ)) (a + ℓ) :=
  ((T.hasDerivWithinAt_chordLength_Iic_add_period a).add
    (T.hasDerivAt_chordLength_left_of_ne ht).hasDerivWithinAt).congr_deriv
    (sub_eq_add_neg _ _).symm

/-- **The chord length is not differentiable on the diagonal** `s₁ = s`, where it behaves like
`|s₁ − s|`. -/
theorem not_differentiableAt_chordLength_self (s : ℝ) :
    ¬DifferentiableAt ℝ (T.chordLength s) s := fun h => by
  have h₁ := (uniqueDiffWithinAt_Ici s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Ici s)
  have h₂ := (uniqueDiffWithinAt_Iic s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Iic s)
  linarith

/-- **The chord length is not differentiable on the line** `s₁ = s + ℓ`, where it behaves like
`|s₁ − s − ℓ|`. -/
theorem not_differentiableAt_chordLength_self_add_period (s : ℝ) :
    ¬DifferentiableAt ℝ (T.chordLength s) (s + ℓ) := by
  rw [← funext (T.chordLength_add_period_left s)]
  exact T.not_differentiableAt_chordLength_self (s + ℓ)

end ConvexTable

end TauCeti
