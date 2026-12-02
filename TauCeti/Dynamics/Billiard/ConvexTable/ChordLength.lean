/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Dynamics.Billiard.GeneratingFunction

/-!
# The chord length of a convex table

Let `γ` be a convex table of perimeter `ℓ` and billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`). The chord length `L(s, s₁) = |γ(s₁) − γ(s)|`
(`TauCeti.ConvexTable.chordLength`) is minus the generating function `S` of the underlying strictly
convex billiard table (`TauCeti.StrictConvexBilliardTable.generatingFunction`), and on the open set
`s < s₁ < s + ℓ`:

* it is positive (`TauCeti.ConvexTable.chordLength_pos`) and of class `C^k`
  (`TauCeti.ConvexTable.contDiffOn_chordLength`), and invariant under the diagonal translation
  (`TauCeti.ConvexTable.chordLength_add_period`);
* along the graph of the lift, `∂L/∂s = −cos δ` and `∂L/∂s₁ = cos δ₁`
  (`TauCeti.ConvexTable.hasDerivAt_chordLength_left`,
  `TauCeti.ConvexTable.hasDerivAt_chordLength_right`), the identity
  `cos δ₁ ds₁ − cos δ ds = dL`;
* the mixed derivative is `∂_{s₁}∂_s L = sin δ sin δ₁ / L > 0`
  (`TauCeti.ConvexTable.hasDerivAt_deriv_chordLength_left`); it exists for every table of class
  `C¹`, since `∂_s L(s, s₁) = −⟨τ(s), u⟩` with `u` the unit chord needs only one derivative of
  `γ` at `s₁`.

At the boundary of the domain, `L` vanishes on the lines `s₁ = s` and `s₁ = s + ℓ`
(`TauCeti.ConvexTable.chordLength_self`, `TauCeti.ConvexTable.chordLength_add_period_right`),
where it is not differentiable (`TauCeti.ConvexTable.not_differentiableAt_chordLength_self`): its
one-sided derivative in `s₁` is `+1` at `s₁ = s`
(`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Ici`) and `−1` at `s₁ = s + ℓ`
(`TauCeti.ConvexTable.hasDerivWithinAt_chordLength_Iic_add_period`), by unit speed.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology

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

theorem chordLength_nonneg (s s₁ : ℝ) : 0 ≤ T.chordLength s s₁ := norm_nonneg _

theorem chordLength_comm (s s₁ : ℝ) : T.chordLength s₁ s = T.chordLength s s₁ := by
  rw [chordLength_def, chordLength_def, ← neg_sub, norm_neg]

/-- The chord length is invariant under the diagonal translation by the period. -/
@[simp]
theorem chordLength_add_period (s s₁ : ℝ) :
    T.chordLength (s + ℓ) (s₁ + ℓ) = T.chordLength s s₁ := by
  simp [chordLength_def, T.apply_add_period]

@[simp]
theorem chordLength_self (s : ℝ) : T.chordLength s s = 0 := by
  simp [chordLength_def]

@[simp]
theorem chordLength_add_period_right (s : ℝ) : T.chordLength s (s + ℓ) = 0 := by
  simp [chordLength_def, T.apply_add_period]

/-- Distinct points `γ(s) ≠ γ(s₁)` for `s < s₁ < s + ℓ`. -/
theorem apply_ne_of_mem_Ioo {s s₁ : ℝ} (h : s₁ ∈ Ioo s (s + ℓ)) : T s₁ ≠ T s := fun he =>
  h.1.ne' (T.injOn_Ico s ⟨h.1.le, h.2⟩ ⟨le_rfl, lt_add_of_pos_right s Fact.out⟩ he)

/-- The chord length is positive on its domain `s < s₁ < s + ℓ`. -/
theorem chordLength_pos {s s₁ : ℝ} (h : s₁ ∈ Ioo s (s + ℓ)) : 0 < T.chordLength s s₁ :=
  norm_pos_iff.2 (sub_ne_zero.2 (T.apply_ne_of_mem_Ioo h))

/-- **The chord length is of class `C^k`** on its domain `{(s, s₁) : s < s₁ < s + ℓ}`. -/
theorem contDiffOn_chordLength :
    ContDiffOn ℝ k (fun p : ℝ × ℝ => T.chordLength p.1 p.2) {p | p.2 ∈ Ioo p.1 (p.1 + ℓ)} := by
  intro p hp
  have hd : ContDiff ℝ k (fun p : ℝ × ℝ => T p.2 - T p.1) :=
    (T.contDiff.comp contDiff_snd).sub (T.contDiff.comp contDiff_fst)
  exact (hd.contDiffAt.norm ℝ (sub_ne_zero.2 (T.apply_ne_of_mem_Ioo hp))).contDiffWithinAt

/-! ### First and mixed derivatives along the graph of the lift -/

/-- **`∂L/∂s = −cos δ`** along the graph of the lift: at `s₁ = F₁(s, δ)`. -/
theorem hasDerivAt_chordLength_left {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.chordLength s' (T.billiardLift (s, δ)).1) (-Real.cos δ) s := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_left
    (T.toStrictConvexBilliardTable.apply_nextParam_ne (s := s) hv)).neg
  rw [T.toStrictConvexBilliardTable.inner_deriv_chordDir_nextParam hv] at h
  rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  exact h.congr_of_eventuallyEq (.of_forall fun s' => T.chordLength_eq_neg_generatingFunction _ _)

/-- **`∂L/∂s₁ = cos δ₁`** along the graph of the lift: at `s₁ = F₁(s, δ)`, with
`δ₁ = F₂(s, δ)`. -/
theorem hasDerivAt_chordLength_right {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (T.chordLength s) (Real.cos (T.billiardLift (s, δ)).2)
      (T.billiardLift (s, δ)).1 := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hd := T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_right
    (T.toStrictConvexBilliardTable.apply_nextParam_ne (s := s) hv)
  have h := hd.neg
  rw [hd.deriv.symm.trans
    (T.toStrictConvexBilliardTable.deriv_generatingFunction_right_nextParam hv), neg_neg] at h
  rw [T.cos_billiardLift_snd hδ, T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  have he : T.chordLength s = fun t => -T.toStrictConvexBilliardTable.generatingFunction s t :=
    funext (T.chordLength_eq_neg_generatingFunction s)
  rw [he]
  exact h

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

/-! ### Collapsed chords -/

/-- Near `t = a`, `|γ(t) − γ(a)|` grows at unit rate from the right. -/
private theorem hasDerivWithinAt_norm_sub_Ici (a : ℝ) :
    HasDerivWithinAt (fun t => ‖T t - T a‖) 1 (Ici a) a := by
  have hf := (hasDerivAt_iff_tendsto_slope.1 ((T.hasDerivAt a).sub_const (T a))).norm
  rw [norm_deriv] at hf
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsub : Ici a \ {a} ⊆ {a}ᶜ := fun t ht => ht.2
  refine (hf.mono_left (nhdsWithin_mono a hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : 0 < t - a := sub_pos.2 (lt_of_le_of_ne ht.1 (Ne.symm ht.2))
  simp only [slope_def_module, sub_self, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hts, smul_eq_mul]

/-- Near `t = a`, `|γ(t) − γ(a)|` grows at unit rate to the left. -/
private theorem hasDerivWithinAt_norm_sub_Iic (a : ℝ) :
    HasDerivWithinAt (fun t => ‖T t - T a‖) (-1) (Iic a) a := by
  have hf := (hasDerivAt_iff_tendsto_slope.1 ((T.hasDerivAt a).sub_const (T a))).norm.neg
  rw [norm_deriv] at hf
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsub : Iic a \ {a} ⊆ {a}ᶜ := fun t ht => ht.2
  refine (hf.mono_left (nhdsWithin_mono a hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : t - a < 0 := sub_neg.2 (lt_of_le_of_ne ht.1 ht.2)
  simp only [slope_def_module, sub_self, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_neg hts, smul_eq_mul, inv_neg, neg_mul, neg_neg]

/-- On the diagonal `s₁ = s` the one-sided derivative of `L(s, ·)` from the right is `+1`. -/
theorem hasDerivWithinAt_chordLength_Ici (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) 1 (Ici s) s :=
  T.hasDerivWithinAt_norm_sub_Ici s

/-- On the diagonal `s₁ = s` the one-sided derivative of `L(s, ·)` from the left is `−1`. -/
theorem hasDerivWithinAt_chordLength_Iic (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic s) s :=
  T.hasDerivWithinAt_norm_sub_Iic s

/-- On the line `s₁ = s + ℓ` the one-sided derivative of `L(s, ·)` from the left is `−1`. -/
theorem hasDerivWithinAt_chordLength_Iic_add_period (s : ℝ) :
    HasDerivWithinAt (T.chordLength s) (-1) (Iic (s + ℓ)) (s + ℓ) := by
  have he : T.chordLength s = fun t => ‖T t - T (s + ℓ)‖ := by
    funext t
    rw [chordLength_def, T.apply_add_period]
  rw [he]
  exact T.hasDerivWithinAt_norm_sub_Iic (s + ℓ)

/-- **The chord length is not differentiable on the diagonal** `s₁ = s`, where it behaves like
`|s₁ − s|`. -/
theorem not_differentiableAt_chordLength_self (s : ℝ) :
    ¬DifferentiableAt ℝ (T.chordLength s) s := fun h => by
  have h₁ := (uniqueDiffWithinAt_Ici s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Ici s)
  have h₂ := (uniqueDiffWithinAt_Iic s).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (T.hasDerivWithinAt_chordLength_Iic s)
  linarith

end ConvexTable

end TauCeti
