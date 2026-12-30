/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation

/-!
# Smooth compression of an interval, and maps acting on each coordinate

Let `a' < a ≤ b < b'`. There is a smooth function `φ : ℝ → ℝ` with positive derivative which is the
identity on `[a, b]` and maps a given bounded interval `[p, q]`, however long, into `(a', b')`.

This replaces the retraction `[p, q] → [a, b]` when a function `u` on `(a', b')` is to be extended
to `[p, q]` without changing it on `[a, b]`: `u ∘ φ` is such an extension. As `φ` is a
diffeomorphism onto its image, `u ∘ φ` has the same Sobolev regularity as `u`, and it takes no value
that `u` does not take, so constraints on the values of `u` are kept.

In several variables, apply such functions to the coordinates. The map `Pi.map φ` on `ι → ℝ` which
applies `φ i` to the coordinate `i` has an invertible derivative wherever the derivatives of the
`φ i` do not vanish.

## Main results

* `TauCeti.exists_contDiff_deriv_pos_eqOn_Icc_mapsTo_Ioo`: the function `φ`.
* `TauCeti.isInvertible_fderiv_piMap`: the derivative of `Pi.map φ`.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

/-- One-sided compression: `φ` is the identity on `(-∞, b]` and maps `(-∞, q]` below `b' > b`. -/
private theorem exists_contDiff_deriv_pos_eqOn_Iic {b b' : ℝ} (hb : b < b') (q : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t ≤ b, φ t = t) ∧
      ∀ t ≤ q, φ t < b' := by
  -- Take `φ = (1 - ε) c + ε id` with `c ≤ m = (b + b') / 2` a truncation of the identity.
  let m := (b + b') / 2
  have hm : 0 < b' - m := by simp only [m]; linarith
  have hd : 0 < b' - m + |q - m| + 1 := by positivity
  let ε := (b' - m) / (b' - m + |q - m| + 1)
  have hε : 0 < ε := div_pos hm hd
  have hε1 : ε ≤ 1 := (div_le_one hd).2 (by linarith [abs_nonneg (q - m)])
  have hεq : ε * (q - m) < b' - m := by
    have h : ε * (b' - m + |q - m| + 1) = b' - m := div_mul_cancel₀ _ hd.ne'
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (q - m)) hε.le, mul_pos hε hm]
  have hderiv (t : ℝ) : HasDerivAt (fun t => (1 - ε) * concaveTruncation b b' t + ε * t)
      ((1 - ε) * deriv (concaveTruncation b b') t + ε) t :=
    (((differentiable_concaveTruncation b b' t).hasDerivAt.const_mul (1 - ε)).add
      ((hasDerivAt_id t).const_mul ε)).congr_deriv (by rw [mul_one])
  refine ⟨fun t => (1 - ε) * concaveTruncation b b' t + ε * t,
    (contDiff_const.mul (contDiff_concaveTruncation b b')).add
    (contDiff_const.mul contDiff_id), fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(hderiv t).deriv]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hε1) (deriv_concaveTruncation_nonneg b b' t)) hε
  · beta_reduce
    rw [concaveTruncation_of_le_left hb.le ht]
    ring
  · have hc : concaveTruncation b b' t ≤ m := by
      refine le_of_le_of_eq ?_ (concaveTruncation_right b b')
      rcases le_total t b' with h | h
      · exact monotone_concaveTruncation b b' h
      · exact (concaveTruncation_of_right_le hb h).le
    beta_reduce
    nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hε1),
      mul_le_mul_of_nonneg_left ht hε.le]

/-- **Smooth compression of an interval.** For `a' < a ≤ b < b'` and all `p` and `q` there is a
smooth `φ : ℝ → ℝ` with positive derivative which is the identity on `[a, b]` and maps `[p, q]`
into `(a', b')`. -/
theorem exists_contDiff_deriv_pos_eqOn_Icc_mapsTo_Ioo {a' a b b' : ℝ} (ha : a' < a) (hab : a ≤ b)
    (hb : b < b') (p q : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t ∈ Icc a b, φ t = t) ∧
      MapsTo φ (Icc p q) (Ioo a' b') := by
  -- Compress from the right by `φ`, then from the left by `t ↦ -ψ (-t)`.
  obtain ⟨φ, hφ, hφ', hφb, hφq⟩ := exists_contDiff_deriv_pos_eqOn_Iic hb q
  obtain ⟨ψ, hψ, hψ', hψa, hψp⟩ :=
    exists_contDiff_deriv_pos_eqOn_Iic (neg_lt_neg ha) (-min p b)
  have hφm := strictMono_of_deriv_pos hφ'
  have hψm := strictMono_of_deriv_pos hψ'
  have hderiv (t : ℝ) : HasDerivAt (fun t => -ψ (-φ t)) (deriv ψ (-φ t) * deriv φ t) t :=
    ((hψ.differentiable (by simp) (-φ t)).hasDerivAt.comp t
      (hφ.differentiable (by simp) t).hasDerivAt.neg).neg.congr_deriv (by ring)
  refine ⟨fun t => -ψ (-φ t), (hψ.comp hφ.neg).neg, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(hderiv t).deriv]
    exact mul_pos (hψ' _) (hφ' t)
  · beta_reduce
    rw [hφb t ht.2, hψa _ (neg_le_neg ht.1), neg_neg]
  · have hmin : min p b ≤ φ t := by
      rcases le_total p b with h | h
      · exact (min_le_left p b).trans ((hφb p h).symm.le.trans (hφm.monotone ht.1))
      · exact (min_le_right p b).trans ((hφb b le_rfl).symm.le.trans (hφm.monotone (h.trans ht.1)))
    refine ⟨lt_neg_of_lt_neg (hψp _ (neg_le_neg hmin)), ?_⟩
    beta_reduce
    rcases le_total a (φ t) with h | h
    · rw [hψa _ (neg_le_neg h), neg_neg]
      exact hφq t ht.2
    · have := hψm.monotone (neg_le_neg h)
      rw [hψa _ le_rfl] at this
      exact (neg_le.1 this).trans_lt (hab.trans_lt hb)

/-- **Maps acting on each coordinate.** If the derivative of `φ i` at `x i` is nonzero for every
`i`, then the map `y ↦ (φ i (y i))ᵢ` has an invertible derivative at `x`. -/
theorem isInvertible_fderiv_piMap {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι]
    {φ : ι → 𝕜 → 𝕜} {x : ι → 𝕜} (hφ : ∀ i, deriv (φ i) (x i) ≠ 0) :
    (fderiv 𝕜 (Pi.map φ) x).IsInvertible := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (Pi.map φ) (ContinuousLinearMap.pi fun i =>
      deriv (φ i) (x i) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i) x :=
    hasFDerivAt_pi.2 fun i => (differentiableAt_of_deriv_ne_zero (hφ i)).hasDerivAt.comp_hasFDerivAt
      x (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i).hasFDerivAt
  rw [h.fderiv]
  refine .of_inverse (g := ContinuousLinearMap.pi fun i =>
    (deriv (φ i) (x i))⁻¹ • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i) ?_ ?_ <;>
  · ext v i
    simp [hφ i]

end TauCeti
