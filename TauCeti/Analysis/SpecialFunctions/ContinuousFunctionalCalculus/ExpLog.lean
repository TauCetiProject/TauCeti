/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The logarithm of a product, and smoothness of the logarithm and real powers

In a Banach algebra `A` with an isometric continuous functional calculus, `CFC.log` inverts the
exponential: `log (exp a) = a` for self-adjoint `a` and `exp (log b) = b` for strictly positive
`b`. Since the exponential turns sums of commuting elements into products, the logarithm turns
products of commuting strictly positive elements into sums, `log (a * b) = log a + log b`. The
scalar bound `Real.log x ≤ x - 1` lifts to the operator inequality `log a ≤ a - 1`, which needs
no norm on `A`.

If the derivative `TauCeti.expFDeriv 𝕂 a` of the exponential is invertible at a self-adjoint
`a`, the inverse function theorem gives an analytic local inverse of `exp` near `exp a`, and the
continuity of `CFC.log` identifies it with `CFC.log` on the strictly positive elements. Hence
`CFC.log` is `C^n` on the strictly positive elements for every `n : ℕ∞ω`, including the analytic
case `n = ω`: near each strictly positive element it agrees on them with a function that is
analytic on a whole neighbourhood in `A`. The real powers `a ^ s = exp (s • log a)` and the square
root inherit this smoothness. The same identity and the continuity of `CFC.log` make the real
powers jointly continuous in the base and the exponent.

The hypothesis on the derivative holds for matrices; see
`TauCeti/Analysis/Matrix/Exponential/Log.lean`.

## Main results

* `CFC.log_mul_of_commute`: `log (a * b) = log a + log b` for commuting strictly positive `a`
  and `b`.
* `CFC.mul_rpow_of_commute`: `(a * b) ^ s = a ^ s * b ^ s` for commuting strictly positive `a`
  and `b`.
* `CFC.rpow_eq_exp_smul_log`: `a ^ s = exp (s • log a)` for strictly positive `a`.
* `CFC.continuousOn_rpow_prod`: `(a, s) ↦ a ^ s` is jointly continuous on the strictly positive
  elements.
* `CFC.contDiffWithinAt_log_exp`: if `expFDeriv 𝕂 a` is invertible at a self-adjoint `a`, then
  `CFC.log` is `C^n` at `exp a` within the strictly positive elements, for every `n`.
* `CFC.contDiffOn_log`, `CFC.contDiffOn_rpow`, `CFC.contDiffOn_sqrt`: if `expFDeriv 𝕂 a` is
  invertible at every self-adjoint `a`, then `CFC.log`, every real power and the square root are
  `C^n` on the strictly positive elements.
* `TauCeti.cfc_log_le_sub_one`: `cfc Real.log a ≤ a - 1` for strictly positive `a`.
* `TauCeti.cfc_log_rpow`: `cfc Real.log (a ^ s) = s • cfc Real.log a` for nonnegative `a` on
  whose real spectrum `Real.log` is continuous, singular or not.
-/

public section

open NormedSpace Filter Topology
open scoped ContDiff

namespace CFC

section RpowExpLog

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [PartialOrder A] [StarOrderedRing A]
  [NonnegSpectrumClass ℝ A]

/-- A real power of a strictly positive element is the exponential of the rescaled logarithm. -/
theorem rpow_eq_exp_smul_log (a : A) (s : ℝ) (ha : IsStrictlyPositive a := by cfc_tac) :
    a ^ s = exp (s • log a) := by
  have hpos : ∀ x ∈ spectrum ℝ a, 0 < x := fun x hx ↦ ha.spectrum_pos hx
  have hlog : ContinuousOn Real.log (spectrum ℝ a) :=
    Real.continuousOn_log.mono fun x hx ↦ (hpos x hx).ne'
  calc
    a ^ s = cfc (fun x : ℝ ↦ x ^ s) a := rpow_eq_cfc_real ha.nonneg
    _ = cfc (fun x ↦ Real.exp (s * Real.log x)) a :=
      cfc_congr fun x hx ↦ by rw [Real.rpow_def_of_pos (hpos x hx), mul_comm]
    _ = cfc Real.exp (cfc (fun x ↦ s * Real.log x) a) :=
      cfc_comp' Real.exp (fun x ↦ s * Real.log x) a
    _ = exp (cfc (fun x ↦ s * Real.log x) a) := real_exp_eq_normedSpace_exp (cfc_predicate _ a)
    _ = exp (s • log a) := by rw [cfc_const_mul s Real.log a hlog, log]

end RpowExpLog

section LogMul

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [PartialOrder A] [StarOrderedRing A]

/-- The logarithm of a product of commuting strictly positive elements is the sum of their
logarithms. -/
theorem log_mul_of_commute {a b : A} (hab : Commute a b)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    log (a * b) = log a + log b := by
  have hlog : Commute (log a) (log b) := ((hab.cfc_real Real.log).symm.cfc_real Real.log).symm
  -- `exp_add_of_commute` is stated for normed `ℚ`-algebras; `exp` itself does not depend on the
  -- choice of `ℚ`-algebra structure.
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  conv_lhs => rw [← exp_log a, ← exp_log b, ← exp_add_of_commute hlog]
  exact log_exp _ (IsSelfAdjoint.log.add IsSelfAdjoint.log)

/-- A real power of a product of commuting strictly positive elements is the product of their
real powers. -/
theorem mul_rpow_of_commute [NonnegSpectrumClass ℝ A] {a b : A} (hab : Commute a b) (s : ℝ)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    (a * b) ^ s = a ^ s * b ^ s := by
  have hlog : Commute (log a) (log b) := ((hab.cfc_real Real.log).symm.cfc_real Real.log).symm
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hab' : IsStrictlyPositive (a * b) := (ha.commute_iff hb).1 hab
  rw [rpow_eq_exp_smul_log (a * b) s, rpow_eq_exp_smul_log a s, rpow_eq_exp_smul_log b s,
    log_mul_of_commute hab, smul_add, exp_add_of_commute ((hlog.smul_left s).smul_right s)]

end LogMul

section Continuity

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [ContinuousStar A] [PartialOrder A]
  [StarOrderedRing A] [NonnegSpectrumClass ℝ A]

/-- **Real powers are jointly continuous** in the base and the exponent: `(a, s) ↦ a ^ s` is
continuous on the pairs whose base is strictly positive. For a fixed exponent this is
`CFC.continuousOn_rpow`. -/
theorem continuousOn_rpow_prod :
    ContinuousOn (fun p : A × ℝ ↦ p.1 ^ p.2) ({a : A | IsStrictlyPositive a} ×ˢ Set.univ) := by
  have hexp : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.2 fun x ↦ (exp_analytic (𝕂 := ℝ) x).continuousAt
  have hlog₀ : ContinuousOn (log : A → A) {a : A | IsStrictlyPositive a} :=
    continuousOn_log.mono fun _ ha ↦ ⟨ha.isSelfAdjoint, ha.isUnit⟩
  have hlog : ContinuousOn (fun p : A × ℝ ↦ log p.1)
      ({a : A | IsStrictlyPositive a} ×ˢ Set.univ) :=
    hlog₀.comp continuousOn_fst fun _ hp ↦ hp.1
  exact (hexp.comp_continuousOn (continuousOn_snd.smul hlog)).congr fun p hp ↦
    rpow_eq_exp_smul_log p.1 p.2 hp.1

end Continuity

section Smooth

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [NormedAlgebra 𝕂 A] [CompleteSpace A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [ContinuousStar A] [PartialOrder A] [StarOrderedRing A]

/-- If the derivative of the exponential is invertible at a self-adjoint `a`, then `CFC.log` is
`C^n` at `exp a` within the strictly positive elements: near `exp a` it agrees on them with the
analytic local inverse of `exp`. -/
theorem contDiffWithinAt_log_exp {a : A} (ha : IsSelfAdjoint a)
    (hda : IsUnit (TauCeti.expFDeriv 𝕂 a)) {n : ℕ∞ω} :
    ContDiffWithinAt 𝕂 n log {b : A | IsStrictlyPositive b} (exp a) := by
  obtain ⟨e, he⟩ := hda
  let e' : A ≃L[𝕂] A := ContinuousLinearEquiv.unitsEquiv 𝕂 A e
  have hcoe : (e' : A →L[𝕂] A) = TauCeti.expFDeriv 𝕂 a := by
    rw [← he]
    ext x
    exact ContinuousLinearEquiv.unitsEquiv_apply 𝕂 A e x
  have hderiv : HasFDerivAt exp (e' : A →L[𝕂] A) a := hcoe ▸ TauCeti.hasFDerivAt_exp a
  have hexp : ContDiffAt 𝕂 ω exp a := (exp_analytic (𝕂 := 𝕂) a).contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  -- The analytic local inverse `g` of `exp` near `exp a`.
  let g := hexp.localInverse hderiv hω
  have hg : ContDiffAt 𝕂 ω g (exp a) := hexp.to_localInverse hderiv hω
  have hleft : ∀ᶠ x in 𝓝 a, g (exp x) = x :=
    (hexp.hasStrictFDerivAt hderiv hω).eventually_left_inverse
  -- `log` is continuous at `exp a` on the strictly positive elements, with value `a` there.
  have hlog : Tendsto log (𝓝[{b : A | IsStrictlyPositive b}] (exp a)) (𝓝 a) := by
    have hcont : ContinuousWithinAt log {b : A | IsSelfAdjoint b ∧ IsUnit b} (exp a) :=
      continuousOn_log _ ⟨ha.exp, isUnit_exp_of_mem_ball (𝕂 := 𝕂)
        ((expSeries_radius_eq_top 𝕂 A).symm ▸ edist_lt_top _ _)⟩
    rw [ContinuousWithinAt, log_exp a ha] at hcont
    exact hcont.mono_left (nhdsWithin_mono _ fun b hb ↦ ⟨hb.isSelfAdjoint, hb.isUnit⟩)
  refine (hg.of_le le_top).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hlog hleft] with b hb hgb
    rw [← hgb, exp_log b hb]
  · rw [log_exp a ha]
    exact (hexp.localInverse_apply_image hderiv hω).symm

/-- If the derivative of the exponential is invertible at every self-adjoint element, then
`CFC.log` is `C^n` on the strictly positive elements. -/
theorem contDiffOn_log (hda : ∀ a : A, IsSelfAdjoint a → IsUnit (TauCeti.expFDeriv 𝕂 a))
    {n : ℕ∞ω} : ContDiffOn 𝕂 n log {b : A | IsStrictlyPositive b} := fun b hb ↦ by
  have h := contDiffWithinAt_log_exp (n := n) (IsSelfAdjoint.log (a := b)) (hda _ .log)
  rwa [exp_log b hb] at h

/-- If the derivative of the exponential is invertible at every self-adjoint element, then every
real power `a ↦ a ^ s` is `C^n` on the strictly positive elements. -/
theorem contDiffOn_rpow (hda : ∀ a : A, IsSelfAdjoint a → IsUnit (TauCeti.expFDeriv 𝕂 a))
    (s : ℝ) {n : ℕ∞ω} : ContDiffOn 𝕂 n (fun a : A ↦ a ^ s) {b : A | IsStrictlyPositive b} := by
  have hexp : ContDiff 𝕂 n (exp : A → A) :=
    NormedSpace.contDiff_exp 𝕂
  exact (hexp.comp_contDiffOn ((contDiffOn_log hda).const_smul s)).congr fun b hb ↦
    rpow_eq_exp_smul_log b s hb

/-- If the derivative of the exponential is invertible at every self-adjoint element, then the
square root is `C^n` on the strictly positive elements. -/
theorem contDiffOn_sqrt (hda : ∀ a : A, IsSelfAdjoint a → IsUnit (TauCeti.expFDeriv 𝕂 a))
    {n : ℕ∞ω} : ContDiffOn 𝕂 n (sqrt : A → A) {b : A | IsStrictlyPositive b} :=
  (contDiffOn_rpow hda (1 / 2)).congr fun _ _ ↦ sqrt_eq_rpow

end Smooth

end CFC

namespace TauCeti

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [TopologicalSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [PartialOrder A] [StarOrderedRing A]
  [NonnegSpectrumClass ℝ A]

/-- The logarithm of a strictly positive element `a` is at most `a - 1`: the operator form of
`Real.log x ≤ x - 1` for `x > 0`. -/
theorem cfc_log_le_sub_one (a : A) (ha : IsStrictlyPositive a := by cfc_tac) :
    cfc Real.log a ≤ a - 1 :=
  calc
    cfc Real.log a ≤ cfc (fun x : ℝ ↦ x + -1) a :=
      cfc_mono (fun x hx ↦ (Real.log_le_sub_one_of_pos (ha.spectrum_pos hx)).trans_eq
        (sub_eq_add_neg x 1)) (Real.continuousOn_log.mono fun x hx ↦ (ha.spectrum_pos hx).ne')
    _ = a - 1 := by
      rw [cfc_add_const (-1) (fun x : ℝ ↦ x) a, cfc_id' ℝ a, map_neg, map_one, ← sub_eq_add_neg]

/-- A closed set of nonnegative reals on which `Real.log` is continuous has no points in some
interval `(0, ε)`: near `0` the logarithm tends to `-∞`, while `Real.log 0 = 0`. -/
private theorem exists_pos_forall_eq_zero_of_continuousOn_log {U : Set ℝ}
    (hU : ∀ x ∈ U, 0 ≤ x) (hc : IsClosed U) (hlog : ContinuousOn Real.log U) :
    ∃ ε > 0, ∀ x ∈ U, x < ε → x = 0 := by
  by_cases h0 : (0 : ℝ) ∈ U
  · have h := hlog 0 h0
    rw [ContinuousWithinAt, Real.log_zero] at h
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 (h (Ioo_mem_nhds neg_one_lt_zero one_pos))
    refine ⟨min δ (Real.exp (-1)), lt_min hδ (Real.exp_pos _), fun x hx hxε ↦ ?_⟩
    by_contra hx0
    have hxpos : 0 < x := (hU x hx).lt_of_ne' hx0
    have h1 := (hδU ⟨by simpa [abs_of_pos hxpos] using hxε.trans_le (min_le_left _ _), hx⟩).1
    have h2 := Real.log_lt_log hxpos (hxε.trans_le (min_le_right _ _))
    rw [Real.log_exp] at h2
    linarith
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hc.isOpen_compl 0 h0
    refine ⟨ε, hε, fun x hx hxε ↦ absurd hx (hεU ?_)⟩
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hU x hx)]

/-- A real function that is continuous away from `0` is continuous on a set with no points in
some interval `(0, ε)`. -/
private theorem continuousOn_of_forall_eq_zero {U : Set ℝ} {g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ x ∈ U, x < ε → x = 0) (hg : ∀ x ∈ U, x ≠ 0 → ContinuousAt g x) :
    ContinuousOn g U := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · refine (continuousWithinAt_const (b := g 0)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with y hy hyε
    rw [hU y hy hyε]
  · exact (hg x hx hx0).continuousWithinAt

/-- The logarithm of a real power of a nonnegative element on whose real spectrum `Real.log` is
continuous is the rescaled logarithm: `log (a ^ s) = s • log a`. The hypothesis holds for every
strictly positive element and for every nonnegative element with finite real spectrum, so `a` may
be singular. At a zero spectral value both sides use `Real.log 0 = 0` when `s ≠ 0`; when `s = 0`
both sides vanish, because `a ^ 0 = 1` and `Real.log 1 = 0`. -/
theorem cfc_log_rpow [IsSemitopologicalRing A] [T2Space A] {a : A} (ha : 0 ≤ a)
    (hlog : ContinuousOn Real.log (spectrum ℝ a)) (s : ℝ) :
    cfc Real.log (a ^ s) = s • cfc Real.log a := by
  have hS (x : ℝ) (hx : x ∈ spectrum ℝ a) : 0 ≤ x := spectrum_nonneg_of_nonneg ha hx
  have hK := ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a
  -- Continuity of `Real.log` forces `0` to be an isolated point of the spectrum, if it lies there.
  obtain ⟨ε, hε, hiso⟩ := exists_pos_forall_eq_zero_of_continuousOn_log hS hK.isClosed hlog
  have hf : ContinuousOn (· ^ s) (spectrum ℝ a) :=
    continuousOn_of_forall_eq_zero hε hiso fun x _ hx ↦ Real.continuousAt_rpow_const x s (.inl hx)
  -- The same holds for the spectrum of `a ^ s`, the image of the spectrum of `a`.
  obtain ⟨ε', hε', hiso'⟩ : ∃ ε' > 0, ∀ x ∈ spectrum ℝ a, x ^ s < ε' → x ^ s = 0 := by
    obtain ⟨M, hM⟩ := hK.bddAbove
    rcases le_or_gt s 0 with hs | hs
    · refine ⟨min 1 (max M 1 ^ s),
        lt_min one_pos (Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _), fun x hx hxs ↦ ?_⟩
      rcases (hS x hx).eq_or_lt with rfl | hx0
      · rcases hs.eq_or_lt with rfl | hs
        · simp at hxs
        · exact Real.zero_rpow hs.ne
      · exact absurd hxs (not_lt.2 ((min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hx0 ((hM hx).trans (le_max_left _ _)) hs)))
    · refine ⟨ε ^ s, Real.rpow_pos_of_pos hε s, fun x hx hxs ↦ ?_⟩
      rw [hiso x hx ((Real.rpow_lt_rpow_iff (hS x hx) hε.le hs).1 hxs), Real.zero_rpow hs.ne']
  have hg : ContinuousOn Real.log ((· ^ s) '' spectrum ℝ a) :=
    continuousOn_of_forall_eq_zero hε' (by rintro _ ⟨x, hx, rfl⟩ hxs; exact hiso' x hx hxs)
      fun y _ hy ↦ Real.continuousAt_log hy
  rw [CFC.rpow_eq_cfc_real ha, ← cfc_comp' Real.log (· ^ s) a hg hf, ← cfc_smul s _ a hlog]
  refine cfc_congr fun x hx ↦ ?_
  rcases (hS x hx).eq_or_lt with rfl | hx
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [Real.zero_rpow hs]
  · rw [Real.log_rpow hx, smul_eq_mul]

end TauCeti
