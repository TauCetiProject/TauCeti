/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Cone.HilbertProjectiveDist
public import TauCeti.Analysis.FunctionalSpaces.C1Jet.Mul
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact

/-!
# Derivative cones of real C¹ jets

For a compact set `K` in a real normed space and a real number `a`, the **derivative cone**
`TauCeti.C1Jet.derivativeCone K a` is the cone of real `C¹` jets `f` on `K` with

`0 ≤ f x` and `‖D f x‖ ≤ a f x` for every `x ∈ K`,

that is, of nonnegative functions whose logarithmic derivative is bounded by `a`. These cones are
the cones of Liverani's approach to the spectral gap of a positive transfer operator: an
operator that maps `C_a` into a smaller cone `C_{κ a}`, `0 ≤ κ < 1`, contracts Hilbert's
projective metric of `C_a` by Birkhoff's theorem (`PointedCone.hilbertProjectiveDist_map_le`),
because `C_{κ a} ∖ {0}` has finite Hilbert diameter in `C_a`.

The derivative bound integrates along segments to the multiplicative Harnack inequality
`f y ≤ exp (a ‖y - x‖) f x` (`TauCeti.C1Jet.value_le_exp_mul_value`). On a convex set it follows
that a nonzero element of the cone is strictly positive everywhere
(`TauCeti.C1Jet.value_pos_of_mem_derivativeCone`), and that its maximum is at most
`exp (a diam K)` times its minimum (`TauCeti.C1Jet.value_le_exp_diam_mul_value`). Comparing with
the constant jet `1` then gives the diameter bound: for `0 ≤ a` and `κ < 1`, any two nonzero
elements of `C_{κ a}` are at Hilbert distance at most `2 log ((1 + κ) / (1 - κ)) + 2 κ a diam K`
in `C_a` (`TauCeti.C1Jet.hilbertProjectiveDist_le_of_mem_derivativeCone`).

## Main definitions

* `TauCeti.C1Jet.derivativeCone K a`: the cone `C_a` of real `C¹` jets on `K` with `f ≥ 0` and
  `‖D f‖ ≤ a f`.

## Main results

* `TauCeti.C1Jet.isClosed_derivativeCone`, `TauCeti.C1Jet.salient_derivativeCone`: the cone is
  closed and contains no line, so Hilbert's projective metric vanishes on it exactly on rays
  (`PointedCone.hilbertProjectiveDist_eq_zero_iff`).
* `TauCeti.C1Jet.value_le_exp_mul_value`: `f y ≤ exp (a ‖y - x‖) f x` along a segment in `K`.
* `TauCeti.C1Jet.value_pos_of_mem_derivativeCone`: on a convex set, nonzero elements of the cone
  are strictly positive.
* `TauCeti.C1Jet.value_le_exp_diam_mul_value`: on a convex set, `f y ≤ exp (a diam K) f x` for
  all points `x` and `y`.
* `TauCeti.C1Jet.add_smul_one_mem_derivativeCone`: for `a > 0`, every real jet becomes an element
  of the cone after adding a large enough constant.
* `TauCeti.C1Jet.hilbertProjectiveDist_one_le_of_mem_derivativeCone` and
  `TauCeti.C1Jet.hilbertProjectiveDist_le_of_mem_derivativeCone`: the Hilbert diameter of
  `C_{κ a} ∖ {0}` in `C_a` is at most `2 log ((1 + κ) / (1 - κ)) + 2 κ a diam K`.

## References

* C. Liverani, *Decay of correlations*, Ann. of Math. 142 (1995), 239--301, §2: the cones of
  functions with bounded logarithmic derivative and their finite Hilbert diameter.
* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), proof of Theorem 39, where these cones of `C¹` functions
  on the ordered simplex give the spectral gap of the transfer operators.
-/

public section

noncomputable section

open AffineMap Real Set
open scoped ENNReal unitInterval

namespace TauCeti.C1Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} [CompactSpace K]

variable (K) in
/-- The **derivative cone** `C_a` of real `C¹` jets on `K`: the jets `f` with `0 ≤ f x` and
`‖D f x‖ ≤ a f x` at every point `x` of `K`. -/
def derivativeCone (a : ℝ) : PointedCone ℝ (C1Jet ℝ K ℝ) where
  carrier := {f | ∀ x, 0 ≤ f.value x ∧ ‖f.deriv x‖ ≤ a * f.value x}
  add_mem' {f g} hf hg x := by
    refine ⟨by simpa using add_nonneg (hf x).1 (hg x).1, ?_⟩
    simp only [value_add, deriv_add, add_apply, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hf x).2 (hg x).2)
  zero_mem' x := by simp
  smul_mem' c _ hf x := by
    rw [← Nonneg.coe_smul, value_smul, deriv_smul]
    simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg c.val_nonneg]
    exact ⟨mul_nonneg c.val_nonneg (hf x).1, by nlinarith [(hf x).2, c.val_nonneg]⟩

variable {a b : ℝ} {f g : C1Jet ℝ K ℝ}

/-- Membership in the derivative cone `C_a`: `0 ≤ f x` and `‖D f x‖ ≤ a f x` at every point. -/
@[simp]
theorem mem_derivativeCone :
    f ∈ derivativeCone K a ↔ ∀ x, 0 ≤ f.value x ∧ ‖f.deriv x‖ ≤ a * f.value x :=
  Iff.rfl

/-- The derivative cones increase with the bound on the logarithmic derivative. -/
theorem derivativeCone_mono (hab : a ≤ b) : derivativeCone K a ≤ derivativeCone K b := by
  intro f hf
  rw [mem_derivativeCone] at hf ⊢
  exact fun x ↦ ⟨(hf x).1, (hf x).2.trans (mul_le_mul_of_nonneg_right hab (hf x).1)⟩

/-- For `a ≥ 0`, the constant jet `1` lies in the derivative cone `C_a`. -/
theorem one_mem_derivativeCone (ha : 0 ≤ a) : 1 ∈ derivativeCone K a :=
  mem_derivativeCone.2 fun x ↦ by simp [ha]

variable (K a) in
/-- The derivative cone is closed. -/
theorem isClosed_derivativeCone : IsClosed (derivativeCone K a : Set (C1Jet ℝ K ℝ)) := by
  have : (derivativeCone K a : Set (C1Jet ℝ K ℝ)) =
      ⋂ x, {f : C1Jet ℝ K ℝ | 0 ≤ evalCLM ℝ x f} ∩
        {f | ‖derivEvalCLM ℝ x f‖ ≤ a * evalCLM ℝ x f} := by
    ext f
    simp [Set.mem_iInter]
  rw [this]
  have hev (x : K) : Continuous (evalCLM ℝ x : C1Jet ℝ K ℝ →L[ℝ] ℝ) :=
    (evalCLM ℝ x).continuous
  have hdev (x : K) : Continuous (derivEvalCLM ℝ x : C1Jet ℝ K ℝ →L[ℝ] E →L[ℝ] ℝ) :=
    (derivEvalCLM ℝ x).continuous
  exact isClosed_iInter fun x ↦ (isClosed_le continuous_const (hev x)).inter
    (isClosed_le (hdev x).norm (continuous_const.mul (hev x)))

/-- A jet in a derivative cone vanishing at every point is zero. -/
private theorem eq_zero_of_mem_derivativeCone (hf : f ∈ derivativeCone K a)
    (h : ∀ x, f.value x = 0) : f = 0 :=
  ext (ContinuousMap.ext fun x ↦ by simp [h x])
    (ContinuousMap.ext fun x ↦ by simpa [h x] using (mem_derivativeCone.1 hf x).2)

variable (K a) in
/-- The derivative cone contains no line: if `f` and `-f` both lie in it, then `f = 0`. -/
theorem salient_derivativeCone : (derivativeCone K a : ConvexCone ℝ (C1Jet ℝ K ℝ)).Salient :=
  fun f hf hf₀ hnf ↦ hf₀ <| eq_zero_of_mem_derivativeCone hf fun x ↦
    le_antisymm (by simpa using (mem_derivativeCone.1 hnf x).1) (mem_derivativeCone.1 hf x).1

/-- **The multiplicative Harnack inequality.** If `f ∈ C_a` and the segment `[x, y]` lies in `K`,
then `f y ≤ exp (a ‖y - x‖) f x`. -/
theorem value_le_exp_mul_value (hf : f ∈ derivativeCone K a) {x y : K}
    (h : segment ℝ (x : E) y ⊆ K) :
    f.value y ≤ exp (a * ‖(y : E) - x‖) * f.value x := by
  classical
  rw [mem_derivativeCone] at hf
  set L := ‖(y : E) - x‖
  -- an extension of the value of `f` to `E`, and the value along the segment
  set F : E → ℝ := fun z ↦ if hz : z ∈ K then f.value ⟨z, hz⟩ else 0
  have hF (z : K) : F z = f.value z := dite_eq_left z.property
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : lineMap (x : E) y t ∈ K :=
    h (lineMap_mem_segment ℝ _ _ ht)
  set D : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
    f.deriv ⟨lineMap (x : E) y t, hmem t ht⟩ ((y : E) - x) else 0
  have hDt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      D t = f.deriv ⟨lineMap (x : E) y t, hmem t ht⟩ ((y : E) - x) :=
    dite_eq_left ht
  -- the derivative of `t ↦ F (x + t (y - x))` on `[0, 1]`
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t ↦ F (lineMap (x : E) y t)) (D t) (Icc 0 1) t := by
    have hFd := f.hasFDerivWithinAt_of_subset (convex_segment (x : E) y) h hF
      ⟨lineMap (x : E) y t, hmem t ht⟩ (lineMap_mem_segment ℝ _ _ ht)
    rw [hDt t ht]
    exact hFd.comp_hasDerivWithinAt t hasDerivWithinAt_lineMap
      fun s hs ↦ lineMap_mem_segment ℝ _ _ hs
  -- `|D t| ≤ ‖D f‖ L ≤ a f L` on `[0, 1]`
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖D t‖ ≤ a * L * ‖F (lineMap (x : E) y t)‖ + 0 := by
    have hz := hf ⟨_, hmem t ht⟩
    rw [hDt t ht, hF ⟨_, hmem t ht⟩, Real.norm_of_nonneg hz.1, add_zero]
    refine ((f.deriv _).le_opNorm _).trans ?_
    nlinarith [hz.2, norm_nonneg ((y : E) - x)]
  -- Gronwall's inequality for `t ↦ F (x + t (y - x))` on `[0, 1]`
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := f.value x)
    (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by rw [lineMap_apply_zero, hF, Real.norm_of_nonneg (hf x).1])
    (fun t ht ↦ hD t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.2 zero_le_one)
  rw [lineMap_apply_one, hF, Real.norm_of_nonneg (hf y).1, gronwallBound_ε0] at hgr
  exact hgr.trans_eq (by ring_nf)

/-- A nonzero jet in a derivative cone is nonzero at some point. -/
private theorem exists_value_ne_zero (hf : f ∈ derivativeCone K a) (hf₀ : f ≠ 0) :
    ∃ x, f.value x ≠ 0 := by
  by_contra! h
  exact hf₀ (eq_zero_of_mem_derivativeCone hf h)

/-- On a convex set, a nonzero element of a derivative cone is strictly positive at every point.
-/
theorem value_pos_of_mem_derivativeCone (hK : Convex ℝ K) (hf : f ∈ derivativeCone K a)
    (hf₀ : f ≠ 0) (x : K) : 0 < f.value x := by
  obtain ⟨x₀, hx₀⟩ := exists_value_ne_zero hf hf₀
  have hpos : 0 < f.value x₀ := lt_of_le_of_ne (mem_derivativeCone.1 hf x₀).1 (Ne.symm hx₀)
  have := value_le_exp_mul_value hf (hK.segment_subset x.property x₀.property)
  exact pos_of_mul_pos_right (hpos.trans_le this) (exp_pos _).le

/-- **The Harnack inequality across a convex set.** On a convex set, an element `f` of `C_a`
satisfies `f y ≤ exp (a diam K) f x` for all points `x` and `y`; in particular its maximum is at
most `exp (a diam K)` times its minimum. -/
theorem value_le_exp_diam_mul_value (hK : Convex ℝ K) (hf : f ∈ derivativeCone K a) (x y : K) :
    f.value y ≤ exp (a * Metric.diam K) * f.value x := by
  have hf' := mem_derivativeCone.1 hf
  rcases le_or_gt 0 a with ha | ha
  · have hdiam : ‖(y : E) - x‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (isCompact_iff_compactSpace.2 ‹_›).isBounded
        y.property x.property
    exact (value_le_exp_mul_value hf (hK.segment_subset x.property y.property)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (mul_le_mul_of_nonneg_left hdiam ha))
        (hf' x).1)
  -- for `a < 0`, `0 ≤ ‖D f y‖ ≤ a f y` forces `f y = 0`
  have hy : f.value y = 0 :=
    le_antisymm (nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (hf' y).2) ha) (hf' y).1
  rw [hy]
  exact mul_nonneg (exp_pos _).le (hf' x).1

/-- The value of the constant jet `c • 1`. -/
private theorem value_smul_one_apply (c : ℝ) (x : K) : (c • 1 : C1Jet ℝ K ℝ).value x = c := by
  simp

/-- The derivative of the constant jet `c • 1`. -/
private theorem deriv_smul_one_apply (c : ℝ) (x : K) : (c • 1 : C1Jet ℝ K ℝ).deriv x = 0 := by
  simp

/-- For `a > 0`, adding to a real jet `f` a constant `c ≥ ‖f‖_∞ + ‖D f‖_∞ / a` gives an element of
the derivative cone `C_a`. -/
theorem add_smul_one_mem_derivativeCone (ha : 0 < a) (f : C1Jet ℝ K ℝ) {c : ℝ}
    (hc : ‖f.value‖ + ‖f.deriv‖ / a ≤ c) : f + c • 1 ∈ derivativeCone K a := by
  rw [mem_derivativeCone]
  intro x
  have hv : -‖f.value‖ ≤ f.value x := neg_le_of_abs_le (f.value.norm_coe_le_norm x)
  have hd := f.deriv.norm_coe_le_norm x
  have hda : ‖f.deriv‖ = a * (‖f.deriv‖ / a) := by field_simp
  simp only [value_add, deriv_add, add_apply, value_smul_one_apply, deriv_smul_one_apply, add_zero]
  have : ‖f.deriv‖ / a ≤ f.value x + c := by linarith
  exact ⟨(div_nonneg (norm_nonneg f.deriv) ha.le).trans this,
    hd.trans (hda.le.trans (mul_le_mul_of_nonneg_left this ha.le))⟩

/-- The Hilbert distance in `C_a` from `1` to a nonzero element of `C_{κ a}`, in the case
`0 ≤ κ`: the comparison `(1 - κ) min f • 1 ≤ f ≤ (1 + κ) max f • 1`. -/
private theorem hilbertProjectiveDist_one_le_of_nonneg (hK : Convex ℝ K) (ha : 0 ≤ a) {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1) (hf : f ∈ derivativeCone K (κ * a)) (hf₀ : f ≠ 0) :
    (derivativeCone K a).hilbertProjectiveDist 1 f ≤
      ENNReal.ofReal (log ((1 + κ) / (1 - κ)) + κ * a * Metric.diam K) := by
  have hpos := value_pos_of_mem_derivativeCone hK hf hf₀
  obtain ⟨x₀, -⟩ := exists_value_ne_zero hf hf₀
  have : Nonempty K := ⟨x₀⟩
  -- the minimum and the maximum of `f`
  obtain ⟨xm, -, hxm⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty f.value.continuous.continuousOn
  obtain ⟨xM, -, hxM⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty f.value.continuous.continuousOn
  have hm (x : K) : f.value xm ≤ f.value x := hxm (mem_univ x)
  have hM (x : K) : f.value x ≤ f.value xM := hxM (mem_univ x)
  -- `max f ≤ exp (κ a diam K) min f`
  have hMm := value_le_exp_diam_mul_value hK hf xm xM
  have hf' := mem_derivativeCone.1 hf
  have h₁ : 0 < 1 - κ := by linarith
  have hα : 0 < (1 - κ) * f.value xm := mul_pos h₁ (hpos xm)
  have hαβ : (1 - κ) * f.value xm ≤ (1 + κ) * f.value xM :=
    mul_le_mul (by linarith) ((hm xM)) (hpos xm).le (by linarith)
  refine (PointedCone.hilbertProjectiveDist_le hα hαβ
    (mem_derivativeCone.2 fun x ↦ ?_) (mem_derivativeCone.2 fun x ↦ ?_)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · -- `f - (1 - κ) min f • 1 ∈ C_a`
    have := hm x
    have hd := (hf' x).2
    simp only [value_sub, deriv_sub, sub_apply, value_smul_one_apply, deriv_smul_one_apply,
      sub_zero]
    refine ⟨by nlinarith [hpos x], hd.trans ?_⟩
    nlinarith [mul_nonneg (mul_nonneg ha h₁.le) (sub_nonneg.2 this)]
  · -- `(1 + κ) max f • 1 - f ∈ C_a`
    have := hM x
    have hd := (hf' x).2
    simp only [value_sub, deriv_sub, sub_apply, value_smul_one_apply, deriv_smul_one_apply,
      zero_sub, norm_neg]
    refine ⟨by nlinarith [hpos x], hd.trans ?_⟩
    nlinarith [mul_nonneg (mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 + κ)) (sub_nonneg.2 this)]
  · -- `log (β / α) = log ((1 + κ) / (1 - κ)) + log (max f / min f)`
    rw [mul_div_mul_comm, log_mul (by positivity) (div_pos ((hpos xm).trans_le (hm xM))
      (hpos xm)).ne']
    gcongr
    rw [log_le_iff_le_exp (div_pos ((hpos xm).trans_le (hm xM)) (hpos xm))]
    exact (div_le_iff₀ (hpos xm)).2 hMm

/-- **The Hilbert distance to the constants.** On a convex set, for `0 ≤ a` and `κ < 1`, every
nonzero element `f` of `C_{κ a}` is at Hilbert distance at most
`log ((1 + κ) / (1 - κ)) + κ a diam K` from the constant jet `1` in the cone `C_a`. -/
theorem hilbertProjectiveDist_one_le_of_mem_derivativeCone (hK : Convex ℝ K) (ha : 0 ≤ a)
    {κ : ℝ} (hκ : κ < 1) (hf : f ∈ derivativeCone K (κ * a)) (hf₀ : f ≠ 0) :
    (derivativeCone K a).hilbertProjectiveDist 1 f ≤
      ENNReal.ofReal (log ((1 + κ) / (1 - κ)) + κ * a * Metric.diam K) := by
  rcases le_or_gt 0 κ with hκ₀ | hκ₀
  · exact hilbertProjectiveDist_one_le_of_nonneg hK ha hκ₀ hκ hf hf₀
  -- for `κ < 0`, `f` lies in `C_0`, where the case `κ = 0` gives the distance `0`
  have hf' : f ∈ derivativeCone K (0 * a) :=
    derivativeCone_mono (mul_le_mul_of_nonneg_right hκ₀.le ha) hf
  refine (hilbertProjectiveDist_one_le_of_nonneg hK ha le_rfl zero_lt_one hf' hf₀).trans ?_
  simp

/-- **The Hilbert diameter of a smaller derivative cone.** On a convex set, for `0 ≤ a` and
`κ < 1`, any two nonzero elements of `C_{κ a}` are at Hilbert distance at most
`2 log ((1 + κ) / (1 - κ)) + 2 κ a diam K` in the cone `C_a`. -/
theorem hilbertProjectiveDist_le_of_mem_derivativeCone (hK : Convex ℝ K) (ha : 0 ≤ a)
    {κ : ℝ} (hκ : κ < 1) (hf : f ∈ derivativeCone K (κ * a))
    (hg : g ∈ derivativeCone K (κ * a)) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) :
    (derivativeCone K a).hilbertProjectiveDist f g ≤
      ENNReal.ofReal (2 * log ((1 + κ) / (1 - κ)) + 2 * κ * a * Metric.diam K) := by
  set r := log ((1 + κ) / (1 - κ)) + κ * a * Metric.diam K with hr_def
  have hr : ENNReal.ofReal r + ENNReal.ofReal r ≤
      ENNReal.ofReal (2 * log ((1 + κ) / (1 - κ)) + 2 * κ * a * Metric.diam K) := by
    rcases le_or_gt 0 r with h | h
    · rw [← ENNReal.ofReal_add h h]
      exact le_of_eq (congrArg ENNReal.ofReal (by rw [hr_def]; ring))
    · simp [ENNReal.ofReal_of_nonpos h.le]
  refine ((derivativeCone K a).hilbertProjectiveDist_triangle f 1 g).trans (le_trans ?_ hr)
  rw [PointedCone.hilbertProjectiveDist_comm _ f 1]
  exact add_le_add (hilbertProjectiveDist_one_le_of_mem_derivativeCone hK ha hκ hf hf₀)
    (hilbertProjectiveDist_one_le_of_mem_derivativeCone hK ha hκ hg hg₀)

end TauCeti.C1Jet
