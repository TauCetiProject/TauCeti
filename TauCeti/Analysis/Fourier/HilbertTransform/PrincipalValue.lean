/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Hilbert transform on the line as a principal value

For a function `f` on the real line with values in a real normed space, the truncated Hilbert
transform is `H_ε f (x) = π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy`, and the Hilbert transform at `x`
is the limit of `H_ε f (x)` as `ε → 0⁺`, where it exists. This file gives the definitions, shows
that the truncations of an `Lᵖ` function converge absolutely for `1 ≤ p < ∞`, folds them onto the
half line,
`H_ε f (x) = π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t)) / t dt`,
and proves the rule for affine changes of variable.

The principal value is a statement about one point `x`, through the predicate
`TauCeti.HasHilbertTransformAt`; the function `TauCeti.hilbertTransform` takes the value `0` where
the limit does not exist. The kernel has the sign of `1 / (π (x - y))`.

The kernel `TauCeti.truncatedHilbertKernel` of
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Truncation` has a second, outer cutoff, because it
serves the operator on `L²`, where the kernel has to be integrable. Here there is only the inner
cutoff: that is the truncation whose limit is the principal value, and for `f` in `Lᵖ`, `p < ∞`, no
outer cutoff is needed.

## Main definitions

* `TauCeti.hilbertTruncated`: the truncated Hilbert transform.
* `TauCeti.HasHilbertTransformAt`: the truncations at `x` converge to a given value.
* `TauCeti.hilbertTransform`: the principal value, or `0` where it does not exist.
* `TauCeti.maximalHilbertTransform`: the supremum of the norms of the truncations.

## Main results

* `TauCeti.integrableOn_inv_sub_smul_of_memLp`: absolute convergence of the truncations.
* `TauCeti.hilbertTruncated_eq_setIntegral_Ioi`: the truncations as integrals over a half line.
* `TauCeti.hasHilbertTransformAt_comp_mul_add_iff`: the Hilbert transform commutes with
  translations and positive dilations, and anticommutes with the reflection.

## Provenance

The definitions follow `SFIT/Hilbert/Basic/PrincipalValue.lean` of B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), and the estimate behind absolute convergence follows
`DLMFMathlib/Analysis/Integral/HilbertKernel.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (1.2), p. 2, and
  (4.64)-(4.75), pp. 155-156.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 5.1.1, p. 314,
  and Remark 5.1.2, p. 315.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Pointwise Real ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Definitions -/

/-- The truncated Hilbert transform `π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy`. It converges
absolutely for `ε > 0` and `f` in `Lᵖ`, `1 ≤ p < ∞`; see `integrableOn_inv_sub_smul_of_memLp`.
Where the integrand is not integrable, the value is `0`. -/
def hilbertTruncated (f : ℝ → E) (ε x : ℝ) : E :=
  π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y

/-- The defining formula of `hilbertTruncated`. -/
theorem hilbertTruncated_def (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x = π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y :=
  (rfl)

/-- The principal value of the Hilbert transform of `f` at `x` exists and equals `L`. -/
def HasHilbertTransformAt (f : ℝ → E) (L : E) (x : ℝ) : Prop :=
  Tendsto (fun ε ↦ hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L)

/-- The principal value is the limit of the truncations. -/
theorem hasHilbertTransformAt_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt f L x ↔ Tendsto (fun ε ↦ hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

open Classical in
/-- The Hilbert transform of `f` at `x`: the principal value where it exists, and `0` where it does
not. -/
def hilbertTransform (f : ℝ → E) (x : ℝ) : E :=
  if h : ∃ L, HasHilbertTransformAt f L x then h.choose else 0

variable {f g : ℝ → E} {L M : E} {ε x : ℝ}

/-- The principal value is unique. -/
theorem HasHilbertTransformAt.unique (hL : HasHilbertTransformAt f L x)
    (hM : HasHilbertTransformAt f M x) : L = M :=
  tendsto_nhds_unique hL hM

/-- Where the principal value exists, it is the value of `hilbertTransform`. -/
theorem HasHilbertTransformAt.hilbertTransform_eq (h : HasHilbertTransformAt f L x) :
    hilbertTransform f x = L := by
  have hex : ∃ L, HasHilbertTransformAt f L x := ⟨L, h⟩
  rw [hilbertTransform, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- The function `hilbertTransform f` gives the principal value at `x` exactly when there is
one. -/
theorem hasHilbertTransformAt_hilbertTransform_iff :
    HasHilbertTransformAt f (hilbertTransform f x) x ↔ ∃ L, HasHilbertTransformAt f L x :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.hilbertTransform_eq.symm ▸ h⟩

/-- Where the principal value does not exist, `hilbertTransform` is `0`. -/
theorem hilbertTransform_eq_zero_of_not_exists (h : ¬∃ L, HasHilbertTransformAt f L x) :
    hilbertTransform f x = 0 := by
  rw [hilbertTransform, dite_eq_right h]

/-- The maximal Hilbert transform `sup_{ε > 0} ‖H_ε f (x)‖`, with values in `[0, ∞]`. -/
def maximalHilbertTransform (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ

/-- The defining formula of `maximalHilbertTransform`. -/
theorem maximalHilbertTransform_def (f : ℝ → E) (x : ℝ) :
    maximalHilbertTransform f x = ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ :=
  (rfl)

/-- Each truncation is bounded by the maximal Hilbert transform. -/
theorem eNorm_hilbertTruncated_le_maximalHilbertTransform (f : ℝ → E) (hε : 0 < ε) (x : ℝ) :
    ‖hilbertTruncated f ε x‖ₑ ≤ maximalHilbertTransform f x :=
  le_iSup₂ (f := fun ε (_ : ε > (0 : ℝ)) ↦ ‖hilbertTruncated f ε x‖ₑ) ε hε

/-- The Hilbert transform is bounded by the maximal Hilbert transform, at every point. -/
theorem eNorm_hilbertTransform_le_maximalHilbertTransform (f : ℝ → E) (x : ℝ) :
    ‖hilbertTransform f x‖ₑ ≤ maximalHilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · refine le_of_tendsto (hasHilbertTransformAt_hilbertTransform_iff.2 h).eNorm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact eNorm_hilbertTruncated_le_maximalHilbertTransform f hε x
  · rw [hilbertTransform_eq_zero_of_not_exists h, eNorm_zero]
    exact zero_le

/-! ### Dependence on the function -/

/-- The truncations depend only on the almost everywhere class of the function. -/
theorem hilbertTruncated_congr_ae (h : f =ᵐ[volume] g) (ε x : ℝ) :
    hilbertTruncated f ε x = hilbertTruncated g ε x := by
  rw [hilbertTruncated_def, hilbertTruncated_def]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (h.mono fun y hy ↦ by simp only [hy]))

/-- The principal value at each point depends only on the almost everywhere class of the
function. -/
theorem hasHilbertTransformAt_congr_ae (h : f =ᵐ[volume] g) :
    HasHilbertTransformAt f L x ↔ HasHilbertTransformAt g L x := by
  simp only [hasHilbertTransformAt_iff, hilbertTruncated_congr_ae h]

/-- Almost everywhere equal functions have the same Hilbert transform at every point. -/
theorem hilbertTransform_congr_ae (h : f =ᵐ[volume] g) :
    hilbertTransform f = hilbertTransform g := by
  funext x
  by_cases hex : ∃ L, HasHilbertTransformAt f L x
  · obtain ⟨L, hL⟩ := hex
    exact hL.hilbertTransform_eq.trans
      ((hasHilbertTransformAt_congr_ae h).1 hL).hilbertTransform_eq.symm
  · rw [hilbertTransform_eq_zero_of_not_exists hex, hilbertTransform_eq_zero_of_not_exists]
    simpa only [hasHilbertTransformAt_congr_ae h] using hex

/-- The maximal Hilbert transform depends only on the almost everywhere class of the function. -/
theorem maximalHilbertTransform_congr_ae (h : f =ᵐ[volume] g) :
    maximalHilbertTransform f = maximalHilbertTransform g := by
  funext x
  simp only [maximalHilbertTransform_def, hilbertTruncated_congr_ae h]

/-- Truncation commutes with scalars that commute with real scalars. -/
theorem hilbertTruncated_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (fun y ↦ c • f y) ε x = c • hilbertTruncated f ε x := by
  simp only [hilbertTruncated_def, smul_comm _ c, integral_smul]

/-- The principal value is compatible with scalars that commute with the real ones. -/
theorem HasHilbertTransformAt.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun y ↦ c • f y) (c • L) x := by
  exact (Tendsto.const_smul h c).congr fun ε ↦ (hilbertTruncated_const_smul c f ε x).symm

/-- The truncation region about the origin is measurable. -/
theorem measurableSet_lt_abs (ε : ℝ) : MeasurableSet {t : ℝ | ε < |t|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The truncation region is measurable. -/
theorem measurableSet_lt_abs_sub (ε x : ℝ) : MeasurableSet {y : ℝ | ε < |x - y|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The truncation is additive when both integrals converge absolutely. -/
theorem hilbertTruncated_add
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (fun y ↦ f y + g y) ε x = hilbertTruncated f ε x + hilbertTruncated g ε x := by
  simp only [hilbertTruncated_def, smul_add]
  rw [integral_add hf hg, smul_add]

/-- The principal value is additive where the truncations converge absolutely. -/
theorem HasHilbertTransformAt.add (hL : HasHilbertTransformAt f L x)
    (hM : HasHilbertTransformAt g M x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (fun y ↦ f y + g y) (L + M) x := by
  refine (Tendsto.add hL hM).congr' ?_
  filter_upwards [hf, hg] with ε hfε hgε
  exact (hilbertTruncated_add hfε hgε).symm

/-! ### Absolute convergence and folding -/

/-- The truncated Hilbert transform as an integral over the distance from the point. -/
theorem hilbertTruncated_eq_setIntegral_comp_sub (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x = π⁻¹ • ∫ t in {t : ℝ | ε < |t|}, t⁻¹ • f (x - t) := by
  have h (t : ℝ) : {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x - y)⁻¹ • f y) (x - t) =
      {t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) t := by
    simp only [indicator, mem_ofPred_eq, sub_sub_cancel]
  rw [hilbertTruncated_def, ← integral_indicator (measurableSet_lt_abs_sub ε x),
    ← integral_sub_left_eq_self _ volume x, integral_congr_ae (.of_forall h),
    integral_indicator (measurableSet_lt_abs ε)]

/-- Absolute convergence of the truncation at `x`, in terms of the distance from `x`. -/
theorem integrableOn_inv_sub_smul_iff :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} ↔
      IntegrableOn (fun t ↦ t⁻¹ • f (x - t)) {t : ℝ | ε < |t|} := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).integrableOn_comp_preimage
    (measurableEmbedding_subLeft x) (f := fun y ↦ (x - y)⁻¹ • f y) (s := {y : ℝ | ε < |x - y|})
  simpa only [Function.comp_def, preimage_ofPred_eq, sub_sub_cancel] using h.symm

/-- A function in `Lᵖ`, `1 ≤ p < ∞`, divided by the variable, is integrable away from the
origin. -/
theorem _root_.MeasureTheory.MemLp.integrableOn_inv_smul {p : ℝ≥0∞} (hf : MemLp f p) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hε : 0 < ε) : IntegrableOn (fun t ↦ t⁻¹ • f t) {t : ℝ | ε < |t|} := by
  have hS := measurableSet_lt_abs ε
  have hmeas : AEStronglyMeasurable (fun t ↦ t⁻¹ • f t) (volume.restrict {t : ℝ | ε < |t|}) :=
    (measurable_inv.aestronglyMeasurable.smul hf.aestronglyMeasurable).restrict
  rcases hp.eq_or_lt with rfl | hp1
  · -- For `p = 1` the kernel is bounded by `ε⁻¹`.
    refine ((memLp_one_iff_integrable.1 hf).norm.const_mul ε⁻¹).integrableOn.mono' hmeas ?_
    refine ae_restrict_of_forall_mem hS fun t ht ↦ ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (le_of_lt ht)) (norm_nonneg _)
  · -- For `p > 1` use Young's inequality with the conjugate exponent `q`.
    have hpR : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp1
    have hpq := Real.HolderConjugate.conjExponent hpR
    set q := Real.conjExponent p.toReal
    have hIoi : IntegrableOn (fun t : ℝ ↦ |t| ^ (-q)) (Ioi ε) :=
      (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hpq.symm.lt) hε).congr_fun
        (fun t ht ↦ by rw [abs_of_pos (hε.trans ht)]) measurableSet_Ioi
    have hker : IntegrableOn (fun t : ℝ ↦ |t| ^ (-q)) {t : ℝ | ε < |t|} := by
      have hunion : {t : ℝ | ε < |t|} = Ioi ε ∪ -Ioi ε := by
        ext t
        simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, Set.mem_neg]
      rw [hunion]
      exact hIoi.union (by simpa only [abs_neg] using hIoi.comp_neg)
    have hpow := (hf.integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp').integrableOn
      (s := {t : ℝ | ε < |t|})
    refine ((hker.div_const q).add (hpow.div_const p.toReal)).mono' hmeas ?_
    refine ae_restrict_of_forall_mem hS fun t _ ↦ ?_
    have h := Real.young_inequality_of_nonneg (inv_nonneg.2 (abs_nonneg t)) (norm_nonneg (f t))
      hpq.symm
    rwa [Real.inv_rpow (abs_nonneg t), ← Real.rpow_neg (abs_nonneg t), ← Real.norm_eq_abs,
      ← norm_inv, ← norm_smul] at h

/-- **Absolute convergence of the truncations.** For `f` in `Lᵖ`, `1 ≤ p < ∞`, the integrand of the
truncated Hilbert transform is integrable. -/
theorem integrableOn_inv_sub_smul_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (x : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  refine integrableOn_inv_sub_smul_iff.2 (MemLp.integrableOn_inv_smul ?_ hp hp' hε)
  exact hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- **The folded form of the truncations.** When the truncation converges absolutely, the Hilbert
kernel sees only the odd part of the function about the point. -/
theorem hilbertTruncated_eq_setIntegral_Ioi (hε : 0 ≤ ε)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated f ε x = π⁻¹ • ∫ t in Ioi ε, t⁻¹ • (f (x - t) - f (x + t)) := by
  have hS := measurableSet_lt_abs ε
  have hcut (g : ℝ → E) :
      ∫ t in Ioi ε, g t = ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator g t := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hε)]
  rw [hilbertTruncated_eq_setIntegral_comp_sub, ← integral_indicator hS,
    integral_eq_setIntegral_Ioi_add_comp_neg
      ((integrable_indicator_iff hS).2 (integrableOn_inv_sub_smul_iff.1 hf)),
    hcut]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [indicator, mem_ofPred_eq, abs_neg, abs_of_pos (mem_Ioi.1 ht), mem_Ioi]
  split_ifs
  · rw [inv_neg, neg_smul, sub_neg_eq_add, smul_sub, ← sub_eq_add_neg]
  · rw [add_zero]

/-- The truncated Hilbert transform of a constant is `0`. For a nonzero constant the integral does
not converge absolutely. -/
@[simp]
theorem hilbertTruncated_const (c : E) (ε x : ℝ) : hilbertTruncated (fun _ ↦ c) ε x = 0 := by
  rw [hilbertTruncated_eq_setIntegral_comp_sub, setIntegral_eq_zero_of_odd, smul_zero]
  · ext t
    rw [Set.mem_neg, mem_ofPred_eq, mem_ofPred_eq, abs_neg]
  · exact .of_forall fun t ↦ by rw [inv_neg, neg_smul]

/-- The principal value of a constant function is `0` at every point. -/
theorem hasHilbertTransformAt_const (c : E) (x : ℝ) : HasHilbertTransformAt (fun _ ↦ c) 0 x := by
  simp only [hasHilbertTransformAt_iff, hilbertTruncated_const, tendsto_const_nhds]

/-- The Hilbert transform of a constant function vanishes everywhere. -/
@[simp]
theorem hilbertTransform_const (c : E) (x : ℝ) : hilbertTransform (fun _ ↦ c) x = 0 :=
  (hasHilbertTransformAt_const c x).hilbertTransform_eq

/-! ### Affine changes of variable -/

/-- The truncations of `f (a · + b)` at `x` are those of `f` at `a x + b` with the
truncation radius scaled by `|a|`, up to the sign of `a`. -/
theorem hilbertTruncated_comp_mul_add (f : ℝ → E) (a b ε x : ℝ) :
    hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      Real.sign a • hilbertTruncated f (|a| * ε) (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set G : ℝ → E := {z : ℝ | |a| * ε < |a * x + b - z|}.indicator fun z ↦ (a * x + b - z)⁻¹ • f z
    with hG
  have h (y : ℝ) : {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x - y)⁻¹ • f (a * y + b)) y =
      a • G (a * y + b) := by
    have hsub : a * x + b - (a * y + b) = a * (x - y) := by ring
    simp only [hG, indicator, mem_ofPred_eq, hsub, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 ha)]
    split_ifs
    · rw [smul_smul, mul_inv, mul_inv_cancel_left₀ ha]
    · rw [smul_zero]
  have hsign : a * |a⁻¹| = Real.sign a := by
    rcases ha.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_inv, abs_of_neg h, inv_neg, mul_neg, mul_inv_cancel₀ ha]
    · rw [Real.sign_of_pos h, abs_inv, abs_of_pos h, mul_inv_cancel₀ ha]
  have hind : hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      π⁻¹ • ∫ y, a • G (a * y + b) := by
    rw [hilbertTruncated_def, ← integral_indicator (measurableSet_lt_abs_sub ε x),
      integral_congr_ae (.of_forall h)]
  have hsub : ∫ y, G (a * y + b) = |a⁻¹| • ∫ z, G z := by
    rw [Measure.integral_comp_mul_left (fun y ↦ G (y + b)) a, integral_add_right_eq_self]
  rw [hind, integral_smul, hsub, smul_smul a, hsign, smul_comm]
  rw [hG, integral_indicator (measurableSet_lt_abs_sub _ _), hilbertTruncated_def]

/-- **Affine changes of variable.** For `a ≠ 0`, the function `f (a · + b)` has the principal value
`sign a • L` at `x` exactly when `f` has the principal value `L` at `a x + b`. -/
theorem hasHilbertTransformAt_comp_mul_add_iff {a b : ℝ} (ha : a ≠ 0) :
    HasHilbertTransformAt (fun t ↦ f (a * t + b)) (Real.sign a • L) x ↔
      HasHilbertTransformAt f L (a * x + b) := by
  have hmap : map (|a| * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    have h := (Homeomorph.mulLeft₀ |a| (abs_pos.2 ha).ne').isEmbedding.map_nhdsWithin_eq (Ioi 0) 0
    simpa only [Homeomorph.coe_mulLeft₀, image_mul_left_Ioi (abs_pos.2 ha), mul_zero] using h
  have hs : Real.sign a ≠ 0 := by simpa [Real.sign_eq_zero_iff] using ha
  simp only [hasHilbertTransformAt_iff, hilbertTruncated_comp_mul_add f]
  rw [tendsto_const_smul_iff₀ hs]
  conv_rhs => rw [← hmap, tendsto_map'_iff, Function.comp_def]

/-- The Hilbert transform of `f (a · + b)` at every point. -/
theorem hilbertTransform_comp_mul_add (f : ℝ → E) (a b x : ℝ) :
    hilbertTransform (fun t ↦ f (a * t + b)) x =
      Real.sign a • hilbertTransform f (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hs : Real.sign a ≠ 0 := by simpa [Real.sign_eq_zero_iff] using ha
  by_cases h : ∃ L, HasHilbertTransformAt f L (a * x + b)
  · obtain ⟨L, hL⟩ := h
    rw [hL.hilbertTransform_eq,
      ((hasHilbertTransformAt_comp_mul_add_iff ha).2 hL).hilbertTransform_eq]
  · rw [hilbertTransform_eq_zero_of_not_exists h, smul_zero, hilbertTransform_eq_zero_of_not_exists]
    rintro ⟨L, hL⟩
    refine h ⟨(Real.sign a)⁻¹ • L, (hasHilbertTransformAt_comp_mul_add_iff ha).1 ?_⟩
    rwa [smul_inv_smul₀ hs]

end TauCeti
