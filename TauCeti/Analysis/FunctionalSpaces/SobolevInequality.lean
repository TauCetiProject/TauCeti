/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Topology.Algebra.Module.FiniteDimension
-- The value of `eLpNormLESNormFDerivOfLeConst` is not exposed by Mathlib.
import all Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Sobolev inequalities for smooth functions

This file contains inequalities bounding a smooth function by integrals of its derivatives.

## The Gagliardo–Nirenberg–Sobolev inequality for integrable functions

Mathlib's Gagliardo–Nirenberg–Sobolev inequality `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`
bounds `‖u‖_p`, for `p = n / (n - 1)`, by `C ‖Du‖₁` for a compactly supported `C¹` function `u`
on a space of dimension `n ≥ 2`, where `C = MeasureTheory.eLpNormLESNormFDerivOneConst μ p`.
This file removes the compact support hypothesis: the same inequality, with the same constant,
holds for every integrable `C¹` function, with `‖Du‖₁` finite or infinite.

The constant is positive (`TauCeti.eLpNormLESNormFDerivOneConst_pos`), as one sees by applying
the inequality to a bump function, so the right-hand side is `⊤` when `‖Du‖₁` is infinite. The
function `u` is approximated in `L¹` by compactly supported `C¹` functions `g n` with
`‖D(g n)‖₁ ≤ ‖Du‖₁ + ε n` for a sequence `ε n → 0`, for finite or infinite `‖Du‖₁`
(`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_fderiv`). Mathlib's inequality holds
for each of them, and Fatou's lemma along an almost everywhere convergent subsequence passes it
to `u`.

## The critical case: a bound in the supremum norm

On a real inner product space `E` of dimension `n`, every compactly supported `Cⁿ` function `u`
satisfies

`‖u x‖ ≤ ∫ ‖Dⁿu y‖ dy` for every `x`

(`HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv`), with constant `1` and the Lebesgue
measure `volume` of `E`. This is the endpoint `p = 1`, `k = n` of the Sobolev embeddings
`W^{k,p} ⊆ C⁰`, which hold for `kp > n` and fail for `kp = n` when `p > 1`. In coordinates of an
orthonormal basis `e₁, …, eₙ` it is the fundamental theorem of calculus applied once in each
coordinate: `|u x| ≤ ∫ |∂ᵢu|` along the line through `x` in the direction `eᵢ`, since `u` vanishes
at infinity on that line. Iterating over the `n` coordinates bounds `|u x|` by the integral of
`|∂ₙ ⋯ ∂₁u|` over all of `E`, and `|∂ₙ ⋯ ∂₁u y| ≤ ‖Dⁿu y‖` since the `eᵢ` are unit vectors.
On a normed space with an arbitrary additive Haar measure the same bound holds up to a constant
(`TauCeti.exists_eLpNorm_top_le_mul_eLpNorm_iteratedFDeriv_finrank`).

## Higher-order inequalities for `p < n`

Iterating the Gagliardo–Nirenberg–Sobolev inequality bounds the `L^q` norm of a compactly supported
function by the `Lᵖ` norms of its derivatives up to order `m` whenever `1 ≤ p < n`, `q ≥ p` is
finite and `1 / q ≥ 1 / p - m / n`; this is the embedding `W^{m,p} ⊆ L^q` for test functions. The
exponents between two steps of the iteration are reached by logarithmic convexity of the `Lᵖ`
norms. It is stated for the derivative `Dʲ u` in terms of `D^{j + l} u`, `l ≤ m`
(`TauCeti.exists_eLpNorm_iteratedFDeriv_le_sum_of_lt_finrank`). At the exact exponent
`1 / q = 1 / p - m / n` the highest derivative alone suffices,
`‖Dʲ u‖_q ≤ C ‖D^{j + m} u‖_p` (`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_of_inv_eq`).

## Main results

* `TauCeti.eLpNormLESNormFDerivOneConst_pos`: the constant of the Gagliardo–Nirenberg–Sobolev
  inequality is positive.
* `TauCeti.eLpNorm_le_eLpNorm_fderiv_one_of_integrable`: the Gagliardo–Nirenberg–Sobolev
  inequality for integrable `C¹` functions.
* `HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv`: the bound `‖u x‖ ≤ ∫ ‖Dⁿu‖` for
  compactly supported `Cⁿ` functions on a space of dimension `n`.
* `HasCompactSupport.eNorm_le_lmarginal_iteratedFDeriv`: its iterated form over a finite set of
  coordinates, along vectors of norm at most one.
* `TauCeti.exists_eLpNorm_top_le_mul_eLpNorm_iteratedFDeriv_finrank`: the bound
  `‖u‖_∞ ≤ C ‖Dⁿu‖_{L¹}` for an additive Haar measure.
* `TauCeti.exists_eLpNorm_iteratedFDeriv_le_sum_of_lt_finrank`: for `1 ≤ p < n` and
  `1 / q ≥ 1 / p - m / n`, `‖Dʲ u‖_q ≤ C ∑_{l ≤ m} ‖D^{j + l} u‖_p` for compactly supported `u`.
* `TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_of_inv_eq`: for `1 ≤ p` and
  `1 / q = 1 / p - m / n`, `‖Dʲ u‖_q ≤ C ‖D^{j + m} u‖_p` for compactly supported `u`.
* `TauCeti.eLpNorm_le_eLpNorm_fderiv_of_inv_add_inv_eq_inv`: Mathlib's
  Gagliardo–Nirenberg–Sobolev inequality for compactly supported `C¹` functions, for exponents in
  `ℝ≥0∞` with `1 / p⋆ + 1 / n = 1 / p`.
* `TauCeti.coe_eLpNormLESNormFDerivOfLeConst`: for a set `s` of finite measure and
  `1 / p⋆ = 1 / p - 1 / n ≤ 1 / q`, Mathlib's constant `eLpNormLESNormFDerivOfLeConst` is the
  constant at `p⋆` times `μ(s) ^ (1 / q - 1 / p⋆)`. Mathlib's inequality with this constant,
  `‖u‖_q ≤ C ‖Du‖_p`, is for `C¹` functions supported in a bounded set `s`.
* `TauCeti.sobolevConst`: the constant `C(n, p)` of the Gagliardo–Nirenberg–Sobolev inequality
  `‖u‖_{p⋆} ≤ C(n, p) ‖Du‖_p`, depending on the dimension and the exponent alone.
* `TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv`: that inequality for compactly supported
  `C¹` maps on any `n`-dimensional real inner product space, with `‖Du‖_p` the `Lᵖ` norm of the
  pointwise operator norm of the derivative (so also with its larger Hilbert–Schmidt norm).
* `TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv_of_inv_add_inv_eq_inv`: the same inequality
  for exponents in `ℝ≥0∞` with `1 / p⋆ + 1 / n = 1 / p`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.1, Theorem 1.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part I, Case A, for
  `p = 1` and `m = n`.
-/

public section

namespace TauCeti

open MeasureTheory Module Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The constant `MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the Gagliardo–Nirenberg–
Sobolev inequality `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` is positive. -/
theorem eLpNormLESNormFDerivOneConst_pos {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) : 0 < eLpNormLESNormFDerivOneConst μ p := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine pos_iff_ne_zero.2 fun h => ?_
  have hle := eLpNorm_le_eLpNorm_fderiv_one μ (χ.contDiff (n := 1)) χ.hasCompactSupport hp
  rw [h, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (by exact_mod_cast hp.symm.pos.ne')] at hle
  -- The bump vanishes almost everywhere, but its support is the open ball `ball 0 2`.
  refine (Metric.measure_ball_pos μ (0 : E) two_pos).ne' ?_
  rw [← χ.support_eq]
  exact ae_iff.1 hle

/-- **The Gagliardo–Nirenberg–Sobolev inequality for integrable functions.** Let `E` have
dimension `n ≥ 2` and let `p = n / (n - 1)`. Every integrable `C¹` function `u` satisfies
`‖u‖_p ≤ C ‖Du‖₁`, with `‖Du‖₁` finite or infinite, where `C` is the constant
`MeasureTheory.eLpNormLESNormFDerivOneConst μ p` of the compactly supported case
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`. -/
theorem eLpNorm_le_eLpNorm_fderiv_one_of_integrable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 1 u) (hi : Integrable u μ) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    eLpNorm u p μ ≤ eLpNormLESNormFDerivOneConst μ p * eLpNorm (fderiv ℝ u) 1 μ := by
  set C := eLpNormLESNormFDerivOneConst μ p
  obtain ⟨g, ε, hg, hgc, hval, hε, hderiv⟩ :=
    exists_contDiff_hasCompactSupport_tendsto_eLpNorm_fderiv le_rfl ENNReal.one_ne_top hu le_rfl
      (memLp_one_iff_integrable.2 hi)
  have hbound : Tendsto (fun n => (C : ℝ≥0∞) * (eLpNorm (fderiv ℝ u) 1 μ + ε n)) atTop
      (𝓝 (C * eLpNorm (fderiv ℝ u) 1 μ)) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hε)
      (Or.inr ENNReal.coe_ne_top)
  -- Fatou's lemma along an almost everywhere convergent subsequence.
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hval).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hg (ns n)).continuous.aestronglyMeasurable)
    u hi.aestronglyMeasurable hae).trans ?_
  refine (liminf_le_liminf (.of_forall fun n => ?_)).trans_eq
    (hbound.comp hns.tendsto_atTop).liminf_eq
  exact (eLpNorm_le_eLpNorm_fderiv_one μ (hg (ns n)) (hgc (ns n)) hp).trans
    (mul_le_mul_right (hderiv (ns n)) _)

end TauCeti

section Critical

open MeasureTheory Module Finset
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated form of the one-dimensional bound `‖u x‖ ≤ ∫ ‖u'‖`. Write the points of `E` as
`L y` for coordinates `y : ι → ℝ` along vectors `L (Pi.single i 1)` of norm at most one. Then for
every finite set `s` of coordinates, the value of a compactly supported `C^#s` function `u` at
`L y` is bounded by the integral of `‖D^#s u‖` over the coordinates in `s`. -/
theorem HasCompactSupport.eNorm_le_lmarginal_iteratedFDeriv {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] [DecidableEq ι] (L : (ι → ℝ) ≃L[ℝ] E)
    (hL : ∀ i, ‖L (Pi.single i 1)‖ ≤ 1) (s : Finset ι) {u : E → F}
    (hu : ContDiff ℝ #s u) (h'u : HasCompactSupport u) (y : ι → ℝ) :
    ‖u (L y)‖ₑ ≤
      (∫⋯∫⁻_s, fun z ↦ ‖iteratedFDeriv ℝ #s u (L z)‖ₑ ∂fun _ ↦ (volume : Measure ℝ)) y := by
  have := Fintype.ofFinite ι
  induction s using Finset.induction_on generalizing u y with
  | empty => rw [lmarginal_empty, eNorm_le_iff_norm_le, card_empty, norm_iteratedFDeriv_zero]
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hu ⊢
    have hmeas : Measurable fun z ↦ ‖iteratedFDeriv ℝ (#s + 1) u (L z)‖ₑ :=
      ((hu.continuous_iteratedFDeriv le_rfl).comp L.continuous).eNorm.measurable
    rw [lmarginal_insert _ hmeas hi]
    -- The derivative of `u` along the `i`-th coordinate direction.
    set v := L (Pi.single i 1)
    have hv : ContDiff ℝ #s (fun w ↦ fderiv ℝ u w v) :=
      (hu.fderiv_right le_rfl).clm_apply contDiff_const
    -- The fundamental theorem of calculus on the line through `L y` in the direction `v`.
    have hline : ContDiff ℝ 1 (fun t ↦ u (L (Function.update y i t))) :=
      (hu.of_le (by simp)).comp (L.contDiff.comp (contDiff_update 1 y i))
    have hderiv (t : ℝ) : deriv (fun t ↦ u (L (Function.update y i t))) t =
        fderiv ℝ u (L (Function.update y i t)) v := by
      have hL : HasDerivAt (fun t ↦ L (Function.update y i t)) v t :=
        L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update y i t)
      exact (((hu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hL).deriv
    have hftc := HasCompactSupport.eNorm_le_lintegral_Ici_deriv hline
      (h'u.comp_isClosedEmbedding (L.toHomeomorph.isClosedEmbedding.comp
        (isClosedEmbedding_update y i))) (y i)
    simp only [Function.update_eq_self, hderiv] at hftc
    refine hftc.trans ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t ↦ ?_))
    refine (ih hv (h'u.fderiv_apply ℝ v) _).trans (lmarginal_mono (fun z ↦ ?_) _)
    -- A derivative in the direction of a vector of norm at most one costs one order.
    rw [eNorm_le_iff_norm_le, ← norm_iteratedFDeriv_fderiv]
    exact (norm_iteratedFDeriv_clm_apply_const (hu.fderiv_right le_rfl).contDiffAt le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hL i))

/-- **The Sobolev inequality in the critical case `W^{n,1} ⊆ L^∞`.** On a real inner product space
of dimension `n` with its Lebesgue measure, a compactly supported `Cⁿ` function `u` satisfies
`‖u x‖ ≤ ∫ ‖Dⁿu y‖ dy` at every point `x`. -/
theorem HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : E → F}
    (hu : ContDiff ℝ (finrank ℝ E) u) (h'u : HasCompactSupport u) (x : E) :
    ‖u x‖ₑ ≤ ∫⁻ y, ‖iteratedFDeriv ℝ (finrank ℝ E) u y‖ₑ := by
  classical
  -- Coordinates along the standard orthonormal basis `b` of `E`.
  let b := stdOrthonormalBasis ℝ E
  let L : (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ ↦ ℝ).symm.trans b.repr.symm.toContinuousLinearEquiv
  have hL (i : Fin (finrank ℝ E)) : ‖L (Pi.single i 1)‖ ≤ 1 := by
    simp [L, b.repr_symm_single]
  have hmp : MeasurePreserving L :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _)
  obtain ⟨y, rfl⟩ := L.surjective x
  have h := h'u.eNorm_le_lmarginal_iteratedFDeriv L hL univ (by simpa using hu) y
  rw [lmarginal_univ, card_univ, Fintype.card_fin, ← volume_pi] at h
  exact h.trans_eq (hmp.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
    fun w ↦ ‖iteratedFDeriv ℝ (finrank ℝ E) u w‖ₑ)

end Critical

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Gagliardo–Nirenberg–Sobolev inequality for `Dʲ u`: if `1 ≤ r` and `1 / s = 1 / r - 1 / n`,
then `‖Dʲ u‖_s ≤ C ‖D^{j + 1} u‖_r` for compactly supported `C^{j + 1}` functions `u`, since the
derivative of `Dʲ u` has the pointwise norm of `D^{j + 1} u`. -/
private theorem exists_eLpNorm_iteratedFDeriv_le_of_inv_eq (j : ℕ)
    {r s : ℝ≥0} (hr : 1 ≤ r) (hn : 0 < finrank ℝ E)
    (hrs : (s : ℝ)⁻¹ = (r : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ (j + 1) u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ j u) s μ ≤ C * eLpNorm (iteratedFDeriv ℝ (j + 1) u) r μ := by
  refine ⟨SNormLESNormFDerivOfEqConst (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) μ r,
    fun u hu hc ↦ ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq μ (hu.iteratedFDeriv_right (add_comm _ _).le)
    (hc.iteratedFDeriv j) hr hn hrs
  rwa [eLpNorm_fderiv_iteratedFDeriv] at h

/-- The first step of the Sobolev inequality, for `1 ≤ p < n` and `p ≤ q ≤ p⋆`, where
`1 / p⋆ = 1 / p - 1 / n`: by logarithmic convexity of the `Lᵖ` norms and the
Gagliardo–Nirenberg–Sobolev inequality, `‖Dʲ u‖_q ≤ C (‖Dʲ u‖_p + ‖D^{j + 1} u‖_p)`. -/
private theorem exists_eLpNorm_iteratedFDeriv_le_add_of_lt_finrank {p : ℝ≥0} (hp : 1 ≤ p)
    (hpn : (p : ℝ) < finrank ℝ E) (j : ℕ) {q : ℝ≥0} (hpq : p ≤ q)
    (hq : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ (j + 1) u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ j u) q μ ≤
        C * (eLpNorm (iteratedFDeriv ℝ j u) p μ + eLpNorm (iteratedFDeriv ℝ (j + 1) u) p μ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hn0 : (0 : ℝ) < finrank ℝ E := hp0.trans hpn
  -- The Sobolev exponent `p⋆`.
  set s : ℝ≥0 := ((p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹)⁻¹.toNNReal
  have hs0 : 0 < (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := sub_pos.2 ((inv_lt_inv₀ hn0 hp0).2 hpn)
  have hs : (s : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ (inv_pos.2 hs0).le, inv_inv]
  have hqs : (q : ℝ≥0∞) ≤ s := by
    have hs' : (0 : ℝ) < s := by rw [← inv_pos, hs]; exact hs0
    have : (q : ℝ) ≤ s := by
      rw [← inv_le_inv₀ hs' (hp0.trans_le (by exact_mod_cast hpq)), hs]
      exact hq
    exact_mod_cast this
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_of_inv_eq μ (F := F) j hp
    (by exact_mod_cast hn0) hs
  refine ⟨max 1 C, fun u hu hc ↦ ?_⟩
  calc eLpNorm (iteratedFDeriv ℝ j u) q μ
      ≤ max (eLpNorm (iteratedFDeriv ℝ j u) p μ) (eLpNorm (iteratedFDeriv ℝ j u) s μ) :=
        eLpNorm_le_max_of_le_of_le (by simpa using hp0.ne') (by exact_mod_cast hpq) hqs
    _ ≤ eLpNorm (iteratedFDeriv ℝ j u) p μ + C * eLpNorm (iteratedFDeriv ℝ (j + 1) u) p μ :=
        max_le le_self_add ((hC u hu hc).trans le_add_self)
    _ ≤ _ := by
        rw [mul_add, ENNReal.coe_max, ENNReal.coe_one]
        gcongr
        exacts [le_mul_of_one_le_left' (le_max_left _ _), le_max_right _ _]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The exponent arithmetic of one step of the Sobolev inequality: if
`1 / p - (m + 2) / n ≤ 1 / q < 1 / p - (m + 1) / n` with `p ≤ q`, then `r` with
`1 / r = 1 / q + 1 / n` satisfies `p ≤ r` and `1 / r ≥ 1 / p - (m + 1) / n`. -/
private theorem exists_le_and_inv_eq_add_inv {p q : ℝ≥0} {m : ℕ} (hp0 : (0 : ℝ) < p)
    (hpq : p ≤ q) (hq : (p : ℝ)⁻¹ - ((m + 1 + 1 : ℕ) : ℝ) / finrank ℝ E ≤ (q : ℝ)⁻¹)
    (hqm : (q : ℝ)⁻¹ < (p : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / finrank ℝ E) :
    ∃ r : ℝ≥0, p ≤ r ∧ (r : ℝ)⁻¹ = (q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ ∧
      (p : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / finrank ℝ E ≤ (r : ℝ)⁻¹ := by
  have hq0 : (0 : ℝ) < q := hp0.trans_le (by exact_mod_cast hpq)
  have hr : (((q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹)⁻¹.toNNReal : ℝ)⁻¹ =
      (q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ (by positivity), inv_inv]
  -- `(m + 1) / n = m / n + 1 / n` and `(m + 2) / n = m / n + 2 / n`.
  have hm₁ : ((m + 1 : ℕ) : ℝ) / finrank ℝ E = m / finrank ℝ E + (finrank ℝ E : ℝ)⁻¹ := by
    push_cast; ring
  have hm₂ : ((m + 1 + 1 : ℕ) : ℝ) / finrank ℝ E = m / finrank ℝ E + 2 * (finrank ℝ E : ℝ)⁻¹ := by
    push_cast; ring
  refine ⟨_, ?_, hr, ?_⟩
  · rw [← NNReal.coe_le_coe, ← inv_le_inv₀ (by positivity) hp0, hr]
    have : (0 : ℝ) ≤ m / finrank ℝ E := by positivity
    linarith
  · linarith

/-- **The Sobolev inequality of order `m` for compactly supported functions, `p < n`.** Let
`1 ≤ p < n`, where `n` is the dimension of `E`, and let `q ≥ p` be finite with
`1 / q ≥ 1 / p - m / n`. For every order `j` there is a constant `C` such that every compactly
supported `C^{j + m}` function `u` with values in a finite-dimensional space satisfies

`‖D^j u‖_{L^q} ≤ C ∑_{l ≤ m} ‖D^{j + l} u‖_{L^p}`.

This is the embedding `W^{m,p} ⊆ L^q` applied to `D^j u`. The exponents `q` with
`1 / q = 1 / p - l / n`, `l ≤ m`, are reached by applying the Gagliardo–Nirenberg–Sobolev
inequality `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` `l` times, and those in between by
logarithmic convexity of the `Lᵖ` norms. -/
theorem exists_eLpNorm_iteratedFDeriv_le_sum_of_lt_finrank {p : ℝ≥0} (hp : 1 ≤ p)
    (hpn : (p : ℝ) < finrank ℝ E) (j m : ℕ) {q : ℝ≥0} (hpq : p ≤ q)
    (hq : (p : ℝ)⁻¹ - m / finrank ℝ E ≤ (q : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ (j + m) u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ j u) q μ ≤
        C * ∑ l ∈ Finset.range (m + 1), eLpNorm (iteratedFDeriv ℝ (j + l) u) p μ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  induction m generalizing j q with
  | zero =>
    -- The exponent condition forces `q = p`.
    have hqp : q = p := le_antisymm (by
      rw [Nat.cast_zero, zero_div, sub_zero] at hq
      exact_mod_cast (inv_le_inv₀ hp0 (hp0.trans_le (by exact_mod_cast hpq))).1 hq) hpq
    exact ⟨1, fun u _ _ ↦ by simp [hqp]⟩
  | succ m ih =>
    by_cases hqm : (p : ℝ)⁻¹ - m / finrank ℝ E ≤ (q : ℝ)⁻¹
    · -- The exponent is reached with one derivative less.
      obtain ⟨C, hC⟩ := ih j hpq hqm
      refine ⟨C, fun u hu hc ↦ (hC u (hu.of_le (by exact_mod_cast (by omega : j + m ≤ j + (m + 1))))
        hc).trans ?_⟩
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))) zero_le
    rw [not_le] at hqm
    rcases m with _ | m
    · -- `p ≤ q ≤ p⋆`.
      obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_add_of_lt_finrank μ (F := F) hp hpn j hpq
        (by simpa using hq)
      exact ⟨C, fun u hu hc ↦ (hC u hu hc).trans_eq (by simp [Finset.sum_range_succ])⟩
    -- `1 / q < 1 / p - (m + 1) / n`: apply the Gagliardo–Nirenberg–Sobolev inequality from the
    -- exponent `r` with `1 / r = 1 / q + 1 / n`, reached by `D^{j + 1} u` with one derivative less.
    obtain ⟨r, hpr, hr, hrm⟩ := exists_le_and_inv_eq_add_inv hp0 hpq hq hqm
    obtain ⟨C₁, hC₁⟩ := ih (j + 1) hpr hrm
    obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_of_inv_eq μ (F := F) j (hp.trans hpr)
      (by exact_mod_cast hp0.trans hpn) (s := q) (by rw [hr]; ring)
    refine ⟨C₀ * C₁, fun u hu hc ↦ ?_⟩
    calc eLpNorm (iteratedFDeriv ℝ j u) q μ
        ≤ C₀ * eLpNorm (iteratedFDeriv ℝ (j + 1) u) r μ :=
          hC₀ u (hu.of_le (by exact_mod_cast (by omega : j + 1 ≤ j + (m + 1 + 1)))) hc
      _ ≤ C₀ * (C₁ * ∑ l ∈ Finset.range (m + 1 + 1),
            eLpNorm (iteratedFDeriv ℝ (j + 1 + l) u) p μ) := by
          gcongr
          exact hC₁ u (hu.of_le
            (by exact_mod_cast (by omega : j + 1 + (m + 1) ≤ j + (m + 1 + 1)))) hc
      _ ≤ (C₀ * C₁ : ℝ≥0) * ∑ l ∈ Finset.range (m + 1 + 1 + 1),
            eLpNorm (iteratedFDeriv ℝ (j + l) u) p μ := by
          rw [Finset.sum_range_succ' _ (m + 1 + 1), ENNReal.coe_mul, mul_assoc]
          gcongr
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)) le_self_add
          rw [add_assoc, add_comm 1 l]

/-- **The homogeneous Sobolev inequality of order `m` for compactly supported functions.** Let
`E` have dimension `n > 0`, let `1 ≤ p` and let `1 / q = 1 / p - m / n`. For every order `j`
there is a constant `C` such that every compactly supported `C^{j + m}` function `u` with values in
a finite-dimensional space satisfies

`‖D^j u‖_{L^q} ≤ C ‖D^{j + m} u‖_{L^p}`.

Only the highest derivative appears on the right: the exponents are related exactly as scaling
`x ↦ u (λ x)` requires, so no lower-order term is needed. This is the embedding
`W^{m,p}_0 ⊆ L^q` for test functions. When `m p = n` the relation gives `q = 0` in `ℝ≥0`, and the
inequality is trivial. -/
theorem exists_eLpNorm_iteratedFDeriv_le_mul_of_inv_eq {p : ℝ≥0} (hp : 1 ≤ p)
    (hn : 0 < finrank ℝ E) (j m : ℕ) {q : ℝ≥0}
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ (j + m) u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ j u) q μ ≤ C * eLpNorm (iteratedFDeriv ℝ (j + m) u) p μ := by
  induction m generalizing j q with
  | zero =>
    -- The exponent relation forces `q = p`.
    rw [Nat.cast_zero, zero_div, sub_zero, inv_inj, NNReal.coe_inj] at hq
    exact ⟨1, fun u _ _ ↦ by simp [hq]⟩
  | succ m ih =>
    -- The intermediate exponent `r`, with `1 / r = 1 / q + 1 / n = 1 / p - m / n`.
    have hn' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
    have hr0 : 0 < (q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ :=
      add_pos_of_nonneg_of_pos (inv_nonneg.2 q.coe_nonneg) (inv_pos.2 hn')
    set r : ℝ≥0 := ((q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹)⁻¹.toNNReal
    have hr : (r : ℝ)⁻¹ = (q : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := by
      rw [Real.coe_toNNReal _ (inv_pos.2 hr0).le, inv_inv]
    have hrm : (r : ℝ)⁻¹ = (p : ℝ)⁻¹ - m / finrank ℝ E := by
      rw [hr, hq]
      push_cast
      field_simp
      ring
    have hr1 : 1 ≤ r := by
      have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
      have hmn : (0 : ℝ) ≤ m / finrank ℝ E := by positivity
      have hrpos : (0 : ℝ) < r := by rw [← inv_pos, hr]; exact hr0
      exact_mod_cast (inv_le_one₀ hrpos).1 (by rw [hrm]; linarith)
    obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_iteratedFDeriv_le_of_inv_eq μ (F := F) j hr1 hn
      (s := q) (by rw [hr]; ring)
    obtain ⟨C₁, hC₁⟩ := ih (j + 1) hrm
    refine ⟨C₀ * C₁, fun u hu hc ↦ ?_⟩
    have hjm : j + 1 + m = j + (m + 1) := by omega
    calc eLpNorm (iteratedFDeriv ℝ j u) q μ
        ≤ C₀ * eLpNorm (iteratedFDeriv ℝ (j + 1) u) r μ :=
          hC₀ u (hu.of_le (by exact_mod_cast (by omega : j + 1 ≤ j + (m + 1)))) hc
      _ ≤ C₀ * (C₁ * eLpNorm (iteratedFDeriv ℝ (j + 1 + m) u) p μ) := by
          gcongr
          exact hC₁ u (hu.of_le (by exact_mod_cast hjm.le)) hc
      _ = (C₀ * C₁ : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ (j + (m + 1)) u) p μ := by
          rw [hjm, ENNReal.coe_mul, mul_assoc]

omit [FiniteDimensional ℝ F] in
/-- **The Sobolev inequality in the critical case `W^{n,1} ⊆ L^∞`, for an additive Haar
measure.** On a finite-dimensional real normed space `E` of dimension `n` with an additive Haar
measure `μ`, there is a constant `C` such that every compactly supported `Cⁿ` function `u`
satisfies `‖u‖_∞ ≤ C ‖Dⁿu‖_{L¹}`. This transports
`HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv` along linear coordinates `ℝⁿ ≃ E`, which
carry the Lebesgue measure to a multiple of `μ`. -/
theorem exists_eLpNorm_top_le_mul_eLpNorm_iteratedFDeriv_finrank :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ (finrank ℝ E) u → HasCompactSupport u →
      eLpNorm u ∞ μ ≤ C * eLpNorm (iteratedFDeriv ℝ (finrank ℝ E) u) 1 μ := by
  set n := finrank ℝ E
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨c, hmap⟩ : ∃ c : ℝ≥0, Measure.map L volume = c • μ :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨‖(L : EuclideanSpace ℝ (Fin n) →L[ℝ] E)‖₊ ^ n * c, fun u hu hc ↦ ?_⟩
  have hv : ContDiff ℝ (finrank ℝ (EuclideanSpace ℝ (Fin n))) (u ∘ L) := by
    simpa using hu.comp L.contDiff
  rw [eLpNorm_exponent_top hu.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := L.surjective x
  have h := (hc.comp_homeomorph L.toHomeomorph).eNorm_le_lintegral_iteratedFDeriv hv y
  rw [finrank_euclideanSpace_fin] at h
  calc ‖u (L y)‖ₑ ≤ ∫⁻ z, ‖iteratedFDeriv ℝ n (u ∘ L) z‖ₑ := h
    _ ≤ ∫⁻ z, ‖(L : EuclideanSpace ℝ (Fin n) →L[ℝ] E)‖ₑ ^ n * ‖iteratedFDeriv ℝ n u (L z)‖ₑ := by
        -- `Dⁿ (u ∘ L) z` is `Dⁿ u (L z)` composed with `L` in each of its `n` arguments.
        refine lintegral_mono fun z ↦ ?_
        rw [← L.coe_coe, ContinuousLinearMap.iteratedFDeriv_comp_right _ hu z le_rfl]
        have hle := (iteratedFDeriv ℝ n u (L z)).norm_compContinuousLinearMap_le
          fun _ : Fin n ↦ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hle.trans_eq (mul_comm _ _))
    _ = ‖(L : EuclideanSpace ℝ (Fin n) →L[ℝ] E)‖ₑ ^ n *
          ∫⁻ w, ‖iteratedFDeriv ℝ n u w‖ₑ ∂(Measure.map L volume) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), lintegral_map
          (hu.continuous_iteratedFDeriv le_rfl).eNorm.measurable L.continuous.measurable]
    _ = _ := by
        rw [hmap, lintegral_smul_measure, eLpNorm_one_eq_lintegral_eNorm
          (hu.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable, ENNReal.smul_def,
          smul_eq_mul]
        push_cast [← eNorm_eq_nnNorm]
        ring

/-- **The Gagliardo–Nirenberg–Sobolev inequality for extended exponents**: Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` for exponents `1 ≤ p` and `p⋆ ≠ ∞` in `ℝ≥0∞` with
`1/p⋆ + 1/n = 1/p`. The conditions `p ≠ ∞` and `0 < n` follow from this relation. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_inv_add_inv_eq_inv {u : E → F} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) {p pstar : ℝ≥0∞} (hp : 1 ≤ p) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    eLpNorm u pstar μ ≤ SNormLESNormFDerivOfEqConst F μ p.toReal * eLpNorm (fderiv ℝ u) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hreal := ENNReal.toReal_inv_add_inv_eq_inv hp0 hexp
  rw [ENNReal.toReal_natCast] at hreal
  lift p to ℝ≥0 using ENNReal.ne_top_of_inv_add_inv_eq_inv (ENNReal.natCast_ne_top _) hexp
  lift pstar to ℝ≥0 using hpstar
  exact eLpNorm_le_eLpNorm_fderiv_of_eq μ hu hc (by exact_mod_cast hp)
    (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (ENNReal.ne_zero_of_inv_add_inv_eq_inv hp0 hexp)))
    (eq_sub_of_add_eq hreal)

variable (F) in
/-- **The constant of the subcritical Gagliardo–Nirenberg–Sobolev inequality.** Mathlib's constant
`MeasureTheory.eLpNormLESNormFDerivOfLeConst` for a set `s` of finite measure and exponents with
`1/p⋆ = 1/p - 1/n ≤ 1/q` is the constant `MeasureTheory.SNormLESNormFDerivOfEqConst` of the
inequality at `p⋆` times `μ(s) ^ (1/q - 1/p⋆)`. In particular it depends on `s` only through its
measure. -/
theorem coe_eLpNormLESNormFDerivOfLeConst {s : Set E} (hs : μ s ≠ ∞) {p q pstar : ℝ≥0}
    (hpstar : (pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹)
    (hq : (pstar : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) :
    (eLpNormLESNormFDerivOfLeConst F μ s p q : ℝ≥0∞) =
      SNormLESNormFDerivOfEqConst F μ p * μ s ^ (1 / (q : ℝ) - 1 / (pstar : ℝ)) := by
  have hpstar' : (p⁻¹ - (finrank ℝ E : ℝ≥0)⁻¹)⁻¹ = pstar := by
    refine inv_eq_iff_eq_inv.2 (tsub_eq_of_eq_add (NNReal.coe_injective ?_))
    push_cast
    exact (sub_eq_iff_eq_add.1 hpstar.symm)
  have hexp : 0 ≤ 1 / (q : ℝ) - 1 / (pstar : ℝ) := by simpa only [one_div, sub_nonneg] using hq
  rw [eLpNormLESNormFDerivOfLeConst, hpstar', mul_comm, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ hexp, ENNReal.coe_toNNReal hs]

end TauCeti

/-! ### The Gagliardo–Nirenberg–Sobolev inequality with a dimensional constant -/

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal NNReal

/-- The constant `C(d, p)` of the **Gagliardo–Nirenberg–Sobolev inequality**
`‖u‖_{p⋆} ≤ C(d, p) ‖Du‖_p`, `1 / p⋆ = 1 / p - 1 / d`, `1 ≤ p < d`, on a `d`-dimensional real
inner product space with its Lebesgue measure
(`TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv`). It depends on the dimension `d` and the
exponent `p` alone; it is Mathlib's constant `MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst`
for `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sobolevConst (d : ℕ) (p : ℝ) : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (EuclideanSpace ℝ (Fin d))) p

/-- `TauCeti.sobolevConst d p` is Mathlib's Gagliardo–Nirenberg–Sobolev constant for the
`d`-dimensional Euclidean space. -/
theorem sobolevConst_def (d : ℕ) (p : ℝ) :
    sobolevConst d p =
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (EuclideanSpace ℝ (Fin d))) p :=
  (rfl)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The Gagliardo–Nirenberg–Sobolev inequality with a dimensional constant.** Let `E` be a real
inner product space of dimension `d > 0` with its Lebesgue measure, `1 ≤ p` and
`1 / p⋆ = 1 / p - 1 / d`. A compactly supported `C¹` map `u` from `E` to a real inner product space
satisfies `‖u‖_{p⋆} ≤ C(d, p) ‖Du‖_p`, where `C(d, p) = TauCeti.sobolevConst d p` depends on `d`
and `p` alone. Here `‖Du‖_p` is the `Lᵖ` norm of the pointwise operator norm of the derivative
`Du(x) : E →L[ℝ] F`; since the operator norm is at most the Hilbert–Schmidt norm, the same bound
holds with the Hilbert–Schmidt norm of `Du` on the right. Since `1 / p⋆ ≥ 0`, the exponent relation
forces `p ≤ d`; the genuine range is the subcritical one `p < d`, and at `p = d` it forces
`p⋆ = 0`, where the inequality is trivial. The exponent and regularity hypotheses are those of
Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`, which is stated for any
finite-dimensional normed space with an additive Haar measure and a constant depending on both;
this version is restricted to real inner product spaces with their canonical measure `volume`. -/
theorem eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv {u : E → F} (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) {p p' : ℝ≥0} (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' volume ≤ sobolevConst (finrank ℝ E) p * eLpNorm (fderiv ℝ u) p volume := by
  -- Transport Mathlib's inequality on `ℝᵈ` along a linear isometry `ℝᵈ ≃ E`.
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have he : MeasurePreserving e := e.measurePreserving
  have hv : ContDiff ℝ 1 (u ∘ e) := hu.comp e.contDiff
  have h2v : HasCompactSupport (u ∘ e) := by
    simpa only [LinearIsometryEquiv.coe_toHomeomorph] using
      h2u.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have key := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hv h2v hp
    (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])
  have hvalue : eLpNorm (u ∘ e) p' volume = eLpNorm u p' volume :=
    eLpNorm_comp_measurePreserving hu.continuous.aestronglyMeasurable he
  have hderiv : eLpNorm (fderiv ℝ (u ∘ e)) p volume = eLpNorm (fderiv ℝ u) p volume := by
    have hcomp : ∀ y, ‖fderiv ℝ (u ∘ e) y‖ = ‖(fderiv ℝ u ∘ e) y‖ := fun y ↦ by
      rw [fderiv_comp y (hu.differentiable one_ne_zero (e y)) e.differentiableAt, e.fderiv,
        Function.comp_apply]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e
    rw [← eLpNorm_comp_measurePreserving
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable he]
    exact eLpNorm_congr_norm_ae (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
      ((hu.continuous_fderiv one_ne_zero).comp e.continuous).aestronglyMeasurable
      (.of_forall hcomp)
  rw [hvalue, hderiv] at key
  simpa only [sobolevConst_def] using key

/-- **The Gagliardo–Nirenberg–Sobolev inequality with a dimensional constant for extended
exponents**: `TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv` for exponents `1 ≤ p` and
`p⋆ ≠ ∞` in `ℝ≥0∞` with `1/p⋆ + 1/d = 1/p`. The conditions `p ≠ ∞` and `0 < d` follow from this
relation. -/
theorem eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv_of_inv_add_inv_eq_inv {u : E → F}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {p pstar : ℝ≥0∞} (hp : 1 ≤ p)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    eLpNorm u pstar volume ≤
      sobolevConst (finrank ℝ E) p.toReal * eLpNorm (fderiv ℝ u) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hreal := ENNReal.toReal_inv_add_inv_eq_inv hp0 hexp
  rw [ENNReal.toReal_natCast] at hreal
  lift p to ℝ≥0 using ENNReal.ne_top_of_inv_add_inv_eq_inv (ENNReal.natCast_ne_top _) hexp
  lift pstar to ℝ≥0 using hpstar
  exact eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv hu hc (by exact_mod_cast hp)
    (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (ENNReal.ne_zero_of_inv_add_inv_eq_inv hp0 hexp)))
    (eq_sub_of_add_eq hreal)

end TauCeti
