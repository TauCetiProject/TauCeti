/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic

/-!
# The Gagliardo–Nirenberg inequality for bounded Sobolev functions

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`1 ≤ p < ∞`, and let `0 ≤ j ≤ k`. For the exponent `q` with `(k + 1) / q = (j + 1) / p` there is a
constant `C` such that every bounded function `u ∈ L^∞ ∩ W^{k+1,p}(E)` satisfies

`‖D^{j+1} u‖_{L^q} ≤ C ‖u‖_{L^∞} ^ (1 - (j + 1) / (k + 1)) ‖D^{k+1} u‖_{L^p} ^ ((j + 1) / (k + 1))`

(`TauCeti.Wkp.exists_eLpNorm_iteratedGradient_le`). Here `D^{i+1} u` is the weak derivative
`TauCeti.Wkp.iteratedGradient i` of order `i + 1`, with the operator norm at each point, and the
derivative of order `j + 1` lies in `L^q` although `W^{k+1,p}(E)` records it only in `Lᵖ`. In
particular the intermediate derivatives of a bounded function in `Hᵏ(E) = W^{k,2}(E)` lie in
`L^{2k/i}`, with the homogeneous bound by `‖u‖_∞` and `‖Dᵏu‖_{L²}`.

## The argument

By `TauCeti.Wkp.exists_testFunction_approximation_norm_le` there are test functions `φ n` with
`|φ n| ≤ ‖u‖_∞` that converge to `u` in `W^{k+1,p}(E)`. For them the inequality is
`TauCeti.exists_eLpNorm_iteratedFDeriv_le`, since the weak derivatives of a test function are its
classical derivatives. The derivatives of order `j + 1` of the `φ n` converge to that of `u` in
`Lᵖ`, hence almost everywhere along a subsequence, so Fatou's lemma bounds the `L^q` norm of the
limit by the limit of the right-hand sides.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3)
  13 (1959), Lecture II.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

noncomputable section

namespace TauCeti

namespace Wkp

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [mu.IsAddHaarMeasure] in
/-- A bound `‖f n‖_s ≤ B n` passes to the limit `g` of the `f n` in `L^r`, for any exponent `s`. -/
private theorem eLpNorm_le_of_tendsto {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {s : ℝ≥0∞} {f : ℕ → Lp G p ν} {g : Lp G p ν} (hf : Tendsto f atTop (𝓝 g))
    {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, eLpNorm (f n) s ν ≤ B n) : eLpNorm g s ν ≤ b := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 hf)).exists_seq_tendsto_ae
  calc eLpNorm g s ν ≤ atTop.liminf fun i ↦ eLpNorm (f (ns i)) s ν :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i ↦ B (ns i) := liminf_le_liminf (.of_forall fun i ↦ h _)
    _ = b := (hB.comp hns.tendsto_atTop).liminf_eq

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [mu.IsAddHaarMeasure] in
private theorem eLpNorm_restrict_top {G : Type*} [NormedAddCommGroup G] [TopologicalSpace E]
    (f : E → G) (r : ℝ≥0∞) : eLpNorm f r (mu.restrict (⊤ : Opens E)) = eLpNorm f r mu := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- For a Sobolev function with a `C^{m+1}` representative `f`, the `L^r` norm of the weak
derivative of order `m + 1` is that of the classical derivative of `f`, for any exponent `r`. -/
private theorem eLpNorm_iteratedGradient_eq {m : ℕ} (v : Wkp mu ⊤ p (m + 1)) {f : E → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (hv : (value (m + 1) v : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)] f)
    (r : ℝ≥0∞) :
    eLpNorm (iteratedGradient m v) r (mu.restrict (⊤ : Opens E)) =
      eLpNorm (iteratedFDeriv ℝ (m + 1) f) r (mu.restrict (⊤ : Opens E)) := by
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (hf.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable ?_
  filter_upwards [iteratedGradient_ae_eq_of_contDiffOn m v hf.contDiffOn hv] with x hx
  rw [hx, norm_iteratedGradientChain]

/-- **The Gagliardo–Nirenberg inequality for bounded Sobolev functions.** Let `1 ≤ p < ∞`,
`0 ≤ j ≤ k`, and let `q` be given by `(k + 1) / q = (j + 1) / p`. There is a constant `C` such
that every `u ∈ W^{k+1,p}(E)` whose value is essentially bounded satisfies

`‖D^{j+1} u‖_{L^q} ≤ C ‖u‖_{L^∞} ^ (1 - (j + 1) / (k + 1)) ‖D^{k+1} u‖_{L^p} ^ ((j + 1) / (k + 1))`,

where `D^{i+1} u` is the weak derivative `TauCeti.Wkp.iteratedGradient i` of order `i + 1`. -/
theorem exists_eLpNorm_iteratedGradient_le (hp : p ≠ ∞) {j k : ℕ} (hjk : j ≤ k) {q : ℝ≥0∞}
    (hq : ((k + 1 : ℕ) : ℝ≥0∞) * q⁻¹ = (j + 1 : ℕ) * p⁻¹) :
    ∃ C : ℝ≥0, ∀ u : Wkp mu ⊤ p (k + 1), MemLp (value (k + 1) u : E → ℝ) ∞ mu →
      eLpNorm (iteratedGradient j (toOrderL (Nat.succ_le_succ hjk) u)) q mu ≤
        C * eLpNorm (value (k + 1) u : E → ℝ) ∞ mu ^ (1 - ((j + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) *
          eLpNorm (iteratedGradient k u) p mu ^ (((j + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) := by
  have hν : mu.restrict (⊤ : Opens E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le (μ := mu) (F := ℝ) (Fact.out : 1 ≤ p)
    k.succ_ne_zero (Nat.succ_le_succ hjk) hq
  refine ⟨C, fun u hu ↦ ?_⟩
  set θ : ℝ := ((j + 1 : ℕ) : ℝ) / (k + 1 : ℕ)
  have hθ1 : 0 ≤ 1 - θ :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ hjk) (by positivity))
  set R := (eLpNorm (value (k + 1) u : E → ℝ) ∞ mu).toReal
  have hR : ∀ᵐ x ∂mu.restrict (⊤ : Opens E), ‖value (k + 1) u x‖ ≤ R := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_le_eLpNormEssSup (μ := mu) (f := (value (k + 1) u : E → ℝ))] with x hx
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at hx
    simpa using ENNReal.toReal_mono hu.eLpNorm_ne_top hx
  obtain ⟨φ, hφR, hφ⟩ := exists_testFunction_approximation_norm_le hp (k + 1) u hR
  set T := ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p) (k + 1)
  have hval (n : ℕ) : (value (k + 1) (T (φ n)) : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)] φ n :=
    value_ofTestFunctionₗ_ae (k + 1) (φ n)
  have hφc (n : ℕ) : ContDiff ℝ (k + 1) (φ n : E → ℝ) := (φ n).contDiff.of_le (mod_cast le_top)
  set G : Wkp mu ⊤ p (k + 1) →L[ℝ] Lp (IteratedGradient E j) p (mu.restrict (⊤ : Opens E)) :=
    (iteratedGradientL j).comp (toOrderL (Nat.succ_le_succ hjk))
  have hbound (n : ℕ) : eLpNorm (G (T (φ n))) q (mu.restrict (⊤ : Opens E)) ≤
      C * ENNReal.ofReal R ^ (1 - θ) * ‖iteratedGradientL k (T (φ n))‖ₑ ^ θ := by
    have hval' : (value (j + 1) (toOrderL (Nat.succ_le_succ hjk) (T (φ n))) : E → ℝ)
        =ᵐ[mu.restrict (⊤ : Opens E)] φ n := by
      rw [value_toOrderL]
      exact hval n
    rw [ContinuousLinearMap.comp_apply, iteratedGradientL_apply, iteratedGradientL_apply,
      eLpNorm_iteratedGradient_eq _ ((hφc n).of_le (by exact_mod_cast Nat.succ_le_succ hjk))
        hval', Lp.eNorm_def, eLpNorm_iteratedGradient_eq _ (hφc n) (hval n), hν]
    refine (hC _ (hφc n) (φ n).hasCompactSupport).trans ?_
    gcongr
    rw [eLpNorm_exponent_top (hφc n).continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall (hφR n))
  have hlim : Tendsto (fun n ↦ C * ENNReal.ofReal R ^ (1 - θ) *
      ‖iteratedGradientL k (T (φ n))‖ₑ ^ θ) atTop
      (𝓝 (C * ENNReal.ofReal R ^ (1 - θ) * ‖iteratedGradientL k u‖ₑ ^ θ)) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((continuous_eNorm.tendsto _).comp
        (((iteratedGradientL (mu := mu) (Omega := ⊤) (p := p) k).continuous.tendsto u).comp
          hφ)))
      (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hθ1 ENNReal.ofReal_ne_top)))
  have h := eLpNorm_le_of_tendsto ((G.continuous.tendsto u).comp hφ) hlim hbound
  rw [ContinuousLinearMap.comp_apply, iteratedGradientL_apply, iteratedGradientL_apply,
    Lp.eNorm_def, ENNReal.ofReal_toReal hu.eLpNorm_ne_top] at h
  rwa [eLpNorm_restrict_top, eLpNorm_restrict_top] at h

end Wkp

end TauCeti
