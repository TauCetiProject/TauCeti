/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.DirichletProblem.WholeSpace
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Exhaustion

/-!
# Krylov's shifted whole-space problem in `W^{1,p}`

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, not necessarily symmetric, of small mean oscillation below a radius `r₀`, and let
`κ ≥ 16 / r₀²` and `2 < p < ∞`. A function `u ∈ W^{1,p}(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, for data `f, G ∈ Lᵖ`, if `∫ ⟨∇φ, a ∇u⟩ + κ u φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` for every test
function `φ`. `TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic`
proves Krylov's estimate for solutions in `H¹(ℝ^{n+1})` with data in `L² ∩ Lᵖ`. This file removes
both `L²` hypotheses, completing Krylov's theorem for `2 < p < ∞`:

* every weak solution `u ∈ W^{1,p}(ℝ^{n+1})` satisfies
  `‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`, with `C` and the oscillation
  threshold depending only on `n`, `p`, `λ` and `Λ`
  (`TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le_of_w1p`);
* for coefficients whose VMO modulus at the scale `r₀` is small, the equation has exactly one weak
  solution in `W^{1,p}(ℝ^{n+1})` for all `f, G ∈ Lᵖ`
  (`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`), and for
  coefficients of vanishing mean oscillation this holds for every `κ` above a threshold `κ₀`
  depending on `a` (`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO`).

## The argument

* **Cutoffs.** For a smooth compactly supported `ψ` and `p ≥ 2`, the cutoff `ψ u` lies in
  `H¹(ℝ^{n+1})`, and testing the equation of `u` with `ψ φ` shows that it solves the same equation
  with the data `ψ f + ⟪G, ∇ψ⟫ - ⟨∇ψ, a ∇u⟩` and `ψ G + u a ∇ψ`, which lie in `L² ∩ Lᵖ`. The
  `H¹` estimate applies to `ψ u`. For cutoffs `ψ_k` equal to one on larger and larger balls with
  `‖∇ψ_k‖ ≲ 1 / k` the extra terms are of order `1 / k`, and Fatou's lemma gives the estimate for
  `u`.
* **Uniqueness.** The difference of two solutions solves the equation with zero data.
* **Existence.** The data cut off to the balls `B(0, k)` lie in `L² ∩ Lᵖ`, so the equation has an
  `H¹` solution, which lies in `W^{1,p}(ℝ^{n+1})` by the regularity theorem for such data. By the
  estimate these solutions form a Cauchy sequence in `W^{1,p}(ℝ^{n+1})`, and both sides of the weak
  equation pass to the limit.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section Cutoff

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the whole space, the shifted energy form of `w ∈ H¹` against a test function `φ` is
`∫ ⟨∇φ, a ∇w⟩ + κ w φ`. -/
private theorem energyFormH1_ofTestFunctionₗ_eq_integral
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (κ : ℝ) (w : W1p volume (⊤ : Opens E) 2)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient w x) +
        κ * W1p.value w x * φ x) := by
  rw [energyFormH1_def]
  simp only [Opens.coe_top, Measure.restrict_univ]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ,
    W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x h1 h2
  simp [energyIntegrand_apply, jetField_apply, massForm_apply, h1, h2]

/-- The cutoff `ψ u` of `u ∈ W^{1,p}(ℝ^{n+1})`, `p ≥ 2`, by a smooth compactly supported `ψ` lies
in `H¹(ℝ^{n+1})`, with weak gradient `ψ ∇u + u ∇ψ`. -/
private theorem exists_w1p_two_cutoff (hp : 2 ≤ p) (u : W1p volume (⊤ : Opens E) p) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ w : W1p volume (⊤ : Opens E) 2,
      W1p.value w =ᵐ[volume] (fun x => ψ x * W1p.value u x) ∧
      W1p.gradient w =ᵐ[volume] fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x := by
  obtain ⟨N, hN, hψN, hgψN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hval := W1p.memLp_smul_value hψ hN (fun x _ => hψN x) u
  have hgrad := W1p.memLp_smul_gradient hψ hN (fun x _ => hψN x) (fun x _ => hgψN x) u
  simp only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] at hval hgrad
  -- Both vanish off the compact support of `ψ`, so they lie in `L²` as well.
  have hval2 : MemLp (fun x => ψ x * W1p.value u x) 2 volume :=
    hval.mono_exponent_of_measure_support_ne_top
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hψc.measure_lt_top.ne hp
  have hgrad2 : MemLp (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) 2 volume :=
    hgrad.mono_exponent_of_measure_support_ne_top
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx])
      hψc.measure_lt_top.ne hp
  have hweak := (W1p.hasWeakFDerivOn u).contDiff_smul_gradient hψ
  have hD : MemLp (fun x => innerSL ℝ (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)) 2
      volume :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hgrad2
  obtain ⟨w, hw1, hw2⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := ⊤) (p := 2) (u := fun x => ψ x * W1p.value u x)
    (D := fun x => innerSL ℝ (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x))
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hval2)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hD)
    (by simpa only [smul_eq_mul] using hweak)
  simp only [Opens.coe_top, Measure.restrict_univ] at hw1 hw2
  refine ⟨w, hw1, hw2.mono fun x hx => ?_⟩
  rw [hx, LinearIsometryEquiv.symm_apply_eq]
  ext y
  simp [InnerProductSpace.toDual_apply_apply]

variable {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam : ℝ}
  {u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {f ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- The terms of the weak equation of a cutoff `ψ u` involving `u`, tested against `φ`, are
integrable: each is supported in `tsupport ψ` and bounded there by a multiple of `‖∇u‖` or `|u|`. -/
private theorem integrable_shiftedCutoff_terms (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (κ : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (ψ x • ∇ φ x + φ x • ∇ ψ x)
      (W1p.gradient u x)) volume ∧
    Integrable (fun x => κ * W1p.value u x * (ψ x * φ x)) volume ∧
    Integrable (fun x => φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) volume ∧
    Integrable (fun x => W1p.value u x * matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)) volume := by
  obtain ⟨N, hN, hψN, hgψN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨P, hP, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hBle (x : E) (v w : E) : ‖matrixBilinearForm (a x) v w‖ ≤ Lam * ‖v‖ * ‖w‖ :=
    ((matrixBilinearForm (a x)).le_opNorm₂ v w).trans (by gcongr; exact hbd x)
  have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans (hbd 0)
  have hBm : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)) volume :=
    continuous_matrixBilinearForm.comp_aestronglyMeasurable ha
  have hgψ : Continuous (∇ ψ) := ContDiff.continuous_gradient hψ (by simp)
  have hgφ : Continuous (∇ (φ : E → ℝ)) := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hu := W1p.memLp_value u
  have hg := W1p.memLp_gradient u
  have hz (x : E) (hx : x ∉ tsupport ψ) : ψ x = 0 ∧ ∇ ψ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hg Fact.out hψc
      (aestronglyMeasurable_matrixBilinearForm_apply hBm
        ((hψ.continuous.smul hgφ).add (φ.continuous.smul hgψ)).aestronglyMeasurable
        hg.aestronglyMeasurable) (M := Lam * (2 * N * P))
      (fun x _ => (hBle x _ _).trans (by
        gcongr; exact norm_smul_gradient_add_smul_gradient_le hψN hgψN hφP hgφP x))
      (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hu Fact.out hψc (M := |κ| * (N * P))
      ((aestronglyMeasurable_const.mul hu.aestronglyMeasurable).mul
        (hψ.continuous.mul φ.continuous).aestronglyMeasurable)
      (fun x _ => ?_) (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hg Fact.out hψc (M := P * (Lam * N))
      (φ.continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBm hgψ.aestronglyMeasurable
          hg.aestronglyMeasurable))
      (fun x _ => ?_) (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hu Fact.out hψc (M := Lam * P * N)
      (hu.aestronglyMeasurable.mul (aestronglyMeasurable_matrixBilinearForm_apply hBm
        hgφ.aestronglyMeasurable hgψ.aestronglyMeasurable))
      (fun x _ => ?_) (fun x hx => by simp [hz x hx])⟩
  · rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |κ| * ‖W1p.value u x‖ * (|ψ x| * |φ x|) = |κ| * (|ψ x| * |φ x|) * ‖W1p.value u x‖ := by
          ring
      _ ≤ |κ| * (N * P) * ‖W1p.value u x‖ := by gcongr <;> simp_all
  · rw [norm_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hφP x) ((hBle x _ _).trans (by gcongr; exact hgψN x)) (by positivity) hP
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hBle x _ _).trans (by gcongr <;> simp_all))
      (norm_nonneg _)

/-- The terms of the weak equation of a cutoff `ψ u` involving the data `f, G ∈ Lᵖ`, `1 ≤ p`,
tested against `φ`, are integrable. -/
private theorem integrable_shiftedCutoff_data_terms (hG : MemLp G p volume)
    (hf : MemLp f p volume) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x => f x * (ψ x * φ x)) volume ∧
    Integrable (fun x => ⟪G x, ψ x • ∇ φ x + φ x • ∇ ψ x⟫_ℝ) volume ∧
    Integrable (fun x => ⟪ψ x • G x, ∇ φ x⟫_ℝ) volume := by
  obtain ⟨N, hN, hψN, hgψN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨P, -, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hgψ : Continuous (∇ ψ) := ContDiff.continuous_gradient hψ (by simp)
  have hgφ : Continuous (∇ (φ : E → ℝ)) := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hz (x : E) (hx : x ∉ tsupport ψ) : ψ x = 0 ∧ ∇ ψ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hf Fact.out hψc (M := N * P)
      (hf.aestronglyMeasurable.mul (hψ.continuous.mul φ.continuous).aestronglyMeasurable)
      (fun x _ => ?_) (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out hψc (M := 2 * N * P)
      (hG.aestronglyMeasurable.inner
        ((hψ.continuous.smul hgφ).add (φ.continuous.smul hgψ)).aestronglyMeasurable)
      (fun x _ => (norm_inner_le_norm _ _).trans (by
        rw [mul_comm]; gcongr; exact norm_smul_gradient_add_smul_gradient_le hψN hgψN hφP hgφP x))
      (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out hψc (M := N * P)
      ((hψ.continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable).inner
        hgφ.aestronglyMeasurable) (fun x _ => ?_) (fun x hx => by simp [hz x hx])⟩
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    gcongr <;> simp_all
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |ψ x| * ‖G x‖ * ‖∇ (φ : E → ℝ) x‖ = |ψ x| * ‖∇ (φ : E → ℝ) x‖ * ‖G x‖ := by ring
      _ ≤ N * P * ‖G x‖ := by gcongr <;> simp_all

/-- **The weak equation of a cutoff.** Let `u ∈ W^{1,p}(ℝ^{n+1})` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` weakly, with `f, G ∈ Lᵖ` and `a` measurable and bounded, and let
`w ∈ H¹(ℝ^{n+1})` have value `ψ u` and weak gradient `ψ ∇u + u ∇ψ` for a smooth compactly
supported `ψ`. Then `w` solves the same equation with the data `ψ f + ⟪G, ∇ψ⟫ - ⟨∇ψ, a ∇u⟩` and
`ψ G + u a ∇ψ`. -/
private theorem energyFormH1_cutoff_eq (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {κ : ℝ} (hG : MemLp G p volume)
    (hf : MemLp f p volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient u x) + κ * W1p.value u x * φ x) ∂volume =
      ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {w : W1p volume (⊤ : Opens E) 2}
    (hw1 : W1p.value w =ᵐ[volume] (fun x => ψ x * W1p.value u x))
    (hw2 : W1p.gradient w =ᵐ[volume] fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x, (ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
          matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) * φ x ∂volume +
        ∫ x, ⟪ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x),
          ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨hT1, hT2, hT3, hT4⟩ := integrable_shiftedCutoff_terms (u := u) ha hbd κ hψ hψc φ
  obtain ⟨hT5, hT6, hT7⟩ := integrable_shiftedCutoff_data_terms hG hf hψ hψc φ
  -- The equation of `u` tested against the test function `ψ φ`.
  obtain ⟨χ, hχ, hgχ⟩ := exists_testFunction_mul hψ (Ω := ⊤) (by simp) φ
  have h := hu χ
  simp only [hgχ] at h
  rw [hχ, integral_add hT1 hT2] at h
  beta_reduce at h
  have eL : ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient w x) +
      κ * W1p.value w x * φ x) =
      ∫ x, (matrixBilinearForm (a x) (ψ x • ∇ (φ : E → ℝ) x + φ x • ∇ ψ x) (W1p.gradient u x) +
        κ * W1p.value u x * (ψ x * φ x) -
        φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x) +
        W1p.value u x * matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (∇ ψ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hw1, hw2] with x h1 h2
    simp only [h1, h2, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  have eX : ∫ x, (ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
      matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) * φ x =
      ∫ x, (f x * (ψ x * φ x) + ⟪G x, ψ x • ∇ (φ : E → ℝ) x + φ x • ∇ ψ x⟫_ℝ -
        ⟪ψ x • G x, ∇ (φ : E → ℝ) x⟫_ℝ -
        φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left]
    ring
  have eY : ∫ x, ⟪ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x),
      ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x, (⟪ψ x • G x, ∇ (φ : E → ℝ) x⟫_ℝ +
        W1p.value u x * matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (∇ ψ x)) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (∇ (φ : E → ℝ) x) (toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x)),
      inner_toEuclideanCLM, matrixBilinearForm_apply]
  have s1 := integral_add (Integrable.sub' (hT1.fun_add hT2) hT3) hT4
  have s2 := integral_sub (hT1.fun_add hT2) hT3
  have s3 := integral_sub (Integrable.sub' (hT5.fun_add hT6) hT7) hT3
  have s4 := integral_sub (hT5.fun_add hT6) hT7
  have s5 := integral_add hT5 hT6
  have s6 := integral_add hT7 hT4
  have s7 := integral_add hT1 hT2
  rw [energyFormH1_ofTestFunctionₗ_eq_integral, eL, eX, eY]
  linarith

/-- The data `ψ G + u a ∇ψ` and `ψ f + ⟪G, ∇ψ⟫ - ⟨∇ψ, a ∇u⟩` of the equation of a cutoff `ψ u`,
for `|ψ| ≤ 1` and `‖∇ψ‖ ≤ L`, lie in `L²` and are bounded in `Lᵖ` by the data of `u` plus `L` times
the norms of `u` and of `∇u`. -/
private theorem memLp_two_and_eLpNorm_cutoffData_le (hp : 2 ≤ p)
    (ha : AEStronglyMeasurable a volume) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hG : MemLp G p volume) (hf : MemLp f p volume)
    (u : W1p volume (⊤ : Opens E) p) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) {L : ℝ} (hL : ∀ x, ‖∇ ψ x‖ ≤ L) :
    MemLp (fun x => ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x)) 2
        volume ∧
      MemLp (fun x => ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
        matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) 2 volume ∧
      eLpNorm (fun x => ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x)) p
          volume ≤
        eLpNorm G p volume + ENNReal.ofReal (Lam * L) * eLpNorm (W1p.value u : E → ℝ) p volume ∧
      eLpNorm (fun x => ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
          matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) p volume ≤
        eLpNorm f p volume + (ENNReal.ofReal L * eLpNorm G p volume +
          ENNReal.ofReal (Lam * L) * eLpNorm (W1p.gradient u : E → E) p volume) := by
  have hgψ : Continuous (∇ ψ) := ContDiff.continuous_gradient hψ (by simp)
  have hum := W1p.memLp_value u
  have hgm := W1p.memLp_gradient u
  set G' : E → E := fun x => ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x)
  set f' : E → ℝ := fun x => ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
    matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
  have hz (x : E) (hx : x ∉ tsupport ψ) : ψ x = 0 ∧ ∇ ψ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  have hG'le : eLpNorm G' p volume ≤
      eLpNorm G p volume + ENNReal.ofReal (Lam * L) * eLpNorm (W1p.value u : E → ℝ) p volume := by
    simpa only [indicator_univ, Measure.restrict_univ] using
      eLpNorm_indicator_cutoffField_le (p := p) ha hbd MeasurableSet.univ hψ.continuous hψ1 hgψ hL
        hG.aestronglyMeasurable.restrict hum.aestronglyMeasurable.restrict
  have hrest := eLpNorm_indicator_cutoffForcing_le (q := p) ha hbd MeasurableSet.univ hgψ hL
    hG.aestronglyMeasurable.restrict hgm.aestronglyMeasurable.restrict
  simp only [indicator_univ, Measure.restrict_univ] at hrest
  have hψf : AEStronglyMeasurable (fun x => ψ x * f x) volume :=
    hψ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hf'le : eLpNorm f' p volume ≤ eLpNorm f p volume +
      (ENNReal.ofReal L * eLpNorm G p volume +
        ENNReal.ofReal (Lam * L) * eLpNorm (W1p.gradient u : E → E) p volume) := by
    have hf' : f' = (fun x => ψ x * f x) + fun x => ⟪G x, ∇ ψ x⟫_ℝ -
        matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x) := by
      ext x
      simp only [f', Pi.add_apply]
      ring
    rw [hf']
    refine (eLpNorm_add_le Fact.out).trans (add_le_add ?_ hrest)
    simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) hψf (ae_of_all _ fun x => by
      rw [norm_mul, one_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 x)) p
  have hG'p : MemLp G' p volume :=
    memLp_iff.2 (hG'le.trans_lt (ENNReal.add_lt_top.2 ⟨hG.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hum.eLpNorm_lt_top⟩))
  have hf'p : MemLp f' p volume :=
    memLp_iff.2 (hf'le.trans_lt (ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgm.eLpNorm_lt_top⟩⟩))
  -- Both data vanish off the compact support of `ψ`, so they lie in `L²`.
  have hG'2 : MemLp G' 2 volume := hG'p.mono_exponent_of_measure_support_ne_top
    (fun x hx => by simp [G', hz x hx]) hψc.measure_lt_top.ne hp
  have hf'2 : MemLp f' 2 volume := hf'p.mono_exponent_of_measure_support_ne_top
    (fun x hx => by
      simp only [f', (hz x hx).1, (hz x hx).2, zero_mul, inner_zero_right, map_zero,
        zero_apply, add_zero, sub_zero]) hψc.measure_lt_top.ne hp
  exact ⟨hG'2, hf'2, hG'le, hf'le⟩

/-- If `w` has weak gradient `ψ ∇u + u ∇ψ` with `‖∇ψ‖ ≤ L`, then
`‖ψ ∇u‖_{Lᵖ} ≤ ‖∇w‖_{Lᵖ} + L ‖u‖_{Lᵖ}`. -/
private theorem eLpNorm_smul_gradient_le {w : W1p volume (⊤ : Opens E) 2}
    (hw2 : W1p.gradient w =ᵐ[volume] fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)
    (hψ : ContDiff ℝ ∞ ψ) {L : ℝ} (hL : ∀ x, ‖∇ ψ x‖ ≤ L) :
    eLpNorm (fun x => ψ x • W1p.gradient u x) p volume ≤
      eLpNorm (W1p.gradient w : E → E) p volume +
        ENNReal.ofReal L * eLpNorm (W1p.value u : E → ℝ) p volume := by
  have huψ : AEStronglyMeasurable (fun x => W1p.value u x • ∇ ψ x) volume :=
    (W1p.memLp_value u).aestronglyMeasurable.smul
      (ContDiff.continuous_gradient hψ (by simp)).aestronglyMeasurable
  calc eLpNorm (fun x => ψ x • W1p.gradient u x) p volume
      = eLpNorm ((W1p.gradient w : E → E) - fun x => W1p.value u x • ∇ ψ x) p volume :=
        eLpNorm_congr_ae (hw2.mono fun x hx => by simp [hx])
    _ ≤ _ := (eLpNorm_sub_le Fact.out).trans
        (add_le_add_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (W1p.value u : E → ℝ)) huψ
          (ae_of_all _ fun x => by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _)) p) _)

/-- **The estimate for a cutoff.** Suppose that the whole-space estimate
`‖∇w‖_{Lᵖ} + √κ ‖w‖_{Lᵖ} ≤ C (‖G'‖_{Lᵖ} + κ^{-1/2} ‖f'‖_{Lᵖ})` holds for solutions `w ∈ H¹` with
data `f', G' ∈ L²` and `∇w ∈ Lᵖ`, and let `u ∈ W^{1,p}(ℝ^{n+1})` solve the equation with data
`f, G ∈ Lᵖ`. For a smooth compactly supported cutoff `ψ` with `|ψ| ≤ 1` and `‖∇ψ‖ ≤ L`, the
estimate for `w = ψ u` bounds `ψ ∇u` and `√κ ψ u` in `Lᵖ` by
`C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})` plus `L` times a quantity independent of `ψ`. -/
private theorem eLpNorm_cutoff_le (hp : 2 ≤ p) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {κ : ℝ} {C : ℝ≥0}
    (hest : ∀ (w : W1p volume (⊤ : Opens E) 2) (G' : E → E) (f' : E → ℝ),
      MemLp G' 2 volume → MemLp f' 2 volume →
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f' x * φ x ∂volume + ∫ x, ⟪G' x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
      MemLp (W1p.gradient w : E → E) p volume →
      eLpNorm (W1p.gradient w : E → E) p volume +
          ENNReal.ofReal √κ * eLpNorm (W1p.value w : E → ℝ) p volume ≤
        C * (eLpNorm G' p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f' p volume))
    (hG : MemLp G p volume) (hf : MemLp f p volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient u x) + κ * W1p.value u x * φ x) ∂volume =
      ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) {L : ℝ}
    (hL : ∀ x, ‖∇ ψ x‖ ≤ L) :
    eLpNorm (fun x => ψ x • W1p.gradient u x) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) +
          ENNReal.ofReal L * (C * (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
            ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
              ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume)) +
            eLpNorm (W1p.value u : E → ℝ) p volume) ∧
      ENNReal.ofReal √κ * eLpNorm (fun x => ψ x * W1p.value u x) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) +
          ENNReal.ofReal L * (C * (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
            ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
              ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume)) +
            eLpNorm (W1p.value u : E → ℝ) p volume) := by
  obtain ⟨w, hw1, hw2⟩ := exists_w1p_two_cutoff hp u hψ hψc
  have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans (hbd 0)
  -- The data of the cutoff, and their `Lᵖ` norms.
  set G' : E → E := fun x => ψ x • G x + W1p.value u x • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ψ x)
  set f' : E → ℝ := fun x => ψ x * f x + ⟪G x, ∇ ψ x⟫_ℝ -
    matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
  obtain ⟨hG'2, hf'2, hG'le, hf'le⟩ := memLp_two_and_eLpNorm_cutoffData_le hp ha hbd hG hf u hψ hψc
    hψ1 hL
  obtain ⟨N, hN, hψN, hgψN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hgradp := W1p.memLp_smul_gradient hψ hN (fun x _ => hψN x) (fun x _ => hgψN x) u
  simp only [Opens.coe_top, Measure.restrict_univ] at hgradp
  have h := hest w G' f' hG'2 hf'2 (energyFormH1_cutoff_eq ha hbd hG hf hu hψ hψc hw1 hw2)
    (hgradp.ae_eq hw2.symm)
  -- The data are bounded by those of `u` plus `L` times a quantity independent of `ψ`.
  have hdata : C * (eLpNorm G' p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f' p volume) ≤
      C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) +
        ENNReal.ofReal L * (C * (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
          ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
            ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume))) := by
    calc _ ≤ C * ((eLpNorm G p volume +
            ENNReal.ofReal (Lam * L) * eLpNorm (W1p.value u : E → ℝ) p volume) +
          ENNReal.ofReal (√κ)⁻¹ * (eLpNorm f p volume +
            (ENNReal.ofReal L * eLpNorm G p volume +
              ENNReal.ofReal (Lam * L) * eLpNorm (W1p.gradient u : E → E) p volume))) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul hLam]
          ring
  have hgu := eLpNorm_smul_gradient_le hw2 hψ hL
  have hvu : eLpNorm (fun x => ψ x * W1p.value u x) p volume =
      eLpNorm (W1p.value w : E → ℝ) p volume := eLpNorm_congr_ae hw1.symm
  constructor
  · calc _ ≤ _ := hgu
      _ ≤ C * (eLpNorm G' p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f' p volume) +
          ENNReal.ofReal L * eLpNorm (W1p.value u : E → ℝ) p volume :=
          add_le_add_left (le_trans le_self_add h) _
      _ ≤ _ := by
          refine (add_le_add_left hdata _).trans (le_of_eq ?_)
          ring
  · rw [hvu]
    refine (le_add_self.trans h).trans (hdata.trans ?_)
    gcongr
    exact le_self_add

end Cutoff

section WeakEquation

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam κ : ℝ}

/-- The terms of the weak equation of `v ∈ W^{1,p}(ℝ^{n+1})` with data `f, G ∈ Lᵖ`, tested against a
test function `φ`, are integrable. -/
private theorem integrable_weak_terms (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (v : W1p volume (⊤ : Opens E) p)
    {G : E → E} {f : E → ℝ} (hG : MemLp G p volume) (hf : MemLp f p volume)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x)) volume ∧
    Integrable (fun x => κ * W1p.value v x * φ x) volume ∧
    Integrable (fun x => f x * φ x) volume ∧
    Integrable (fun x => ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) volume := by
  obtain ⟨P, -, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hgφ : Continuous (∇ (φ : E → ℝ)) := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hz (x : E) (hx : x ∉ tsupport (φ : E → ℝ)) : φ x = 0 ∧ ∇ (φ : E → ℝ) x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  have hum := W1p.memLp_value v
  have hgm := W1p.memLp_gradient v
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hgm Fact.out φ.hasCompactSupport
      (M := Lam * P)
      (aestronglyMeasurable_matrixBilinearForm_apply
        (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha) hgφ.aestronglyMeasurable
        hgm.aestronglyMeasurable)
      (fun x _ => ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans
        (by gcongr; exacts [(ContinuousLinearMap.opNorm_nonneg _).trans (hbd x), hbd x,
          hgφP x])) (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hum Fact.out φ.hasCompactSupport (M := |κ| * P)
      ((aestronglyMeasurable_const.mul hum.aestronglyMeasurable).mul
        φ.continuous.aestronglyMeasurable) (fun x _ => ?_) (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hf Fact.out φ.hasCompactSupport (M := P)
      (hf.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) (fun x _ => ?_)
      (fun x hx => by simp [hz x hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out φ.hasCompactSupport (M := P)
      (hG.aestronglyMeasurable.inner hgφ.aestronglyMeasurable)
      (fun x _ => (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hgφP x))
      (fun x hx => by simp [hz x hx])⟩
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
    gcongr
    exact hφP x
  · rw [norm_mul, Real.norm_eq_abs, mul_comm]
    gcongr
    exact hφP x

/-- **Linearity of the weak equation.** If `v₁` and `v₂` solve the shifted equation with data
`(f₁, G₁)` and `(f₂, G₂)` in `Lᵖ`, then `v₁ - v₂` solves it with data `(f₁ - f₂, G₁ - G₂)`. -/
private theorem forall_integral_eq_sub (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {v₁ v₂ : W1p volume (⊤ : Opens E) p}
    {G₁ G₂ : E → E} {f₁ f₂ : E → ℝ} (hG₁ : MemLp G₁ p volume) (hf₁ : MemLp f₁ p volume)
    (hG₂ : MemLp G₂ p volume) (hf₂ : MemLp f₂ p volume)
    (h₁ : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient v₁ x) + κ * W1p.value v₁ x * φ x) ∂volume =
      ∫ x, f₁ x * φ x ∂volume + ∫ x, ⟪G₁ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (h₂ : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient v₂ x) + κ * W1p.value v₂ x * φ x) ∂volume =
      ∫ x, f₂ x * φ x ∂volume + ∫ x, ⟪G₂ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient (v₁ - v₂) x) +
        κ * W1p.value (v₁ - v₂) x * φ x) ∂volume =
      ∫ x, (f₁ x - f₂ x) * φ x ∂volume + ∫ x, ⟪G₁ x - G₂ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨hA₁, hB₁, hF₁, hH₁⟩ := integrable_weak_terms (κ := κ) ha hbd v₁ hG₁ hf₁ φ
  obtain ⟨hA₂, hB₂, hF₂, hH₂⟩ := integrable_weak_terms (κ := κ) ha hbd v₂ hG₂ hf₂ φ
  have eL : ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient (v₁ - v₂) x) +
      κ * W1p.value (v₁ - v₂) x * φ x) ∂volume =
      ∫ x, ((matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v₁ x) +
        κ * W1p.value v₁ x * φ x) - (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient v₂ x) + κ * W1p.value v₂ x * φ x)) ∂volume := by
    refine integral_congr_ae ?_
    have h1 := W1p.value_sub_ae v₁ v₂
    have h2 := W1p.gradient_sub_ae v₁ v₂
    simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [hx1, hx2, Pi.sub_apply, map_sub]
    ring
  rw [eL, integral_sub (hA₁.fun_add hB₁) (hA₂.fun_add hB₂), h₁, h₂]
  simp only [sub_mul, inner_sub_left]
  rw [integral_sub hF₁ hF₂, integral_sub hH₁ hH₂]
  ring

/-- The left side of the weak equation, `∫ ⟨∇φ, a ∇v⟩ + κ v φ`, is continuous in
`v ∈ W^{1,p}(ℝ^{n+1})` along sequences. -/
private theorem tendsto_integral_weak_lhs (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {v : ℕ → W1p volume (⊤ : Opens E) p}
    {v₀ : W1p volume (⊤ : Opens E) p} (hv : Tendsto v atTop (𝓝 v₀))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun k => ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
      (W1p.gradient (v k) x) + κ * W1p.value (v k) x * φ x) ∂volume) atTop
      (𝓝 (∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v₀ x) +
        κ * W1p.value v₀ x * φ x) ∂volume)) := by
  obtain ⟨P, hP, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hLam : 0 ≤ Lam := (ContinuousLinearMap.opNorm_nonneg _).trans (hbd 0)
  have hz (x : E) (hx : x ∉ tsupport (φ : E → ℝ)) : φ x = 0 ∧ ∇ (φ : E → ℝ) x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  obtain ⟨hvv, hvg⟩ := W1p.tendsto_iff_value_gradient.1 hv
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hvv hvg
  simp only [Opens.coe_top, Measure.restrict_univ] at hvv hvg
  have h0 : MemLp (0 : E → ℝ) p volume := MemLp.zero
  have h0' : MemLp (0 : E → E) p volume := MemLp.zero
  obtain ⟨hA₀, hB₀, -, -⟩ := integrable_weak_terms (κ := κ) ha hbd v₀ h0' h0 φ
  have hint (k : ℕ) := integrable_weak_terms (κ := κ) ha hbd (v k) h0' h0 φ
  have hbA (k : ℕ) (x : E) :
      ‖matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient (v k) x) -
        matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v₀ x)‖ ≤
      Lam * P * ‖(⇑(W1p.gradient (v k)) - ⇑(W1p.gradient v₀)) x‖ := by
    rw [Pi.sub_apply, ← map_sub]
    refine ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans ?_
    gcongr
    · exact hbd x
    · exact hgφP x
  have hbB (k : ℕ) (x : E) :
      ‖κ * W1p.value (v k) x * φ x - κ * W1p.value v₀ x * φ x‖ ≤
      |κ| * P * ‖(⇑(W1p.value (v k)) - ⇑(W1p.value v₀)) x‖ := by
    rw [Pi.sub_apply, ← sub_mul, ← mul_sub, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_right_comm]
    gcongr
    exact hφP x
  have hA := tendsto_integral_of_norm_sub_le_of_isCompact (fun k => (hint k).1)
    hA₀.aestronglyMeasurable
    (fun k => (W1p.memLp_gradient (v k)).aestronglyMeasurable.sub
      (W1p.memLp_gradient v₀).aestronglyMeasurable) φ.hasCompactSupport
    (mul_nonneg hLam hP) (fun k x _ => hbA k x) (fun k x hx => by simp [hz x hx]) hvg
  have hB := tendsto_integral_of_norm_sub_le_of_isCompact (fun k => (hint k).2.1)
    hB₀.aestronglyMeasurable
    (fun k => (W1p.memLp_value (v k)).aestronglyMeasurable.sub
      (W1p.memLp_value v₀).aestronglyMeasurable) φ.hasCompactSupport
    (mul_nonneg (abs_nonneg κ) hP) (fun k x _ => hbB k x) (fun k x hx => by simp [hz x hx]) hvv
  rw [integral_add hA₀ hB₀]
  exact (hA.add hB).congr fun k => (integral_add (hint k).1 (hint k).2.1).symm

/-- **The weak equation passes to limits.** If `v k → v₀` in `W^{1,p}(ℝ^{n+1})` and the data
`(f k, G k)` of the equation of `v k` converge to `(f, G)` in `Lᵖ`, then `v₀` solves the equation
with data `(f, G)`. -/
private theorem forall_integral_eq_of_tendsto (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {v : ℕ → W1p volume (⊤ : Opens E) p}
    {v₀ : W1p volume (⊤ : Opens E) p} (hv : Tendsto v atTop (𝓝 v₀)) {Gk : ℕ → E → E}
    {fk : ℕ → E → ℝ} {G : E → E} {f : E → ℝ} (hGk : ∀ k, MemLp (Gk k) p volume)
    (hfk : ∀ k, MemLp (fk k) p volume) (hG : MemLp G p volume) (hf : MemLp f p volume)
    (hGl : Tendsto (fun k => eLpNorm (Gk k - G) p volume) atTop (𝓝 0))
    (hfl : Tendsto (fun k => eLpNorm (fk k - f) p volume) atTop (𝓝 0))
    (h : ∀ k, ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (v k) x) + κ * W1p.value (v k) x * φ x) ∂volume =
      ∫ x, fk k x * φ x ∂volume + ∫ x, ⟪Gk k x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v₀ x) +
        κ * W1p.value v₀ x * φ x) ∂volume =
      ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨P, hP, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hz (x : E) (hx : x ∉ tsupport (φ : E → ℝ)) : φ x = 0 ∧ ∇ (φ : E → ℝ) x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  obtain ⟨-, -, hF₀, hH₀⟩ := integrable_weak_terms (κ := κ) ha hbd v₀ hG hf φ
  have hL := tendsto_integral_weak_lhs (κ := κ) ha hbd hv φ
  have hR : Tendsto (fun k => ∫ x, fk k x * φ x ∂volume + ∫ x, ⟪Gk k x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)) := by
    refine Tendsto.add (tendsto_integral_of_norm_sub_le_of_isCompact
      (fun k => (integrable_weak_terms (κ := κ) ha hbd v₀ (hGk k) (hfk k) φ).2.2.1)
      hF₀.aestronglyMeasurable (fun k => ((hfk k).sub hf).aestronglyMeasurable)
      φ.hasCompactSupport hP (fun k x _ => ?_) (fun k x hx => by simp [hz x hx]) hfl)
      (tendsto_integral_of_norm_sub_le_of_isCompact
      (fun k => (integrable_weak_terms (κ := κ) ha hbd v₀ (hGk k) (hfk k) φ).2.2.2)
      hH₀.aestronglyMeasurable (fun k => ((hGk k).sub hG).aestronglyMeasurable)
      φ.hasCompactSupport hP (fun k x _ => ?_) (fun k x hx => by simp [hz x hx]) hGl)
    · rw [← sub_mul, norm_mul, Pi.sub_apply, mul_comm]
      gcongr
      exact hφP x
    · rw [← inner_sub_left, Pi.sub_apply]
      exact (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hgφP x)
  exact tendsto_nhds_unique (hL.congr fun k => h k φ) hR

/-- A solution `u ∈ H¹(ℝ^{n+1})` of the shifted equation whose value and weak gradient lie in `Lᵖ`
is a solution in `W^{1,p}(ℝ^{n+1})`. -/
private theorem exists_w1p_forall_integral_eq {u : W1p volume (⊤ : Opens E) 2}
    (hgp : MemLp (W1p.gradient u : E → E) p volume) (hvp : MemLp (W1p.value u : E → ℝ) p volume)
    {G : E → E} {f : E → ℝ}
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) :
    ∃ v : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) +
        κ * W1p.value v x * φ x) ∂volume =
        ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  have hD : MemLp (fun x => innerSL ℝ (W1p.gradient u x)) p volume :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hgp
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := ⊤) (p := p) (u := W1p.value u)
    (D := fun x => innerSL ℝ (W1p.gradient u x))
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hvp)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hD) (W1p.hasWeakFDerivOn u)
  simp only [Opens.coe_top, Measure.restrict_univ] at hv1 hv2
  refine ⟨v, fun φ => ?_⟩
  rw [← hu φ, energyFormH1_ofTestFunctionₗ_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hv1, hv2] with x h1 h2
  have h2' : W1p.gradient v x = W1p.gradient u x := by
    rw [h2, LinearIsometryEquiv.symm_apply_eq]
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  rw [h1, h2']

/-- **The distance between two solutions.** If the estimate
`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})` holds for all `W^{1,p}` solutions, then
two solutions with data `(f₁, G₁)` and `(f₂, G₂)` are at distance at most
`(1 + κ^{-1/2}) C (‖G₁ - G₂‖_{Lᵖ} + κ^{-1/2} ‖f₁ - f₂‖_{Lᵖ})` in `W^{1,p}(ℝ^{n+1})`. -/
private theorem dist_le_of_forall_integral_eq (hκ : 0 < κ) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {C : ℝ≥0}
    (hest : ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
      MemLp G p volume → MemLp f p volume →
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
          κ * W1p.value u x * φ x) ∂volume =
          ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
      eLpNorm (W1p.gradient u : E → E) p volume +
          ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume))
    {v₁ v₂ : W1p volume (⊤ : Opens E) p} {G₁ G₂ : E → E} {f₁ f₂ : E → ℝ}
    (hG₁ : MemLp G₁ p volume) (hf₁ : MemLp f₁ p volume) (hG₂ : MemLp G₂ p volume)
    (hf₂ : MemLp f₂ p volume)
    (h₁ : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient v₁ x) + κ * W1p.value v₁ x * φ x) ∂volume =
      ∫ x, f₁ x * φ x ∂volume + ∫ x, ⟪G₁ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    (h₂ : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient v₂ x) + κ * W1p.value v₂ x * φ x) ∂volume =
      ∫ x, f₂ x * φ x ∂volume + ∫ x, ⟪G₂ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) :
    dist v₁ v₂ ≤ ((1 + (ENNReal.ofReal √κ)⁻¹) * (C * (eLpNorm (G₁ - G₂) p volume +
      ENNReal.ofReal (√κ)⁻¹ * eLpNorm (f₁ - f₂) p volume))).toReal := by
  have h := hest (v₁ - v₂) (G₁ - G₂) (f₁ - f₂) (hG₁.sub hG₂) (hf₁.sub hf₂)
    (forall_integral_eq_sub ha hbd hG₁ hf₁ hG₂ hf₂ h₁ h₂)
  set X := eLpNorm (W1p.gradient (v₁ - v₂) : E → E) p volume
  set Y := eLpNorm (W1p.value (v₁ - v₂) : E → ℝ) p volume
  set Z := C * (eLpNorm (G₁ - G₂) p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm (f₁ - f₂) p volume)
  have hr0 : ENNReal.ofReal √κ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hκ)).ne'
  have hZ : Z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨(hG₁.sub hG₂).eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf₁.sub hf₂).eLpNorm_ne_top⟩)
  have hY : Y ≤ (ENNReal.ofReal √κ)⁻¹ * Z := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hr0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact le_add_self.trans h
  have hXY : Y + X ≤ (1 + (ENNReal.ofReal √κ)⁻¹) * Z := by
    rw [add_mul, one_mul, add_comm]
    exact add_le_add (le_self_add.trans h) hY
  have hfin : (1 + (ENNReal.ofReal √κ)⁻¹) * Z ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 hr0⟩) hZ
  have hY' : Y ≠ ⊤ := ne_top_of_le_ne_top hfin (le_self_add.trans hXY)
  have hX' : X ≠ ⊤ := ne_top_of_le_ne_top hfin (le_add_self.trans hXY)
  calc dist v₁ v₂ = ‖v₁ - v₂‖ := dist_eq_norm _ _
    _ ≤ ‖W1p.value (v₁ - v₂)‖ + ‖W1p.gradient (v₁ - v₂)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
    _ = Y.toReal + X.toReal := by
        simp only [Lp.norm_def, Opens.coe_top, Measure.restrict_univ, X, Y]
    _ = (Y + X).toReal := (ENNReal.toReal_add hY' hX').symm
    _ ≤ _ := ENNReal.toReal_mono hfin hXY

/-- The triangle inequality for the data norm `c (d (‖G₁ - G₂‖_{Lᵖ} + s ‖f₁ - f₂‖_{Lᵖ}))`
through a third pair `(f, G)`, `1 ≤ p`. -/
private theorem mul_eLpNorm_sub_add_le_add (c d s : ℝ≥0∞) (G₁ G₂ G : E → E)
    (f₁ f₂ f : E → ℝ) :
    c * (d * (eLpNorm (G₁ - G₂) p volume + s * eLpNorm (f₁ - f₂) p volume)) ≤
      c * (d * (eLpNorm (G₁ - G) p volume + s * eLpNorm (f₁ - f) p volume)) +
        c * (d * (eLpNorm (G₂ - G) p volume + s * eLpNorm (f₂ - f) p volume)) := by
  have hsub {F : Type} [NormedAddCommGroup F] (g₁ g₂ g : E → F) :
      eLpNorm (g₁ - g₂) p volume ≤ eLpNorm (g₁ - g) p volume + eLpNorm (g₂ - g) p volume := by
    rw [show g₁ - g₂ = (g₁ - g) - (g₂ - g) by abel]
    exact eLpNorm_sub_le Fact.out
  calc _ ≤ c * (d * ((eLpNorm (G₁ - G) p volume + eLpNorm (G₂ - G) p volume) +
        s * (eLpNorm (f₁ - f) p volume + eLpNorm (f₂ - f) p volume))) := by
        gcongr
        exacts [hsub _ _ G, hsub _ _ f]
    _ = _ := by ring

/-- **Existence by approximation of the data.** If every pair of data in `L² ∩ Lᵖ` has a
`W^{1,p}` solution and the estimate holds for all `W^{1,p}` solutions, then every pair of data in
`Lᵖ` has one: the data cut off to balls converge in `Lᵖ`, by the estimate their solutions form a
Cauchy sequence in `W^{1,p}(ℝ^{n+1})`, and the limit solves the equation. -/
private theorem exists_forall_integral_eq_of_memLp_two (hp : 2 ≤ p) (hp_top : p ≠ ⊤)
    (hκ : 0 < κ) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {C : ℝ≥0}
    (hest : ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
      MemLp G p volume → MemLp f p volume →
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
          κ * W1p.value u x * φ x) ∂volume =
          ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
      eLpNorm (W1p.gradient u : E → E) p volume +
          ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume))
    (hsolve : ∀ (G : E → E) (f : E → ℝ), MemLp G 2 volume → MemLp f 2 volume →
      MemLp G p volume → MemLp f p volume → ∃ v : W1p volume (⊤ : Opens E) p,
        ∀ φ : 𝓓((⊤ : Opens E), ℝ),
          ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) +
            κ * W1p.value v x * φ x) ∂volume =
            ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    {G : E → E} {f : E → ℝ} (hG : MemLp G p volume) (hf : MemLp f p volume) :
    ∃ v : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) +
        κ * W1p.value v x * φ x) ∂volume =
        ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  -- The data cut off to the balls `B(0, k)`, in `L² ∩ Lᵖ`.
  set Gk : ℕ → E → E := fun k => (closedBall (0 : E) k).indicator G
  set fk : ℕ → E → ℝ := fun k => (closedBall (0 : E) k).indicator f
  have hGk (k : ℕ) : MemLp (Gk k) p volume :=
    hG.indicator measurableSet_closedBall.nullMeasurableSet
  have hfk (k : ℕ) : MemLp (fk k) p volume :=
    hf.indicator measurableSet_closedBall.nullMeasurableSet
  choose v hv using fun k => hsolve (Gk k) (fk k)
    ((hGk k).mono_exponent_of_measure_support_ne_top (fun x hx => indicator_of_notMem hx _)
      (measure_closedBall_lt_top (μ := volume)).ne hp)
    ((hfk k).mono_exponent_of_measure_support_ne_top (fun x hx => indicator_of_notMem hx _)
      (measure_closedBall_lt_top (μ := volume)).ne hp) (hGk k) (hfk k)
  have hGl := tendsto_eLpNorm_indicator_closedBall_sub hp_top hG 0
  have hfl := tendsto_eLpNorm_indicator_closedBall_sub hp_top hf 0
  -- The solutions form a Cauchy sequence.
  set B : ℕ → ℝ≥0∞ := fun k => (1 + (ENNReal.ofReal √κ)⁻¹) * (C * (eLpNorm (Gk k - G) p volume +
    ENNReal.ofReal (√κ)⁻¹ * eLpNorm (fk k - f) p volume))
  have hr0 : ENNReal.ofReal √κ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hκ)).ne'
  have hc : 1 + (ENNReal.ofReal √κ)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 hr0⟩
  have hBt (k : ℕ) : B k ≠ ⊤ := ENNReal.mul_ne_top hc (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨((hGk k).sub hG).eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hfk k).sub hf).eLpNorm_ne_top⟩))
  have hB : Tendsto (fun k => (B k).toReal) atTop (𝓝 0) := by
    have h : Tendsto B atTop (𝓝 ((1 + (ENNReal.ofReal √κ)⁻¹) *
        (C * (0 + ENNReal.ofReal (√κ)⁻¹ * 0)))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hGl.add
      (ENNReal.Tendsto.const_mul hfl (Or.inr ENNReal.ofReal_ne_top))) (Or.inr ENNReal.coe_ne_top))
      (Or.inr hc)
    simp only [mul_zero, add_zero] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hd (k m : ℕ) : dist (v k) (v m) ≤ (B k).toReal + (B m).toReal := by
    refine (dist_le_of_forall_integral_eq hκ ha hbd hest (hGk k) (hfk k) (hGk m) (hfk m) (hv k)
      (hv m)).trans ?_
    rw [← ENNReal.toReal_add (hBt k) (hBt m)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hBt k, hBt m⟩)
      (mul_eLpNorm_sub_add_le_add _ _ _ _ _ _ _ _ _)
  have hcau : CauchySeq v := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => hd n.1 n.2) ?_)
    rw [← prod_atTop_atTop_eq]
    simpa using (hB.comp tendsto_fst).add (hB.comp tendsto_snd)
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨v₀, forall_integral_eq_of_tendsto ha hbd hv₀ hGk hfk hG hf hGl hfl hv⟩

end WeakEquation

section Estimate

/-- Smooth compactly supported cutoffs `ψ k` with `|ψ k| ≤ 1` and `‖∇ψ k‖ ≤ c / (k + 1)`, equal to
one at every point for all large `k`. -/
private theorem exists_cutoff_seq : ∃ (c : ℝ) (ψ : ℕ → E → ℝ), (∀ k, ContDiff ℝ ∞ (ψ k)) ∧
    (∀ k, HasCompactSupport (ψ k)) ∧ (∀ k x, |ψ k x| ≤ 1) ∧
    (∀ k x, ‖∇ (ψ k) x‖ ≤ c / (k + 1)) ∧ ∀ x, ∀ᶠ k in atTop, ψ k x = 1 := by
  obtain ⟨c, -, hcut⟩ := @exists_forall_contDiff_cutoff_ball E _ _ _
  -- `ψ k` equals one on `closedBall 0 (k + 1)` and is supported in `ball 0 (2 (k + 1))`.
  choose ψ hψ hψc hψr hψ1 _ hψg using fun k : ℕ =>
    hcut (0 : E) (by positivity : (0 : ℝ) ≤ k + 1) (by linarith : (k : ℝ) + 1 < 2 * (k + 1))
  refine ⟨c, ψ, hψ, hψc, fun k x => abs_le.2 ⟨by linarith [(hψr k ⟨x, rfl⟩).1],
    (hψr k ⟨x, rfl⟩).2⟩, fun k x => ?_, fun x => ?_⟩
  · simpa [show 2 * ((k : ℝ) + 1) - (k + 1) = k + 1 by ring] using hψg k x
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with k hk
    exact hψ1 k (by simpa using hk.trans (le_add_of_nonneg_right zero_le_one))

/-- **Krylov's whole-space estimate for `W^{1,p}` solutions.** Let `2 < p < ∞` and `0 < λ ≤ Λ`.
There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following
property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ`, not necessarily symmetric, and of mean oscillation at most `δ` on every ball of
radius at most `r₀`, and let `κ ≥ 16 / r₀²`. If `u ∈ W^{1,p}(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, that is `∫ ⟨∇φ, a ∇u⟩ + κ u φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` for every test function `φ`, with
`f, G ∈ Lᵖ`, then

`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

Unlike `TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le`, the
solution need not lie in `H¹(ℝ^{n+1})` and the data need not lie in `L²`. -/
theorem exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le_of_w1p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ : ℝ}, 0 < r₀ → 16 / r₀ ^ 2 ≤ κ →
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
          MemLp G p volume → MemLp f p volume →
          (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
          eLpNorm (W1p.gradient u : E → E) p volume +
              ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
            C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, hest⟩ :=
    exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le (n := n) hp hp_top
      lam Lam
  obtain ⟨c, ψ, hψ, hψc, hψ1, hψg, hev⟩ := exists_cutoff_seq (n := n)
  refine ⟨2 * C, δ, hδ, fun {a r₀ κ} hr₀ hκ ham hell hsa u G f hG hf hu => ?_⟩
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    hell.opNorm_matrixBilinearForm_le (mem_univ x)
  have hb (k : ℕ) := eLpNorm_cutoff_le hp.le ham hbd (hest hr₀ hκ ham hell hsa) hG hf hu
    (hψ k) (hψc k) (hψ1 k) (hψg k)
  have hum := W1p.memLp_value u
  have hgm := W1p.memLp_gradient u
  have hK : C * (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
      ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
        ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume)) +
      eLpNorm (W1p.value u : E → ℝ) p volume ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hum.eLpNorm_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hG.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgm.eLpNorm_ne_top⟩)⟩),
      hum.eLpNorm_ne_top⟩
  -- Letting the cutoffs exhaust the space, by Fatou's lemma.
  have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (c / (k + 1)) * (C *
      (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
        ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
          ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume)) +
      eLpNorm (W1p.value u : E → ℝ) p volume)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop))) (Or.inr hK)
  have h1 := eLpNorm_le_of_eventually_eq_of_eLpNorm_le_add hgm.aestronglyMeasurable
    (Φ := fun k x => ψ k x • W1p.gradient u x)
    (fun k => (hψ k).continuous.aestronglyMeasurable.smul hgm.aestronglyMeasurable)
    (fun x => by filter_upwards [hev x] with k hk using by simp [hk]) hε fun k => (hb k).1
  have h2 := eLpNorm_le_of_eventually_eq_of_eLpNorm_le_add
    (hum.aestronglyMeasurable.const_smul √κ)
    (Φ := fun k => √κ • fun x => ψ k x * W1p.value u x)
    (fun k => ((hψ k).continuous.aestronglyMeasurable.mul hum.aestronglyMeasurable).const_smul _)
    (fun x => by filter_upwards [hev x] with k hk using by simp [hk]) hε fun k => by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.sqrt_nonneg κ)]
      exact (hb k).2
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.sqrt_nonneg κ)] at h2
  calc _ ≤ C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) +
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := add_le_add h1 h2
    _ = _ := by
      push_cast
      ring

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of small
mean oscillation and data in `Lᵖ`.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not
necessarily symmetric, whose VMO modulus at a scale `r₀ > 0` is at most `δ`, and let
`κ ≥ 16 / r₀²`. For all `f, G ∈ Lᵖ` the equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

has exactly one weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in
`W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

This is N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Theorem 2.8, for
`2 < p < ∞`. For data also in `L²` the solution is the `H¹` solution of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_pos`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ : ℝ}, 0 < r₀ → 16 / r₀ ^ 2 ≤ κ →
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (G : E → E) (f : E → ℝ), MemLp G p volume → MemLp f p volume →
          (∃! u : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
          ∀ u : W1p volume (⊤ : Opens E) p, (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ₁, hδ₁, hA⟩ :=
    exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le_of_w1p (n := n) hp
      hp_top lam Lam
  obtain ⟨_, δ₂, hδ₂, hreg⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n) hp
      hp_top lam Lam
  refine ⟨C, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {a r₀ κ} hr₀ hκ ham hell hη G f hG hf => ?_⟩
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / r₀ ^ 2).trans_le hκ
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    hell.opNorm_matrixBilinearForm_le (mem_univ x)
  have hest := fun (u : W1p volume (⊤ : Opens E) p) G f hG hf hu =>
    hA hr₀ hκ ham hell (fun c r hr hrr =>
      exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le ham hell hδ₁.le
        (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) c r hr hrr) u G f hG hf hu
  -- Data in `L² ∩ Lᵖ`: the `H¹` solution lies in `W^{1,p}`.
  have hsolve (G : E → E) (f : E → ℝ) (hG2 : MemLp G 2 volume) (hf2 : MemLp f 2 volume)
      (hGp : MemLp G p volume) (hfp : MemLp f p volume) :
      ∃ v : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) +
          κ * W1p.value v x * φ x) ∂volume =
          ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
    obtain ⟨u, hu, -⟩ := hell.existsUnique_forall_energyFormH1_eq_of_pos ham hκ0 hG2 hf2
    obtain ⟨hgp, hvp, -⟩ := hreg hr₀ hκ ham hell
      (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) u G f hG2 hf2 hGp hfp hu
    exact exists_w1p_forall_integral_eq hgp hvp hu
  refine ⟨?_, fun u hu => hest u G f hG hf hu⟩
  obtain ⟨v, hv⟩ :=
    exists_forall_integral_eq_of_memLp_two hp.le hp_top hκ0 ham hbd hest hsolve hG hf
  refine ⟨v, hv, fun w hw => dist_le_zero.1 ?_⟩
  simpa using dist_le_of_forall_integral_eq hκ0 ham hbd hest hG hf hG hf hw hv

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of vanishing
mean oscillation and data in `Lᵖ`.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose
operators `a(x)` have vanishing mean oscillation. Then there is a threshold `κ₀ > 0` such that for
every `κ ≥ κ₀` and all `f, G ∈ Lᵖ` the equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` has exactly one
weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in `W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

The threshold `κ₀` depends on `a` only through its VMO modulus; see
`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
        ∀ (G : E → E) (f : E → ℝ), MemLp G p volume → MemLp f p volume →
          (∃! u : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
          ∀ u : W1p volume (⊤ : Opens E) p, (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  refine ⟨16 / (r₁ / 2) ^ 2, by positivity, fun {κ} hκ => ?_⟩
  exact hmain (by positivity) hκ (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hbmo.locallyIntegrable.aestronglyMeasurable) hell (hsub ⟨by positivity, by linarith⟩).le

end Estimate

end PDE

end TauCeti
