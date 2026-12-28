/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.Exhaustion
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.DirichletProblem.WholeSpace
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Exhaustion
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp

/-!
# Krylov's shifted whole-space problem in `W^{1,p}`

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, not necessarily symmetric, of small mean oscillation below a radius `r₀`, and let
`κ ≥ 16 / r₀²` and `1 < p < ∞`. A function `u ∈ W^{1,p}(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, for data `f, G ∈ Lᵖ`, if `∫ ⟨∇φ, a ∇u⟩ + κ u φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` for every test
function `φ`. `TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic`
proves Krylov's estimate for solutions in `H¹(ℝ^{n+1})` with data in `L² ∩ Lᵖ`. This file removes
both `L²` hypotheses, completing Krylov's theorem for `1 < p < ∞`:

* for `2 < p < ∞`, every weak solution `u ∈ W^{1,p}(ℝ^{n+1})` satisfies
  `‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`, with `C` and the oscillation
  threshold depending only on `n`, `p`, `λ` and `Λ`, under the mean oscillation hypothesis alone
  (`TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_setAverage_le_of_w1p`);
* for `1 < p < ∞` and coefficients whose VMO modulus at the scale `r₀` is small, the equation has
  exactly one weak solution in `W^{1,p}(ℝ^{n+1})` for all `f, G ∈ Lᵖ`, and every weak solution in
  `W^{1,p}(ℝ^{n+1})` satisfies the estimate
  (`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`); for
  coefficients of vanishing mean oscillation this holds for every `κ` above a threshold `κ₀`
  depending on `a` (`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO`);
* for `1 < p ≤ r < ∞` with `1/p - 1/r < 1/(n + 1)`, a solution `u ∈ W^{1,p}(ℝ^{n+1})` with data
  `f₁ + f₂` and `G`, where `f₂ ∈ Lᵖ` vanishes off a ball `B` of radius `R ≤ r₀` and `κ ≥ 16 / R²`,
  satisfies `‖∇u‖_{Lʳ} + √κ ‖u‖_{Lʳ} ≤ C (‖G‖_{Lʳ} + κ^{-1/2} ‖f₁‖_{Lʳ} +
  R |B|^(1/r - 1/p) ‖f₂‖_{Lᵖ})`
  (`TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le`).

Dividing `a`, `κ`, `f` and `G` by `λ` does not change the solutions, so both theorems also hold with
`C` and the threshold depending on `λ` and `Λ` only through a bound for `Λ / λ`, for VMO modulus at
most `λ δ` and `κ ≥ 16 λ / r₀²`, with the estimate
`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`
(`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul` and
`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO_of_le_mul`). For coefficients
which are only elliptic almost everywhere, in the inverse-coercive sense, see
`TauCeti/Analysis/PDE/Regularity/InverseCoercive/ZeroOrderShift.lean`.

For `p < 2` a solution in `W^{1,p}(ℝ^{n+1})` need not lie in `H¹(ℝ^{n+1})`, and its data need not
lie in `L²`, so neither the energy method nor the estimate in `H¹` applies to it directly. It can
still be tested against solutions of the adjoint equation at the conjugate exponent
(`TauCeti.PDE.integral_mul_add_integral_inner_eq_of_forall_transpose_of_w1p`); an `H¹` solution
whose value and gradient lie in `Lᵖ` is a `W^{1,p}` solution
(`TauCeti.PDE.exists_w1p_forall_integral_eq`).

## The argument

* **Cutoffs, `p > 2`.** For a smooth compactly supported `ψ` and `p ≥ 2`, the cutoff `ψ u` lies in
  `H¹(ℝ^{n+1})`, and testing the equation of `u` with `ψ φ` shows that it solves the same equation
  with the data `ψ f + ⟪G, ∇ψ⟫ - ⟨∇ψ, a ∇u⟩` and `ψ G + u a ∇ψ`, which lie in `L² ∩ Lᵖ`. The
  `H¹` estimate applies to `ψ u`. For cutoffs `ψ_k` equal to one on larger and larger balls with
  `‖∇ψ_k‖ ≲ 1 / k` the extra terms are of order `1 / k`, and Fatou's lemma gives the estimate for
  `u`.
* **Duality, `1 < p ≤ r < ∞`.** Let `p'` and `r'` be the conjugate exponents. Test functions are
  dense in `W^{1,p'}(ℝ^{n+1})` and both sides of the weak equation of `u` are continuous on it, so
  the equation holds against every `v ∈ W^{1,p'}(ℝ^{n+1})`. For bounded data `(g, H)`, the adjoint
  equation `-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) + κ w = g - div H` has a solution `w ∈ H¹(ℝ^{n+1})`, which lies in
  `W^{1,p'}(ℝ^{n+1})`, with Krylov's estimate in `W^{1,r'}`. Testing each equation with the other
  solution gives `∫ g u + ∫ ⟨H, ∇u⟩ = ∫ f w + ∫ ⟨G, ∇w⟩`; the Sobolev inequality bounds `w` in
  `L^{p'}` on the ball where it is paired with `f₂`, and the duality step
  `TauCeti.PDE.eLpNorm_add_sqrt_mul_eLpNorm_le_of_forall_enorm_integral_le` gives the estimate
  for `u`. For `r = p` and `f₂ = 0` this is the argument of Di Fazio and of Auscher and Qafsaoui.
* **Uniqueness.** The difference of two solutions solves the equation with zero data.
* **Existence.** The data are limits in `Lᵖ` of simple functions, which lie in `L² ∩ Lᵖ`, so the
  equation with these data has an `H¹` solution, which lies in `W^{1,p}(ℝ^{n+1})` by the
  regularity theorem for such data. By the estimate these solutions form a Cauchy sequence in
  `W^{1,p}(ℝ^{n+1})`, and both sides of the weak equation pass to the limit.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- `v ∈ W^{1,p}(ℝ^{n+1})` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼv) + κ v = f - div G`:
`∫ ⟨∇φ, a ∇v⟩ + κ v φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` for every test function `φ`. -/
private def IsWeakSolution {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (κ : ℝ) (f : E → ℝ) (G : E → E) (v : W1p volume (⊤ : Opens E) p) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
      (W1p.gradient v x) + κ * W1p.value v x * φ x) ∂volume =
    ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume

section Cutoff

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hg Fact.out hψc
      (aestronglyMeasurable_matrixBilinearForm_apply hBm
        ((hψ.continuous.smul hgφ).add (φ.continuous.smul hgψ)).aestronglyMeasurable
        hg.aestronglyMeasurable) (M := Lam * (2 * N * P))
      (fun x _ => (hBle x _ _).trans (by
        gcongr; exact norm_smul_gradient_add_smul_gradient_le hψN hgψN hφP hgφP x))
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hu Fact.out hψc (M := |κ| * (N * P))
      ((aestronglyMeasurable_const.mul hu.aestronglyMeasurable).mul
        (hψ.continuous.mul φ.continuous).aestronglyMeasurable)
      (fun x _ => ?_) (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hg Fact.out hψc (M := P * (Lam * N))
      (φ.continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBm hgψ.aestronglyMeasurable
          hg.aestronglyMeasurable))
      (fun x _ => ?_) (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hu Fact.out hψc (M := Lam * P * N)
      (hu.aestronglyMeasurable.mul (aestronglyMeasurable_matrixBilinearForm_apply hBm
        hgφ.aestronglyMeasurable hgψ.aestronglyMeasurable))
      (fun x _ => ?_) (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx])⟩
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
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hf Fact.out hψc (M := N * P)
      (hf.aestronglyMeasurable.mul (hψ.continuous.mul φ.continuous).aestronglyMeasurable)
      (fun x _ => ?_) (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out hψc (M := 2 * N * P)
      (hG.aestronglyMeasurable.inner
        ((hψ.continuous.smul hgφ).add (φ.continuous.smul hgψ)).aestronglyMeasurable)
      (fun x _ => (norm_inner_le_norm _ _).trans (by
        rw [mul_comm]; gcongr; exact norm_smul_gradient_add_smul_gradient_le hψN hgψN hφP hgφP x))
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out hψc (M := N * P)
      ((hψ.continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable).inner
        hgφ.aestronglyMeasurable) (fun x _ => ?_)
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx])⟩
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
    (hu : IsWeakSolution a κ f G u)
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
  obtain ⟨χ, hχ, hgχ⟩ := exists_testFunction_mul (Ω := ⊤) le_top hψ.contDiffOn φ (by simp)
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
  have hG'le : eLpNorm G' p volume ≤
      eLpNorm G p volume + ENNReal.ofReal (Lam * L) * eLpNorm (W1p.value u : E → ℝ) p volume := by
    simpa only [indicator_univ, Measure.restrict_univ] using
      eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le (p := p) ha hbd MeasurableSet.univ
        hψ.continuous hψ1 hgψ hL
        hG.aestronglyMeasurable.restrict hum.aestronglyMeasurable.restrict
  have hrest := eLpNorm_indicator_inner_sub_matrixBilinearForm_le (q := p) ha hbd
    MeasurableSet.univ hgψ hL hG.aestronglyMeasurable.restrict hgm.aestronglyMeasurable.restrict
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
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hG'p : MemLp G' p volume :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hG'le.trans_lt (ENNReal.add_lt_top.2 ⟨hG.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hum.eLpNorm_lt_top⟩))
  have hf'p : MemLp f' p volume :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hf'le.trans_lt (ENNReal.add_lt_top.2
      ⟨hf.eLpNorm_lt_top, ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgm.eLpNorm_lt_top⟩⟩))
  -- Both data vanish off the compact support of `ψ`, so they lie in `L²`.
  have hG'2 : MemLp G' 2 volume := hG'p.mono_exponent_of_measure_support_ne_top
    (fun x hx => by simp [G', eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx])
    hψc.measure_lt_top.ne hp
  have hf'2 : MemLp f' 2 volume := hf'p.mono_exponent_of_measure_support_ne_top
    (fun x hx => by
      obtain ⟨h1, h2⟩ := eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx
      simp only [f', h1, h2, zero_mul, inner_zero_right, map_zero,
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
    (hu : IsWeakSolution a κ f G u)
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
  obtain ⟨w, hw1, hw2⟩ :=
    W1p.exists_value_gradient_ae_eq_smul_of_hasCompactSupport (q := 2) hp u hψ hψc
  simp only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] at hw1 hw2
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

/-- The left-side terms of the weak equation of `v ∈ W^{1,p}(ℝ^{n+1})`, tested against a test
function `φ`, are integrable. -/
theorem integrable_matrixBilinearForm_gradient_and_mul_value_mul
    (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (v : W1p volume (⊤ : Opens E) p)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient v x)) volume ∧
    Integrable (fun x => κ * W1p.value v x * φ x) volume := by
  obtain ⟨P, -, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hgφ : Continuous (∇ (φ : E → ℝ)) := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hum := W1p.memLp_value v
  have hgm := W1p.memLp_gradient v
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hgm Fact.out φ.hasCompactSupport
      (M := Lam * P)
      (aestronglyMeasurable_matrixBilinearForm_apply
        (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha) hgφ.aestronglyMeasurable
        hgm.aestronglyMeasurable)
      (fun x _ => ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans
        (by gcongr; exacts [(ContinuousLinearMap.opNorm_nonneg _).trans (hbd x), hbd x,
          hgφP x])) (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hum Fact.out φ.hasCompactSupport (M := |κ| * P)
      ((aestronglyMeasurable_const.mul hum.aestronglyMeasurable).mul
        φ.continuous.aestronglyMeasurable) (fun x _ => ?_)
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx])⟩
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
  gcongr
  exact hφP x

/-- The data terms of the weak equation with data `f, G ∈ Lᵖ`, tested against a test function `φ`,
are integrable. -/
private theorem integrable_weak_data_terms {G : E → E} {f : E → ℝ} (hG : MemLp G p volume)
    (hf : MemLp f p volume) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x => f x * φ x) volume ∧
    Integrable (fun x => ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) volume := by
  obtain ⟨P, -, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hgφ : Continuous (∇ (φ : E → ℝ)) := ContDiff.continuous_gradient φ.contDiff (by simp)
  refine ⟨MemLp.integrable_of_norm_le_mul_of_isCompact hf Fact.out φ.hasCompactSupport (M := P)
      (hf.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) (fun x _ => ?_)
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]),
    MemLp.integrable_of_norm_le_mul_of_isCompact hG Fact.out φ.hasCompactSupport (M := P)
      (hG.aestronglyMeasurable.inner hgφ.aestronglyMeasurable)
      (fun x _ => (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hgφP x))
      (fun x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx])⟩
  rw [norm_mul, Real.norm_eq_abs, mul_comm]
  gcongr
  exact hφP x

/-- **Linearity of the weak equation.** If `v₁` and `v₂` solve the shifted equation with data
`(f₁, G₁)` and `(f₂, G₂)` in `Lᵖ`, then `v₁ - v₂` solves it with data `(f₁ - f₂, G₁ - G₂)`. -/
private theorem forall_integral_eq_sub (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {v₁ v₂ : W1p volume (⊤ : Opens E) p}
    {G₁ G₂ : E → E} {f₁ f₂ : E → ℝ} (hG₁ : MemLp G₁ p volume) (hf₁ : MemLp f₁ p volume)
    (hG₂ : MemLp G₂ p volume) (hf₂ : MemLp f₂ p volume)
    (h₁ : IsWeakSolution a κ f₁ G₁ v₁) (h₂ : IsWeakSolution a κ f₂ G₂ v₂) :
    IsWeakSolution a κ (f₁ - f₂) (G₁ - G₂) (v₁ - v₂) := by
  intro φ
  obtain ⟨hA₁, hB₁⟩ := integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd v₁ φ
  obtain ⟨hA₂, hB₂⟩ := integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd v₂ φ
  obtain ⟨hF₁, hH₁⟩ := integrable_weak_data_terms hG₁ hf₁ φ
  obtain ⟨hF₂, hH₂⟩ := integrable_weak_data_terms hG₂ hf₂ φ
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
    rw [hx1, hx2]
    simp only [Pi.sub_apply, map_sub]
    ring
  rw [eL, integral_sub (hA₁.fun_add hB₁) (hA₂.fun_add hB₂), h₁, h₂]
  simp only [Pi.sub_apply, sub_mul, inner_sub_left]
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
  obtain ⟨hvv, hvg⟩ := W1p.tendsto_iff_value_gradient.1 hv
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hvv hvg
  simp only [Opens.coe_top, Measure.restrict_univ] at hvv hvg
  obtain ⟨hA₀, hB₀⟩ := integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd v₀ φ
  have hint (k : ℕ) :=
    integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd (v k) φ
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
    (mul_nonneg hLam hP) (fun k x _ => hbA k x)
    (fun k x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]) hvg
  have hB := tendsto_integral_of_norm_sub_le_of_isCompact (fun k => (hint k).2)
    hB₀.aestronglyMeasurable
    (fun k => (W1p.memLp_value (v k)).aestronglyMeasurable.sub
      (W1p.memLp_value v₀).aestronglyMeasurable) φ.hasCompactSupport
    (mul_nonneg (abs_nonneg κ) hP) (fun k x _ => hbB k x)
    (fun k x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]) hvv
  rw [integral_add hA₀ hB₀]
  exact (hA.add hB).congr fun k => (integral_add (hint k).1 (hint k).2).symm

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
    (h : ∀ k, IsWeakSolution a κ (fk k) (Gk k) (v k)) : IsWeakSolution a κ f G v₀ := by
  intro φ
  obtain ⟨P, hP, hφP, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  obtain ⟨hF₀, hH₀⟩ := integrable_weak_data_terms hG hf φ
  have hL := tendsto_integral_weak_lhs (κ := κ) ha hbd hv φ
  have hR : Tendsto (fun k => ∫ x, fk k x * φ x ∂volume + ∫ x, ⟪Gk k x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)) := by
    refine Tendsto.add (tendsto_integral_of_norm_sub_le_of_isCompact
      (fun k => (integrable_weak_data_terms (hGk k) (hfk k) φ).1)
      hF₀.aestronglyMeasurable (fun k => ((hfk k).sub hf).aestronglyMeasurable)
      φ.hasCompactSupport hP (fun k x _ => ?_)
      (fun k x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]) hfl)
      (tendsto_integral_of_norm_sub_le_of_isCompact
      (fun k => (integrable_weak_data_terms (hGk k) (hfk k) φ).2)
      hH₀.aestronglyMeasurable (fun k => ((hGk k).sub hG).aestronglyMeasurable)
      φ.hasCompactSupport hP (fun k x _ => ?_)
      (fun k x hx => by simp [eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx]) hGl)
    · rw [← sub_mul, norm_mul, Pi.sub_apply, mul_comm]
      gcongr
      exact hφP x
    · rw [← inner_sub_left, Pi.sub_apply]
      exact (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hgφP x)
  exact tendsto_nhds_unique (hL.congr fun k => h k φ) hR

/-- A solution `u ∈ H¹(ℝ^{n+1})` of the shifted equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` whose
value and weak gradient lie in `Lᵖ` is a solution in `W^{1,p}(ℝ^{n+1})`, with the same value and
gradient: there is `v ∈ W^{1,p}(ℝ^{n+1})` with `v = u` and `∇v = ∇u` almost everywhere and
`∫ ⟨∇φ, a ∇v⟩ + κ v φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` for every test function `φ`. -/
theorem exists_w1p_forall_integral_eq {u : W1p volume (⊤ : Opens E) 2}
    (hgp : MemLp (W1p.gradient u : E → E) p volume) (hvp : MemLp (W1p.value u : E → ℝ) p volume)
    {G : E → E} {f : E → ℝ}
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
        ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) :
    ∃ v : W1p volume (⊤ : Opens E) p, W1p.value v =ᵐ[volume] W1p.value u ∧
      W1p.gradient v =ᵐ[volume] W1p.gradient u ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient v x) + κ * W1p.value v x * φ x) ∂volume =
        ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_memLp u
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hvp)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgp)
  simp only [Opens.coe_top, Measure.restrict_univ] at hv1 hv2
  refine ⟨v, hv1, hv2, fun φ => ?_⟩
  rw [← hu φ, energyFormH1_ofTestFunctionₗ_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hv1, hv2] with x h1 h2
  rw [h1, h2]

/-- **The distance between two solutions.** If the estimate
`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})` holds for all `W^{1,p}` solutions, then
two solutions with data `(f₁, G₁)` and `(f₂, G₂)` are at distance at most
`(1 + κ^{-1/2}) C (‖G₁ - G₂‖_{Lᵖ} + κ^{-1/2} ‖f₁ - f₂‖_{Lᵖ})` in `W^{1,p}(ℝ^{n+1})`. -/
private theorem dist_le_of_forall_integral_eq (hκ : 0 < κ) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {C : ℝ≥0}
    (hest : ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
      MemLp G p volume → MemLp f p volume → IsWeakSolution a κ f G u →
      eLpNorm (W1p.gradient u : E → E) p volume +
          ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume))
    {v₁ v₂ : W1p volume (⊤ : Opens E) p} {G₁ G₂ : E → E} {f₁ f₂ : E → ℝ}
    (hG₁ : MemLp G₁ p volume) (hf₁ : MemLp f₁ p volume) (hG₂ : MemLp G₂ p volume)
    (hf₂ : MemLp f₂ p volume)
    (h₁ : IsWeakSolution a κ f₁ G₁ v₁) (h₂ : IsWeakSolution a κ f₂ G₂ v₂) :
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
`Lᵖ` has one: the data are limits in `Lᵖ` of simple functions in `L² ∩ Lᵖ`, by the estimate the
solutions with these data form a Cauchy sequence in `W^{1,p}(ℝ^{n+1})`, and the limit solves the
equation. -/
private theorem exists_forall_integral_eq_of_memLp_two (hp_top : p ≠ ⊤)
    (hκ : 0 < κ) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {C : ℝ≥0}
    (hest : ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
      MemLp G p volume → MemLp f p volume → IsWeakSolution a κ f G u →
      eLpNorm (W1p.gradient u : E → E) p volume +
          ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume))
    (hsolve : ∀ (G : E → E) (f : E → ℝ), MemLp G 2 volume → MemLp f 2 volume →
      MemLp G p volume → MemLp f p volume →
      ∃ v : W1p volume (⊤ : Opens E) p, IsWeakSolution a κ f G v)
    {G : E → E} {f : E → ℝ} (hG : MemLp G p volume) (hf : MemLp f p volume) :
    ∃ v : W1p volume (⊤ : Opens E) p, IsWeakSolution a κ f G v := by
  -- Simple functions in `L² ∩ Lᵖ` approximating the data in `Lᵖ`.
  obtain ⟨sG, hsG, hGl⟩ := hG.exists_seq_simpleFunc_memLp_tendsto_eLpNorm_sub hp_top
  obtain ⟨sf, hsf, hfl⟩ := hf.exists_seq_simpleFunc_memLp_tendsto_eLpNorm_sub hp_top
  set Gk : ℕ → E → E := fun k => sG k
  set fk : ℕ → E → ℝ := fun k => sf k
  have hGk (k : ℕ) : MemLp (Gk k) p volume := hsG k p
  have hfk (k : ℕ) : MemLp (fk k) p volume := hsf k p
  choose v hv using fun k => hsolve (Gk k) (fk k) (hsG k 2) (hsf k 2) (hGk k) (hfk k)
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


/-- For the element of `W^{1,q}(ℝ^{n+1})` given by a test function `φ`, the pairing identity
`∫ ⟨∇φ, a ∇u⟩ + ∫ κ u φ = ∫ f φ + ∫ ⟪G, ∇φ⟫` is the weak equation of `u` tested with `φ`. -/
private theorem integral_add_integral_eq_ofTestFunctionₗ_of_isWeakSolution {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {u : W1p volume (⊤ : Opens E) p} {G : E → E}
    {f : E → ℝ} (hu : IsWeakSolution a κ f G u) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ q φ) x)
          (W1p.gradient u x) ∂volume +
        ∫ x, κ * W1p.value u x * W1p.value (W1p.ofTestFunctionₗ volume ⊤ q φ) x ∂volume =
      ∫ x, f x * W1p.value (W1p.ofTestFunctionₗ volume ⊤ q φ) x ∂volume +
        ∫ x, ⟪G x, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ q φ) x⟫_ℝ ∂volume := by
  obtain ⟨hA, hB⟩ :=
    integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd u φ
  have h1 := W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := q) φ
  have h2 := W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := q) φ
  calc _ = ∫ x, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) ∂volume +
        ∫ x, κ * W1p.value u x * φ x ∂volume := by
        congr 1
        · exact integral_congr_ae (h2.mono fun x hx => by simp only [hx])
        · exact integral_congr_ae (h1.mono fun x hx => by simp only [hx])
    _ = ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume :=
        (integral_add hA hB).symm.trans (hu φ)
    _ = _ := by
        congr 1
        · exact integral_congr_ae (h1.mono fun x hx => by simp only [hx])
        · exact integral_congr_ae (h2.mono fun x hx => by simp only [hx])

/-- **Testing with a `W^{1,q}` function.** If `u ∈ W^{1,p}(ℝ^{n+1})` solves the shifted equation
with data `f, G ∈ Lᵖ`, its equation also holds against every `v ∈ W^{1,q}(ℝ^{n+1})`, for the
conjugate exponent `q < ∞`:

`∫ ⟨∇v, a ∇u⟩ + ∫ κ u v = ∫ f v + ∫ ⟪G, ∇v⟫`.

Both sides are continuous in `v` by Hölder's inequality, and they agree on the test functions,
which are dense in `W^{1,q}(ℝ^{n+1})`. -/
private theorem integral_add_integral_eq_of_isWeakSolution {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hq : q ≠ ⊤) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (ha : AEStronglyMeasurable a volume) {u : W1p volume (⊤ : Opens E) p} {G : E → E}
    {f : E → ℝ} (hG : MemLp G p volume) (hf : MemLp f p volume) (hu : IsWeakSolution a κ f G u)
    (v : W1p volume (⊤ : Opens E) q) :
    ∫ x, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂volume +
        ∫ x, κ * W1p.value u x * W1p.value v x ∂volume =
      ∫ x, f x * W1p.value v x ∂volume + ∫ x, ⟪G x, W1p.gradient v x⟫_ℝ ∂volume := by
  set μ := volume.restrict ((⊤ : Opens E) : Set E) with hμ
  have hκu : MemLp (fun x => κ * W1p.value u x) p μ := ((W1p.memLp_value u).const_mul κ).restrict _
  -- The left side is continuous in `v`: its gradient part pairs `∇v` with `aᵀ ∇u ∈ Lᵖ`.
  set F : E → E →L[ℝ] ℝ := fun x => matrixBilinearForm (a x)ᵀ (W1p.gradient u x)
  have hF : MemLp F p μ := by
    refine (Lp.memLp (W1p.gradient u)).of_le_mul (c := Lam)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((continuous_matrixBilinearForm.comp
          continuous_id.matrix_transpose).comp_aestronglyMeasurable ha.restrict).prodMk
            (Lp.aestronglyMeasurable _))) (ae_of_all _ fun x => ?_)
    exact ((matrixBilinearForm (a x)ᵀ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((norm_matrixBilinearForm_transpose (a x)).trans_le (hbd x)) (norm_nonneg _))
  let L := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ p q (hF.toLp F)
  have hΦ : Continuous fun w : W1p volume (⊤ : Opens E) q =>
      ∫ x, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂volume +
        ∫ x, κ * W1p.value u x * W1p.value w x ∂volume := by
    refine ((L.comp W1p.gradient).continuous.add
      ((hκu.innerLpCLM ℝ (q' := q)).comp W1p.value).continuous).congr fun w => ?_
    rw [Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      MemLp.innerLpCLM_apply, ContinuousLinearMap.lpPairing_eq_integral]
    have hFae : hF.toLp F =ᵐ[volume] F := by
      simpa only [hμ, Opens.coe_top, Measure.restrict_univ] using hF.coeFn_toLp
    simp only [hμ, Opens.coe_top, Measure.restrict_univ]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hFae] with x hx
      simp only [ContinuousLinearMap.id_apply, hx, F, matrixBilinearForm_transpose_apply]
    · exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [RCLike.inner_apply, conj_trivial]
        ring)
  let Ψ : W1p volume (⊤ : Opens E) q →L[ℝ] ℝ :=
    ((hf.restrict _).innerLpCLM ℝ (q' := q)).comp W1p.value +
      ((hG.restrict _).innerLpCLM ℝ (q' := q)).comp W1p.gradient
  have hΨ (w : W1p volume (⊤ : Opens E) q) : Ψ w =
      ∫ x, f x * W1p.value w x ∂volume + ∫ x, ⟪G x, W1p.gradient w x⟫_ℝ ∂volume := by
    simp only [Ψ, add_apply, ContinuousLinearMap.comp_apply, MemLp.innerLpCLM_apply,
      Opens.coe_top, Measure.restrict_univ]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [RCLike.inner_apply, conj_trivial]
      ring)
  rw [← hΨ]
  refine (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := q) hq).induction_on v
    (isClosed_eq hΦ Ψ.continuous) fun φ => ?_
  rw [hΨ]
  exact integral_add_integral_eq_ofTestFunctionₗ_of_isWeakSolution ha hbd hu φ

/-- **Reciprocity of the shifted equation and its adjoint, for conjugate exponents.** Let `p` and
`q` be finite Hölder conjugate exponents and let `a` be measurable and bounded, with
`‖⟨a(x) ·, ·⟩‖ ≤ Λ` for every `x`; no ellipticity is needed. Let
`u ∈ W^{1,p}(ℝ^{n+1})` solve `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` weakly with `f, G ∈ Lᵖ`, and let
`w ∈ W^{1,q}(ℝ^{n+1})` solve the adjoint equation `-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) + κ w = g - div H` weakly with
`g, H ∈ L^q`. Then

`∫ g u + ∫ ⟪H, ∇u⟫ = ∫ f w + ∫ ⟪G, ∇w⟫`.

Neither solution need have finite energy; compare
`TauCeti.PDE.integral_mul_add_integral_inner_eq_of_forall_transpose`, where both do. An adjoint
solution in `H¹(ℝ^{n+1})` with value and gradient in `L^q` is one in `W^{1,q}(ℝ^{n+1})`
(`TauCeti.PDE.exists_w1p_forall_integral_eq`). -/
theorem integral_mul_add_integral_inner_eq_of_forall_transpose_of_w1p {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (ha : AEStronglyMeasurable a volume)
    {u : W1p volume (⊤ : Opens E) p} {G H : E → E} {f g : E → ℝ} (hG : MemLp G p volume)
    (hf : MemLp f p volume) (hH : MemLp H q volume) (hg : MemLp g q volume)
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient u x) + κ * W1p.value u x * φ x) ∂volume =
      ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume)
    {w : W1p volume (⊤ : Opens E) q}
    (hw : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm ((a x)ᵀ) (∇ (φ : E → ℝ) x)
        (W1p.gradient w x) + κ * W1p.value w x * φ x) ∂volume =
      ∫ x, g x * φ x ∂volume + ∫ x, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) :
    ∫ x, g x * W1p.value u x ∂volume + ∫ x, ⟪H x, W1p.gradient u x⟫_ℝ ∂volume =
      ∫ x, f x * W1p.value w x ∂volume + ∫ x, ⟪G x, W1p.gradient w x⟫_ℝ ∂volume := by
  -- Testing each equation with the other solution.
  rw [← integral_add_integral_eq_of_isWeakSolution hq_top hbd ha hG hf hu w,
    ← integral_add_integral_eq_of_isWeakSolution (p := q) hp_top
      (fun x => (norm_matrixBilinearForm_transpose (a x)).trans_le (hbd x))
      ((continuous_id.matrix_transpose).comp_aestronglyMeasurable ha) hH hg hw u]
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun x => matrixBilinearForm_transpose_apply _ _ _)
  · exact integral_congr_ae (ae_of_all _ fun x => by ring)

end WeakEquation

section Estimate

/-- **The Sobolev inequality on a ball, in Krylov's norms.** Let `1 ≤ q ≤ s < ∞` with
`d = 1/q - 1/s < 1/(n + 1)`, and let `κ ≥ 16 / R²`. If `w ∈ H¹(ℝ^{n+1})` has value and gradient in
`L^q`, then on `B = B(x₀, R)`

`‖w‖_{Lˢ(B)} ≤ (K + 1) R |B|^(-d) (‖∇w‖_{L^q} + √κ ‖w‖_{L^q})`,

with the Sobolev–Poincaré constant `K`. The bound on `κ` gives `1 ≤ R √κ`, so that the zero-order
term of the Sobolev inequality is absorbed by the shift. -/
private theorem eLpNorm_value_ball_le_of_shift {q s : ℝ≥0∞} [Fact (1 ≤ q)] (hqs : q ≤ s)
    (hs_top : s ≠ ⊤) {d : ℝ} (hd : q.toReal⁻¹ - s.toReal⁻¹ = d) (hdn : d < ((n : ℝ) + 1)⁻¹)
    {w : W1p volume (⊤ : Opens E) 2} (hg : MemLp (W1p.gradient w : E → E) q volume)
    (hv : MemLp (W1p.value w : E → ℝ) q volume) {x₀ : E} {R κ : ℝ} (hR : 0 < R)
    (hκ : 16 / R ^ 2 ≤ κ) :
    eLpNorm (W1p.value w : E → ℝ) s (volume.restrict (ball x₀ R)) ≤
      ((sobolevPoincareConst (n + 1) d).toNNReal + 1 : ℝ≥0) *
        (ENNReal.ofReal R * volume (ball x₀ R) ^ (-d)) *
          (eLpNorm (W1p.gradient w : E → E) q volume +
            ENNReal.ofReal √κ * eLpNorm (W1p.value w : E → ℝ) q volume) := by
  set K := (sobolevPoincareConst (n + 1) d).toNNReal
  -- The Sobolev inequality, for `w` as an element of `W^{1,q}`.
  obtain ⟨w', hv', hg'⟩ := W1p.exists_value_gradient_ae_eq_of_memLp (p := q) w
    (by simpa using hv) (by simpa using hg)
  simp only [Opens.coe_top, Measure.restrict_univ] at hv' hg'
  have hS := W1p.eLpNorm_value_le_of_ball_subset (s := s.toNNReal) (δ := d)
    (ne_top_of_le_ne_top hs_top hqs) le_rfl (by rwa [ENNReal.coe_toNNReal hs_top])
    (by rwa [ENNReal.coe_toNNReal_eq_toReal]) (by simpa using hdn) hR
    (subset_univ (ball x₀ R)) w'
  rw [ENNReal.coe_toNNReal hs_top, eLpNorm_congr_ae (ae_restrict_of_ae hv'),
    eLpNorm_congr_ae (ae_restrict_of_ae hg'), eLpNorm_congr_ae (ae_restrict_of_ae hv'),
    finrank_euclideanSpace_fin, ENNReal.ofReal_mul' hR.le] at hS
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R * ENNReal.ofReal √κ := by
    rw [← ENNReal.ofReal_mul hR.le, ENNReal.one_le_ofReal]
    have h4 : 4 / R ≤ √κ := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact hκ)
    calc (1 : ℝ) ≤ R * (4 / R) := by field_simp; norm_num
      _ ≤ R * √κ := by gcongr
  set A := eLpNorm (W1p.gradient w : E → E) q volume
  set B := eLpNorm (W1p.value w : E → ℝ) q volume
  set ρ := ENNReal.ofReal R
  set σ := ENNReal.ofReal √κ
  calc _ ≤ volume (ball x₀ R) ^ (-d) * (K * ρ * A + ρ * σ * B) := by
        refine hS.trans ?_
        gcongr
        · exact (ENNReal.ofNNReal_toNNReal _).ge
        · exact eLpNorm_mono_measure _ Measure.restrict_le_self
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
            (le_mul_of_one_le_left zero_le hone)
    _ ≤ volume (ball x₀ R) ^ (-d) * (K * ρ * A + ρ * σ * B + (ρ * A + K * ρ * σ * B)) :=
        mul_le_mul_right le_self_add _
    _ = _ := by
        push_cast
        ring

/-- **The adjoint solutions.** Let `1 < p ≤ r < ∞` with `1/p - 1/r < 1/(n + 1)`, and let `p'` and
`r'` be the conjugate exponents, so `r' ≤ p'`. For bounded data `g`, `H` in every `Lˢ`, the adjoint
problem `-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) + κ w = g - div H` has a solution `w ∈ H¹(ℝ^{n+1})` whose value and
gradient lie in `L^{p'}`, and which is bounded in Krylov's norms at the exponent `r'`, with
`D = ‖H‖_{L^{r'}} + κ^{-1/2} ‖g‖_{L^{r'}}`, by `C D`. On a ball `B` of radius `R ≤ r₀` with
`κ ≥ 16 / R²` its `L^{p'}` norm is at most `C R |B|^(1/r - 1/p) D`, by the Sobolev inequality. -/
private theorem exists_adjoint_solution {p r : ℝ≥0∞} (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ R : ℝ} (x₀ : E), 0 < R → R ≤ r₀ →
        16 / R ^ 2 ≤ κ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (g : E → ℝ) (H : E → E), (∀ s : ℝ≥0∞, MemLp g s volume) →
          (∀ s : ℝ≥0∞, MemLp H s volume) →
          ∃ w : W1p volume (⊤ : Opens E) 2,
            (∀ φ : 𝓓((⊤ : Opens E), ℝ),
              energyFormH1 (fun x => (a x)ᵀ) 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
                ∫ x, g x * φ x ∂volume + ∫ x, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
            MemLp (W1p.gradient w : E → E) p.conjExponent volume ∧
            MemLp (W1p.value w : E → ℝ) p.conjExponent volume ∧
            eLpNorm (W1p.gradient w : E → E) r.conjExponent volume +
                ENNReal.ofReal √κ * eLpNorm (W1p.value w : E → ℝ) r.conjExponent volume ≤
              C * (eLpNorm H r.conjExponent volume +
                ENNReal.ofReal (√κ)⁻¹ * eLpNorm g r.conjExponent volume) ∧
            eLpNorm (W1p.value w : E → ℝ) p.conjExponent (volume.restrict (ball x₀ R)) ≤
              C * (ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹)) *
                (eLpNorm H r.conjExponent volume +
                  ENNReal.ofReal (√κ)⁻¹ * eLpNorm g r.conjExponent volume) := by
  have hr : 1 < r := hp.trans_le hpr
  have hp't : p.conjExponent ≠ ⊤ := ENNReal.conjExponent_ne_top hp
  have : Fact (1 ≤ r.conjExponent) := ⟨(ENNReal.one_lt_conjExponent hr_top).le⟩
  have hd : r.conjExponent.toReal⁻¹ - p.conjExponent.toReal⁻¹ = p.toReal⁻¹ - r.toReal⁻¹ := by
    rw [ENNReal.inv_toReal_conjExponent hr.le, ENNReal.inv_toReal_conjExponent hp.le]
    ring
  obtain ⟨C, δ₁, hδ₁, hK₁⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n)
      (ENNReal.one_lt_conjExponent hr_top) (ENNReal.conjExponent_ne_top hr) lam Lam
  obtain ⟨_, δ₂, hδ₂, hK₂⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n)
      (ENNReal.one_lt_conjExponent (ne_top_of_le_ne_top hr_top hpr)) hp't lam Lam
  set K := (sobolevPoincareConst (n + 1) (p.toReal⁻¹ - r.toReal⁻¹)).toNNReal
  refine ⟨(K + 1) * C, min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {a r₀ κ R} x₀ hR hRr₀ hκ ham hell hη g H hg hH => ?_⟩
  have hr₀ : 0 < r₀ := hR.trans_le hRr₀
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / R ^ 2).trans_le hκ
  have hκ' : 16 / r₀ ^ 2 ≤ κ := le_trans (by gcongr) hκ
  have haT : AEStronglyMeasurable (fun x => (a x)ᵀ) volume :=
    (continuous_id.matrix_transpose).comp_aestronglyMeasurable ham
  have hηT : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)ᵀ) volume r₀ ≤
      ENNReal.ofReal (min δ₁ δ₂) := (vmoModulus_toEuclideanCLM_transpose r₀).trans_le hη
  obtain ⟨w, hw, -⟩ :=
    hell.transpose.existsUnique_forall_energyFormH1_eq_of_pos haT hκ0 (hH 2) (hg 2)
  obtain ⟨hgr, hvr, hB⟩ := hK₁ hr₀ hκ' haT hell.transpose
    (hηT.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) w H g (hH 2) (hg 2) (hH _) (hg _) hw
  obtain ⟨hgp, hvp, -⟩ := hK₂ hr₀ hκ' haT hell.transpose
    (hηT.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) w H g (hH 2) (hg 2) (hH _) (hg _) hw
  have h1K : (C : ℝ≥0∞) ≤ ((K + 1) * C : ℝ≥0) := by
    exact_mod_cast le_mul_of_one_le_left zero_le le_add_self
  refine ⟨w, hw, hgp, hvp, hB.trans (by gcongr), ?_⟩
  refine (eLpNorm_value_ball_le_of_shift (ENNReal.conjExponent_le_conjExponent hpr) hp't hd hgap
    hgr hvr hR hκ).trans ((mul_le_mul_right hB _).trans_eq ?_)
  rw [neg_sub]
  push_cast
  ring

/-- **Gain of integrability for the shifted equation on the whole space.** Let `1 < p ≤ r < ∞` with
`1/p - 1/r < 1/(n + 1)`, and let `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on
`n`, `p`, `r`, `λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix
on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO modulus
at the radius `r₀` is at most `δ`, let `0 < R ≤ r₀` and let `κ ≥ 16 / R²`. If
`u ∈ W^{1,p}(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f₁ + f₂ - div G`

weakly, with `f₁, f₂, G ∈ Lᵖ` and `f₂ = 0` off `B = B(x₀, R)`, then

`‖∇u‖_{Lʳ} + √κ ‖u‖_{Lʳ} ≤ C (‖G‖_{Lʳ} + κ^{-1/2} ‖f₁‖_{Lʳ} + R |B|^(1/r - 1/p) ‖f₂‖_{Lᵖ})`.

The norm of the datum `f₂` is taken in the space `Lᵖ` of the solution, and the other two in `Lʳ`. In
particular, for `f₂ = 0` a `W^{1,p}` solution with data in `Lᵖ ∩ Lʳ` is one in `W^{1,r}`. -/
theorem exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ R : ℝ} {x₀ : E}, 0 < R → R ≤ r₀ →
        16 / R ^ 2 ≤ κ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f₁ f₂ : E → ℝ), MemLp G p volume →
          MemLp f₁ p volume → MemLp f₂ p volume → (∀ x ∉ ball x₀ R, f₂ x = 0) →
          (∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient u x) + κ * W1p.value u x * φ x) ∂volume =
            ∫ x, (f₁ x + f₂ x) * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
          eLpNorm (W1p.gradient u : E → E) r volume +
              ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) r volume ≤
            C * (eLpNorm G r volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f₁ r volume +
              ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm f₂ p volume) := by
  obtain ⟨C, δ, hδ, hadj⟩ := exists_adjoint_solution (n := n) hp hpr hr_top hgap lam Lam
  refine ⟨2 * C, δ, hδ,
    fun {a r₀ κ R x₀} hR hRr₀ hκ ham hell hη u G f₁ f₂ hG hf₁ hf₂ hsupp hu => ?_⟩
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / R ^ 2).trans_le hκ
  have : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  have : r.HolderConjugate r.conjExponent := .conjExponent (hp.le.trans hpr)
  set V := ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹)
  set A := eLpNorm G r volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f₁ r volume
  refine (eLpNorm_add_sqrt_mul_eLpNorm_le_of_forall_enorm_integral_le (q := r.conjExponent)
    (N := C * (A + V * eLpNorm f₂ p volume)) hκ0 (W1p.memLp_value u).aestronglyMeasurable
    (W1p.memLp_gradient u).aestronglyMeasurable fun g H hg hH => ?_).trans_eq
      (by push_cast; ring)
  obtain ⟨w, hw, hgw, hvw, hB, hBR⟩ := hadj x₀ hR hRr₀ hκ ham hell hη g H hg hH
  set D := eLpNorm H r.conjExponent volume + ENNReal.ofReal (√κ)⁻¹ *
    eLpNorm g r.conjExponent volume
  -- Reciprocity with the adjoint solution in `W^{1,p'}`, and the two parts of the scalar datum.
  have : Fact (1 ≤ p.conjExponent) :=
    ⟨(ENNReal.one_lt_conjExponent (ne_top_of_le_ne_top hr_top hpr)).le⟩
  obtain ⟨w', hv1, hv2, hw'⟩ := exists_w1p_forall_integral_eq hgw hvw hw
  have e₁ : ∫ x, (f₁ + f₂) x * W1p.value w' x = ∫ x, (f₁ + f₂) x * W1p.value w x :=
    integral_congr_ae (hv1.mono fun x hx => by simp only [hx])
  have e₂ : ∫ x, ⟪G x, W1p.gradient w' x⟫_ℝ = ∫ x, ⟪G x, W1p.gradient w x⟫_ℝ :=
    integral_congr_ae (hv2.mono fun x hx => by simp only [hx])
  rw [integral_mul_add_integral_inner_eq_of_forall_transpose_of_w1p (ne_top_of_le_ne_top hr_top hpr)
    (ENNReal.conjExponent_ne_top hp) (fun x => hell.opNorm_matrixBilinearForm_le (mem_univ x))
    ham hG (hf₁.add hf₂) (hH _) (hg _) hu hw', e₁, e₂]
  have hsplit : ∫ x, (f₁ + f₂) x * W1p.value w x =
      (∫ x, f₁ x * W1p.value w x) + ∫ x in ball x₀ R, f₂ x * W1p.value w x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hsupp x hx, zero_mul],
      ← integral_add (f := fun x => f₁ x * W1p.value w x) (hf₁.integrable_mul hvw)
        (g := fun x => f₂ x * W1p.value w x) (hf₂.integrable_mul hvw)]
    simp only [Pi.add_apply, add_mul]
  rw [hsplit, add_right_comm]
  refine (eNorm_add_le _ _).trans ?_
  calc _ ≤ A * (C * D) + eLpNorm f₂ p volume * (C * V * D) := by
        refine add_le_add (enorm_integral_mul_add_integral_inner_le_of_shift hκ0 hB)
          ((enorm_integral_mul_le (p := p) (q := p.conjExponent)).trans ?_)
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by ring


/-- **Krylov's estimate for `W^{1,p}` solutions, `1 < p < ∞`, by duality.** Let `1 < p < ∞` and
`0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, such
that, for `a` measurable, uniformly elliptic with constants `λ, Λ` and of VMO modulus at most `δ`
at a scale `r₀ > 0`, and for `κ ≥ 16 / r₀²`, every weak solution `u ∈ W^{1,p}(ℝ^{n+1})` with data
`f, G ∈ Lᵖ` satisfies `‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

This is the case `r = p`, `R = r₀` and `f₂ = 0` of
`TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le`. -/
private theorem exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_w1p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ : ℝ}, 0 < r₀ → 16 / r₀ ^ 2 ≤ κ →
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f : E → ℝ),
          MemLp G p volume → MemLp f p volume → IsWeakSolution a κ f G u →
          eLpNorm (W1p.gradient u : E → E) p volume +
              ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) p volume ≤
            C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, hgain⟩ :=
    exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le (n := n) hp
      le_rfl hp_top (by rw [sub_self]; positivity) lam Lam
  refine ⟨C, δ, hδ, fun {a r₀ κ} hr₀ hκ ham hell hη u G f hG hf hu => ?_⟩
  refine (hgain (x₀ := 0) hr₀ le_rfl hκ ham hell hη u G f 0 hG hf MemLp.zero (fun _ _ => rfl)
    fun φ => by simpa using hu φ).trans_eq ?_
  simp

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
  obtain ⟨c, ψ, hψ, hψc, hψ01, hψg, hev⟩ := exists_seq_contDiff_cutoff_eventually_eq_one («E» := E)
  refine ⟨2 * C, δ, hδ, fun {a r₀ κ} hr₀ hκ ham hell hsa u G f hG hf hu => ?_⟩
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    hell.opNorm_matrixBilinearForm_le (mem_univ x)
  have hb (k : ℕ) := eLpNorm_cutoff_le hp.le ham hbd (hest hr₀ hκ ham hell hsa) hG hf hu
    (hψ k) (hψc k) (fun x => abs_le.2 ⟨by linarith [(hψ01 k x).1], (hψ01 k x).2⟩) (hψg k)
  have hum := W1p.memLp_value u
  have hgm := W1p.memLp_gradient u
  -- The error term of the cutoff estimates, independent of the cutoff.
  let K := C * (ENNReal.ofReal Lam * eLpNorm (W1p.value u : E → ℝ) p volume +
      ENNReal.ofReal (√κ)⁻¹ * (eLpNorm G p volume +
        ENNReal.ofReal Lam * eLpNorm (W1p.gradient u : E → E) p volume)) +
      eLpNorm (W1p.value u : E → ℝ) p volume
  have hK : K ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hum.eLpNorm_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hG.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgm.eLpNorm_ne_top⟩)⟩),
      hum.eLpNorm_ne_top⟩
  -- Letting the cutoffs exhaust the space, by Fatou's lemma.
  have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (c / (k + 1)) * K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop))) (Or.inr hK)
  have h1 := eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add (g := (W1p.gradient u : E → E))
    (Φ := fun k x => ψ k x • W1p.gradient u x)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [hev x] with k hk using by simp [hk])) hε (.of_forall fun k => (hb k).1)
  have h2 := eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add (g := √κ • (W1p.value u : E → ℝ))
    (Φ := fun k => √κ • fun x => ψ k x * W1p.value u x)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [hev x] with k hk using by simp [hk])) hε (.of_forall fun k => by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.sqrt_nonneg κ)]
      exact (hb k).2)
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.sqrt_nonneg κ)] at h2
  calc _ ≤ C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) +
        C * (eLpNorm G p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f p volume) := add_le_add h1 h2
    _ = _ := by
      push_cast
      ring

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of small
mean oscillation and data in `Lᵖ`.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not
necessarily symmetric, whose VMO modulus at a scale `r₀ > 0` is at most `δ`, and let
`κ ≥ 16 / r₀²`. For all `f, G ∈ Lᵖ` the equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

has exactly one weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in
`W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

This is N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Theorem 2.8. For
data also in `L²` the solution is the `H¹` solution of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_pos`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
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
    exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_w1p (n := n) hp
      hp_top lam Lam
  obtain ⟨_, δ₂, hδ₂, hreg⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n) hp
      hp_top lam Lam
  refine ⟨C, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {a r₀ κ} hr₀ hκ ham hell hη G f hG hf => ?_⟩
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / r₀ ^ 2).trans_le hκ
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    hell.opNorm_matrixBilinearForm_le (mem_univ x)
  have hest := fun (u : W1p volume (⊤ : Opens E) p) G f hG hf hu =>
    hA hr₀ hκ ham hell (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) u G f hG hf hu
  -- Data in `L² ∩ Lᵖ`: the `H¹` solution lies in `W^{1,p}`.
  have hsolve (G : E → E) (f : E → ℝ) (hG2 : MemLp G 2 volume) (hf2 : MemLp f 2 volume)
      (hGp : MemLp G p volume) (hfp : MemLp f p volume) :
      ∃ v : W1p volume (⊤ : Opens E) p, IsWeakSolution a κ f G v := by
    obtain ⟨u, hu, -⟩ := hell.existsUnique_forall_energyFormH1_eq_of_pos ham hκ0 hG2 hf2
    obtain ⟨hgp, hvp, -⟩ := hreg hr₀ hκ ham hell
      (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) u G f hG2 hf2 hGp hfp hu
    obtain ⟨v, -, -, hv⟩ := exists_w1p_forall_integral_eq hgp hvp hu
    exact ⟨v, hv⟩
  refine ⟨?_, fun u hu => hest u G f hG hf hu⟩
  obtain ⟨v, hv⟩ := exists_forall_integral_eq_of_memLp_two hp_top hκ0 ham hbd hest hsolve hG hf
  refine ⟨v, hv, fun w hw => dist_le_zero.1 ?_⟩
  simpa using dist_le_of_forall_integral_eq hκ0 ham hbd hest hG hf hG hf hw hv

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of vanishing
mean oscillation and data in `Lᵖ`.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose
operators `a(x)` have vanishing mean oscillation. Then there is a threshold `κ₀ > 0` such that for
every `κ ≥ κ₀` and all `f, G ∈ Lᵖ` the equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` has exactly one
weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in `W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + √κ ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} + κ^{-1/2} ‖f‖_{Lᵖ})`.

The threshold `κ₀` depends on `a` only through its VMO modulus; see
`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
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

section Normalized

/-! ### Normalizing the ellipticity constant

Dividing the coefficients `a`, the shift `κ` and the data `f`, `G` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` by `λ > 0` does not change the weak solutions. It turns the
ellipticity constants `λ`, `Λ` into `1`, `Λ / λ`, the VMO modulus `η_a` into `η_a / λ` and the
shift into `κ / λ`. So Krylov's theorem holds with constants and an oscillation threshold depending
on `λ` and `Λ` only through a bound for `Λ / λ`, once the data, the shift and the VMO modulus are
measured relative to `λ`. -/

/-- Multiplying the coefficients, the shift and the data of `-∂ᵢ(aⁱʲ ∂ⱼv) + κ v = f - div G` by
`c ≠ 0` does not change its weak solutions. -/
private theorem isWeakSolution_smul_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {κ : ℝ} {f : E → ℝ} {G : E → E}
    {v : W1p volume (⊤ : Opens E) p} {c : ℝ} (hc : c ≠ 0) :
    IsWeakSolution (c • a) (c * κ) (c • f) (c • G) v ↔ IsWeakSolution a κ f G v := by
  refine forall_congr' fun φ => ?_
  have hL : ∫ x, (matrixBilinearForm ((c • a) x) (∇ (φ : E → ℝ) x) (W1p.gradient v x) +
      c * κ * W1p.value v x * φ x) ∂volume = c * ∫ x, (matrixBilinearForm (a x)
        (∇ (φ : E → ℝ) x) (W1p.gradient v x) + κ * W1p.value v x * φ x) ∂volume := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [Pi.smul_apply, matrixBilinearForm_smul_apply]
    ring
  have hR : ∫ x, (c • f) x * φ x ∂volume + ∫ x, ⟪(c • G) x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume =
      c * (∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) := by
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
      mul_add]
  rw [hL, hR, mul_right_inj' hc]

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of small
mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞`. There are constants
`C` and `δ > 0`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`,
with the following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose VMO modulus at a
scale `r₀ > 0` is at most `λ δ`, and let `κ ≥ 16 λ / r₀²`. For all `f, G ∈ Lᵖ` the equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

has exactly one weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in
`W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

Dividing `a`, `κ`, `f` and `G` by `λ` changes neither the weak solutions nor the two sides of the
estimate, and normalizes the ellipticity constants to `1` and `Λ / λ`; compare
`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`, whose constants
depend on `λ` and `Λ` separately. The factor `λ` cannot be dropped from the data: for `a = λ I` the
solution with data `(f, G)` is that of `-Δu + (κ / λ) u = (f - div G) / λ`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ lam Lam : ℝ}, 0 < r₀ →
        16 * lam / r₀ ^ 2 ≤ κ →
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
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
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ κ lam Lam} hr₀ hκ ham hell hratio hη G f hG hf => ?_⟩
  have hlam := hell.pos
  have hlam' : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
  -- The equation divided by `λ`, with shift `κ / λ ≥ 16 / r₀²`.
  have hκ' : 16 / r₀ ^ 2 ≤ lam⁻¹ * κ := by
    rwa [inv_mul_eq_div, le_div_iff₀ hlam, div_mul_eq_mul_div]
  obtain ⟨hex, hest⟩ := h hr₀ hκ' (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (by
      simp only [Pi.smul_apply, map_smul]
      exact vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le)))
    (lam⁻¹ • G) (lam⁻¹ • f) (hG.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
  refine ⟨(existsUnique_congr fun u => isWeakSolution_smul_iff hlam').1 hex, fun u hu => ?_⟩
  have key := hest u ((isWeakSolution_smul_iff hlam').2 hu)
  rwa [eLpNorm_inv_smul_add_mul_eLpNorm_inv_smul_eq hlam, ← div_eq_inv_mul] at key

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.** Let `1 < p < ∞`. There is a constant
`C`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the
following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose operators `a(x)` have vanishing mean
oscillation. Then there is a threshold `κ₀ > 0` such that for every `κ ≥ κ₀` and all `f, G ∈ Lᵖ`
the equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` has exactly one weak solution
`u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in `W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

The threshold `κ₀` depends on `a` only through `λ` and its VMO modulus; see
`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO_of_le_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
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
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul (n := n) hp hp_top
      ratio
  refine ⟨C, fun {a lam Lam} hvmo hell hratio => ?_⟩
  have hlam := hell.pos
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r, hr, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
  refine ⟨16 * lam / r ^ 2, by positivity, fun {κ} hκ => ?_⟩
  exact hmain hr hκ (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hbmo.locallyIntegrable.aestronglyMeasurable) hell hratio hηr

end Normalized

end PDE

end TauCeti
