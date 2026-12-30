/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
public import TauCeti.Analysis.Sobolev.BesselPotential.ExponentInterpolation
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.UMD
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Gaussian
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.Sobolev.BesselPotential.ImaginaryOrder
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Complex interpolation of Bessel-potential spaces of different orders

Let `E` be a finite-dimensional real inner product space, `F` a complex UMD space and
`H^{s,p} = H^{s,p}(E, F)` Mathlib's Bessel-potential spaces. For real orders `s₀`, `s₁`, exponents
`1 < p₀, p₁ < ∞` and `0 < θ < 1`, this file proves that Calderón's complex interpolation space of
the couple `(H^{s₀,p₀}, H^{s₁,p₁})` is again a Bessel-potential space, with equivalent norms:

`[H^{s₀,p₀}, H^{s₁,p₁}]_θ = H^{s_θ,p_θ}`, `s_θ = (1 - θ) s₀ + θ s₁`,
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`

(`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodContinuousLinearEquiv`). The
isomorphism keeps the underlying tempered distribution. For `s₀ = s₁` this is
`TauCeti.CompatibleCouple.besselPotentialSpaceOfOrderComplexMethodEquiv`, and for Hilbert targets
with `p₀ = p₁ = 2` it is `TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`.
Both identifications are isometric.

## The argument

Both inclusions are instances of Stein's interpolation theorem for the analytic family of Bessel
potentials `J^{λ(z)}`, `λ(z) = (1 - z) λ₀ + z λ₁`, between the couples
`(H^{a₀,p₀}, H^{a₁,p₁})` and `(H^{b₀,p₀}, H^{b₁,p₁})` with `λⱼ = aⱼ - bⱼ`
(`TauCeti.CompatibleCouple.exists_besselPotentialSpace_complexMethod_map`): the inclusion
`[H^{s₀,p₀}, H^{s₁,p₁}]_θ ⊆ J^{-s_θ} [L^{p₀}, L^{p₁}]_θ` is the case `a = s`, `b = 0`, and the
reverse inclusion the case `a = 0`, `b = s`. Calderón's identity
`[H^{0,p₀}, H^{0,p₁}]_θ = H^{0,p_θ}` and the isometry `J^{s_θ} : H^{s_θ,p_θ} ≃ H^{0,p_θ}` finish
the proof.

To interpolate along `J^{λ(z)}`, the family is applied to elementary admissible functions
`G z = exp (δ z² + ω z) x` with `x ∈ H^{a₀,p₀} ∩ H^{a₁,p₁}`, which are dense among all admissible
functions (Calderón's density lemma, applied through
`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_map_of_forall_elementaryStripTraces`). If
`λ₀ ≤ λ₁`, the function `z ↦ J^{λ(z)} x` is computed from the component of `x` in `H^{a₁,p₁}` as
`J^{-b₁} J^{λ(z) - λ₁} J^{a₁} x`, where `re (λ(z) - λ₁) = (1 - re z) (λ₀ - λ₁) ≤ 0` on the strip,
so that `J^{λ(z) - λ₁}` is the analytic family of
`TauCeti.exists_besselPotential_analyticFamily_of_beta_ne_top` on `Lᵖ`. If `λ₀ ≥ λ₁`, use the
component in `H^{a₀,p₀}`. On the boundary lines `re z = j` the family is `J^{λⱼ}` followed by the
imaginary power `J^{i t (λ₁ - λ₀)}`, whose norm grows at most polynomially in `t`.
The Gaussian factor `exp ((z - θ)²)` absorbs this growth, so the norms are equivalent.

## Main declarations

* `TauCeti.CompatibleCouple.exists_besselPotentialSpace_complexMethod_map`: Stein interpolation
  of the Bessel potentials between Bessel-potential couples.
* `TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodContinuousLinearEquiv`: the
  isomorphism `[H^{s₀,p₀}, H^{s₁,p₁}]_θ ≃L[ℂ] H^{s_θ,p_θ}`, with
  `TauCeti.CompatibleCouple.toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply`.

The following applications concern Hilbert targets.

* `TemperedDistribution.MemSobolev.map_of_memSobolev_of_memSobolev`: a continuous linear map of
  tempered distributions that maps `H^{s₀,p₀}` into `H^{t₀,q₀}` and `H^{s₁,p₁}` into `H^{t₁,q₁}`
  maps `H^{s_θ,p_θ}` into `H^{t_θ,q_θ}`.
* `TemperedDistribution.MemSobolev.map_of_forall_intCast`: a continuous linear map of tempered
  distributions that maps `H^{k,p}` into `H^{k,q}` for every integer `k` with `|k| ≤ ⌈|s|⌉` maps
  `H^{s,p}` into `H^{s,q}`.
* `BesselPotentialSpace.exists_norm_inclusion_le_mul_norm_inclusion_rpow_mul_norm_rpow`: the
  interpolation inequality `‖u‖_{H^{t,p}} ≤ C ‖u‖_{H^{r,p}} ^ (1 - θ) ‖u‖_{H^{s,p}} ^ θ` for
  `t = (1 - θ) r + θ s`; for `p = 2` it holds with `C = 1`
  (`BesselPotentialSpace.norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.6 (Seeley interpolation on UMD spaces).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 4.2.2, Lemma 4.2.3 and Theorem 6.4.5 (7).
* E. M. Stein, *Interpolation of linear operators*, Trans. Amer. Math. Soc. 83 (1956), 482–492.
* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland,
  1978, §2.4.2, Theorem 1.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology TemperedDistribution Complex
open Complex.HadamardThreeLines
open TauCeti.Complex.HadamardThreeLines (stripGaussian stripGaussian_self norm_stripGaussian
  differentiable_stripGaussian)
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace BoundedContinuousFunction ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section UMDTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

namespace TauCeti

namespace CompatibleCouple

open BesselPotentialSpace

/-! ### Preliminaries -/

section Preliminaries

/-- The operator `J^{-b} J^w J^a : H^{a,q} → H^{b,q}` for `re w ≤ 0`, used both on the boundary
lines and inside the strip. Its distribution is `J^{a - b + w} u`. -/
private def shiftedFamily {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (hF : UMD.beta ℝ F q ≠ ∞) (a b : ℝ) (w : ℂ) : H^{a, q}(E, F) →L[ℂ] H^{b, q}(E, F) :=
  ((toLpₗᵢ E F b q).symm : Lp F q (volume : Measure E) →L[ℂ] H^{b, q}(E, F)) ∘L
    (exists_besselPotential_analyticFamily_of_beta_ne_top (E := E) hq hq_top hF).choose w ∘L
      (toLpₗᵢ E F a q : H^{a, q}(E, F) →L[ℂ] Lp F q (volume : Measure E))

private theorem toDistr_shiftedFamily {q : ℝ≥0∞} [Fact (1 ≤ q)] {hq : 1 < q} {hq_top : q ≠ ∞}
    {hF : UMD.beta ℝ F q ≠ ∞} {a b : ℝ} {w : ℂ} (hw : w.re ≤ 0) (u : H^{a, q}(E, F)) :
    (shiftedFamily hq hq_top hF a b w u).toDistr =
      fourierMultiplierCLM F (japaneseBracketCpow (a + w - b)) u.toDistr := by
  obtain ⟨_, hJ, -, -⟩ :=
    (exists_besselPotential_analyticFamily_of_beta_ne_top (E := E) hq hq_top hF).choose_spec
  simp only [shiftedFamily, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    toLpₗᵢ_symm_apply, toLpₗᵢ_apply, hJ w hw,
    ← u.bessel_toDistr_eq_toLp, besselPotential_eq_fourierMultiplierCLM_japaneseBracketCpow,
    fourierMultiplierCLM_japaneseBracketCpow_fourierMultiplierCLM_japaneseBracketCpow,
    ofReal_neg, sub_eq_add_neg]

/-- Strong continuity and holomorphy of the family between two fixed orders. -/
private theorem continuousOn_and_differentiableOn_shiftedFamily_apply {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) (hF : UMD.beta ℝ F q ≠ ∞)
    (a b : ℝ) (u : H^{a, q}(E, F)) :
    ContinuousOn (fun w ↦ shiftedFamily hq hq_top hF a b w u) {w | w.re ≤ 0} ∧
      DifferentiableOn ℂ (fun w ↦ shiftedFamily hq hq_top hF a b w u) {w | w.re < 0} := by
  obtain ⟨_, -, hJ, -⟩ :=
    (exists_besselPotential_analyticFamily_of_beta_ne_top (E := E) hq hq_top hF).choose_spec
  let L := (toLpₗᵢ E F b q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hc, hd⟩ := hJ (toLpₗᵢ E F a q u)
  exact ⟨L.continuous.comp_continuousOn hc, L.differentiable.comp_differentiableOn hd⟩

/-- Gaussian damping absorbs the growth in the imaginary part, uniformly in the real shift
`c` wherever the translated order is in the closed left half-plane. -/
private theorem exists_norm_stripGaussian_smul_shiftedFamily_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) (hF : UMD.beta ℝ F q ≠ ∞) (a b κ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ K : ℝ≥0, ∀ z ∈ verticalClosedStrip 0 1, ∀ c : ℝ, (z.re - c) * κ ≤ 0 →
      ‖stripGaussian 1 θ z • (shiftedFamily hq hq_top hF a b ((z - c) * κ) :
        H^{a, q}(E, F) →L[ℂ] H^{b, q}(E, F))‖ ≤ K := by
  obtain ⟨C, -, -, hC⟩ :=
    (exists_besselPotential_analyticFamily_of_beta_ne_top (E := E) hq hq_top hF).choose_spec
  set N := finrank ℝ E
  let K := Real.exp 1 * (C * ((1 + |κ|) ^ N *
    (N.factorial / (1 / 2 : ℝ) ^ N * Real.exp 1)))
  refine ⟨⟨K, by unfold K; positivity⟩, fun z hz c hc ↦ ?_⟩
  have hg : ‖stripGaussian 1 θ z‖ ≤ Real.exp 1 * Real.exp (-z.im ^ 2) := by
    rw [norm_stripGaussian, ← Real.exp_add, Real.exp_le_exp]
    have hz' : z.re ∈ Icc (0 : ℝ) 1 := hz
    nlinarith [hz'.1, hz'.2, hθ.1, hθ.2]
  have hJ := hC ((z - c) * κ) (by simpa using hc)
  have hi : ((z - c) * κ).im = z.im * κ := by simp
  rw [hi, abs_mul] at hJ
  have hpow : (1 + |z.im| * |κ|) ^ N ≤ (1 + |κ|) ^ N * (1 + |z.im|) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg κ, abs_nonneg z.im]) N
  have hb : ‖(shiftedFamily hq hq_top hF a b ((z - c) * κ) :
      H^{a, q}(E, F) →L[ℂ] H^{b, q}(E, F))‖ ≤ C * ((1 + |κ|) ^ N * (1 + |z.im|) ^ N) := by
    rw [shiftedFamily, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    exact hJ.trans (mul_le_mul_of_nonneg_left hpow C.coe_nonneg)
  have hd := one_add_pow_mul_exp_neg_mul_sq_le one_pos N (r := |z.im|)
  rw [sq_abs, neg_one_mul] at hd
  rw [norm_smul]
  refine (mul_le_mul hg hb (norm_nonneg _) (by positivity)).trans ?_
  calc _ = Real.exp 1 * (C * ((1 + |κ|) ^ N * ((1 + |z.im|) ^ N * Real.exp (-z.im ^ 2)))) := by
            ring
       _ ≤ K := by unfold K; gcongr

end Preliminaries

/-! ### Stein interpolation of the Bessel potentials -/

section Stein

/-- The strip functions `z ↦ exp ((z - θ)²) exp (δ z² + ω z) ι (J^{-b} J^{(z - c) κ} J^a u)` are
bounded on the closed unit strip when `(re z - c) κ ≤ 0` there: the Gaussian factor beats the
polynomial growth of the family. -/
private theorem isBounded_aux {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (hF : UMD.beta ℝ F q ≠ ∞) {a b : ℝ}
    (ι : H^{b, q}(E, F) →L[ℂ] W₀) {c κ : ℝ}
    (hcl : ∀ x ∈ Icc (0 : ℝ) 1, (x - c) * κ ≤ 0) (u : H^{a, q}(E, F)) {δ : ℝ} (hδ : 0 < δ)
    (ω : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Bornology.IsBounded ((fun z ↦ stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
      ι (shiftedFamily hq hq_top hF a b ((z - c) * κ) u)) '' verticalClosedStrip 0 1) := by
  obtain ⟨K, hK⟩ :=
    exists_norm_stripGaussian_smul_shiftedFamily_le (E := E) hq hq_top hF a b κ hθ
  refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (δ + |ω|) * (‖ι‖ * (K * ‖u‖)), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  beta_reduce
  have hv := ContinuousLinearMap.le_of_opNorm_le _ (hK z hz c (hcl _ hz)) u
  rw [smul_apply] at hv
  rw [smul_comm, ← map_smul, norm_smul]
  exact mul_le_mul (norm_exp_ofReal_mul_sq_add_ofReal_mul_le hδ.le ω hz)
    ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) (by positivity)

/-- The strip functions `z ↦ exp ((z - θ)²) exp (δ z² + ω z) ι (J^{-b} J^{(z - c) κ} J^a u)` are
holomorphic inside the unit strip, continuous up to its boundary and bounded, as long as
`(re z - c) κ ≤ 0` on the strip. -/
private theorem diffContOnCl_and_isBounded_aux {W₀ : Type*} [NormedAddCommGroup W₀]
    [NormedSpace ℂ W₀] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (hF : UMD.beta ℝ F q ≠ ∞) {a b : ℝ}
    (ι : H^{b, q}(E, F) →L[ℂ] W₀) {c κ : ℝ}
    (hcl : ∀ x ∈ Icc (0 : ℝ) 1, (x - c) * κ ≤ 0)
    (hop : κ = 0 ∨ ∀ x ∈ Ioo (0 : ℝ) 1, (x - c) * κ < 0) (u : H^{a, q}(E, F)) {δ : ℝ}
    (hδ : 0 < δ) (ω : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    DiffContOnCl ℂ (fun z ↦ stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
        ι (shiftedFamily hq hq_top hF a b ((z - c) * κ) u)) (verticalStrip 0 1) ∧
      Bornology.IsBounded ((fun z ↦ stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
        ι (shiftedFamily hq hq_top hF a b ((z - c) * κ) u)) '' verticalClosedStrip 0 1) := by
  set ν : ℂ → ℂ := fun z ↦ (z - c) * κ
  have hν : Differentiable ℂ ν := (differentiable_id.sub_const _).mul_const _
  have hre (z : ℂ) : (ν z).re = (z.re - c) * κ := by simp [ν]
  set f : ℂ → W₀ := fun z ↦ ι (shiftedFamily hq hq_top hF a b (ν z) u)
  obtain ⟨hc, hd⟩ := continuousOn_and_differentiableOn_shiftedFamily_apply hq hq_top hF a b u
  have hfc : ContinuousOn f (verticalClosedStrip 0 1) :=
    ι.continuous.comp_continuousOn (hc.comp
      hν.continuous.continuousOn fun z hz ↦ (hre z).trans_le (hcl _ hz))
  have hfd : DifferentiableOn ℂ f (verticalStrip 0 1) := by
    rcases hop with hκ | hop
    · have : f = fun _ ↦ ι (shiftedFamily hq hq_top hF a b 0 u) := by
        funext z; simp [f, ν, hκ]
      rw [this]
      exact differentiableOn_const _
    · exact ι.differentiable.comp_differentiableOn
        (hd.comp hν.differentiableOn
          fun z hz ↦ (hre z).trans_lt (hop _ hz))
  have hdc : DiffContOnCl ℂ f (verticalStrip 0 1) :=
    ⟨hfd, by rwa [TauCeti.Complex.HadamardThreeLines.closure_verticalStrip zero_lt_one]⟩
  have he₂ : Differentiable ℂ fun z : ℂ ↦ cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) := by fun_prop
  exact ⟨(differentiable_stripGaussian 1 θ).diffContOnCl.smul (he₂.diffContOnCl.smul hdc),
    isBounded_aux hq hq_top hF ι hcl u hδ ω hθ⟩

/-- The boundary operator `exp ((x + i t - θ)²) J^{-b} J^{i t κ} J^a : H^{a,q} → H^{b,q}`. -/
private def boundaryOp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (hF : UMD.beta ℝ F q ≠ ∞) (a b κ x θ t : ℝ) : H^{a, q}(E, F) →L[ℂ] H^{b, q}(E, F) :=
  stripGaussian 1 θ ((x : ℝ) + (t : ℂ) * I) • shiftedFamily hq hq_top hF a b ((t : ℂ) * I * κ)

/-- The boundary operators are strongly continuous in `t`. -/
private theorem continuous_boundaryOp_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ∞) (hF : UMD.beta ℝ F q ≠ ∞) (a b κ x θ : ℝ) (v : H^{a, q}(E, F)) :
    Continuous fun t ↦ boundaryOp hq hq_top hF a b κ x θ t v := by
  simp only [boundaryOp, smul_apply]
  exact ((differentiable_stripGaussian 1 θ).continuous.comp
    (by fun_prop : Continuous fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I)).smul
    ((continuousOn_and_differentiableOn_shiftedFamily_apply hq hq_top hF a b v).1.comp_continuous
      (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I * κ) fun t ↦ by simp)

/-- The base case of `exists_besselPotentialSpace_complexMethod_map_aux`: the strip function
`Ψ` of an elementary admissible function `exp (δ z² + ω z) x` is a bounded-boundary strip function
whose traces `g` are the boundary operators applied to those of `exp (δ z² + ω z) x`. -/
private theorem exists_isBoundedStripFunction_expGaussianTrace {p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁)
    (hp₁_top : p₁ ≠ ∞) (hF₀ : UMD.beta ℝ F p₀ ≠ ∞) (hF₁ : UMD.beta ℝ F p₁ ≠ ∞)
    {a₀ a₁ b₀ b₁ : ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (x : (besselPotentialSpace E F a₀ p₀ a₁ p₁).inter) {δ : ℝ} (hδ : 0 < δ) (ω : ℝ)
    {Ψ : ℂ → (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace}
    (hdc : DiffContOnCl ℂ Ψ (verticalStrip 0 1))
    (hbd : Bornology.IsBounded (Ψ '' verticalClosedStrip 0 1))
    (hΨ : ∀ z ∈ verticalClosedStrip 0 1,
      (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ z) =
      stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
        fourierMultiplierCLM F (japaneseBracketCpow (a₀ + z * ((a₁ - b₁) - (a₀ - b₀) : ℝ) - b₀))
          ((besselPotentialSpace E F a₀ p₀ a₁ p₁).interFst x).toDistr)
    (g : (ℝ →ᵇ H^{b₀, p₀}(E, F)) × (ℝ →ᵇ H^{b₁, p₁}(E, F)))
    (hg₀ : ∀ t, g.1 t = boundaryOp hp₀ hp₀_top hF₀ a₀ b₀ ((a₁ - b₁) - (a₀ - b₀)) 0 θ t
        (((besselPotentialSpace E F a₀ p₀ a₁ p₁).expGaussianTrace hδ ω x :
          C₀(ℝ, H^{a₀, p₀}(E, F)) × C₀(ℝ, H^{a₁, p₁}(E, F))).1 t))
    (hg₁ : ∀ t, g.2 t = boundaryOp hp₁ hp₁_top hF₁ a₁ b₁ ((a₁ - b₁) - (a₀ - b₀)) 1 θ t
        (((besselPotentialSpace E F a₀ p₀ a₁ p₁).expGaussianTrace hδ ω x :
          C₀(ℝ, H^{a₀, p₀}(E, F)) × C₀(ℝ, H^{a₁, p₁}(E, F))).2 t)) :
    (besselPotentialSpace E F b₀ p₀ b₁ p₁).IsBoundedStripFunction Ψ g ∧
      (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ θ) =
        besselPotential E F ((1 - θ) * (a₀ - b₀) + θ * (a₁ - b₁))
          ((besselPotentialSpace E F a₀ p₀ a₁ p₁).sumSpaceEmbed
            ((besselPotentialSpace E F a₀ p₀ a₁ p₁).stripEval θ
              ((besselPotentialSpace E F a₀ p₀ a₁ p₁).expGaussianTrace hδ ω x))) := by
  -- The goal depends on `x`, so `set` alone would add a new `x` of the abbreviated type and
  -- shadow the one the goal mentions; reverting `x` and the hypotheses about it first lets `set`
  -- abstract the couples in the goal as well.
  revert x hΨ hg₀ hg₁
  set X := besselPotentialSpace E F a₀ p₀ a₁ p₁
  set Y := besselPotentialSpace E F b₀ p₀ b₁ p₁
  intro x hΨ hg₀ hg₁
  set κ : ℝ := (a₁ - b₁) - (a₀ - b₀) with hκ_def
  set x₀ := X.interFst x
  have hx : (X.interSnd x).toDistr = x₀.toDistr := by
    simpa [X, x₀] using (X.embed₀_interFst x).symm
  refine ⟨⟨hdc, hbd, fun t ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · -- On `re z = 0` both sides are `exp ((i t - θ)²) exp (δ (i t)² + ω i t) J^{λ₀ + i t κ} x`.
    refine Y.sumSpace_ext ?_
    rw [hΨ _ (by simp [verticalClosedStrip]), sumSpaceEmbed_fstToSum, hg₀]
    simp only [Y, besselPotentialSpace_embed₀_apply, expGaussianTrace_apply_fst, boundaryOp,
      map_smul, smul_apply, Complex.ofReal_zero, zero_add,
      toDistr_shiftedFamily (le_of_eq (by simp : ((t : ℂ) * I * κ).re = 0))]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · -- On `re z = 1` both sides are `J^{λ₁ + i t κ} x` with the corresponding factors.
    refine Y.sumSpace_ext ?_
    rw [hΨ _ (by simp [verticalClosedStrip]), sumSpaceEmbed_sndToSum, hg₁]
    simp only [Y, besselPotentialSpace_embed₁_apply, expGaussianTrace_apply_snd, boundaryOp,
      map_smul, smul_apply, Complex.ofReal_one,
      toDistr_shiftedFamily (le_of_eq (by simp : ((t : ℂ) * I * κ).re = 0))]
    rw [hx, smul_smul, smul_smul]
    congr 1
    · ring
    · congr 3
      rw [hκ_def]
      push_cast
      ring
  · -- At `θ` the strip function is `exp (δ θ² + ω θ) J^{λ_θ} x`.
    rw [hΨ _ (by simpa [verticalClosedStrip] using hθ), X.stripEval_expGaussianTrace hδ ω x
      (by simpa [verticalClosedStrip] using hθ), map_smul, map_smul, sumSpaceEmbed_fstToSum]
    simp only [X, besselPotentialSpace_embed₀_apply,
      besselPotential_eq_fourierMultiplierCLM_japaneseBracketCpow, stripGaussian_self, one_smul]
    congr 3
    rw [hκ_def]
    push_cast
    ring_nf

/-- Every elementary admissible function `G` of `(H^{a₀,p₀}, H^{a₁,p₁})` is matched by a
bounded-boundary strip function whose traces are the boundary operators applied to those of `G`
and whose value at `θ` is `J^{λ_θ} (G θ)`, given such strip functions for the generators
`exp (δ z² + ω z) x` and operators `B₀`, `B₁` applying the boundary operators pointwise. -/
private theorem exists_isBoundedStripFunction_of_mem_elementaryStripTraces {p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁)
    (hp₁_top : p₁ ≠ ∞) (hF₀ : UMD.beta ℝ F p₀ ≠ ∞) (hF₁ : UMD.beta ℝ F p₁ ≠ ∞)
    {a₀ a₁ b₀ b₁ : ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hstrip : ∀ (x : (besselPotentialSpace E F a₀ p₀ a₁ p₁).inter) {δ : ℝ} (_ : 0 < δ) (ω : ℝ),
      ∃ Ψ : ℂ → (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace,
        DiffContOnCl ℂ Ψ (verticalStrip 0 1) ∧ Bornology.IsBounded (Ψ '' verticalClosedStrip 0 1) ∧
        ∀ z ∈ verticalClosedStrip 0 1, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ z) =
          stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
            fourierMultiplierCLM F (japaneseBracketCpow (a₀ + z * ((a₁ - b₁) - (a₀ - b₀) : ℝ) - b₀))
              ((besselPotentialSpace E F a₀ p₀ a₁ p₁).interFst x).toDistr)
    (B₀ : C₀(ℝ, H^{a₀, p₀}(E, F)) →L[ℂ] C₀(ℝ, H^{b₀, p₀}(E, F)))
    (B₁ : C₀(ℝ, H^{a₁, p₁}(E, F)) →L[ℂ] C₀(ℝ, H^{b₁, p₁}(E, F)))
    (hB₀ : ∀ f t, B₀ f t = boundaryOp hp₀ hp₀_top hF₀ a₀ b₀ ((a₁ - b₁) - (a₀ - b₀)) 0 θ t (f t))
    (hB₁ : ∀ f t, B₁ f t = boundaryOp hp₁ hp₁_top hF₁ a₁ b₁ ((a₁ - b₁) - (a₀ - b₀)) 1 θ t (f t))
    {G : (besselPotentialSpace E F a₀ p₀ a₁ p₁).stripTraces}
    (hG : G ∈ (besselPotentialSpace E F a₀ p₀ a₁ p₁).elementaryStripTraces) :
    ∃ (Ψ : ℂ → (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace)
      (g : (ℝ →ᵇ H^{b₀, p₀}(E, F)) × (ℝ →ᵇ H^{b₁, p₁}(E, F))),
      (besselPotentialSpace E F b₀ p₀ b₁ p₁).IsBoundedStripFunction Ψ g ∧
      g.1 = (B₀ (G : C₀(ℝ, H^{a₀, p₀}(E, F)) × C₀(ℝ, H^{a₁, p₁}(E, F))).1).toBCF ∧
      g.2 = (B₁ (G : C₀(ℝ, H^{a₀, p₀}(E, F)) × C₀(ℝ, H^{a₁, p₁}(E, F))).2).toBCF ∧
      (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ θ) =
        besselPotential E F ((1 - θ) * (a₀ - b₀) + θ * (a₁ - b₁))
          ((besselPotentialSpace E F a₀ p₀ a₁ p₁).sumSpaceEmbed
            ((besselPotentialSpace E F a₀ p₀ a₁ p₁).stripEval θ G)) := by
  induction hG using elementaryStripTraces_induction with
  | @expGaussian δ hδ ω x =>
    obtain ⟨Ψ, hdc, hbd, hΨ⟩ := hstrip x hδ ω
    obtain ⟨hΨg, hθG⟩ := exists_isBoundedStripFunction_expGaussianTrace hp₀ hp₀_top hp₁
      hp₁_top hF₀ hF₁ hθ x hδ ω hdc hbd hΨ ((B₀ _).toBCF, (B₁ _).toBCF) (hB₀ _) (hB₁ _)
    exact ⟨Ψ, _, hΨg, rfl, rfl, hθG⟩
  | zero => exact ⟨0, 0, .zero, by ext; simp, by ext; simp, by simp⟩
  | add G H _ _ hG hH =>
    obtain ⟨Ψ, g, hΨ, hg₀, hg₁, hθG⟩ := hG
    obtain ⟨Φ, h, hΦ, hh₀, hh₁, hθH⟩ := hH
    exact ⟨Ψ + Φ, g + h, hΨ.add hΦ, by ext; simp [hg₀, hh₀], by ext; simp [hg₁, hh₁],
      by simp [hθG, hθH]⟩
  | smul c G _ hG =>
    obtain ⟨Ψ, g, hΨ, hg₀, hg₁, hθG⟩ := hG
    exact ⟨c • Ψ, c • g, hΨ.const_smul c, by ext; simp [hg₀], by ext; simp [hg₁],
      by simp [hθG]⟩

/-- Stein interpolation of the Bessel potentials `J^{λ(z)}`, `λ(z) = (1 - z) λ₀ + z λ₁` with
`λⱼ = aⱼ - bⱼ`, given the strip functions `z ↦ exp ((z - θ)²) exp (δ z² + ω z) J^{λ(z)} x` for
`x ∈ H^{a₀,p₀} ∩ H^{a₁,p₁}`. On the boundary lines they are `exp ((j + i t - θ)²) J^{λⱼ + i t κ}`,
`κ = λ₁ - λ₀`, applied to the traces of `exp (δ z² + ω z) x`. -/
private theorem exists_besselPotentialSpace_complexMethod_map_aux {p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁)
    (hp₁_top : p₁ ≠ ∞) (hF₀ : UMD.beta ℝ F p₀ ≠ ∞) (hF₁ : UMD.beta ℝ F p₁ ≠ ∞)
    {a₀ a₁ b₀ b₁ : ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hstrip : ∀ (x : (besselPotentialSpace E F a₀ p₀ a₁ p₁).inter) {δ : ℝ} (_ : 0 < δ) (ω : ℝ),
      ∃ Ψ : ℂ → (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace,
        DiffContOnCl ℂ Ψ (verticalStrip 0 1) ∧ Bornology.IsBounded (Ψ '' verticalClosedStrip 0 1) ∧
        ∀ z ∈ verticalClosedStrip 0 1, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ z) =
          stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
            fourierMultiplierCLM F (japaneseBracketCpow (a₀ + z * ((a₁ - b₁) - (a₀ - b₀) : ℝ) - b₀))
              ((besselPotentialSpace E F a₀ p₀ a₁ p₁).interFst x).toDistr) :
    ∃ T : (besselPotentialSpace E F a₀ p₀ a₁ p₁).ComplexMethodSpace θ →L[ℂ]
        (besselPotentialSpace E F b₀ p₀ b₁ p₁).ComplexMethodSpace θ,
      ∀ u, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum (T u)) =
        besselPotential E F ((1 - θ) * (a₀ - b₀) + θ * (a₁ - b₁))
          ((besselPotentialSpace E F a₀ p₀ a₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u)) := by
  set X := besselPotentialSpace E F a₀ p₀ a₁ p₁
  set Y := besselPotentialSpace E F b₀ p₀ b₁ p₁
  set κ : ℝ := (a₁ - b₁) - (a₀ - b₀)
  obtain ⟨K₀, hK₀⟩ :=
    exists_norm_stripGaussian_smul_shiftedFamily_le (E := E) hp₀ hp₀_top hF₀ a₀ b₀ κ hθ
  obtain ⟨K₁, hK₁⟩ :=
    exists_norm_stripGaussian_smul_shiftedFamily_le (E := E) hp₁ hp₁_top hF₁ a₁ b₁ κ hθ
  let K : ℝ := max (K₀ : ℝ) K₁
  have hK : 0 ≤ K := by unfold K; positivity
  set T₀ := boundaryOp (E := E) hp₀ hp₀_top hF₀ a₀ b₀ κ 0 θ
  set T₁ := boundaryOp (E := E) hp₁ hp₁_top hF₁ a₁ b₁ κ 1 θ
  have hT₀ (t : ℝ) : ‖T₀ t‖ ≤ K := by
    apply le_trans _ (le_max_left _ _)
    simpa [T₀, boundaryOp] using hK₀ (t * I) (by simp [verticalClosedStrip]) 0 (by simp)
  have hT₁ (t : ℝ) : ‖T₁ t‖ ≤ K := by
    apply le_trans _ (le_max_right _ _)
    simpa [T₁, boundaryOp] using hK₁ (1 + t * I) (by simp [verticalClosedStrip]) 1 (by simp)
  have hK₀ (t : ℝ) (v : H^{a₀, p₀}(E, F)) : ‖T₀ t v‖ ≤ K * ‖v‖ := (T₀ t).le_of_opNorm_le (hT₀ t) v
  have hK₁ (t : ℝ) (v : H^{a₁, p₁}(E, F)) : ‖T₁ t v‖ ≤ K * ‖v‖ := (T₁ t).le_of_opNorm_le (hT₁ t) v
  -- Their pointwise action on boundary traces.
  set B₀ := ZeroAtInftyContinuousMap.compLeftFamily T₀
    (continuous_boundaryOp_apply hp₀ hp₀_top hF₀ a₀ b₀ κ 0 θ) ⟨K, hK₀⟩
  set B₁ := ZeroAtInftyContinuousMap.compLeftFamily T₁
    (continuous_boundaryOp_apply hp₁ hp₁_top hF₁ a₁ b₁ κ 1 θ) ⟨K, hK₁⟩
  obtain ⟨T, -, hT⟩ := ComplexMethodSpace.exists_map_of_forall_elementaryStripTraces (θ := θ)
    (besselPotential E F ((1 - θ) * (a₀ - b₀) + θ * (a₁ - b₁))) hK fun G hG ↦ by
      obtain ⟨Ψ, g, hΨ, h₀, h₁, hθG⟩ :=
        exists_isBoundedStripFunction_of_mem_elementaryStripTraces hp₀ hp₀_top hp₁ hp₁_top
          hF₀ hF₁ hθ hstrip B₀ B₁ (ZeroAtInftyContinuousMap.compLeftFamily_apply _ _ _)
          (ZeroAtInftyContinuousMap.compLeftFamily_apply _ _ _) hG
      refine ⟨Ψ, g, hΨ, hθG, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · rw [h₀, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ hK₀ _).trans
          (mul_le_mul_of_nonneg_left (norm_fst_le _) hK)
      · rw [h₁, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (ZeroAtInftyContinuousMap.norm_compLeftFamily_apply_le _ _ _ hK₁ _).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le _) hK)
  exact ⟨T, hT⟩

/-- The strip function of `exists_besselPotentialSpace_complexMethod_map`, computed from the
component `u ∈ H^{a,q}` of `x ∈ H^{a₀,p₀} ∩ H^{a₁,p₁}` on the boundary line `re z = c`, when
`(re z - c) κ ≤ 0` on the strip. It is
`z ↦ exp ((z - θ)²) exp (δ z² + ω z) ι (J^{-b} J^{(z - c) κ} J^a u)`, where
`ι : H^{b,q} → H^{b₀,p₀} + H^{b₁,p₁}` is the inclusion of the matching component. -/
private theorem exists_strip_of_component {p₀ p₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) (hF : UMD.beta ℝ F q ≠ ∞)
    {a₀ a₁ b₀ b₁ a b c κ θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hcl : ∀ y ∈ Icc (0 : ℝ) 1, (y - c) * κ ≤ 0)
    (hop : κ = 0 ∨ ∀ y ∈ Ioo (0 : ℝ) 1, (y - c) * κ < 0) (hab : a - b - c * κ = a₀ - b₀)
    (ι : H^{b, q}(E, F) →L[ℂ] (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace)
    (hι : ∀ v, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (ι v) = v.toDistr)
    (x : (besselPotentialSpace E F a₀ p₀ a₁ p₁).inter) (u : H^{a, q}(E, F))
    (hu : u.toDistr = ((besselPotentialSpace E F a₀ p₀ a₁ p₁).interFst x).toDistr) {δ : ℝ}
    (hδ : 0 < δ) (ω : ℝ) :
    ∃ Ψ : ℂ → (besselPotentialSpace E F b₀ p₀ b₁ p₁).SumSpace,
      DiffContOnCl ℂ Ψ (verticalStrip 0 1) ∧ Bornology.IsBounded (Ψ '' verticalClosedStrip 0 1) ∧
      ∀ z ∈ verticalClosedStrip 0 1, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (Ψ z) =
        stripGaussian 1 θ z • cexp ((δ : ℂ) * z ^ 2 + (ω : ℂ) * z) •
          fourierMultiplierCLM F (japaneseBracketCpow (a₀ + z * κ - b₀))
            ((besselPotentialSpace E F a₀ p₀ a₁ p₁).interFst x).toDistr := by
  obtain ⟨hdc, hbd⟩ := diffContOnCl_and_isBounded_aux hq hq_top hF ι hcl hop u hδ ω hθ
  refine ⟨_, hdc, hbd, fun z hz ↦ ?_⟩
  have hre : ((z - c) * κ).re ≤ 0 := by simpa using hcl z.re hz
  have hab' : (a : ℂ) - b - c * κ = a₀ - b₀ := mod_cast hab
  simp only [map_smul, hι]
  rw [toDistr_shiftedFamily hre, hu,
    show (a : ℂ) + (z - c) * κ - b = a₀ + z * κ - b₀ by linear_combination hab']

/-- **Stein interpolation of Bessel potentials on a complex UMD space.** Let
`1 < p₀, p₁ < ∞`, `0 ≤ θ ≤ 1` and real orders `a₀, a₁, b₀, b₁`. The Bessel potential
`J^{λ_θ}`, `λ_θ = (1 - θ) (a₀ - b₀) + θ (a₁ - b₁)`, restricts to a bounded operator
`[H^{a₀,p₀}, H^{a₁,p₁}]_θ → [H^{b₀,p₀}, H^{b₁,p₁}]_θ`. This interpolates the analytic family
`J^{λ(z)}`, `λ(z) = (1 - z) (a₀ - b₀) + z (a₁ - b₁)`, which maps `H^{aⱼ,pⱼ}` to `H^{bⱼ,pⱼ}` on
the boundary lines `re z = j` with norm growing polynomially in `im z`. -/
theorem exists_besselPotentialSpace_complexMethod_map {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p₁)] (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF₀ : UMD.beta ℝ F p₀ ≠ ∞) (a₀ a₁ b₀ b₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ T : (besselPotentialSpace E F a₀ p₀ a₁ p₁).ComplexMethodSpace θ →L[ℂ]
        (besselPotentialSpace E F b₀ p₀ b₁ p₁).ComplexMethodSpace θ,
      ∀ u, (besselPotentialSpace E F b₀ p₀ b₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum (T u)) =
        besselPotential E F ((1 - θ) * (a₀ - b₀) + θ * (a₁ - b₁))
          ((besselPotentialSpace E F a₀ p₀ a₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u)) := by
  set κ : ℝ := (a₁ - b₁) - (a₀ - b₀) with hκ_def
  set X := besselPotentialSpace E F a₀ p₀ a₁ p₁
  set Y := besselPotentialSpace E F b₀ p₀ b₁ p₁
  have hF₁ : UMD.beta ℝ F p₁ ≠ ∞ := by
    have h₀ : 1 < p₀.toReal := by simpa using ENNReal.toReal_strict_mono hp₀_top hp₀
    have h₁ : 1 < p₁.toReal := by simpa using ENNReal.toReal_strict_mono hp₁_top hp₁
    rw [← ENNReal.ofReal_toReal hp₁_top]
    exact UMD.beta_ne_top_of_exponent h₀.le h₁ (by rwa [ENNReal.ofReal_toReal hp₀_top])
  refine exists_besselPotentialSpace_complexMethod_map_aux hp₀ hp₀_top hp₁ hp₁_top hF₀ hF₁ hθ ?_
  intro x δ hδ ω
  rcases le_total 0 κ with hκ | hκ
  · -- `λ₀ ≤ λ₁`: compute `J^{λ(z)} x` from the component of `x` in `H^{a₁,p₁}`.
    exact exists_strip_of_component (c := 1) hp₁ hp₁_top hF₁ hθ
      (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) hκ)
      (hκ.eq_or_lt.imp Eq.symm fun h y hy ↦ mul_neg_of_neg_of_pos (by linarith [hy.2]) h)
      (by rw [hκ_def]; ring) Y.sndToSum (fun v ↦ by simp [Y]) x (X.interSnd x)
      (by simpa [X] using (X.embed₀_interFst x).symm) hδ ω
  · -- `λ₀ ≥ λ₁`: compute `J^{λ(z)} x` from the component of `x` in `H^{a₀,p₀}`.
    exact exists_strip_of_component (c := 0) hp₀ hp₀_top hF₀ hθ
      (fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) hκ)
      (hκ.eq_or_lt.imp id fun h y hy ↦ mul_neg_of_pos_of_neg (by linarith [hy.1]) h)
      (by ring) Y.fstToSum (fun v ↦ by simp [Y]) x (X.interFst x) rfl hδ ω

end Stein

/-! ### The identification `[H^{s₀,p₀}, H^{s₁,p₁}]_θ = H^{s_θ,p_θ}` -/

section Identification

variable {s₀ s₁ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

variable (E F s₀ s₁ p₀ p₁) in
/-- **Complex interpolation of Bessel-potential spaces** (Bergh–Löfström, Theorem 6.4.5 (7)). For
`1 < p₀, p₁ < ∞`, `0 < θ < 1`, real orders `s₀, s₁` and the interpolated parameters
`s_θ = (1 - θ) s₀ + θ s₁` and `1 / p = (1 - θ) / p₀ + θ / p₁`, Calderón's complex interpolation
space `[H^{s₀,p₀}, H^{s₁,p₁}]_θ` is isomorphic to `H^{s_θ,p}`, by an isomorphism that keeps the
underlying tempered distribution. -/
private theorem exists_besselPotentialSpace_complexMethod_continuousLinearEquiv (hp₀ : 1 < p₀)
    (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ∃ e : (besselPotentialSpace E F s₀ p₀ s₁ p₁).ComplexMethodSpace θ ≃L[ℂ]
        H^{(1 - θ) * s₀ + θ * s₁, p}(E, F),
      ∀ u, (e u).toDistr =
        (besselPotentialSpace E F s₀ p₀ s₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  set C := besselPotentialSpace E F s₀ p₀ s₁ p₁
  set D := besselPotentialSpace E F 0 p₀ 0 p₁
  set sθ := (1 - θ) * s₀ + θ * s₁
  set eD := besselPotentialSpaceOfOrderComplexMethodEquiv E F 0 p₀ p₁ hθ hp
  -- `J^{s_θ}` maps `[H^{s₀,p₀}, H^{s₁,p₁}]_θ` to `[L^{p₀}, L^{p₁}]_θ`, and `J^{-s_θ}` back.
  obtain ⟨TB, hTB⟩ := exists_besselPotentialSpace_complexMethod_map (E := E) (F := F) hp₀
    hp₀_top hp₁ hp₁_top hF s₀ s₁ 0 0 (Ioo_subset_Icc_self hθ)
  obtain ⟨TA, hTA⟩ := exists_besselPotentialSpace_complexMethod_map (E := E) (F := F) hp₀
    hp₀_top hp₁ hp₁_top hF 0 0 s₀ s₁ (Ioo_subset_Icc_self hθ)
  have hB : (1 - θ) * (s₀ - 0) + θ * (s₁ - 0) = sθ := by ring
  have hA : (1 - θ) * (0 - s₀) + θ * (0 - s₁) = -sθ := by ring
  rw [hB] at hTB
  rw [hA] at hTA
  set f : C.ComplexMethodSpace θ →L[ℂ] H^{sθ, p}(E, F) :=
    ((toOrderZeroₗᵢ E F sθ p).symm.toContinuousLinearEquiv : H^{0, p}(E, F) →L[ℂ] _) ∘L
      (eD.toContinuousLinearEquiv : D.ComplexMethodSpace θ →L[ℂ] _) ∘L TB
  set g : H^{sθ, p}(E, F) →L[ℂ] C.ComplexMethodSpace θ :=
    TA ∘L (eD.symm.toContinuousLinearEquiv : H^{0, p}(E, F) →L[ℂ] _) ∘L
      ((toOrderZeroₗᵢ E F sθ p).toContinuousLinearEquiv : H^{sθ, p}(E, F) →L[ℂ] _)
  have hf (u : C.ComplexMethodSpace θ) :
      (f u).toDistr = C.sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
    simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [toDistr_toOrderZeroₗᵢ_symm, toDistr_besselPotentialSpaceOfOrderComplexMethodEquiv_apply,
      hTB, besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have hg (v : H^{sθ, p}(E, F)) :
      C.sumSpaceEmbed (ComplexMethodSpace.toSum (g v)) = v.toDistr := by
    simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hTA, sumSpaceEmbed_toSum_besselPotentialSpaceOfOrderComplexMethodEquiv_symm_apply,
      toDistr_toOrderZeroₗᵢ, besselPotential_besselPotential_apply, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap f g (ContinuousLinearMap.ext fun v ↦ ?_)
    (ContinuousLinearMap.ext fun u ↦ ?_), hf⟩
  · exact BesselPotentialSpace.ext (by simp [hf, hg])
  · exact ComplexMethodSpace.toSum_injective (C.sumSpaceEmbed_injective (by simp [hg, hf]))

variable (E F s₀ s₁ p₀ p₁) in
/-- **Seeley interpolation of Bessel-potential spaces** on a complex UMD space. The
isomorphism `[H^{s₀,p₀}, H^{s₁,p₁}]_θ ≃L[ℂ] H^{s_θ,p}` for `1 < p₀, p₁ < ∞`, `0 < θ < 1`,
`s_θ = (1 - θ) s₀ + θ s₁` and `1 / p = (1 - θ) / p₀ + θ / p₁`. It keeps the underlying
tempered distribution
(`TauCeti.CompatibleCouple.toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply`),
which determines it. Finiteness of the real-sign UMD constant at `p₀` suffices for both
endpoints by extrapolation. -/
def besselPotentialSpaceComplexMethodContinuousLinearEquiv (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞)
    (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    (besselPotentialSpace E F s₀ p₀ s₁ p₁).ComplexMethodSpace θ ≃L[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁, p}(E, F) :=
  (exists_besselPotentialSpace_complexMethod_continuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top
    hp₁ hp₁_top hF hθ hp).choose

/-- `besselPotentialSpaceComplexMethodContinuousLinearEquiv` keeps the underlying tempered
distribution: an element of `[H^{s₀,p₀}, H^{s₁,p₁}]_θ` is sent to the element of `H^{s_θ,p}` with
the same distribution. -/
@[simp]
theorem toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply (hp₀ : 1 < p₀)
    (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (besselPotentialSpace E F s₀ p₀ s₁ p₁).ComplexMethodSpace θ) :
    (besselPotentialSpaceComplexMethodContinuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top hp₁
      hp₁_top hF hθ hp u).toDistr =
        (besselPotentialSpace E F s₀ p₀ s₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  (exists_besselPotentialSpace_complexMethod_continuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top
    hp₁ hp₁_top hF hθ hp).choose_spec u

/-- The inverse of `besselPotentialSpaceComplexMethodContinuousLinearEquiv` sends `v ∈ H^{s_θ,p}`
to the element of `[H^{s₀,p₀}, H^{s₁,p₁}]_θ` with the same tempered distribution. -/
@[simp]
theorem sumSpaceEmbed_toSum_besselPotentialSpaceComplexMethodContinuousLinearEquiv_symm_apply
    (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (v : H^{(1 - θ) * s₀ + θ * s₁, p}(E, F)) :
    (besselPotentialSpace E F s₀ p₀ s₁ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum
      ((besselPotentialSpaceComplexMethodContinuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top hp₁
        hp₁_top hF hθ hp).symm v)) = v.toDistr := by
  rw [← toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply hp₀ hp₀_top hp₁
    hp₁_top hF hθ hp, ContinuousLinearEquiv.apply_symm_apply]

/-- `besselPotentialSpaceComplexMethodContinuousLinearEquiv` sends the class in
`[H^{s₀,p₀}, H^{s₁,p₁}]_θ` of an element `x` of the intersection `H^{s₀,p₀} ∩ H^{s₁,p₁}` to the
element of `H^{s_θ,p}` with the tempered distribution of `x`. -/
theorem toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter (hp₀ : 1 < p₀)
    (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : (besselPotentialSpace E F s₀ p₀ s₁ p₁).inter) :
    (besselPotentialSpaceComplexMethodContinuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top hp₁
      hp₁_top hF hθ hp (ComplexMethodSpace.ofInter θ x)).toDistr =
        ((besselPotentialSpace E F s₀ p₀ s₁ p₁).interFst x).toDistr := by
  rw [toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply,
    ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ), sumSpaceEmbed_fstToSum,
    besselPotentialSpace_embed₀_apply]

/-- The `Lᵖ` function of the image under `besselPotentialSpaceComplexMethodContinuousLinearEquiv`
of the class in `[H^{s₀,p₀}, H^{s₁,p₁}]_θ` of an element `x` of the intersection
`H^{s₀,p₀} ∩ H^{s₁,p₁}` agrees almost everywhere with the `Lᵖ` function of `x` in `H^{s₀,p₀}`, for
nonnegative orders `s₀` and `s_θ`. -/
theorem coeFn_inclusionLp_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter
    (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hF : UMD.beta ℝ F p₀ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hs : 0 ≤ (1 - θ) * s₀ + θ * s₁) (hs₀ : 0 ≤ s₀)
    (x : (besselPotentialSpace E F s₀ p₀ s₁ p₁).inter) :
    inclusionLp hs (besselPotentialSpaceComplexMethodContinuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀
      hp₀_top hp₁ hp₁_top hF hθ hp (ComplexMethodSpace.ofInter θ x)) =ᵐ[volume]
        inclusionLp hs₀ ((besselPotentialSpace E F s₀ p₀ s₁ p₁).interFst x) :=
  (toDistr_eq_toDistr_iff_inclusionLp_ae_eq hs hs₀).1
    (toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter hp₀ hp₀_top hp₁
      hp₁_top hF hθ hp x)

end Identification

end CompatibleCouple

end TauCeti

end UMDTarget

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

open TauCeti TauCeti.CompatibleCouple

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {s₀ s₁ t₀ t₁ θ : ℝ} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]

/-- **Interpolation of Bessel-potential regularity.** Let `1 < p₀, p₁, q₀, q₁ < ∞`, `0 < θ < 1`,
`s_θ = (1 - θ) s₀ + θ s₁`, `t_θ = (1 - θ) t₀ + θ t₁`, `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`. A continuous linear map `A` of tempered distributions that maps
`H^{s₀,p₀}` into `H^{t₀,q₀}` and `H^{s₁,p₁}` into `H^{t₁,q₁}` also maps `H^{s_θ,p}` into
`H^{t_θ,q}`. The orders may shift, as for a differential operator of order `m` with
`tⱼ = sⱼ - m`, and so may the exponents, as for multiplication by a Schwartz function, which maps
`H^{s,p}` into `H^{s,q}` for `q ≤ p`. -/
theorem MemSobolev.map_of_memSobolev_of_memSobolev (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞)
    (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞) (hq₀ : 1 < q₀) (hq₀_top : q₀ ≠ ∞) (hq₁ : 1 < q₁)
    (hq₁_top : q₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (A : 𝓢'(E, F) →L[ℂ] 𝓢'(E, G)) (h₀ : ∀ u, MemSobolev s₀ p₀ u → MemSobolev t₀ q₀ (A u))
    (h₁ : ∀ u, MemSobolev s₁ p₁ u → MemSobolev t₁ q₁ (A u)) {u : 𝓢'(E, F)}
    (hu : MemSobolev ((1 - θ) * s₀ + θ * s₁) p u) :
    MemSobolev ((1 - θ) * t₀ + θ * t₁) q (A u) := by
  set C := besselPotentialSpace E F s₀ p₀ s₁ p₁
  set D := besselPotentialSpace E G t₀ q₀ t₁ q₁
  -- `A` restricts to the two endpoint spaces, compatibly on their intersection.
  set T₀ := BesselPotentialSpace.mapCLM A fun v : H^{s₀, p₀}(E, F) ↦ h₀ _ v.memSobolev_toDistr
  set T₁ := BesselPotentialSpace.mapCLM A fun v : H^{s₁, p₁}(E, F) ↦ h₁ _ v.memSobolev_toDistr
  have hT (x : C.inter) : D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)) :=
    D.sumSpaceEmbed_injective (by simpa [T₀, T₁, C, D] using congr_arg A (C.embed₀_interFst x))
  have hF := (UMD.beta_complex_ne_top_iff_real (E := F) hp₀.le).mp
    (UMD.beta_ne_top_iff.mpr (UMD.exists_cubeBound_hilbert hp₀ hp₀_top))
  have hG := (UMD.beta_complex_ne_top_iff_real (E := G) hq₀.le).mp
    (UMD.beta_ne_top_iff.mpr (UMD.exists_cubeBound_hilbert hq₀ hq₀_top))
  set eC := besselPotentialSpaceComplexMethodContinuousLinearEquiv E F s₀ s₁ p₀ p₁ hp₀ hp₀_top
    hp₁ hp₁_top hF hθ hp
  set eD := besselPotentialSpaceComplexMethodContinuousLinearEquiv E G t₀ t₁ q₀ q₁ hq₀ hq₀_top
    hq₁ hq₁_top hG hθ hq
  -- The interpolated map sends `u` to `A u`: split `u = x₀ + x₁` with `xⱼ ∈ H^{sⱼ,pⱼ}`.
  have h := (eD (ComplexMethodSpace.map θ T₀ T₁ hT (eC.symm hu.toBesselPotentialSpace)))
    |>.memSobolev_toDistr
  have hu' := sumSpaceEmbed_toSum_besselPotentialSpaceComplexMethodContinuousLinearEquiv_symm_apply
    hp₀ hp₀_top hp₁ hp₁_top hF hθ hp hu.toBesselPotentialSpace
  rw [toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply,
    ComplexMethodSpace.toSum_map] at h
  rw [MemSobolev.toBesselPotentialSpace_toDistr] at hu'
  obtain ⟨x₀, x₁, hx⟩ := C.exists_fstToSum_add_sndToSum_eq
    (ComplexMethodSpace.toSum (eC.symm hu.toBesselPotentialSpace))
  rw [← hx, map_add, C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) hT,
    C.sumLift_sndToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) hT] at h
  rw [← hx] at hu'
  simpa [← hu', T₀, T₁, C, D] using h

/-- **Real orders from integer orders.** Let `1 < p, q < ∞`. A continuous linear map `A` of
tempered distributions that maps `H^{k,p}` into `H^{k,q}` for every integer `k` with
`|k| ≤ ⌈|s|⌉` also maps `H^{s,p}` into `H^{s,q}`. For non-integer `s`, interpolate between the
integer orders `⌊s⌋` and `⌊s⌋ + 1`. -/
theorem MemSobolev.map_of_forall_intCast (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q)
    (hq_top : q ≠ ∞) {s : ℝ} (A : 𝓢'(E, F) →L[ℂ] 𝓢'(E, G))
    (hA : ∀ k : ℤ, k.natAbs ≤ ⌈|s|⌉₊ → ∀ u, MemSobolev k p u → MemSobolev k q (A u))
    {u : 𝓢'(E, F)} (hu : MemSobolev s p u) : MemSobolev s q (A u) := by
  have h₀ := Int.natAbs_floor_le_natCeil_abs s
  rcases eq_or_ne (Int.fract s) 0 with hs | hs
  · -- An integer order `s = ⌊s⌋`.
    have hk : (⌊s⌋ : ℝ) = s := (sub_eq_zero.1 ((Int.self_sub_floor s).trans hs)).symm
    rw [← hk] at hu ⊢
    exact hA _ h₀ _ hu
  have hθ : s = (1 - Int.fract s) * ((⌊s⌋ : ℤ) : ℝ) + Int.fract s * ((⌊s⌋ + 1 : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor]
    push_cast
    ring
  have hθ' : Int.fract s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(Int.fract_nonneg s).lt_of_ne' hs, Int.fract_lt_one s⟩
  have hr (r : ℝ≥0∞) :
      r⁻¹ = ENNReal.ofReal (1 - Int.fract s) * r⁻¹ + ENNReal.ofReal (Int.fract s) * r⁻¹ :=
    (ofReal_one_sub_mul_add_ofReal_mul (Ioo_subset_Icc_self hθ') _).symm
  rw [hθ] at hu ⊢
  exact map_of_memSobolev_of_memSobolev hp hp_top hp hp_top hq hq_top hq hq_top hθ' (hr p) (hr q)
    A (hA _ h₀) (hA _ (Int.natAbs_floor_add_one_le_natCeil_abs hs)) hu

end TemperedDistribution

namespace BesselPotentialSpace

open TauCeti TauCeti.CompatibleCouple

variable {r s t θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The interpolation inequality of the `H^{·,p}` scale.** Let `1 < p < ∞`, `0 < θ < 1` and
`t = (1 - θ) r + θ s` with `r ≤ t ≤ s`. There is `C` with
`‖u‖_{H^{t,p}} ≤ C ‖u‖_{H^{r,p}} ^ (1 - θ) ‖u‖_{H^{s,p}} ^ θ` for every `u ∈ H^{s,p}(E, F)`. It
comes from the complex interpolation `[H^{r,p}, H^{s,p}]_θ = H^{t,p}`
(`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodContinuousLinearEquiv`); for `p = 2`
the inequality holds with `C = 1`
(`BesselPotentialSpace.norm_inclusion_le_norm_inclusion_rpow_mul_norm_rpow`). -/
theorem exists_norm_inclusion_le_mul_norm_inclusion_rpow_mul_norm_rpow (hp : 1 < p)
    (hp_top : p ≠ ∞) (hrt : r ≤ t) (hts : t ≤ s) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ht : t = (1 - θ) * r + θ * s) :
    ∃ C : ℝ, ∀ u : H^{s, p}(E, F),
      ‖inclusion hts u‖ ≤ C * ‖inclusion (hrt.trans hts) u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * p⁻¹ :=
    (ofReal_one_sub_mul_add_ofReal_mul (Ioo_subset_Icc_self hθ) _).symm
  let C := besselPotentialSpace E F r p s p
  have hF := (UMD.beta_complex_ne_top_iff_real (E := F) hp.le).mp
    (UMD.beta_ne_top_iff.mpr (UMD.exists_cubeBound_hilbert hp hp_top))
  let e : C.ComplexMethodSpace θ ≃L[ℂ] H^{(1 - θ) * r + θ * s, p}(E, F) :=
    besselPotentialSpaceComplexMethodContinuousLinearEquiv E F r s p p hp hp_top hp hp_top hF hθ hpθ
  refine ⟨‖e.toContinuousLinearMap‖, fun u ↦ ?_⟩
  -- `u` is the element `(u, u)` of `H^{r,p} ∩ H^{s,p}`, whose norm in `[H^{r,p}, H^{s,p}]_θ` is
  -- at most the geometric mean of its two norms.
  let x : C.inter := ⟨(inclusion (hrt.trans hts) u, u), C.mem_inter_iff.2 (by simp [C])⟩
  have hx : inclusion hts u = (e (ComplexMethodSpace.ofInter θ x)).copy t ht.symm := by
    refine ext ?_
    rw [toDistr_copy _ ht.symm]
    simp [x, e, C, ComplexMethodSpace.toSum_ofInter ⟨hθ.1.le, hθ.2.le⟩]
  calc ‖inclusion hts u‖ = ‖e (ComplexMethodSpace.ofInter θ x)‖ := by
        rw [hx, norm_copy]
    _ ≤ ‖e.toContinuousLinearMap‖ * ‖ComplexMethodSpace.ofInter θ x‖ :=
        e.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.toContinuousLinearMap‖ * (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
        gcongr
        exact ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow θ x
    _ = _ := by rw [interFst_apply, interSnd_apply, mul_assoc]

end BesselPotentialSpace
