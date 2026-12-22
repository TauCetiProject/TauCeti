/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Distribution.TestFunction.Curl
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Pairing
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Curl-free fields in `Lᵖ`

A field `u ∈ Lᵖ(μ; E)`, `1 ≤ p ≤ ∞`, is **curl free** when its distributional derivatives are
symmetric, `∂_b ⟪a, u⟫ = ∂_a ⟪b, u⟫` for all directions `a` and `b`; tested against a test
function `φ`, this is `∫ ∂_b φ ⟪a, u⟫ = ∫ ∂_a φ ⟪b, u⟫`. Equivalently, `u` pairs to zero with the
curls `∂_b φ • a - ∂_a φ • b` of test functions (`TestFunction.curlCLM`). Each such pairing is a
continuous linear functional on `Lᵖ`, so the curl-free fields form a closed subspace. A weak
gradient in `Lᵖ` is curl free, by the symmetry of weak second derivatives.

## Main declarations

* `TauCeti.curlFreeLp`: the closed subspace of curl-free fields in `Lᵖ(μ; E)`, with
  `TauCeti.mem_curlFreeLp_iff`, `TauCeti.mem_curlFreeLp_iff_integral_inner_curlCLM_eq_zero` and
  `TauCeti.le_curlFreeLp_iff` its membership and inclusion criteria.
* `TauCeti.HasWeakFDerivOn.mem_curlFreeLp`: a weak gradient in `Lᵖ` is curl free.
* `TauCeti.mem_curlFreeLp_of_ae_eq_convolution`: convolution with an integrable `C¹` kernel that is
  itself curl free maps `L²` into the curl-free fields.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace LineDeriv
open scoped Convolution ENNReal Distributions RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- The continuous linear functional on `Lᵖ(μ; E)` pairing a field with the curl of a test
function. -/
private def curlPairingCLM (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E) : Lp E p μ →L[ℝ] ℝ :=
  haveI : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  MemLp.innerLpCLM ℝ ((TestFunction.curlCLM a b φ).continuous.memLp_of_hasCompactSupport
    (p := p.conjExponent) (μ := μ) (TestFunction.curlCLM a b φ).hasCompactSupport)

variable (E p μ) in
/-- The closed subspace of `Lᵖ(μ; E)` of **curl-free fields**: the fields `u` whose
distributional derivatives are symmetric, `∂_b ⟪a, u⟫ = ∂_a ⟪b, u⟫` for all directions `a` and
`b` (see `TauCeti.mem_curlFreeLp_iff`). -/
def curlFreeLp : ClosedSubmodule ℝ (Lp E p μ) :=
  ⨅ t : 𝓓((⊤ : Opens E), ℝ) × E × E,
    (⊥ : ClosedSubmodule ℝ ℝ).comap (curlPairingCLM t.1 t.2.1 t.2.2)

/-- A field is curl free exactly when it pairs to zero with the curl `∂_b φ • a - ∂_a φ • b` of
every test function `φ`, for all directions `a` and `b`. -/
theorem mem_curlFreeLp_iff_integral_inner_curlCLM_eq_zero {u : Lp E p μ} :
    u ∈ curlFreeLp E p μ ↔ ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E),
      ∫ x, ⟪TestFunction.curlCLM a b φ x, u x⟫ ∂μ = 0 := by
  simp only [curlFreeLp, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, curlPairingCLM, MemLp.innerLpCLM_apply, Prod.forall]

/-- A field is curl free exactly when `∫ ∂_b φ ⟪a, u⟫ = ∫ ∂_a φ ⟪b, u⟫` for every test function
`φ` and all directions `a` and `b`. -/
theorem mem_curlFreeLp_iff {u : Lp E p μ} :
    u ∈ curlFreeLp E p μ ↔ ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E),
      ∫ x, (∂_{b} φ) x * ⟪a, u x⟫ ∂μ = ∫ x, (∂_{a} φ) x * ⟪b, u x⟫ ∂μ := by
  have h (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E) : ∫ x, ⟪TestFunction.curlCLM a b φ x, u x⟫ ∂μ =
      ∫ x, (∂_{b} φ) x * ⟪a, u x⟫ ∂μ - ∫ x, (∂_{a} φ) x * ⟪b, u x⟫ ∂μ := by
    rw [← integral_sub ((∂_{b} φ).integrable_mul_inner_of_memLp (Lp.memLp u) a)
      ((∂_{a} φ).integrable_mul_inner_of_memLp (Lp.memLp u) b)]
    simp only [TestFunction.curlCLM_apply, inner_sub_left, real_inner_smul_left]
  simp only [mem_curlFreeLp_iff_integral_inner_curlCLM_eq_zero, h, sub_eq_zero]

/-- A subspace of `Lᵖ(μ; E)` consists of curl-free fields exactly when each of its elements
satisfies `∫ ∂_b φ ⟪a, u⟫ = ∫ ∂_a φ ⟪b, u⟫` for every test function `φ` and all directions `a`
and `b`. -/
theorem le_curlFreeLp_iff {K : Submodule ℝ (Lp E p μ)} :
    K ≤ (curlFreeLp E p μ).toSubmodule ↔ ∀ u ∈ K, ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E),
      ∫ x, (∂_{b} φ) x * ⟪a, u x⟫ ∂μ = ∫ x, (∂_{a} φ) x * ⟪b, u x⟫ ∂μ := by
  simp only [IsMemLE.le_iff_mem_imp_mem, ClosedSubmodule.mem_toSubmodule_iff, mem_curlFreeLp_iff]

/-- **A weak gradient in `Lᵖ` is curl free**, by the symmetry of weak second derivatives. -/
theorem HasWeakFDerivOn.mem_curlFreeLp {q : E → ℝ} {w : Lp E p μ}
    (hq : HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ (w x)) : w ∈ curlFreeLp E p μ := by
  refine mem_curlFreeLp_iff.2 fun φ a b ↦ ?_
  have h := (hq.hasWeakLineDerivOn a).integral_inner_lineDeriv_comm (hq.hasWeakLineDerivOn b) φ
  simpa [TestFunction.lineDerivOp_apply, real_inner_comm, mul_comm] using h

/-- **Convolution with a curl-free kernel.** Let `k` be an integrable kernel for which every field
`x ↦ L (k x) w` is `C¹` with a symmetric derivative. Then the convolution of `k` with any
`f ∈ L²` is curl free. -/
theorem mem_curlFreeLp_of_ae_eq_convolution [FiniteDimensional ℝ E] {ν : Measure E}
    [ν.IsAddHaarMeasure] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W →L[ℝ] E) {k : E → V}
    {f : E → W} (hk : Integrable k ν) (hf : MemLp f 2 ν)
    (hL : ∀ w, ContDiff ℝ 1 fun x ↦ L (k x) w)
    (hsymm : ∀ w x a b, ⟪a, fderiv ℝ (fun y ↦ L (k y) w) x b⟫ =
      ⟪b, fderiv ℝ (fun y ↦ L (k y) w) x a⟫)
    {u : Lp E 2 ν} (hu : u =ᵐ[ν] k ⋆[L, ν] f) : u ∈ curlFreeLp E 2 ν := by
  refine mem_curlFreeLp_iff.2 fun φ a b ↦ ?_
  -- Fubini moves the pairing with `∂_b φ` onto the translates of the kernel.
  have hfub (a b : E) : ∫ x, (∂_{b} φ) x * ⟪a, u x⟫ ∂ν =
      ∫ y, ∫ x, (∂_{b} φ) x * ⟪a, L (k (x - y)) (f y)⟫ ∂ν ∂ν := by
    have hφ : MemLp (∂_{b} φ : 𝓓((⊤ : Opens E), ℝ)) 2 ν :=
      (∂_{b} φ).continuous.memLp_of_hasCompactSupport (∂_{b} φ).hasCompactSupport
    have h := hk.integral_bilin_convolution_eq_integral_integral hf hφ
      ((ContinuousLinearMap.lsmul ℝ ℝ).flip (innerSL ℝ a)) L
    exact (integral_congr_ae
      (hu.mono fun x hx ↦ congrArg (fun v ↦ (∂_{b} φ) x * ⟪a, v⟫) hx)).trans h
  -- Integration by parts turns it into the pairing of `φ` with the derivative of the translate.
  have hparts (y a b : E) : ∫ x, (∂_{b} φ) x * ⟪a, L (k (x - y)) (f y)⟫ ∂ν =
      -∫ x, φ x * ⟪a, fderiv ℝ (fun z ↦ L (k z) (f y)) (x - y) b⟫ ∂ν := by
    have hC : ContDiff ℝ 1 fun x ↦ ⟪a, L (k (x - y)) (f y)⟫ :=
      (innerSL ℝ a).contDiff.comp ((hL (f y)).comp (contDiff_id.sub contDiff_const))
    have h := (hC.contDiffOn.hasWeakFDerivOn_fderiv (μ := ν) (Ω := ⊤)).hasWeakLineDerivOn b
      |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hD (x : E) : fderiv ℝ (fun x ↦ ⟪a, L (k (x - y)) (f y)⟫) x b =
        ⟪a, fderiv ℝ (fun z ↦ L (k z) (f y)) (x - y) b⟫ := by
      have hy := (((hL (f y)).differentiable one_ne_zero (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y))
      exact congr($(((innerSL ℝ a).hasFDerivAt.comp x hy).fderiv) b)
    simpa only [smul_eq_mul, hD, TestFunction.lineDerivOp_apply] using h
  simp only [hfub, hparts, hsymm _ _ a b]

end TauCeti
