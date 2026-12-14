/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Solenoidal subspaces

In `Lᵖ`, the solenoidal fields form the intersection of the kernels of the continuous pairings
`TauCeti.testGradientPairingCLM` with scalar test gradients. At `p = 2`, these pairings are
Hilbert space inner products, so the closed subspace is the orthogonal complement of the closed
span of the test gradients, given by `TauCeti.wassersteinTangentSpace`, and its orthogonal
complement is that closed span (`TauCeti.orthogonal_solenoidalLp_two`).

The class in `Lᵖ` of a test field lies in the solenoidal subspace exactly when the test field has
zero divergence (`TauCeti.ambientToLp_mem_solenoidalLp_iff`).
Weak derivatives of solenoidal fields are solenoidal
(`TauCeti.HasWeakLineDerivOn.mem_solenoidalLp`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

section Lp

variable [CompleteSpace E] (E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- The continuous linear functional `u ↦ ∫ ⟪u, ∇φ⟫ dμ` on `Lᵖ(μ; E)` pairing a field with the
gradient of a scalar test function `φ`, for every `1 ≤ p ≤ ∞`. -/
noncomputable def testGradientPairingCLM (φ : 𝓓((⊤ : Opens E), ℝ)) : Lp E p μ →L[ℝ] ℝ :=
  haveI : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  MemLp.innerLpCLM ℝ ((TestFunction.gradientCLM φ).continuous.memLp_of_hasCompactSupport
    (p := p.conjExponent) (μ := μ) (TestFunction.gradientCLM φ).hasCompactSupport)

/-- The closed subspace of `Lᵖ(μ; E)` annihilating scalar test gradients.
It is defined by continuous pairings with test gradients, including at `p = 1` and `p = ∞`. -/
noncomputable def solenoidalLp : ClosedSubmodule ℝ (Lp E p μ) :=
  ⨅ φ : 𝓓((⊤ : Opens E), ℝ), (⊥ : ClosedSubmodule ℝ ℝ).comap (testGradientPairingCLM E p μ φ)

variable {E p μ}

/-- The test-gradient pairing of `u` is the integral of `⟪u, ∇φ⟫`. -/
theorem testGradientPairingCLM_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (u : Lp E p μ) :
    testGradientPairingCLM E p μ φ u = ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
  simp_rw [testGradientPairingCLM, MemLp.innerLpCLM_apply, TestFunction.gradientCLM_apply,
    real_inner_comm]

/-- Membership in the closed solenoidal subspace is equivalent to every test-gradient pairing
vanishing. -/
theorem mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero {u : Lp E p μ} :
    u ∈ solenoidalLp E p μ ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ), testGradientPairingCLM E p μ φ u = 0 := by
  simp only [solenoidalLp, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot]

/-- Membership in the closed solenoidal subspace is equivalent to annihilating every test
gradient. -/
theorem mem_solenoidalLp_iff_integral_inner_eq_zero {u : Lp E p μ} :
    u ∈ solenoidalLp E p μ ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  simp only [mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero, testGradientPairingCLM_apply]

/-- **Weak derivatives of solenoidal fields are solenoidal:** if `u ∈ Lᵖ_σ` has weak derivative
`u' ∈ Lᵖ` in the direction `v` on the whole space, then `u' ∈ Lᵖ_σ`. Testing `u'` against `∇φ`
amounts to testing `u` against `∂ᵥ∇φ = ∇∂ᵥφ`. -/
theorem HasWeakLineDerivOn.mem_solenoidalLp [FiniteDimensional ℝ E] {u u' : Lp E p μ} {v : E}
    (h : HasWeakLineDerivOn μ ⊤ u u' v) (hu : u ∈ solenoidalLp E p μ) :
    u' ∈ solenoidalLp E p μ := by
  rw [mem_solenoidalLp_iff_integral_inner_eq_zero] at hu ⊢
  intro φ
  -- Directional derivatives commute with the gradient: `∂ᵥ∇φ = ∇∂ᵥφ`.
  have hcomm (x : E) : lineDeriv ℝ (∇ (φ : E → ℝ)) x v =
      ∇ (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ v φ : E → ℝ) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (φ : E → ℝ)) x :=
      (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    have hL : HasFDerivAt (∇ (φ : E → ℝ))
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x)) x :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
        hd.hasFDerivAt
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [(hL.hasLineDerivAt v).lineDeriv, real_inner_comm w (∇ _ x),
      ← TestFunction.lineDerivCLM_apply_eq_inner (k := ⊤) _ le_top,
      TestFunction.lineDerivCLM_lineDerivCLM_apply _ le_top le_top]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_symm_apply]
    exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have e := h.integral_inner_lineDeriv_eq_neg (TestFunction.gradientCLM φ)
  simp only [TestFunction.gradientCLM_apply, hcomm, real_inner_comm (u _), real_inner_comm (u' _),
    hu] at e
  exact neg_eq_zero.1 e.symm

end Lp

/-- The closed solenoidal subspace consists of precisely the fields whose representatives
have weak divergence zero on the whole space. -/
@[simp]
theorem mem_solenoidalLp_iff [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {u : Lp E p μ} :
    u ∈ solenoidalLp E p μ ↔ IsSolenoidalOn μ ⊤ (u : E → E) := by
  have hu : LocallyIntegrableOn (u : E → E) (⊤ : Opens E) μ :=
    ((Lp.memLp u).locallyIntegrable Fact.out).locallyIntegrableOn _
  rw [mem_solenoidalLp_iff_integral_inner_eq_zero, isSolenoidalOn_iff, and_iff_right hu]

/-- The class in `Lᵖ` of a test field is solenoidal exactly when the test field is. -/
theorem ambientToLp_mem_solenoidalLp_iff [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : 𝓓((⊤ : Opens E), E)} :
    TestFunction.ambientToLp ℝ p μ φ ∈ solenoidalLp E p μ ↔
      φ ∈ TestFunction.solenoidalSubmodule ⊤ := by
  have h := ae_restrict_of_ae (s := ((⊤ : Opens E) : Set E))
    (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := μ) φ)
  rw [mem_solenoidalLp_iff, TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)]
  exact ⟨fun hφ ↦ hφ.congr_ae h, fun hφ ↦ hφ.congr_ae (.symm h)⟩

/-- The solenoidal `L²(μ)` fields are orthogonal to the closed span of the test gradients,
which is `wassersteinTangentSpace μ`. -/
theorem solenoidalLp_two_eq_orthogonal_wassersteinTangentSpace [FiniteDimensional ℝ E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    (solenoidalLp E 2 μ).toSubmodule = (wassersteinTangentSpace μ)ᗮ := by
  ext u
  rw [ClosedSubmodule.mem_toSubmodule_iff, mem_solenoidalLp_iff_integral_inner_eq_zero,
    mem_orthogonal_wassersteinTangentSpace_iff]
  constructor
  · intro h φ hφ hc
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hc, by simp⟩
    simpa [inner_gradient_right, ψ] using h ψ
  · intro h φ
    simpa [inner_gradient_right] using h φ φ.contDiff φ.hasCompactSupport

/-- **Helmholtz–Weyl, abstract form.** The orthogonal complement of the solenoidal fields in
`L²(μ; E)` is the closure of the gradients of smooth compactly supported functions. -/
theorem orthogonal_solenoidalLp_two [FiniteDimensional ℝ E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] :
    (solenoidalLp E 2 μ).toSubmoduleᗮ = wassersteinTangentSpace μ := by
  rw [solenoidalLp_two_eq_orthogonal_wassersteinTangentSpace, Submodule.orthogonal_orthogonal]

end TauCeti
