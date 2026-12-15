/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Mollify
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Young
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Convolution.Pairing
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Translation, convolution and mollification of solenoidal fields

The closed solenoidal subspace `Lᵖ_σ(E)` of `Lᵖ(E; E)` is invariant under translations, and
hence under convolution with an integrable scalar kernel: for `p < ∞` the convolution
`TauCeti.convolutionLp` is the `Lᵖ`-valued Bochner integral `∫ k(y) • u(· - y) dy` of
translates, and each pairing with a test gradient is a continuous linear functional, which
commutes with the Bochner integral and vanishes on every translate.

Mollification maps solenoidal fields to smooth ones: convolving a locally integrable solenoidal
field with a compactly supported `C¹` kernel produces a `C¹` field whose classical divergence
vanishes everywhere.
Combined with the approximate identity `TauCeti.tendsto_normedBumpLp`, every
field of `Lᵖ_σ`, `1 ≤ p < ∞`, is an `Lᵖ` limit of solenoidal fields with smooth
representatives.

## Main declarations

* `TauCeti.translateLp_mem_solenoidalLp_iff`: translation preserves and reflects `Lᵖ_σ`.
* `TauCeti.convolutionLp_mem_solenoidalLp`: convolution with a scalar kernel preserves `Lᵖ_σ`.
* `TauCeti.isSolenoidalOn_convolution`: the pointwise convolution of a field in `Lᵖ_σ` with an
  integrable scalar kernel is weakly solenoidal.
* `TauCeti.isSolenoidalOn_convolution_of_memLp`: so is the convolution of a field in `Lᵖ_σ`,
  `1 < p < ∞`, with a scalar kernel in the conjugate `L^q`, which is bounded but need not lie in
  any `Lʳ`, `r < ∞`.
* `TestFunction.mollifyCLM_mem_solenoidalSubmodule`: mollification preserves the smooth compactly
  supported solenoidal fields.
* `TauCeti.IsSolenoidalOn.trace_fderiv_convolution_eq_zero`: the mollification of a solenoidal
  field by a compactly supported `C¹` kernel has vanishing classical divergence at every point.
* `TauCeti.isSolenoidalOn_convolution_of_forall_isSolenoidalOn`: convolution with an integrable
  kernel that is itself solenoidal maps every `Lʳ` into the solenoidal fields.
* `TauCeti.mem_closure_contDiff_of_mem_solenoidalLp`: fields of `Lᵖ_σ` are `Lᵖ` limits of fields
  of `Lᵖ_σ` with smooth representatives.

## References

* T. Tao, *254A: Incompressible fluid equations*, Notes 1 (2018).
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.2.
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap Filter
open scoped ENNReal Convolution Distributions Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E}

section Translation

variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
  [IsLocallyFiniteMeasure μ]

/-- Translating an `Lᵖ` field preserves and reflects membership in the solenoidal subspace. -/
theorem translateLp_mem_solenoidalLp_iff {u : Lp E p μ} {a : E} :
    μ.translateLp p a u ∈ solenoidalLp E p μ ↔ u ∈ solenoidalLp E p μ := by
  suffices h : ∀ (v : Lp E p μ) (b : E), v ∈ solenoidalLp E p μ →
      μ.translateLp p b v ∈ solenoidalLp E p μ by
    refine ⟨fun hu ↦ ?_, h u a⟩
    have h' := h _ (-a) hu
    rwa [← Measure.translateLp_symm, LinearIsometryEquiv.symm_apply_apply] at h'
  intro v b hv
  rw [mem_solenoidalLp_iff] at hv ⊢
  exact (hv.comp_add_right (V := ⊤) (a := b) (mapsTo_univ _ _)).congr_ae
    (ae_restrict_of_ae (Measure.coeFn_translateLp b v).symm)

end Translation

section Convolution

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **Convolution preserves solenoidality.** For `p < ∞`, convolution with a scalar kernel maps
`Lᵖ_σ(E)` into itself. The kernel is unrestricted because `TauCeti.convolutionLp` is zero for a
non-integrable kernel. -/
theorem convolutionLp_mem_solenoidalLp (hp : p ≠ ∞) (k : E → ℝ) {u : Lp E p μ}
    (hu : u ∈ solenoidalLp E p μ) : convolutionLp hp k μ u ∈ solenoidalLp E p μ := by
  by_cases hk : Integrable k μ
  swap
  · rw [convolutionLp_of_not_integrable hp hk, zero_apply]
    exact zero_mem _
  rw [mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero]
  intro φ
  -- The pairing with `∇φ` is a continuous linear functional on `Lᵖ`, so it commutes with the
  -- `Lᵖ`-valued integral defining the convolution and vanishes on each translate of `u`.
  rw [convolutionLp_apply hp hk,
    ← integral_comp_comm _ (integrable_smul_translateLp hp hk u)]
  simp [fun y : E ↦ mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero.mp
    (translateLp_mem_solenoidalLp_iff (a := -y) |>.mpr hu) φ]

/-- The pointwise convolution `k ⋆ u` of a field `u ∈ Lᵖ_σ(E)`, `p < ∞`, with an integrable
scalar kernel is weakly solenoidal on the whole space. -/
theorem isSolenoidalOn_convolution (hp : p ≠ ∞) {k : E → ℝ} (hk : Integrable k μ)
    {u : Lp E p μ} (hu : u ∈ solenoidalLp E p μ) :
    IsSolenoidalOn μ ⊤ (k ⋆[lsmul ℝ ℝ, μ] (u : E → E)) :=
  (mem_solenoidalLp_iff.mp (convolutionLp_mem_solenoidalLp hp k hu)).congr_ae
    (ae_restrict_of_ae (convolutionLp_ae_eq_convolution_coeFn hp hk u))

/-- **Convolution with a kernel of the conjugate exponent.** Let `1 < p < ∞` and let `q` be the
conjugate exponent. The pointwise convolution `k ⋆ u` of a field `u ∈ Lᵖ_σ(E)` with a scalar
kernel `k ∈ L^q` is weakly solenoidal on the whole space. By Young's inequality, `k ⋆ u` is
bounded, but it need not lie in any `Lʳ` with `r < ∞`. -/
theorem isSolenoidalOn_convolution_of_memLp {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp : p ≠ ∞) (hq : q ≠ ∞) {k : E → ℝ} (hk : MemLp k q μ) {u : Lp E p μ}
    (hu : u ∈ solenoidalLp E p μ) : IsSolenoidalOn μ ⊤ (k ⋆[lsmul ℝ ℝ, μ] (u : E → E)) := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  have hpq : q⁻¹ + p⁻¹ = 1 + (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, add_zero, ENNReal.HolderTriple.inv_add_inv_eq_inv q p 1, inv_one]
  set C := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).convolutionLpL μ hpq
  -- The kernels `K ∈ L^q` with `K ⋆ u ∈ L^∞_σ` form a closed set. It contains the integrable
  -- kernels, which are dense in `L^q`.
  have hclosed : IsClosed {K : Lp ℝ q μ | C K u ∈ solenoidalLp E ∞ μ} :=
    (solenoidalLp E ∞ μ).isClosed.preimage (C.flip u).continuous
  have hK : C (hk.toLp k) u ∈ solenoidalLp E ∞ μ := by
    refine (hclosed.closure_subset_iff (s := {K : Lp ℝ q μ | MemLp K 1 μ})).2 (fun K hK ↦ ?_)
      ((Lp.dense_setOf_memLp (E := ℝ) (μ := μ) hq 1).closure_eq ▸ mem_univ _)
    rw [mem_ofPred_eq, mem_solenoidalLp_iff]
    exact (isSolenoidalOn_convolution hp (memLp_one_iff_integrable.1 hK) hu).congr_ae
      (ae_restrict_of_ae ((lsmul ℝ ℝ).coeFn_convolutionLpL hpq K u).symm)
  rw [← convolution_congr _ hk.coeFn_toLp .rfl]
  exact (mem_solenoidalLp_iff.1 hK).congr_ae
    (ae_restrict_of_ae ((lsmul ℝ ℝ).coeFn_convolutionLpL hpq _ u))

/-- **Mollification preserves solenoidal test fields.** -/
theorem _root_.TestFunction.mollifyCLM_mem_solenoidalSubmodule (ρ : ContDiffBump (0 : E))
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    TestFunction.mollifyCLM μ ρ φ ∈ TestFunction.solenoidalSubmodule ⊤ := by
  rw [TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)]
  have h := isSolenoidalOn_convolution ENNReal.one_ne_top ρ.integrable_normed
    (ambientToLp_mem_solenoidalLp_iff (p := 1) (μ := μ).2 hφ)
  rw [convolution_congr _ .rfl (TestFunction.coeFn_ambientToLp φ)] at h
  exact (funext (TestFunction.mollifyCLM_apply (μ := μ) (ρ := ρ) φ)) ▸ h

omit [Fact (1 ≤ p)] in
/-- **Mollification of solenoidal fields.** If `ρ` is a compactly supported `C¹` scalar kernel
and `u` is a solenoidal field on the whole space, then the `C¹` field `ρ ⋆ u` has vanishing
classical divergence at every point. Its smoothness is
`HasCompactSupport.contDiff_convolution_left`. Only local integrability of `u` is needed. For a
field of `Lᵖ_σ(E)`, the hypothesis is `mem_solenoidalLp_iff`. -/
theorem IsSolenoidalOn.trace_fderiv_convolution_eq_zero {u : E → E} (hu : IsSolenoidalOn μ ⊤ u)
    {ρ : E → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] u) x) = 0 := by
  have hloc : LocallyIntegrable u μ := by
    simpa [locallyIntegrableOn_univ] using (isSolenoidalOn_iff.1 hu).1
  set L := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL E
  have hint : Integrable (fun t ↦ L (fderiv ℝ ρ t) (u (x - t))) μ :=
    (hρc.fderiv ℝ).convolutionExists_left L (hρ.continuous_fderiv one_ne_zero) hloc x
  -- The divergence is the pairing of `u` with the gradient of the test function `ρ (x - ·)`.
  have htest := (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hu)
    |>.integral_inner_gradient_eq_neg_integral_mul_of_contDiff (φ := fun y ↦ ρ (x - y))
      (hρ.comp (contDiff_const.sub contDiff_id))
      (hρc.comp_homeomorph (Homeomorph.subLeft x)) (fun _ _ ↦ trivial)
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero, inner_gradient_right,
    fderiv_comp_const_sub, neg_apply, conj_trivial, integral_neg, neg_eq_zero] at htest
  have hL (t : E) : L (fderiv ℝ ρ t) (u (x - t)) = (fderiv ℝ ρ t).smulRight (u (x - t)) := by
    ext
    simp [L]
  have htr (t : E) : traceCLM ℝ E (L (fderiv ℝ ρ t) (u (x - t))) = fderiv ℝ ρ t (u (x - t)) := by
    rw [hL, traceCLM_apply]
    exact LinearMap.trace_smulRight _ _
  calc LinearMap.trace ℝ E (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] u) x)
      = traceCLM ℝ E (∫ t, L (fderiv ℝ ρ t) (u (x - t)) ∂μ) := by
        rw [(hρc.hasFDerivAt_convolution_left _ hρ hloc x).fderiv, convolution_def,
          traceCLM_apply]
    _ = ∫ t, fderiv ℝ ρ t (u (x - t)) ∂μ := by
        rw [← (traceCLM ℝ E).integral_comp_comm hint]
        simp only [htr]
    _ = ∫ y, fderiv ℝ ρ (x - y) (u y) ∂μ := by
        rw [← integral_sub_left_eq_self _ μ x]
        simp
    _ = 0 := htest

/-- For `p < ∞`, every field of `Lᵖ_σ(E)` is an `Lᵖ` limit of fields of `Lᵖ_σ(E)` with smooth
representatives: the mollifications `ρₙ ⋆ u` of `u` by the shrinking normalized smooth bumps
`ContDiffBump.shrinking`. -/
theorem mem_closure_contDiff_of_mem_solenoidalLp (hp : p ≠ ∞) {u : Lp E p μ}
    (hu : u ∈ solenoidalLp E p μ) :
    u ∈ closure {v : Lp E p μ | v ∈ solenoidalLp E p μ ∧
      ∃ w : E → E, ContDiff ℝ (⊤ : ℕ∞) w ∧ (v : E → E) =ᵐ[μ] w} := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  refine mem_closure_of_tendsto
    (tendsto_normedBumpLp hp (ContDiffBump.tendsto_rOut_shrinking one_pos) u)
    (Eventually.of_forall fun n ↦ ?_)
  rw [normedBumpLp_eq_convolutionLp]
  exact ⟨convolutionLp_mem_solenoidalLp hp _ hu, _,
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      ((Lp.memLp u).locallyIntegrable Fact.out),
    convolutionLp_ae_eq_convolution_coeFn hp (φ n).integrable_normed u⟩

end Convolution

section SolenoidalKernel

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Convolution with a solenoidal kernel.** Let `k` be an integrable kernel for which every
field `x ↦ L (k x) w` is solenoidal. Then the convolution of `k` with any `f ∈ Lʳ`, `1 ≤ r ≤ ∞`,
is solenoidal. -/
theorem isSolenoidalOn_convolution_of_forall_isSolenoidalOn {r : ℝ≥0∞} (hr : 1 ≤ r)
    (L : V →L[ℝ] W →L[ℝ] E) {k : E → V} {f : E → W} (hk : Integrable k μ) (hf : MemLp f r μ)
    (hL : ∀ w, IsSolenoidalOn μ ⊤ fun x ↦ L (k x) w) : IsSolenoidalOn μ ⊤ (k ⋆[L, μ] f) := by
  have : r.conjExponent.HolderConjugate r := (ENNReal.HolderConjugate.conjExponent hr).symm
  refine isSolenoidalOn_iff.2
    ⟨((hk.memLp_convolution L hf hr).locallyIntegrable hr).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ : MemLp (∇ (φ : E → ℝ)) r.conjExponent μ := by
    simpa only [TestFunction.gradientCLM_apply] using!
      (TestFunction.gradientCLM φ).continuous.memLp_of_hasCompactSupport
        (TestFunction.gradientCLM φ).hasCompactSupport
  -- Fubini moves the pairing with `∇φ` onto the translates of the kernel, where it vanishes.
  have h := hk.integral_bilin_convolution_eq_integral_integral hf hφ
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) L
  have hzero (y : E) : ∫ x, ⟪∇ (φ : E → ℝ) x, L (k (x - y)) (f y)⟫_ℝ ∂μ = 0 := by
    have hy := (hL (f y)).comp_add_right (V := ⊤) (a := -y) (mapsTo_univ _ _)
    simpa only [real_inner_comm, sub_eq_add_neg] using (isSolenoidalOn_iff.1 hy).2 φ
  exact (integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)).trans
    (h.trans (integral_eq_zero_of_ae (.of_forall hzero)))

end SolenoidalKernel

end TauCeti
