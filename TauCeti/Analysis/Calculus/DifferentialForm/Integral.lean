/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Along
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.Alternating

/-!
# Compactly supported exact top forms on a vector space

A compactly supported C1 form has an integrable exterior derivative whose top-degree
coefficient integrates to zero against the Haar measure of any basis
(`Module.Basis.integral_extDeriv_eq_zero`); the form may take values in any normed space.
Integration by parts for forms is the identity `∫ dφ ∧ ψ = -(-1) ^ k ∫ φ ∧ dψ` for real-valued
forms, where `ψ` is `C¹` with compact support and `φ`, of degree `k`, is `C¹` at every point of the
support of `ψ` (`Module.Basis.integral_extDeriv_wedge_eq_integral_wedge_extDeriv`). Both are the
cases `P = id` of the results for the exterior derivative along a linear map `P : V → E`
(`ContinuousLinearMap.extDerivAlong`) and forms on `V` depending on a point of `E`,
`ContinuousLinearMap.integral_extDerivAlong_eq_zero` and
`ContinuousLinearMap.integral_pairedWedge_extDerivAlong`. The latter holds for the paired wedge of
vector-valued forms.

The integral of a wedge `ω ∧ η` with `η` vanishing outside a set `K` is bounded by a constant
depending only on the evaluation vectors times `sup ‖η‖ ∫_K ‖ω‖`
(`TauCeti.abs_integral_wedge_apply_le`, `Module.Basis.exists_abs_integral_wedge_le`).
So when the mass `∫_K ‖ω_i‖` of a family of forms on a compact set `K` tends to `0`, their pairings
with a fixed form vanishing off `K` tend to `0` (`TauCeti.tendsto_integral_wedge_apply_nhds_zero`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace ContinuousLinearMap

open ContinuousAlternatingMap TauCeti

section Integral

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ω : E → V [⋀^Fin n]→L[ℝ] F}
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Stokes' theorem for the exterior derivative along a linear map.** If `ω` is `C¹` with compact
support, then every coefficient of `D_P ω` has integral zero. -/
theorem integral_extDerivAlong_eq_zero (P : V →L[ℝ] E) (hω : ContDiff ℝ 1 ω)
    (hc : HasCompactSupport ω) (v : Fin (n + 1) → V) : ∫ x, extDerivAlong P ω x v ∂μ = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · exact integral_of_not_completeSpace hF
  -- On a space of infinite dimension only the zero function is continuous with compact support.
  rcases hc.eq_zero_or_finiteDimensional ℝ hω.continuous with rfl | _
  · simp
  have h := (ContinuousAlternatingMap.apply ℝ V F v ∘L extDerivAlongCLM P).integral_comp_comm
    ((hω.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (μ := μ)
      (hc.fderiv (𝕜 := ℝ)))
  rw [integral_fderiv_eq_zero_of_hasCompactSupport hω hc, _root_.map_zero] at h
  simpa [← extDerivAlong_def] using h

/-- **Integration by parts for the exterior derivative along a linear map.** If `ψ` is `C¹` with
compact support and `φ`, of degree `k`, is `C¹` at every point of the support of `ψ`, then the
coefficients of `φ ∧ D_P ψ` have the integrals of those of
`(-1) ^ (k + 1) • D_P φ ∧ ψ`. The degrees `k + 1 + l` and `k + (l + 1)` are identified with
`k + l + 1` by `Fin.cast`. -/
theorem integral_pairedWedge_extDerivAlong {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k l : ℕ} (P : V →L[ℝ] E)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {φ : E → V [⋀^Fin k]→L[ℝ] F₁} {ψ : E → V [⋀^Fin l]→L[ℝ] F₂}
    (hφ : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 φ x) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (v : Fin (k + l + 1) → V) :
    ∫ x, pairedWedge B B.continuous₂ (φ x) (extDerivAlong P ψ x)
        (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) ∂μ =
      (-1 : ℝ) ^ (k + 1) • ∫ x, pairedWedge B B.continuous₂ (extDerivAlong P φ x) (ψ x)
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) ∂μ := by
  rcases hc.eq_zero_or_finiteDimensional ℝ hψ.continuous with rfl | _
  · simp
  -- A globally `C¹` function `Φ` equal to `φ` near the support of `ψ` gives the same integrands.
  obtain ⟨Φ, hΦ, -, hΦφ⟩ := hc.isCompact.exists_contDiff_eventuallyEq 1 hφ
  have hΦ₁ (x : E) : pairedWedge B B.continuous₂ (φ x) (extDerivAlong P ψ x) =
      pairedWedge B B.continuous₂ (Φ x) (extDerivAlong P ψ x) := by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hΦφ x hx).eq_of_nhds]
    · simp [(notMem_tsupport_iff_eventuallyEq.1 hx).extDerivAlong_eq P]
  have hΦ₂ (x : E) : pairedWedge B B.continuous₂ (extDerivAlong P φ x) (ψ x) =
      pairedWedge B B.continuous₂ (extDerivAlong P Φ x) (ψ x) := by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hΦφ x hx).extDerivAlong_eq P]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [hΦ₁, hΦ₂]
  have hw : ContDiff ℝ 1 fun x ↦ pairedWedge B B.continuous₂ (Φ x) (ψ x) :=
    contDiff_const.pairedWedge hΦ hψ
  have h0 := integral_extDerivAlong_eq_zero (μ := μ) P hw
    (hc.pairedWedge_left (μ := fun _ ↦ B)) v
  simp only [extDerivAlong_pairedWedge P B (hΦ.differentiable one_ne_zero _)
    (hψ.differentiable one_ne_zero _)] at h0
  have h1 := B.integrable_pairedWedge_apply (μ := μ)
    (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega))
    (hΦ.extDerivAlong P (s := 0) (by simp)).continuous.continuousOn hψ.continuous hc
  have h2 := B.integrable_pairedWedge_apply (μ := μ)
    (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) hΦ.continuous.continuousOn
    (hψ.extDerivAlong P (s := 0) (by simp)).continuous (hc.extDerivAlong P)
  rw [integral_add h1 (h2.fun_smul _), integral_smul] at h0
  simpa [neg_one_pow_smul_neg_one_pow_smul, pow_succ] using
    congrArg ((-1 : ℝ) ^ k • ·) (eq_neg_of_add_eq_zero_right h0)

end Integral

end ContinuousLinearMap

namespace TauCeti

/-- A compactly supported C1 form has an integrable exterior derivative, and the top-degree
coefficient integrates to zero for every basis and its normalized Haar measure. -/
theorem _root_.Module.Basis.integral_extDeriv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ E) {ω : E → E [⋀^Fin n]→L[ℝ] F}
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    Integrable (fun x ↦ extDeriv ω x b) b.addHaar ∧
      (∫ x, extDeriv ω x b ∂b.addHaar) = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine ⟨((contDiff_extDeriv hω (zero_add 1).le).continuous.eval_const _)
    |>.integrable_of_hasCompactSupport (hc.extDeriv.mono fun x hx h ↦ hx (by simp [h])), ?_⟩
  simpa using (ContinuousLinearMap.id ℝ E).integral_extDerivAlong_eq_zero (μ := b.addHaar) hω hc b

open ContinuousAlternatingMap in
/-- **Integration by parts for differential forms.** Let `φ` and `ψ` be real-valued forms of
degrees `k` and `l` on a space of dimension `N = k + l + 1`. If `ψ` is `C¹` with compact support and
`φ` is `C¹` at every point of the support of `ψ`, then
`∫ dφ ∧ ψ = -(-1) ^ k ∫ φ ∧ dψ`. The top-degree coefficients are taken on a basis `b` and
integrated against its Haar measure; the degrees `k + 1 + l` and `k + (l + 1)` of the two wedges
are identified with `N` by `Fin.cast`. -/
theorem _root_.Module.Basis.integral_extDeriv_wedge_eq_integral_wedge_extDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k l N : ℕ} (b : Module.Basis (Fin N) ℝ E) (hN : k + l + 1 = N)
    {φ : E → E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    (hφ : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 φ x) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, wedge (extDeriv φ x) (ψ x) (b ∘ Fin.cast (by omega)) ∂b.addHaar =
      -(-1 : ℝ) ^ k * ∫ x, wedge (φ x) (extDeriv ψ x) (b ∘ Fin.cast (by omega)) ∂b.addHaar := by
  subst hN
  have h := (ContinuousLinearMap.id ℝ E).integral_pairedWedge_extDerivAlong (μ := b.addHaar)
    (.mul ℝ ℝ) hφ hψ hc b
  simp only [ContinuousLinearMap.extDerivAlong_id, ← wedge_def] at h
  rw [h, show -(-1 : ℝ) ^ k = (-1) ^ (k + 1) by ring, ← smul_eq_mul,
    neg_one_pow_smul_neg_one_pow_smul]

open ContinuousAlternatingMap in
/-- The integral of the top-degree coefficient `(ω ∧ η)(v)` of the wedge of a form `ω` with a form
`η` vanishing outside a measurable set `K` is at most `C(k + l, k) ∏ ‖v i‖` times `A ∫_K G`, when
`‖ω‖ ≤ G` on `K` and `‖η‖ ≤ A`. -/
theorem abs_integral_wedge_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {k l : ℕ} {μ : Measure E} {ω : E → E [⋀^Fin k]→L[ℝ] ℝ}
    {η : E → E [⋀^Fin l]→L[ℝ] ℝ} {K : Set E} {G : E → ℝ} {A : ℝ} (v : Fin (k + l) → E)
    (hK : MeasurableSet K) (hη0 : ∀ x ∉ K, η x = 0) (hG : IntegrableOn G K μ)
    (hωG : ∀ x ∈ K, ‖ω x‖ ≤ G x) (hηA : ∀ x, ‖η x‖ ≤ A) :
    |∫ x, wedge (ω x) (η x) v ∂μ| ≤
      (k + l).choose k * (∏ i, ‖v i‖) * (A * ∫ x in K, G x ∂μ) := by
  have hvan (x : E) (hx : x ∉ K) : wedge (ω x) (η x) v = 0 := by
    simp [hη0 x hx, wedge_def]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← integral_const_mul,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hG.const_mul _).const_mul _)
    (ae_restrict_of_forall_mem hK fun x hx ↦ ?_)
  have hG0 : 0 ≤ G x := (norm_nonneg _).trans (hωG x hx)
  calc ‖wedge (ω x) (η x) v‖ ≤ ‖wedge (ω x) (η x)‖ * ∏ i, ‖v i‖ :=
        (wedge (ω x) (η x)).le_opNorm _
    _ ≤ (k + l).choose k * ‖ω x‖ * ‖η x‖ * ∏ i, ‖v i‖ := by
        gcongr
        exact norm_wedge_le _ _
    _ ≤ (k + l).choose k * G x * A * ∏ i, ‖v i‖ := by
        gcongr
        exacts [hωG x hx, hηA x]
    _ = _ := by ring

/-- The integral of the wedge of a form `ω` with a form `η` vanishing outside a set `K` is at
most a constant depending only on the basis `b` times `A ∫_K G`, when `‖ω‖ ≤ G` on `K` and
`‖η‖ ≤ A`. -/
theorem _root_.Module.Basis.exists_abs_integral_wedge_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {k l : ℕ}
    (b : Module.Basis (Fin (k + l)) ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ω : E → E [⋀^Fin k]→L[ℝ] ℝ⦄ ⦃η : E → E [⋀^Fin l]→L[ℝ] ℝ⦄ ⦃K : Set E⦄
      ⦃G : E → ℝ⦄ ⦃A : ℝ⦄, MeasurableSet K → (∀ x ∉ K, η x = 0) →
      IntegrableOn G K b.addHaar → (∀ x ∈ K, ‖ω x‖ ≤ G x) → (∀ x, ‖η x‖ ≤ A) →
      |∫ x, ContinuousAlternatingMap.wedge (ω x) (η x) b ∂b.addHaar| ≤
        C * (A * ∫ x in K, G x ∂b.addHaar) :=
  ⟨(k + l).choose k * ∏ i, ‖b i‖, by positivity, fun _ _ _ _ _ hK hη0 hG hωG hηA ↦
    abs_integral_wedge_apply_le b hK hη0 hG hωG hηA⟩

open ContinuousAlternatingMap Filter Topology in
/-- If the mass `∫_S ‖ω_i‖` of forms `ω_i` on a compact set `S` tends to `0`, then their pairings
`∫ (ω_i ∧ η)(v)` with a form `η` that is continuous on `S` and vanishes off `S` tend to `0`. -/
theorem tendsto_integral_wedge_apply_nhds_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {k l : ℕ} {ι : Type*}
    {L : Filter ι} {μ : Measure E} {S : Set E} {ω : ι → E → E [⋀^Fin k]→L[ℝ] ℝ}
    {η : E → E [⋀^Fin l]→L[ℝ] ℝ} (v : Fin (k + l) → E) (hS : IsCompact S) (hη : ContinuousOn η S)
    (hηS : ∀ x ∉ S, η x = 0) (hω : ∀ᶠ i in L, IntegrableOn (ω i) S μ)
    (hmass : Tendsto (fun i ↦ ∫ x in S, ‖ω i x‖ ∂μ) L (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, wedge (ω i x) (η x) v ∂μ) L (𝓝 0) := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hη
  have hηA (x : E) : ‖η x‖ ≤ max A 0 := by
    by_cases hx : x ∈ S
    · exact (hA x hx).trans (le_max_left _ _)
    · simp [hηS x hx]
  refine squeeze_zero_norm' ?_
    (by simpa using hmass.const_mul ((k + l).choose k * (∏ j, ‖v j‖) * max A 0))
  filter_upwards [hω] with i hωi
  rw [Real.norm_eq_abs]
  exact (abs_integral_wedge_apply_le v hS.measurableSet hηS hωi.norm (fun _ _ ↦ le_rfl)
    hηA).trans_eq (by ring)

end TauCeti
