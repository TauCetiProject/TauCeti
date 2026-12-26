/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply

/-!
# Pulling operator fields through conditional expectations

Let `m ≤ m0` be a sub-σ-algebra and `v : α → E →L[ℝ] F` an operator field that is only
*strongly* `m`-measurable: for each fixed vector `x`, the orbit `ω ↦ v ω x` is strongly
`m`-measurable. The operator-valued map `v` itself need not be strongly measurable for the operator
norm, and no bound on `‖v ω‖` is assumed. Such fields are the coefficients of martingale transforms
with operator-valued predictable multipliers.

The main result is the pull-out property for relative conditional expectations
(`TauCeti.IsRelativeCondExp.clm_apply_of_forall`): if `g` is a relative conditional expectation of
a σ-integrable `f`, then `ω ↦ v ω (g ω)` is a relative conditional expectation of
`ω ↦ v ω (f ω)`. The trimmed measure need not be σ-finite. For Mathlib's conditional expectation
this gives `μ[v f | m] = v μ[f | m]` almost everywhere whenever `f` and `v f` are integrable
(`TauCeti.condExp_clm_apply_of_forall`).

For a continuous bilinear map `B` and an almost everywhere strongly `m`-measurable factor `a`, the
field `ω ↦ B (a ω)` has strongly `m`-measurable orbits, so `x ↦ B (a x) (g x)` is a relative
conditional expectation of `x ↦ B (a x) (f x)`
(`TauCeti.IsRelativeCondExp.bilin_of_aestronglyMeasurable_left`). Consequently, on an
`m`-measurable set on which both mixed pairings `B f v` and `B u k` of two σ-integrable functions
and their relative conditional expectations are integrable, the twice-conditioned pairing `B u v`
is integrable and all three pairings have the same integral
(`TauCeti.IsRelativeCondExp.setIntegral_bilin_eq`). On the whole space this makes Mathlib's
conditional expectation its own transpose, `∫ B f μ[k | m] = ∫ B μ[f | m] k`
(`TauCeti.integral_bilin_condExp_right_eq_left`). For Hilbert-valued `f`, the integral of the
pairing of the error `f - g` with any `m`-measurable function vanishes; when the pairing is
integrable, this is the orthogonality of the error to that function
(`TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero`).

An operator field that is only strongly measurable admits no approximation by simple
`m`-measurable fields, so the proof approximates the vector instead, in three steps.

* For an integrable input and an operator field bounded almost everywhere, Mathlib's conditional
  expectation commutes with the field. For indicators of constants this is the scalar pull-out
  property, and the identity passes to all integrable inputs by additivity and `L¹` continuity.
* The bound is needed only on a closed separable subspace containing the values of the inputs,
  which is a Banach space in its own right. On the `m`-measurable sets where the field is bounded
  on a countable dense subset of that subspace, it is bounded on the whole subspace.
* On such a set, the identity of set integrals is transported to the finite measure with density
  `‖f‖ + ‖g‖`, on which conditional expectations exist although `μ.trim hm` may fail to be
  σ-finite.

## Main results

* `TauCeti.IsRelativeCondExp.clm_apply_of_forall`: a strongly `m`-measurable operator field passes
  through relative conditional expectations.
* `TauCeti.condExp_clm_apply_of_forall`: the same for Mathlib's conditional expectation.
* `TauCeti.IsRelativeCondExp.bilin_of_aestronglyMeasurable_left`,
  `TauCeti.IsRelativeCondExp.bilin_of_aestronglyMeasurable_right`: pulling an `m`-measurable
  factor out of a bilinear map.
* `TauCeti.IsRelativeCondExp.setIntegral_bilin_eq`: the two mixed pairings and the twice-conditioned
  pairing have equal integrals.
* `TauCeti.integral_bilin_condExp_right_eq_left`: Mathlib's conditional expectation is its own
  transpose under integral pairings.
* `TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero`: the conditioning error is orthogonal
  to `m`-measurable functions whenever the pairing is integrable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6 (conditional expectations on general measure spaces) and §3.5 (martingale
  transforms with operator-valued multipliers).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α E F : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

section Bounded

/-- Orbitwise essentially bounded operator fields preserve sigma-integrability on the
same conditioning cover. Only the fixed-vector evaluations must be measurable. -/
theorem SigmaIntegrable.clm_apply_of_forall {f : α → E} (hf : SigmaIntegrable m f μ)
    {A : α → E →L[ℝ] F} (hA : ∀ x, AEStronglyMeasurable (fun ω ↦ A ω x) μ)
    {C : ℝ} (hC : ∀ x, ∀ᵐ ω ∂μ, ‖A ω x‖ ≤ C * ‖x‖) :
    SigmaIntegrable m (fun ω ↦ A ω (f ω)) μ := by
  obtain ⟨s, hs, hsu, hfs⟩ := sigmaIntegrable_def.mp hf
  refine sigmaIntegrable_def.mpr ⟨s, hs, hsu, fun n ↦ ?_⟩
  exact memLp_one_iff_integrable.mp <| (memLp_one_iff_integrable.mpr (hfs n)).clm_apply_of_forall
    (fun x ↦ (hA x).restrict) (fun x ↦ ae_restrict_of_ae (hC x))

variable [CompleteSpace E] [CompleteSpace F]

/-- The `L¹` seminorm of the defect `μ[v f | m] - v μ[f | m]` changes by at most `2 K ‖f - u‖₁`
when the integrable input `f` is replaced by an integrable input `u`. -/
private theorem eLpNorm_condExp_clm_apply_sub_le (hm : m ≤ m0)
    {v : α → E →L[ℝ] F} (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ K) {f u : α → E} (hf : Integrable f μ) (hu : Integrable u μ) :
    eLpNorm (μ[fun ω ↦ v ω (f ω) | m] - fun ω ↦ v ω (μ[f | m] ω)) 1 μ ≤
      eLpNorm (μ[fun ω ↦ v ω (u ω) | m] - fun ω ↦ v ω (μ[u | m] ω)) 1 μ +
        2 * ENNReal.ofReal K * eLpNorm (f - u) 1 μ := by
  have hint {w : α → E} (hw : Integrable w μ) :=
    hw.clm_apply_of_forall (fun x ↦ ((hv x).mono hm).aestronglyMeasurable) hK
  have hmeas {w : α → E} (hw : AEStronglyMeasurable w μ) :
      AEStronglyMeasurable (fun ω ↦ v ω (w ω)) μ :=
    hw.clm_apply_of_forall fun x ↦ ((hv x).mono hm).aestronglyMeasurable
  -- Split the defect at `f` into the defect at `u` and two terms linear in `f - u`.
  set a := μ[(fun ω ↦ v ω (f ω)) - fun ω ↦ v ω (u ω) | m]
  set b := (fun ω ↦ v ω (μ[f | m] ω)) - fun ω ↦ v ω (μ[u | m] ω)
  have hsplit : μ[fun ω ↦ v ω (f ω) | m] - (fun ω ↦ v ω (μ[f | m] ω)) =ᵐ[μ]
      (μ[fun ω ↦ v ω (u ω) | m] - fun ω ↦ v ω (μ[u | m] ω)) + (a - b) := by
    filter_upwards [condExp_sub (m := m) (hint hf) (hint hu)] with ω h
    simp only [a, b, Pi.sub_apply, Pi.add_apply, h]
    abel
  have hbound {w : α → E} (hw : AEStronglyMeasurable w μ) :
      eLpNorm (fun ω ↦ v ω (w ω)) 1 μ ≤ ENNReal.ofReal K * eLpNorm w 1 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas hw)
      (hK.mono fun ω hω ↦ (v ω).le_of_opNorm_le hω _) 1
  have ha : eLpNorm a 1 μ ≤ ENNReal.ofReal K * eLpNorm (f - u) 1 μ := by
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
    convert hbound (hf.sub hu).aestronglyMeasurable using 2
    ext ω; simp
  have hb : eLpNorm b 1 μ ≤ ENNReal.ofReal K * eLpNorm (f - u) 1 μ := by
    have hfu : μ[f | m] - μ[u | m] =ᵐ[μ] μ[f - u | m] := (condExp_sub hf hu m).symm
    have hbe : b = fun ω ↦ v ω ((μ[f | m] - μ[u | m]) ω) := by ext ω; simp [b]
    rw [hbe]
    refine (hbound ((stronglyMeasurable_condExp.mono hm).aestronglyMeasurable.sub
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable)).trans ?_
    rw [eLpNorm_congr_ae hfu]
    gcongr
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  rw [eLpNorm_congr_ae hsplit, two_mul, add_mul]
  refine (eLpNorm_add_le le_rfl).trans ?_
  gcongr
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add ha hb)

/-- For an almost everywhere bounded field, the integrable classes `f` with
`μ[v f | m] = v μ[f | m]` almost everywhere form a closed subset of `L¹`. -/
private theorem isClosed_setOf_condExp_clm_apply_ae_eq (hm : m ≤ m0)
    {v : α → E →L[ℝ] F} (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ K) :
    IsClosed {f : α →₁[μ] E | μ[fun ω ↦ v ω (f ω) | m] =ᵐ[μ] fun ω ↦ v ω (μ[⇑f | m] ω)} := by
  -- Along an `L¹`-convergent sequence the defect at the limit is at most `2 K ‖f - fₙ‖₁`.
  refine IsSeqClosed.isClosed fun u f hu hlim ↦ ?_
  have hlim' : Tendsto (fun n ↦ 2 * ENNReal.ofReal K * eLpNorm (⇑f - ⇑(u n)) 1 μ) atTop
      (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).1 hlim
    simpa using ENNReal.Tendsto.const_mul (this.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))
  have hzero : eLpNorm (μ[fun ω ↦ v ω (f ω) | m] - fun ω ↦ v ω (μ[f | m] ω)) 1 μ = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim' fun n ↦ ?_) zero_le
    have h := eLpNorm_condExp_clm_apply_sub_le hm hv hK (L1.integrable_coeFn f)
      (L1.integrable_coeFn (u n))
    have hun : μ[fun ω ↦ v ω (u n ω) | m] - (fun ω ↦ v ω (μ[⇑(u n) | m] ω)) =ᵐ[μ] 0 :=
      (Set.mem_ofPred_eq ▸ hu n).mono fun ω hω ↦ by simp [hω]
    rwa [eLpNorm_congr_ae hun, eLpNorm_zero, zero_add] at h
  exact ((eLpNorm_eq_zero_iff one_ne_zero).1 hzero).mono fun ω hω ↦ sub_eq_zero.1 hω

/-- **Pull-out property for bounded operator fields.** For an integrable `f` and an orbitwise
strongly `m`-measurable operator field `v` bounded almost everywhere, `μ[v f | m] = v μ[f | m]`
almost everywhere. -/
private theorem condExp_clm_apply_of_norm_le (hm : m ≤ m0)
    {v : α → E →L[ℝ] F} (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ K) {f : α → E} (hf : Integrable f μ) :
    μ[fun ω ↦ v ω (f ω) | m] =ᵐ[μ] fun ω ↦ v ω (μ[f | m] ω) := by
  have hint {u : α → E} (hu : Integrable u μ) :=
    hu.clm_apply_of_forall (fun x ↦ ((hv x).mono hm).aestronglyMeasurable) hK
  refine Integrable.induction
    (P := fun f ↦ μ[fun ω ↦ v ω (f ω) | m] =ᵐ[μ] fun ω ↦ v ω (μ[f | m] ω)) ?_ ?_ ?_ ?_ hf
  · intro c s hs hμs
    -- For `𝟙_s c` both sides are the scalar conditional expectation of `𝟙_s` times `v c`.
    have hind : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μ :=
      (integrableOn_const hμs.ne).integrable_indicator hs
    have hvc : (fun ω ↦ v ω (s.indicator (fun _ ↦ c) ω)) =
        (s.indicator fun _ ↦ (1 : ℝ)) • fun ω ↦ v ω c := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hc : s.indicator (fun _ ↦ c) = (s.indicator fun _ ↦ (1 : ℝ)) • fun _ ↦ c := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hcint : Integrable ((s.indicator fun _ ↦ (1 : ℝ)) • fun _ : α ↦ c) μ :=
      hc ▸ (integrableOn_const hμs.ne).integrable_indicator hs
    have hvcint : Integrable ((s.indicator fun _ ↦ (1 : ℝ)) • fun ω ↦ v ω c) μ :=
      hvc ▸ hint ((integrableOn_const hμs.ne).integrable_indicator hs)
    rw [hvc, hc]
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right hind hvcint
        (hv c).aestronglyMeasurable,
      condExp_smul_of_aestronglyMeasurable_right (m := m) hind hcint aestronglyMeasurable_const]
      with ω h₁ h₂
    rw [h₁, h₂]
    simp
  · intro f g _ hf hg hPf hPg
    have hva : (fun ω ↦ v ω ((f + g) ω)) = (fun ω ↦ v ω (f ω)) + fun ω ↦ v ω (g ω) := by
      ext ω; simp
    rw [hva]
    filter_upwards [condExp_add (m := m) (hint hf) (hint hg), condExp_add (m := m) hf hg, hPf, hPg]
      with ω h₁ h₂ h₃ h₄
    simp only [Pi.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, h₃, h₄, map_add]
  · exact isClosed_setOf_condExp_clm_apply_ae_eq hm hv hK
  · intro f g hfg _ hPf
    filter_upwards [condExp_congr_ae (m := m) (hfg.mono fun ω h ↦ by simp only [h] :
        (fun ω ↦ v ω (f ω)) =ᵐ[μ] fun ω ↦ v ω (g ω)),
      condExp_congr_ae (m := m) hfg, hPf] with ω h₁ h₂ h₃
    rw [← h₁, h₃, h₂]

/-- **Pull-out property on a subspace.** For a σ-finite trimmed measure, let `f` be integrable
with values almost everywhere in a complete subspace `E₀`, and let the operator field `v` be bounded
by `K` on `E₀` almost everywhere. Then `∫ v μ[f | m] = ∫ v f`. -/
private theorem integral_clm_apply_condExp_of_ae_mem (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {v : α → E →L[ℝ] F} (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x)
    (E₀ : Submodule ℝ E) [CompleteSpace E₀] {K : ℝ≥0}
    (hK : ∀ᵐ ω ∂μ, ∀ y ∈ E₀, ‖v ω y‖ ≤ K * ‖y‖) {f : α → E} (hf : Integrable f μ)
    (hfE₀ : ∀ᵐ ω ∂μ, f ω ∈ E₀) :
    ∫ ω, v ω (μ[f | m] ω) ∂μ = ∫ ω, v ω (f ω) ∂μ := by
  classical
  -- The bounded pull-out property applies to the `E₀`-valued version `f₀` of `f` and to the
  -- restriction `V` of `v` to `E₀`, which is bounded by `K`.
  let f₀ : α → E₀ := fun ω ↦ if h : f ω ∈ E₀ then ⟨f ω, h⟩ else 0
  have hf₀ : ∀ᵐ ω ∂μ, (f₀ ω : E) = f ω := hfE₀.mono fun ω h ↦ by simp [f₀, h]
  have hf₀m : AEStronglyMeasurable f₀ μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
      (hf.aestronglyMeasurable.congr (hf₀.mono fun ω h ↦ h.symm))
  have hf₀i : Integrable f₀ μ := hf.congr' hf₀m (hf₀.mono fun ω h ↦ by simp [← h])
  let V : α → E₀ →L[ℝ] F := fun ω ↦ (v ω).comp E₀.subtypeL
  have hVK : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ K := hK.mono fun ω h ↦
    ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun y ↦ by simpa [V] using h y y.property
  have hpull := condExp_clm_apply_of_norm_le hm (v := V) (fun y ↦ hv y) hVK hf₀i
  have hc : (fun ω ↦ (μ[f₀ | m] ω : E)) =ᵐ[μ] μ[f | m] :=
    (E₀.subtypeL.comp_condExp_comm hf₀i).trans (condExp_congr_ae hf₀)
  calc ∫ ω, v ω (μ[f | m] ω) ∂μ = ∫ ω, V ω (μ[f₀ | m] ω) ∂μ :=
        integral_congr_ae (hc.mono fun ω h ↦ by simp [V, h])
    _ = ∫ ω, μ[fun ω ↦ V ω (f₀ ω) | m] ω ∂μ := integral_congr_ae hpull.symm
    _ = ∫ ω, V ω (f₀ ω) ∂μ := integral_condExp hm
    _ = ∫ ω, v ω (f ω) ∂μ := integral_congr_ae (hf₀.mono fun ω h ↦ by simp [V, h])

/-- **Change of measure.** Let `f` and `g` be integrable with values almost everywhere in a complete
subspace `E₀`, on which the field `v` is bounded almost everywhere, and suppose `f` and `g` have the
same integral over every `m`-measurable set. Then `∫ v f = ∫ v g`, without σ-finiteness of
`μ.trim hm`. -/
private theorem integral_clm_apply_eq_of_forall_setIntegral_eq (hm : m ≤ m0)
    {v : α → E →L[ℝ] F} (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x)
    (E₀ : Submodule ℝ E) [CompleteSpace E₀] {K : ℝ≥0}
    (hK : ∀ᵐ ω ∂μ, ∀ y ∈ E₀, ‖v ω y‖ ≤ K * ‖y‖) {f g : α → E} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfE₀ : ∀ᵐ ω ∂μ, f ω ∈ E₀) (hgE₀ : ∀ᵐ ω ∂μ, g ω ∈ E₀)
    (hfg : ∀ s, MeasurableSet[m] s → ∫ ω in s, g ω ∂μ = ∫ ω in s, f ω ∂μ) :
    ∫ ω, v ω (g ω) ∂μ = ∫ ω, v ω (f ω) ∂μ := by
  -- Both sides are computed for the finite measure `ρ` with density `w = ‖f‖ + ‖g‖`, on which `f`
  -- and `g` become `w⁻¹ f` and `w⁻¹ g` with the same conditional expectation.
  let w : α → ℝ≥0 := fun ω ↦ ‖f ω‖₊ + ‖g ω‖₊
  have hw : AEMeasurable w μ :=
    hf.aestronglyMeasurable.nnNorm.aemeasurable.add hg.aestronglyMeasurable.nnNorm.aemeasurable
  let ρ := μ.withDensity fun ω ↦ (w ω : ℝ≥0∞)
  have hρμ : ρ ≪ μ := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity <| by
    simp only [w, ENNReal.coe_add, ← eNorm_eq_nnNorm]
    rw [lintegral_add_left' hf.aestronglyMeasurable.eNorm]
    exact ENNReal.add_ne_top.2 ⟨hf.hasFiniteIntegral.ne, hg.hasFiniteIntegral.ne⟩
  -- The rescaled functions `w⁻¹ u` for `u = f, g`, recovering `u` after multiplication by `w`.
  let φ (u : α → E) (ω : α) : E := (w ω : ℝ)⁻¹ • u ω
  have hφ {u : α → E} (hu : ∀ ω, ‖u ω‖ ≤ w ω) (ω : α) : (w ω : ℝ) • φ u ω = u ω := by
    by_cases h0 : (w ω : ℝ) = 0
    · have : u ω = 0 := norm_le_zero_iff.1 (h0 ▸ hu ω)
      simp [φ, h0, this]
    · simp [φ, smul_smul, mul_inv_cancel₀ h0]
  have hfw (ω : α) : ‖f ω‖ ≤ w ω := by simp [w]
  have hgw (ω : α) : ‖g ω‖ ≤ w ω := by simp [w]
  have hφint {u : α → E} (hu : Integrable u μ) (huw : ∀ ω, ‖u ω‖ ≤ w ω) :
      Integrable (φ u) ρ :=
    (integrable_withDensity_iff_integrable_smul₀ hw).2 <| by
      simpa only [NNReal.smul_def, hφ huw] using hu
  have hφE₀ {u : α → E} (huE₀ : ∀ᵐ ω ∂μ, u ω ∈ E₀) : ∀ᵐ ω ∂ρ, φ u ω ∈ E₀ :=
    hρμ.ae_le (huE₀.mono fun ω h ↦ E₀.smul_mem _ h)
  have hint {u : α → E} (huw : ∀ ω, ‖u ω‖ ≤ w ω) :
      ∫ ω, v ω (φ u ω) ∂ρ = ∫ ω, v ω (u ω) ∂μ := by
    rw [integral_withDensity_eq_integral_smul₀ hw]
    simp only [NNReal.smul_def, ← map_smul, hφ huw]
  have hset {u : α → E} (huw : ∀ ω, ‖u ω‖ ≤ w ω) {s : Set α} (hs : MeasurableSet[m] s) :
      ∫ ω in s, φ u ω ∂ρ = ∫ ω in s, u ω ∂μ := by
    rw [setIntegral_withDensity_eq_setIntegral_smul₀ hw.restrict _ (hm s hs)]
    simp only [NNReal.smul_def, hφ huw]
  -- For `ρ`, the conditional expectations of `φ f` and `φ g` agree.
  have hcond : ρ[φ g | m] =ᵐ[ρ] ρ[φ f | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm (hφint hf hfw)
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun s hs _ ↦ by rw [setIntegral_condExp hm (hφint hg hgw) hs, hset hgw hs, hfg s hs,
        hset hfw hs])
      stronglyMeasurable_condExp.aestronglyMeasurable
  have hKρ := hρμ.ae_le hK
  rw [← hint hgw, ← hint hfw,
    ← integral_clm_apply_condExp_of_ae_mem hm hv E₀ hKρ (hφint hg hgw) (hφE₀ hgE₀),
    ← integral_clm_apply_condExp_of_ae_mem hm hv E₀ hKρ (hφint hf hfw) (hφE₀ hfE₀)]
  exact integral_congr_ae (hcond.mono fun ω h ↦ by simp only [h])

end Bounded

variable [CompleteSpace E] {hm : m ≤ m0} {f g : α → E}

/-- **Pull-out property for operator fields.** Let `f` be σ-integrable with respect to `m` and let
`g` be a relative conditional expectation of `f`. For an operator field `v` whose orbits
`ω ↦ v ω x` are strongly `m`-measurable, `ω ↦ v ω (g ω)` is a relative conditional expectation of
`ω ↦ v ω (f ω)`. The field need not be strongly measurable for the operator norm, no bound on
`‖v ω‖` is assumed, and `μ.trim hm` need not be σ-finite. -/
theorem IsRelativeCondExp.clm_apply_of_forall (h : IsRelativeCondExp hm μ f g)
    (hf : SigmaIntegrable m f μ) {v : α → E →L[ℝ] F}
    (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x) :
    IsRelativeCondExp hm μ (fun ω ↦ v ω (f ω)) fun ω ↦ v ω (g ω) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  have hvg₀ : FinStronglyMeasurable (fun ω ↦ v ω (g₀ ω)) (μ.trim hm) := by
    -- The trimmed measure lives on `m`, so instance search must use `m` rather than `m0`.
    let := m
    exact hg₀.clm_apply_of_forall hv
  have hmeas {ν : Measure α} {u : α → E} (hu : AEStronglyMeasurable u ν) :
      AEStronglyMeasurable (fun ω ↦ v ω (u ω)) ν :=
    hu.clm_apply_of_forall fun x ↦ ((hv x).mono hm).aestronglyMeasurable
  -- A closed separable subspace `E₀` containing the values of `f` and `g`.
  obtain ⟨E₀, hE₀c, hE₀, hE₀mem⟩ := exists_isClosed_isSeparable_submodule_ae_mem (R := ℝ)
    (f := ![f, g]) fun i ↦ by
      fin_cases i
      exacts [hf.aestronglyMeasurable, h.aestronglyMeasurable.mono hm]
  have hfE₀ : ∀ᵐ ω ∂μ, f ω ∈ E₀ := hE₀mem 0
  have hgE₀ : ∀ᵐ ω ∂μ, g ω ∈ E₀ := hE₀mem 1
  have : CompleteSpace E₀ := hE₀c.completeSpace_coe
  -- Test on a cover by `m`-measurable sets `A n` on which `f` is integrable and `v` is bounded
  -- by `n` on `E₀`.
  obtain ⟨a, ha, haE₀⟩ := by
    let := m
    exact exists_measurable_norm_apply_le_mul hv hE₀
  obtain ⟨A, hA, hAU, hfA⟩ := hf.exists_integrableOn_and_norm_le
    (a := fun ω ↦ (a ω : ℝ)) (measurable_from_nat.comp ha).stronglyMeasurable
  have hAE₀ {n : ℕ} {ω : α} (hω : ω ∈ A n) {y : E} (hy : y ∈ E₀) : ‖v ω y‖ ≤ n * ‖y‖ :=
    (haE₀ ω y hy).trans (by gcongr; simpa using (hfA n).2 ω hω)
  have hgA (n : ℕ) : IntegrableOn g (A n) μ := h.integrableOn (hA n) (hfA n).1
  have hvA {n : ℕ} {s : Set α} (hs : MeasurableSet[m] s) (hsA : s ⊆ A n) {u : α → E}
      (hu : IntegrableOn u s μ) (huE₀ : ∀ᵐ ω ∂μ, u ω ∈ E₀) :
      IntegrableOn (fun ω ↦ v ω (u ω)) s μ := by
    refine Integrable.mono' (hu.norm.const_mul n) (hmeas hu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (hm s hs), ae_restrict_of_ae huE₀] with ω hω hu
    exact hAE₀ (hsA hω) hu
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨_, hvg₀, hgg₀.mono fun ω hω ↦ by simp only [hω]⟩ hA hAU
    (fun n ↦ hvA (hA n) subset_rfl (hfA n).1 hfE₀) (fun n ↦ hvA (hA n) subset_rfl (hgA n) hgE₀)).2
    fun n s hs hsA ↦ ?_
  -- On `s ⊆ A n` compare the integrals by a change of measure.
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have hfs := (hfA n).1.mono_set hsA
  have hgs := (hgA n).mono_set hsA
  refine integral_clm_apply_eq_of_forall_setIntegral_eq hm hv E₀ (K := n) ?_ hfs hgs
    (ae_restrict_of_ae hfE₀) (ae_restrict_of_ae hgE₀) fun t ht ↦ ?_
  · filter_upwards [ae_restrict_mem (hm s hs)] with ω hω y hy
    simpa using hAE₀ (hsA hω) hy
  · rw [Measure.restrict_restrict (hm t ht)]
    exact h.setIntegral_eq (ht.inter hs) (hfs.mono_set inter_subset_right)
      (hgs.mono_set inter_subset_right)

/-- **Pull-out property for operator fields.** For an operator field `v` whose orbits
`ω ↦ v ω x` are strongly `m`-measurable, and integrable `f` and `ω ↦ v ω (f ω)`, the conditional
expectation of `ω ↦ v ω (f ω)` is `ω ↦ v ω (μ[f | m] ω)` almost everywhere. The field need not be
strongly measurable for the operator norm, and no bound on `‖v ω‖` is assumed. -/
theorem condExp_clm_apply_of_forall [CompleteSpace F] {v : α → E →L[ℝ] F}
    (hv : ∀ x, StronglyMeasurable[m] fun ω ↦ v ω x) (hf : Integrable f μ)
    (hvf : Integrable (fun ω ↦ v ω (f ω)) μ) :
    μ[fun ω ↦ v ω (f ω) | m] =ᵐ[μ] fun ω ↦ v ω (μ[f | m] ω) := by
  by_cases hm : m ≤ m0
  swap
  · rw [condExp_of_not_le hm, condExp_of_not_le hm]
    exact ae_of_all _ fun _ ↦ (map_zero _).symm
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · rw [condExp_of_not_sigmaFinite hm hσ, condExp_of_not_sigmaFinite hm hσ]
    exact ae_of_all _ fun _ ↦ (map_zero _).symm
  exact ((hf.isRelativeCondExp_condExp (hm := hm)).clm_apply_of_forall hf.sigmaIntegrable
    hv).ae_eq_condExp hvf |>.symm

section Bilinear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : α → F}

namespace IsRelativeCondExp

/-- **Pull-out property.** Let `f` be σ-integrable with respect to `m` and let `g` be a relative
conditional expectation of `f`. For a continuous bilinear map `B` and an almost everywhere strongly
`m`-measurable `a`, the function `x ↦ B (a x) (g x)` is a relative conditional expectation of
`x ↦ B (a x) (f x)`. Neither `a` nor `f` needs to be integrable or bounded, and `μ.trim hm` need
not be σ-finite. -/
theorem bilin_of_aestronglyMeasurable_left (h : IsRelativeCondExp hm μ f g)
    (B : F →L[ℝ] E →L[ℝ] G) (ha : AEStronglyMeasurable[m] a μ) (hf : SigmaIntegrable m f μ) :
    IsRelativeCondExp hm μ (fun x ↦ B (a x) (f x)) (fun x ↦ B (a x) (g x)) := by
  -- The field `x ↦ B (a₀ x)` for the strongly `m`-measurable representative `a₀` of `a` has
  -- strongly `m`-measurable orbits.
  have hB (u : α → E) : (fun x ↦ B (ha.mk a x) (u x)) =ᵐ[μ] fun x ↦ B (a x) (u x) := by
    filter_upwards [ha.ae_eq_mk] with x hx
    rw [hx]
  refine ((h.clm_apply_of_forall hf (v := fun x ↦ B (ha.mk a x)) fun y ↦ ?_).congr_left
    (hB f)).congr_right (hB g)
  exact Continuous.comp_stronglyMeasurable (g := fun z ↦ B z y) (by fun_prop)
    ha.stronglyMeasurable_mk

/-- **Pull-out property.** Let `f` be σ-integrable with respect to `m` and let `g` be a relative
conditional expectation of `f`. For a continuous bilinear map `B` and an almost everywhere strongly
`m`-measurable `a`, the function `x ↦ B (g x) (a x)` is a relative conditional expectation of
`x ↦ B (f x) (a x)`. -/
theorem bilin_of_aestronglyMeasurable_right (h : IsRelativeCondExp hm μ f g)
    (B : E →L[ℝ] F →L[ℝ] G) (ha : AEStronglyMeasurable[m] a μ) (hf : SigmaIntegrable m f μ) :
    IsRelativeCondExp hm μ (fun x ↦ B (f x) (a x)) (fun x ↦ B (g x) (a x)) := by
  simpa only [ContinuousLinearMap.flip_apply] using
    h.bilin_of_aestronglyMeasurable_left B.flip ha hf

/-- **Conditioning either factor of a pairing.** Let `u` and `v` be relative conditional
expectations of `f` and `k`, both σ-integrable with respect to `m`, and let `B` be a continuous
bilinear map. On an `m`-measurable set `s` on which both mixed pairings `B f v` and `B u k` are
integrable, the twice-conditioned pairing `B u v` is integrable, and the integrals of both mixed
pairings are equal to its integral. -/
theorem setIntegral_bilin_eq [CompleteSpace F] (B : E →L[ℝ] F →L[ℝ] G)
    {u : α → E} {k v : α → F} (hu : IsRelativeCondExp hm μ f u) (hv : IsRelativeCondExp hm μ k v)
    (hf : SigmaIntegrable m f μ) (hk : SigmaIntegrable m k μ) {s : Set α}
    (hs : MeasurableSet[m] s) (hfv : IntegrableOn (fun x ↦ B (f x) (v x)) s μ)
    (huk : IntegrableOn (fun x ↦ B (u x) (k x)) s μ) :
    IntegrableOn (fun x ↦ B (u x) (v x)) s μ ∧
      ∫ x in s, B (f x) (v x) ∂μ = ∫ x in s, B (u x) (v x) ∂μ ∧
      ∫ x in s, B (u x) (k x) ∂μ = ∫ x in s, B (u x) (v x) ∂μ := by
  have hfuv := hu.bilin_of_aestronglyMeasurable_right B hv.aestronglyMeasurable hf
  by_cases hG : CompleteSpace G
  · exact ⟨hfuv.integrableOn hs hfv, (hfuv.setIntegral_eq_of_integrableOn hs hfv).symm,
      ((hv.bilin_of_aestronglyMeasurable_left B hu.aestronglyMeasurable hk
        ).setIntegral_eq_of_integrableOn hs huk).symm⟩
  -- Integrals with values in an incomplete space vanish. Integrability is tested after the
  -- isometric embedding `ι` of `G` into its completion.
  refine ⟨?_, by simp only [integral_of_not_completeSpace hG],
    by simp only [integral_of_not_completeSpace hG]⟩
  let ι : G →ₗᵢ[ℝ] UniformSpace.Completion G := UniformSpace.Completion.toComplₗᵢ
  have hι {w : α → G} : Integrable (ι ∘ w) (μ.restrict s) ↔ IntegrableOn w s μ :=
    ι.lipschitzWith.integrable_comp_iff_of_antilipschitz ι.antilipschitzWith ι.map_zero
  exact hι.1 ((hu.bilin_of_aestronglyMeasurable_right
    ((ContinuousLinearMap.compL ℝ F G _ ι.toContinuousLinearMap).comp B) hv.aestronglyMeasurable
    hf).integrableOn hs (hι.2 hfv))

end IsRelativeCondExp

/-- **Conditional expectation is its own transpose** under integral pairings: for a continuous
bilinear map `B` and integrable `f` and `k` for which both mixed pairings are integrable,
`∫ B f μ[k | m] = ∫ B μ[f | m] k`. No σ-finiteness is assumed. This is the case of the whole space
in `TauCeti.IsRelativeCondExp.setIntegral_bilin_eq`. -/
theorem integral_bilin_condExp_right_eq_left [CompleteSpace F] (B : E →L[ℝ] F →L[ℝ] G)
    {k : α → F} (hf : Integrable f μ) (hk : Integrable k μ)
    (hfk : Integrable (fun x ↦ B (f x) (μ[k | m] x)) μ)
    (hkf : Integrable (fun x ↦ B (μ[f | m] x) (k x)) μ) :
    ∫ x, B (f x) (μ[k | m] x) ∂μ = ∫ x, B (μ[f | m] x) (k x) ∂μ := by
  -- Without a σ-finite sub-σ-algebra both conditional expectations are zero.
  by_cases hm : m ≤ m0
  swap
  · simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · simp [condExp_of_not_sigmaFinite hm hσ]
  have h := (hf.isRelativeCondExp_condExp (hm := hm)).setIntegral_bilin_eq B
    (hk.isRelativeCondExp_condExp (hm := hm)) hf.sigmaIntegrable hk.sigmaIntegrable
    MeasurableSet.univ hfk.integrableOn hkf.integrableOn
  simpa only [Measure.restrict_univ] using h.2.1.trans h.2.2.symm

end Bilinear

section Inner

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {a : α → E}

/-- **Orthogonality of the conditioning error.** Let `g` be a relative conditional expectation of
a σ-integrable Hilbert-valued function `f` with respect to `m`, and let `a` be almost everywhere
strongly `m`-measurable. Then the integral of the pairing `x ↦ ⟪a x, f x - g x⟫` vanishes. When
this pairing is integrable, for instance when `a` and `f - g` are square integrable, this says that
`f - g` is orthogonal to `a`; otherwise the integral is `0` by the convention for non-integrable
functions, and the statement carries no information. -/
theorem IsRelativeCondExp.integral_inner_sub_eq_zero (h : IsRelativeCondExp hm μ f g)
    (hf : SigmaIntegrable m f μ) (ha : AEStronglyMeasurable[m] a μ) :
    ∫ x, ⟪a x, f x - g x⟫_𝕜 ∂μ = 0 := by
  by_cases hint : Integrable (fun x ↦ ⟪a x, f x - g x⟫_𝕜) μ
  swap
  · exact integral_undef hint
  -- The error `f - g` has the relative conditional expectation `0`, which passes through the
  -- real-bilinear inner product with the `m`-measurable factor `a`.
  have hg := h.sigmaIntegrable
  have h0 : IsRelativeCondExp hm μ (f - g) 0 := by
    simpa only [sub_self] using h.sub (hg.isRelativeCondExp_self h.aestronglyMeasurable) hf hg
  have hB := h0.bilin_of_aestronglyMeasurable_left
    (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := E)).toContinuousLinearMap ha (hf.sub hg)
  simpa only [Measure.restrict_univ, IsBoundedBilinearMap.toContinuousLinearMap_apply,
    Pi.sub_apply, Pi.zero_apply, inner_zero_right, integral_zero] using
    (hB.setIntegral_eq_of_integrableOn MeasurableSet.univ hint.integrableOn).symm

end Inner

end TauCeti
