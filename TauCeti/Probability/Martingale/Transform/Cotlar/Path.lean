/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ConditionalMaximal
public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.MeasureTheory.Function.Lorentz.Fatou
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Martingale.Transform.StartedDistribution
import TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided

/-!
# Cotlar's inequality for transformed paths of integrable inputs

Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels and conditional expectations `Eⱼ`, and
let `u` be an integrable function. A martingale transform with operator-valued coefficients sends
the martingale `Eⱼ u` to a path `g` with terminal value `t` (`TauCeti.IsTransformPath`), given by
the ordered limits of its truncations. No finite window is involved: `u` may have infinitely many
nonzero differences in both directions, its maximal function need not be integrable, and the
filtration need not generate the ambient σ-algebra.

If the transform is of weak type `(1, 1)` with constant `K` on finite tests, then for `0 < δ < 1`,
almost everywhere,

`supⱼ ‖g j‖ ≤ 2 ^ (1 / δ - 1) M_δ t + (2 / (1 - δ)) ^ (1 / δ) K M₁ u`,

where `M_δ h = supⱼ (Eⱼ ‖h‖ ^ δ) ^ (1 / δ)` is `TauCeti.conditionalMaxPower`.

* `TauCeti.IsTransformPath.ae_iSup_eNorm_le_of_weak_one`: this inequality.
* `TauCeti.IsTransformPath.ae_iSup_eNorm_le_of_weak`: the inequality under a weak `(q, q)` bound on
  finite tests for one `1 ≤ q < ∞`, with `K` replaced by `34 K` when `q > 1`.
* `TauCeti.IsTransformPath.eLorentzNorm_iSup_le_of_weak_one`: if also `‖t‖_{1, ∞} ≤ K ‖u‖₁`, then
  `‖supⱼ ‖g j‖‖_{1, ∞} ≤ 48 K ‖u‖₁`. So the maximal transform of integrable functions is of weak
  type `(1, 1)` with at most `48` times the constant of the terminal transform.

## Implementation notes

Cotlar's inequality needs the localized weak bound `‖1_A (t - g j)‖_{1, ∞} ≤ K ∫_A ‖u - Eⱼ u‖` for
`A` in `ℱ j`. The increment `g n - g j` is the sum of the weighted differences of the input over
`(j, n]`, so the bound on finite tests localizes to
`‖1_A (g n - g j)‖_{1, ∞} ≤ K ‖1_A (Eₙ u - Eⱼ u)‖₁`, and the right-hand side is at most
`K ‖1_A (u - Eⱼ u)‖₁` by conditional contraction. Fatou's inequality for weak norms passes to the
limit `n → ∞`. The path is measurable at each time for the filtration only as a map into the
completion of the target; as this does not change norms, the target need not be complete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Sections 3.5.a and 3.5.c,
  pp. 223–226 and 235–238.
-/

public section

open Filter Finset MeasureTheory Topology UniformSpace UniformSpace.Completion
open scoped ENNReal NNReal

namespace TauCeti.IsTransformPath

section NormedField

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [SigmaFiniteFiltration μ ℱ] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {t : Ω → Y}
  {u : Ω → E} {K : ℝ≥0}

omit [SigmaFiniteFiltration μ ℱ] in
/-- The localized weak bound for the increments of a transformed path over `(j, n]`. -/
private theorem eLorentzNorm_indicator_path_sub_le (h : IsTransformPath μ z v f g t)
    (hf : MartingaleOnCover f ℱ μ) (hu : Integrable u μ)
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ → (∀ k ≤ a, F k = 0) →
      (∀ k, b ≤ k → F k = F b) → MemLp (F b) 1 μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (F k ω - F (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (F b) 1 μ)
    {j n : ℤ} (hjn : j ≤ n) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    eLorentzNorm (A.indicator fun ω ↦ g n ω - g j ω) 1 ∞ μ ≤
      K * ∫⁻ ω in A, ‖u ω - f j ω‖ₑ ∂μ := by
  have hfi (i : ℤ) : Integrable (f i) μ := (hfu i).integrable hu
  have hfp : MemLp (f n - f j) 1 μ := memLp_one_iff_integrable.2 ((hfi n).sub (hfi j))
  -- `f n - f j` is the conditional expectation of `u - f j` at time `n`.
  have hrel : IsRelativeCondExp (ℱ.le n) μ (u - f j) (f n - f j) :=
    (hfu n).sub ((hfi j).sigmaIntegrable.isRelativeCondExp_self
      ((hf.stronglyAdapted j).mono (ℱ.mono hjn)).aestronglyMeasurable)
      hu.sigmaIntegrable (hfi j).sigmaIntegrable
  calc eLorentzNorm (A.indicator fun ω ↦ g n ω - g j ω) 1 ∞ μ
      = eLorentzNorm (A.indicator fun ω ↦ ∑ k ∈ Ioc j n, v k ω (f k ω - f (k - 1) ω)) 1 ∞ μ :=
        eLorentzNorm_congr_ae <| h.ae_sub_eq_sum_Ioc.mono fun ω hω ↦ by
          by_cases hωA : ω ∈ A <;> simp [hωA, hω hjn]
    _ ≤ K * eLpNorm (A.indicator (f n - f j)) 1 μ :=
        MartingaleOnCover.eLorentzNorm_indicator_sum_le le_rfl hjn (hK hjn) hf hfp hA
    _ = K * ∫⁻ ω in A, ‖(f n - f j) ω‖ₑ ∂μ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (ℱ.le j _ hA).nullMeasurableSet,
          eLpNorm_one_eq_lintegral_eNorm hfp.aestronglyMeasurable.restrict]
    _ ≤ K * ∫⁻ ω in A, ‖u ω - f j ω‖ₑ ∂μ :=
        mul_le_mul_right (hrel.setLIntegral_eNorm_le (ℱ.mono hjn _ hA)
          ((hu.sub (hfi j)).sigmaIntegrable.restrict _)) _

/-- The localized weak bound for the distance of a transformed path to its terminal transform. -/
private theorem eLorentzNorm_indicator_terminal_sub_le (h : IsTransformPath μ z v f g t)
    (hu : Integrable u μ) (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ → (∀ k ≤ a, F k = 0) →
      (∀ k, b ≤ k → F k = F b) → MemLp (F b) 1 μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (F k ω - F (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (F b) 1 μ)
    (j : ℤ) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    eLorentzNorm (A.indicator fun ω ↦ t ω - g j ω) 1 ∞ μ ≤
      K * ∫⁻ ω in A, ‖u ω - μ[u | ℱ j] ω‖ₑ ∂μ := by
  -- Take the conditional expectations of `u` as the input.
  replace h := h.congr (fun j ↦ (hfu j).ae_eq_condExp hu) (fun _ ↦ .rfl) .rfl
  have hAm : NullMeasurableSet A μ := (ℱ.le j _ hA).nullMeasurableSet
  have hm : AEStronglyMeasurable (A.indicator fun ω ↦ t ω - g j ω) μ :=
    (h.aestronglyMeasurable_terminal.sub (h.aestronglyMeasurable_path j)).indicator₀ hAm
  have hmn (n : ℕ) : AEStronglyMeasurable (A.indicator fun ω ↦ g (j + n) ω - g j ω) μ :=
    ((h.aestronglyMeasurable_path _).sub (h.aestronglyMeasurable_path j)).indicator₀ hAm
  have hlim : ∀ᵐ ω ∂μ, ‖A.indicator (fun ω ↦ t ω - g j ω) ω‖ₑ ≤
      liminf (fun n : ℕ ↦ ‖A.indicator (fun ω ↦ g (j + n) ω - g j ω) ω‖ₑ) atTop := by
    filter_upwards [h.ae_tendsto] with ω ⟨_, _, _, ht⟩
    refine (Tendsto.liminf_eq ((continuous_eNorm.tendsto _).comp ?_)).ge
    by_cases hω : ω ∈ A
    · simpa only [Set.indicator_of_mem hω, Function.comp_def] using
        (ht.comp (tendsto_atTop_add_const_left _ j tendsto_natCast_atTop_atTop)).sub_const (g j ω)
    · simpa only [Set.indicator_of_notMem hω] using tendsto_const_nhds
  have hF := eLorentzNorm_top_le_of_ae_le_liminf (r := 1) one_pos hm.eNorm hlim
    (C := K * ∫⁻ ω in A, ‖u ω - μ[u | ℱ j] ω‖ₑ ∂μ) fun n ↦ by
      rw [ENNReal.ofReal_one, eLorentzNorm_eNorm (hmn n)]
      exact h.eLorentzNorm_indicator_path_sub_le (martingale_condExp u ℱ μ).martingaleOnCover hu
        (fun _ ↦ hu.isRelativeCondExp_condExp) hK (by omega) hA
  rwa [ENNReal.ofReal_one, eLorentzNorm_eNorm hm] at hF

/-- In the completion of the target, a transformed path of the relative conditional expectations of
an integrable function is almost everywhere strongly measurable at each time with respect to the
filtration. -/
private theorem aestronglyMeasurable_coe_path (h : IsTransformPath μ z v f g t)
    (hu : Integrable u μ) (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x) (j : ℤ) :
    AEStronglyMeasurable[ℱ j] (fun ω ↦ (g j ω : Completion Y)) μ :=
  ((h.congr (fun j ↦ (hfu j).ae_eq_condExp hu) (fun _ ↦ .rfl) .rfl).clm_comp
    (toComplL : Y →L[𝕜] Completion Y)).aestronglyMeasurable_filtration
      (martingale_condExp u ℱ μ).stronglyAdapted
      (fun x ↦ (continuous_coe Y).comp_stronglyMeasurable (hz x))
      (fun k x ↦ (continuous_coe Y).comp_stronglyMeasurable (hv k x)) j

/-- The localized weak bound for the distance of a transformed path to its terminal transform, in
the completion of the target. -/
private theorem eLorentzNorm_indicator_coe_terminal_sub_le (h : IsTransformPath μ z v f g t)
    (hu : Integrable u μ) (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ → (∀ k ≤ a, F k = 0) →
      (∀ k, b ≤ k → F k = F b) → MemLp (F b) 1 μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (F k ω - F (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (F b) 1 μ)
    (j : ℤ) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    eLorentzNorm (A.indicator fun ω ↦ (t ω : Completion Y) - (g j ω : Completion Y)) 1 ∞ μ ≤
      K * ∫⁻ ω in A, ‖u ω - μ[u | ℱ j] ω‖ₑ ∂μ := by
  have hAm : NullMeasurableSet A μ := (ℱ.le j _ hA).nullMeasurableSet
  have ht := h.aestronglyMeasurable_terminal
  have hg := h.aestronglyMeasurable_path j
  refine (eLorentzNorm_congr_eNorm_ae
    ((((continuous_coe Y).comp_aestronglyMeasurable ht).sub
      ((continuous_coe Y).comp_aestronglyMeasurable hg)).indicator₀ hAm)
    ((ht.sub hg).indicator₀ hAm) (.of_forall fun ω ↦ ?_)).trans_le
      (h.eLorentzNorm_indicator_terminal_sub_le hu hfu hK j hA)
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, Pi.sub_apply, ← Completion.coe_sub, eNorm_coe]
  · simp only [Set.indicator_of_notMem hω, eNorm_zero]

/-- **Cotlar's inequality for transformed paths.** Let `ℱ` be a filtration indexed by `ℤ` with
σ-finite levels, let `f` be a family of relative conditional expectations of an integrable function
`u` on the levels of `ℱ`, and let `g` be a transformed path of `f` with terminal transform `t`. Let
the orbits `ω ↦ z ω x` be strongly measurable for the tail σ-algebra and the orbits `ω ↦ v k ω x` at
time `k`. Suppose that `‖∑_{a < k ≤ b} v k (F k - F (k - 1))‖_{1, ∞} ≤ K ‖F b‖₁` for all `a ≤ b` and
every martingale on a cover `F` that vanishes up to time `a` and is constant from time `b` on, with
`F b ∈ L¹`. Then, for `0 < δ < 1`, almost everywhere

`supⱼ ‖g j‖ ≤ 2 ^ (1 / δ - 1) M_δ t + (2 / (1 - δ)) ^ (1 / δ) K M₁ u`. -/
theorem ae_iSup_eNorm_le_of_weak_one (h : IsTransformPath μ z v f g t)
    (hu : Integrable u μ) (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ → (∀ k ≤ a, F k = 0) →
      (∀ k, b ≤ k → F k = F b) → MemLp (F b) 1 μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (F k ω - F (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (F b) 1 μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖g j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * conditionalMaxPower μ ℱ δ t ω +
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * K * conditionalMaxPower μ ℱ 1 u ω := by
  simpa only [conditionalMaxPower_apply, eNorm_coe] using
    ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one hδ hδ1
      ((continuous_coe Y).comp_aestronglyMeasurable h.aestronglyMeasurable_terminal)
      (h.aestronglyMeasurable_coe_path hu hfu hz hv) u K
      fun j _ hA _ ↦ h.eLorentzNorm_indicator_coe_terminal_sub_le hu hfu hK j hA

/-- **Weak type `(1, 1)` of the maximal transform of integrable functions.** Under the hypotheses
of `TauCeti.IsTransformPath.ae_iSup_eNorm_le_of_weak_one`, if the terminal transform satisfies
`‖t‖_{1, ∞} ≤ K ‖u‖₁`, then the maximal transform satisfies `‖supⱼ ‖g j‖‖_{1, ∞} ≤ 48 K ‖u‖₁`. -/
theorem eLorentzNorm_iSup_le_of_weak_one (h : IsTransformPath μ z v f g t)
    (hu : Integrable u μ) (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ → (∀ k ≤ a, F k = 0) →
      (∀ k, b ≤ k → F k = F b) → MemLp (F b) 1 μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (F k ω - F (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (F b) 1 μ)
    (ht : eLorentzNorm t 1 ∞ μ ≤ K * eLpNorm u 1 μ) :
    eLorentzNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) 1 ∞ μ ≤ 48 * K * eLpNorm u 1 μ :=
  eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower
    (.iSup fun j ↦ (h.aestronglyMeasurable_path j).eNorm) ht fun _ hδ hδ1 ↦
      h.ae_iSup_eNorm_le_of_weak_one hu hfu hz hv hK hδ hδ1

end NormedField

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [SigmaFiniteFiltration μ ℱ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {t : Ω → Y}
  {u : Ω → E} {K : ℝ≥0}

/-- **Cotlar's inequality for transformed paths from a weak `(q, q)` bound.** Let `ℱ` be a
filtration indexed by `ℤ` with σ-finite levels, let the orbits `ω ↦ z ω x` be strongly measurable
for the tail σ-algebra and let `v` be predictable: every orbit `ω ↦ v k ω x` is strongly measurable
at time `k - 1`. Suppose that, for some `1 ≤ q`, on every finite test `F` on a window `[a, b]`, a
martingale on a cover constant up to time `a` and from time `b` on with `F b ∈ Lᵠ`, the transform
started at `a` satisfies `‖T_b F‖_{q, ∞} ≤ K ‖F b‖_q`. Then, for `0 < δ < 1`, every transformed path
`g` of the relative conditional expectations of an integrable function `u`, with terminal transform
`t`, satisfies almost everywhere

`supⱼ ‖g j‖ ≤ 2 ^ (1 / δ - 1) M_δ t + (2 / (1 - δ)) ^ (1 / δ) c_q K M₁ u`

with `c₁ = 1` and `c_q = 34` for `q > 1`. -/
theorem ae_iSup_eNorm_le_of_weak (h : IsTransformPath μ z v f g t) (hu : Integrable u μ)
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ (k - 1)] fun ω ↦ v k ω x) {q : ℝ} (hq : 1 ≤ q)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) (ENNReal.ofReal q) μ →
      eLorentzNorm (martingaleTransform z v a F b) (ENNReal.ofReal q) ∞ μ ≤
        K * eLpNorm (F b) (ENNReal.ofReal q) μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖g j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * conditionalMaxPower μ ℱ δ t ω +
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * ((if q = 1 then 1 else 34) * K : ℝ≥0) *
        conditionalMaxPower μ ℱ 1 u ω := by
  refine h.ae_iSup_eNorm_le_of_weak_one hu hfu hz
    (fun k x ↦ (hv k x).mono (ℱ.mono (sub_le_self k zero_le_one)))
    (fun a b hab F hF hF₀ _ hFb ↦ ?_) hδ hδ1
  -- A test vanishing up to time `a` has initial term `z (F a) = 0`.
  have h := hF.eLorentzNorm_transform_le_ite hab (fun j hj ↦ by rw [hF₀ j hj, hF₀ a le_rfl])
    (memLp_one_iff_integrable.1 hFb)
    (fun x ↦ ((hz x).mono (iInf_le_of_le a (ℱ.le a))).aestronglyMeasurable) hv hq
    fun a' b' hab' F' hF' ha' hb' hFq ↦ by
      simpa only [← martingaleTransform_apply] using hK hab' hF' ha' hb' hFq
  simpa only [hF₀ a le_rfl, Pi.zero_apply, map_zero, zero_add] using h

end TauCeti.IsTransformPath
