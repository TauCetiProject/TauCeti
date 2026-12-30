/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Truncation
public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import TauCeti.Order.Filter.AtTopBot.Prod
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.Transform.Boundedness.Path
import TauCeti.Probability.Martingale.Transform.Maximal.Normalized
import TauCeti.Probability.Martingale.Transform.Maximal.Path

/-!
# Norm convergence of Hardy martingale transform truncations

For a martingale indexed by `ℤ`, a finite-window transform keeps the transformed backward value
and sums the weighted differences over `(a, b]`. If the transformed maximal function is in `Lᵖ`,
the `Lᵖ` seminorm of the pathwise supremum error tends to zero. In particular the terminal
truncations converge in `Lᵖ` as the endpoints tend independently to `-∞` and `+∞`.

A terminal weak Hardy bound uniform over finite tests supplies the required maximal estimate
for generated martingales whose maximal function is in `Lᵖ`. This gives `L¹` convergence at the
`H¹` endpoint.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §3.5.a.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {f : ℤ → Ω → E}
  {g : ℤ → Ω → Y} {t : Ω → Y} {c : Ω → E} {p : ℝ≥0∞}

namespace IsTransformPath

/-- The transformed path tends at `-∞` to the initial coefficient applied to the input's
backward value. -/
theorem ae_tendsto_atBot (h : IsTransformPath μ z v f g t)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 (z ω (c ω))) := by
  filter_upwards [h.ae_tendsto, h.ae_sub_eq_sum_Ioc, hc] with ω ⟨x, hx, hg, _⟩ hsum hcω
  have hxc := tendsto_nhds_unique hx hcω
  subst x
  -- The lower truncations ending at time zero equal the initial value plus `g 0 - g a`.
  have hlim := tendsto_const_nhds (x := z ω (c ω) + g 0 ω) |>.sub (hg 0)
  rw [add_sub_cancel_right] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with a ha
  rw [← hsum ha]
  abel

/-- Truncating the transformed path to `(a, b]` retains the weighted differences of the input in
that window, starting at the transformed initial value `z c`. -/
theorem ae_truncateDifferences_eq_add_sum_Ioc (h : IsTransformPath μ z v f g t)
    {a b : ℤ} (hab : a ≤ b) (c : Ω → E) :
    ∀ᵐ ω ∂μ, ∀ j, truncateDifferences (fun ω ↦ z ω (c ω)) g a b j ω =
      z ω (c ω) + ∑ k ∈ Ioc a (min j b), v k ω (f k ω - f (k - 1) ω) := by
  filter_upwards [h.ae_sub_eq_sum_Ioc] with ω hω j
  rw [truncateDifferences_apply]
  rcases le_or_gt a j with hj | hj
  · rw [min_eq_right hj, hω (le_min hj hab)]
  · have hjb := hj.le.trans hab
    rw [min_eq_left hj.le, min_eq_left hjb, sub_self, Ioc_eq_empty hj.le.not_gt, sum_empty]

/-- The terminal value of any finite-window transform lies in `Lᵖ` when the transformed maximal
function has finite `Lᵖ` seminorm and the truncation keeps the backward value. -/
theorem memLp_add_sum_Ioc (h : IsTransformPath μ z v f g t)
    (hp : p ≠ 0) (hM : eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ < ∞)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) {a b : ℤ} (hab : a ≤ b) :
    MemLp (fun ω ↦ z ω (c ω) + ∑ k ∈ Ioc a b, v k ω (f k ω - f (k - 1) ω)) p μ := by
  refine (memLp_congr_ae ?_).1
    (memLp_truncateDifferences hp h.aestronglyMeasurable_path hM (h.ae_tendsto_atBot hc) a b b)
  filter_upwards [h.ae_truncateDifferences_eq_add_sum_Ioc hab c] with ω hω
  simpa only [min_self] using hω b

/-- Finite-window transforms converge to the transformed path in the `Lᵖ` seminorm of the
pathwise supremum error if the transformed maximal function has finite `Lᵖ` seminorm and
`p < ∞`. At time `j` the window is clipped above at `j`. -/
theorem tendsto_eLpNorm_iSup_eNorm_sub_sum_Ioc (h : IsTransformPath μ z v f g t)
    (hp : p ≠ ∞) (hM : eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ < ∞)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    Tendsto (fun w : ℤ × ℤ ↦ eLpNorm (fun ω ↦
      ⨆ j, ‖g j ω - (z ω (c ω) + ∑ k ∈ Ioc w.1 (min j w.2), v k ω (f k ω - f (k - 1) ω))‖ₑ)
      p μ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have htop : ∀ᵐ ω ∂μ, ∃ y, Tendsto (g · ω) atTop (𝓝 y) :=
    h.ae_tendsto.mono fun ω ⟨_, _, _, hω⟩ ↦ ⟨t ω, hω⟩
  refine (tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences hp h.aestronglyMeasurable_path hM
    (h.ae_tendsto_atBot hc) htop).congr' ?_
  filter_upwards [eventually_fst_le_snd_atBot_prod_atTop] with w hw
  apply eLpNorm_congr_ae
  filter_upwards [h.ae_truncateDifferences_eq_add_sum_Ioc hw c] with ω hω
  simp only [hω]

/-- With a finite `Lᵖ` seminorm of the transformed maximal function and `p < ∞`, the terminal
ordered truncations converge in `Lᵖ` to the terminal transform. -/
theorem tendsto_eLpNorm_sub_add_sum_Ioc (h : IsTransformPath μ z v f g t)
    (hp : p ≠ ∞) (hM : eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ < ∞)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    Tendsto (fun w : ℤ × ℤ ↦ eLpNorm (fun ω ↦
      t ω - (z ω (c ω) + ∑ k ∈ Ioc w.1 w.2, v k ω (f k ω - f (k - 1) ω))) p μ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  refine (tendsto_eLpNorm_sub_add_sub_of_tendsto_atTop hp h.aestronglyMeasurable_path hM
    (h.ae_tendsto_atBot hc) (h.ae_tendsto.mono fun _ ⟨_, _, _, hω⟩ ↦ hω)).congr' ?_
  filter_upwards [eventually_fst_le_snd_atBot_prod_atTop] with w hw
  apply eLpNorm_congr_ae
  filter_upwards [h.ae_sub_eq_sum_Ioc] with ω hω
  simp only [Pi.sub_apply, Pi.add_apply, hω hw]

end IsTransformPath

section Hardy

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ Y] [CompleteSpace Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z₀ : Ω → E →L[ℝ] Y} {v₀ : ℤ → Ω → E →L[ℝ] Y}

/-- **Norm convergence on martingale Hardy inputs.** Suppose a predictable transform has a
terminal weak Hardy bound at a finite exponent `q ≥ 1`, uniformly over finite tests. Let
`1 ≤ p < ∞` and let `f` be the relative conditional expectations of an `Lᵖ` input whose maximal
function is also in `Lᵖ`. Then the transform has an `Lᵖ` terminal value, and the ordered terminal
truncations that keep the backward value converge to it in `Lᵖ`. The transformed maximal function
has finite `Lᵖ` seminorm, so `IsTransformPath.tendsto_eLpNorm_iSup_eNorm_sub_sum_Ioc` also applies.
-/
theorem exists_tendsto_eLpNorm_sub_add_sum_Ioc_of_finiteTest_weak_hardy
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z₀ ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v₀ j ω x)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) q μ →
      eLorentzNorm (martingaleTransform z₀ v₀ a F b) q ∞ μ ≤ K * eLpNorm (runningMax F b) q μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {u : Ω → E} (hu : MemLp u p μ)
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hM : eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ < ∞) :
    ∃ (c : Ω → E) (g : ℤ → Ω → Y) (t : Ω → Y), IsTransformPath μ z₀ v₀ f g t ∧
      (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) ∧
      eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ < ∞ ∧ MemLp t p μ ∧
      Tendsto (fun w : ℤ × ℤ ↦ eLpNorm (fun ω ↦
        t ω - (z₀ ω (c ω) + ∑ k ∈ Ioc w.1 w.2, v₀ k ω (f k ω - f (k - 1) ω))) p μ)
        (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨g, t, hgt⟩ := exists_isTransformPath_of_finiteTest_weak_hardy hz hv hq hq_top hK hp
    hp_top hu hfu
  let c (ω : Ω) := limUnder atBot (f · ω)
  have hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)) := by
    filter_upwards [hgt.ae_tendsto] with ω ⟨c', hc', _, _⟩
    simpa only [c, hc'.limUnder_eq] using hc'
  obtain ⟨F, hF, -, hFf⟩ := hu.exists_martingaleOnCover_ae_eq hp hfu
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hFM : MemLp (fun ω ↦ ⨆ j, ‖F j ω‖ₑ) p μ := by
    have heq : (fun ω ↦ ⨆ j, ‖F j ω‖ₑ) =ᵐ[μ] fun ω ↦ ⨆ j, ‖f j ω‖ₑ := by
      filter_upwards [ae_all_iff.2 hFf] with ω hω
      simp only [hω]
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((eLpNorm_congr_ae heq).trans_lt hM)
  let C : ℝ≥0 := NNReal.mk (113 * p.toReal * (1 + p.toReal / q.toReal)) (by positivity) * K
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * K := by
    exact congrArg (fun r : ℝ≥0∞ ↦ r * K) (ENNReal.coe_nnreal_eq
      (NNReal.mk (113 * p.toReal * (1 + p.toReal / q.toReal)) (by positivity)))
  have hbound := (hgt.congr hFf (fun _ ↦ .rfl) .rfl).eLpNorm_iSup_le_of_finiteTest_hardy_bound
    hF hp hp_top hFM (K := C) ?_
  · have hgp := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hFM.eLpNorm_lt_top)
    exact ⟨c, g, t, hgt, hc, hgp,
      (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hgt.eLpNorm_le_eLpNorm_iSup p).trans_lt hgp),
      hgt.tendsto_eLpNorm_sub_add_sum_Ioc hp_top hgp hc⟩
  · intro a b hab G hG ha hb hGp
    rw [iSup_le_eNorm_martingaleTransform_eq_iSup_Icc hab]
    have h := hG.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy hq hq_top hp hp_top
      hz hv hK hab (fun j hj ↦ .of_eq (ha j hj)) (fun j hj ↦ .of_eq (hb j hj)) hGp
    refine h.trans ?_
    rw [hC]
    apply mul_le_mul_right
    refine eLpNorm_mono_eNorm (measurable_iSup_enorm
      (fun j _ ↦ hG.stronglyAdapted j)).aestronglyMeasurable fun ω ↦ ?_
    rw [eNorm_eq_self]
    exact iSup₂_le fun j hj ↦ eNorm_le_runningMax (mem_Icc.1 hj).2

end Hardy

end TauCeti
