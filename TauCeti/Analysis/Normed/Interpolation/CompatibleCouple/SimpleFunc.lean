/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Function.SimpleFunc.Compatible
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Simple approximation in a compatible intersection

Compatible endpoint functions admit common finite-measure simple approximants with values in
the fibre intersection. The first endpoint error tends to zero when its exponent is finite;
if the second endpoint norm is finite, its error stays bounded, even at exponent infinity.
These are the two estimates needed
to approximate in a norm bounded by the geometric mean of the endpoint norms.

The approximation reuses
`MeasureTheory.MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub`, packaging its compatible
pairs as functions into `TauCeti.CompatibleCouple.inter`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.2.
-/

public noncomputable section

open MeasureTheory Filter Function Set Topology
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 S X₀ X₁ V : Type*} [NormedField 𝕜] [MeasurableSpace S]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure S} {p₀ p₁ : ℝ≥0∞}
  {f₀ : S → X₀} {f₁ : S → X₁}

/-- Compatible endpoint functions have common simple approximants in the fibre intersection,
supported on sets of finite measure. The first error tends to zero and the second is bounded
by the original second endpoint norm plus `1/n`; the second exponent may be infinite. -/
theorem exists_simpleFunc_inter_tendsto_eLpNorm_sub (hf₀ : MemLp f₀ p₀ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁)
    (hf₁ : AEStronglyMeasurable f₁ μ)
    (hc : ∀ᵐ s ∂μ, C.embed₀ (f₀ s) = C.embed₁ (f₁ s)) :
    ∃ w : ℕ → SimpleFunc S C.inter,
      (∀ n, μ (support (w n)) < ∞) ∧
      Tendsto (fun n ↦ eLpNorm (fun s ↦ C.interFst (w n s) - f₀ s) p₀ μ)
        atTop (𝓝 0) ∧
      ∀ n, eLpNorm (fun s ↦ C.interSnd (w n s) - f₁ s) p₁ μ ≤
        eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨u, v, huv, hsupp, hlim, hbound⟩ :=
    hf₀.exists_compatible_simpleFunc_tendsto_eLpNorm_sub hp₀ hp₀' hp₁ hf₁ hc
  let lift : X₀ × X₁ → C.inter := fun z ↦ if hz : z ∈ C.inter then ⟨z, hz⟩ else 0
  let w : ℕ → SimpleFunc S C.inter := fun n ↦ ((u n).pair (v n)).map lift
  have hw (n : ℕ) (s : S) : (w n s : X₀ × X₁) = (u n s, v n s) := by
    simp [w, lift, SimpleFunc.map_apply, SimpleFunc.pair_apply, C.mem_inter_iff, huv]
  have hfst (n : ℕ) (s : S) : C.interFst (w n s) = u n s := by
    rw [C.interFst_apply, hw]
  have hsnd (n : ℕ) (s : S) : C.interSnd (w n s) = v n s := by
    rw [C.interSnd_apply, hw]
  refine ⟨w, fun n ↦ ?_, ?_, ?_⟩
  · refine (measure_mono ?_).trans_lt (hsupp n).1
    simpa only [Function.comp_def, hfst] using support_subset_comp
      (fun {_} h ↦ C.interFst_injective (h.trans (map_zero _).symm)) (w n)
  · simpa only [hfst, Pi.sub_def] using hlim
  · simpa only [hsnd, Pi.sub_def] using hbound

end TauCeti.CompatibleCouple

namespace TauCeti.CompatibleCouple

variable {𝕜 S X₀ X₁ V W : Type*} [NormedField 𝕜] [MeasurableSpace S]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  {μ : Measure S} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (P : Submodule 𝕜 (Lp X₁ p₁ μ))
  (D : CompatibleCouple 𝕜 (Lp X₀ p₀ μ) P W)

/-- A finite-measure simple function in the fibre intersection represents an element of
the endpoint intersection of a Bochner couple, including a subspace as upper endpoint. -/
theorem exists_inter_of_simpleFunc
    (hP : ∀ s : SimpleFunc S X₁, μ (support s) < ∞ → ∃ g : P, (g.val : S → X₁) =ᵐ[μ] s)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s))
    (w : SimpleFunc S C.inter) (hw : μ (support w) < ∞) :
    ∃ u : D.inter,
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) := by
  have h₀ : MemLp (w.map C.interFst) p₀ μ :=
    SimpleFunc.memLp_of_support_subset subset_rfl
      (SimpleFunc.finMeasSupp_iff_support.mp (SimpleFunc.FinMeasSupp.map
        (SimpleFunc.finMeasSupp_iff_support.mpr hw) (map_zero C.interFst))).ne
  let f₀ : Lp X₀ p₀ μ := h₀.toLp (w.map C.interFst)
  obtain ⟨f₁, hf₁⟩ := hP (w.map C.interSnd)
    (SimpleFunc.finMeasSupp_iff_support.mp (SimpleFunc.FinMeasSupp.map
      (SimpleFunc.finMeasSupp_iff_support.mpr hw) (map_zero C.interSnd)))
  have hf₀ : (f₀ : S → X₀) =ᵐ[μ] fun s ↦ C.interFst (w s) := h₀.coeFn_toLp
  have hc : (f₀, f₁) ∈ D.inter := by
    apply D.mem_inter_iff.2 ((hD _ _).2 ?_)
    filter_upwards [hf₀, hf₁] with s h₀ h₁
    rw [h₀, h₁, SimpleFunc.map_apply]
    exact C.embed₀_interFst _
  refine ⟨⟨(f₀, f₁), hc⟩, ?_, ?_⟩
  · simpa only [D.interFst_apply] using hf₀
  · simpa only [D.interSnd_apply, SimpleFunc.coe_map, Function.comp_def] using hf₁

/-- In a couple of Bochner spaces whose equality is pointwise fibre compatibility, finite-measure
simple intersection functions approximate every endpoint-intersection element in the first
endpoint norm, with bounded second endpoint error. The second endpoint may be a subspace, provided
it contains all finite-measure simple functions; this includes the support-restricted infinity
endpoint. No completeness or σ-finiteness assumption is needed. -/
theorem exists_inter_simpleFunc_approx (hp₀ : p₀ ≠ ∞)
    (hP : ∀ s : SimpleFunc S X₁, μ (support s) < ∞ → ∃ g : P, (g.val : S → X₁) =ᵐ[μ] s)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) (u : D.inter) :
    ∃ (w : ℕ → SimpleFunc S C.inter) (v : ℕ → D.inter),
      (∀ n, μ (support (w n)) < ∞) ∧
      (∀ n, (D.interFst (v n) : S → X₀) =ᵐ[μ] fun s ↦ C.interFst (w n s)) ∧
      (∀ n, ((D.interSnd (v n)).val : S → X₁) =ᵐ[μ] fun s ↦ C.interSnd (w n s)) ∧
      Tendsto (fun n ↦ ‖D.interFst (v n - u)‖) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ‖D.interSnd (v n - u)‖ ≤ ‖D.interSnd u‖ + 1 := by
  classical
  obtain ⟨w, hw, hlim, hb⟩ := C.exists_simpleFunc_inter_tendsto_eLpNorm_sub
    (Lp.memLp (D.interFst u)) (Fact.out : 1 ≤ p₀) hp₀ (Fact.out : 1 ≤ p₁)
    (Lp.aestronglyMeasurable (D.interSnd u).val) ((hD _ _).1 (D.embed₀_interFst u))
  choose v h₀ h₁ using fun n ↦ C.exists_inter_of_simpleFunc P D hP hD (w n) (hw n)
  have he₀ (n : ℕ) : ‖D.interFst (v n - u)‖ =
      (eLpNorm (fun s ↦ C.interFst (w n s) - D.interFst u s) p₀ μ).toReal := by
    rw [map_sub D.interFst, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans ((h₀ n).sub (EventuallyEq.refl _ _))))
  have he₁ (n : ℕ) : ‖D.interSnd (v n - u)‖ =
      (eLpNorm (fun s ↦ C.interSnd (w n s) - (D.interSnd u).val s) p₁ μ).toReal := by
    rw [map_sub D.interSnd, ← Submodule.norm_coe, Submodule.coe_sub, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans ((h₁ n).sub (EventuallyEq.refl _ _))))
  refine ⟨w, v, hw, h₀, h₁, ?_, ?_⟩
  · simpa only [he₀, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hn)
    rw [he₁]
    have hbound := (hb n).trans (add_le_add_right hn' _)
    refine (ENNReal.toReal_mono (by finiteness) hbound).trans_eq ?_
    rw [ENNReal.toReal_add (Lp.eLpNorm_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl

end TauCeti.CompatibleCouple
