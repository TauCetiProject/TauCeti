/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
import TauCeti.MeasureTheory.Function.SimpleFunc.Compatible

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

/-- Endpoint functions whose fibre embeddings agree almost everywhere have common simple
approximants in the fibre intersection, supported on sets of finite measure. The first error
tends to zero in `eLpNorm` for the finite exponent `p₀`. The second error satisfies the extended
`eLpNorm` estimate `eLpNorm f₁ p₁ μ + 1/n`, for any `1 ≤ p₁ ≤ ∞`; when `eLpNorm f₁ p₁ μ < ∞`
this is a finite bound for every positive index `n`. -/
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
  · have hlift : lift 0 = 0 := by simp [lift]
    exact SimpleFunc.finMeasSupp_iff_support.mp
      (((SimpleFunc.finMeasSupp_iff_support.mpr (hsupp n).1).pair
        (SimpleFunc.finMeasSupp_iff_support.mpr (hsupp n).2)).map hlift)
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

/-- A simple function `w` in the fibre intersection whose first projection is in `MemLp` for `p₀`
represents an element of the endpoint intersection of a Bochner couple whose upper endpoint is a
subspace `P` of `Lp X₁ p₁ μ`. The subspace `P` must contain the class of the second projection
of `w`, and the endpoint embeddings must identify a pair whenever its fibre embeddings agree
almost everywhere. Finite-measure support of `w` implies the condition on the first projection,
but is not required; for instance, nonzero constants are covered when `p₀ = ∞`. -/
theorem exists_inter_of_simpleFunc (w : SimpleFunc S C.inter)
    (h₀ : MemLp (w.map C.interFst) p₀ μ)
    (hP : ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P),
      (∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) → D.embed₀ f = D.embed₁ g) :
    ∃ u : D.inter,
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) := by
  let f₀ : Lp X₀ p₀ μ := h₀.toLp (w.map C.interFst)
  obtain ⟨f₁, hf₁⟩ := hP
  have hf₀ : (f₀ : S → X₀) =ᵐ[μ] fun s ↦ C.interFst (w s) :=
    h₀.coeFn_toLp.trans (.of_eq (SimpleFunc.coe_map _ _))
  have hc : (f₀, f₁) ∈ D.inter := by
    refine D.mem_inter_iff.2 (hD _ _ ?_)
    filter_upwards [hf₀, hf₁] with s hs₀ hs₁
    rw [hs₀, hs₁, SimpleFunc.map_apply]
    exact C.embed₀_interFst _
  refine ⟨⟨(f₀, f₁), hc⟩, ?_, ?_⟩
  · simpa only [D.interFst_apply] using hf₀
  · simpa only [D.interSnd_apply, SimpleFunc.coe_map, Function.comp_def] using hf₁

/-- Consider a couple of Bochner spaces with finite first exponent `p₀`, whose endpoint
embeddings identify a pair exactly when its fibre embeddings agree almost everywhere. Then
finite-measure simple functions in the fibre intersection approximate every
endpoint-intersection element in the first endpoint norm, with bounded second endpoint error.
The second endpoint may be a subspace `P` of `Lp X₁ p₁ μ`, provided it contains the classes of
the second projections of finite-measure simple functions in the fibre intersection; this
includes the support-restricted infinity endpoint. No completeness or σ-finiteness assumption is
needed. -/
theorem exists_simpleFunc_inter_tendsto_norm_interFst_sub (hp₀ : p₀ ≠ ∞)
    (hP : ∀ w : SimpleFunc S C.inter, μ (support w) < ∞ →
      ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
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
  choose v h₀ h₁ using fun n ↦ C.exists_inter_of_simpleFunc P D (w n)
    (SimpleFunc.memLp_of_finite_measure_preimage p₀ (SimpleFunc.finMeasSupp_iff.mp
      ((SimpleFunc.finMeasSupp_iff_support.mpr (hw n)).map (map_zero C.interFst))))
    (hP (w n) (hw n)) fun f g ↦ (hD f g).2
  refine ⟨w, v, hw, h₀, h₁, ?_, ?_⟩
  · simp only [map_sub D.interFst]
    refine tendsto_iff_norm_sub_tendsto_zero.1 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)
    exact hlim.congr fun n ↦ eLpNorm_congr_ae ((h₀ n).symm.sub (EventuallyEq.refl _ _))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hbound : eLpNorm (fun s ↦ C.interSnd (w n s) - (D.interSnd u).val s) p₁ μ ≤
        eLpNorm (D.interSnd u).val p₁ μ + 1 :=
      (hb n).trans (add_le_add_right
        (ENNReal.inv_le_one.2 (show (1 : ℝ≥0∞) ≤ n by exact_mod_cast hn)) _)
    calc ‖D.interSnd (v n - u)‖
        = dist (D.interSnd (v n)).val (D.interSnd u).val := by
          rw [map_sub D.interSnd, ← Submodule.norm_coe, Submodule.coe_sub, dist_eq_norm_sub]
      _ = (eLpNorm (fun s ↦ C.interSnd (w n s) - (D.interSnd u).val s) p₁ μ).toReal := by
          rw [Lp.dist_def, eLpNorm_congr_ae ((h₁ n).sub (EventuallyEq.refl _ _)), Pi.sub_def]
      _ ≤ ‖D.interSnd u‖ + 1 := by
          rw [← Submodule.norm_coe, Lp.norm_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_le_add hbound (Lp.eLpNorm_ne_top _) ENNReal.one_ne_top

end TauCeti.CompatibleCouple
