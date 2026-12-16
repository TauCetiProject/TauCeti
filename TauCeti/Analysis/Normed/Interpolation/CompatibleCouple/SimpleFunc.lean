/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Function.SimpleFunc.Compatible
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Simple approximation in the intersection of a compatible couple

Compatible endpoint functions admit common simple approximations taking values in the fibre
intersection. If the first function belongs to `Lᵖ⁰` with `1 ≤ p₀ < ∞` and the second to
`Lᵖ¹` with `1 ≤ p₁ ≤ ∞`, the first endpoint error tends to zero and the second is eventually
bounded by a finite constant. Consequently the geometric mean of the endpoint errors tends to
zero, including when the second exponent is infinity. These are the simple approximants needed
for density in interpolation spaces of Bochner functions.

The construction uses `MeasureTheory.MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub`
and packages its compatible pairs as intersection-valued simple functions.

For a Bochner couple whose endpoint embeddings identify a pair exactly when its fibre embeddings
agree almost everywhere, `TauCeti.CompatibleCouple.exists_inter_ae_eq` realizes compatible
endpoint functions in the endpoint intersection, and
`TauCeti.CompatibleCouple.exists_simpleFunc_inter_tendsto_norm_interFst_sub` approximates every
endpoint-intersection element by finite-measure simple functions in the fibre intersection.
Hence, for any additive map out of the endpoint intersection with dense range and an
interpolation inequality, such as the inclusion into a complex or real interpolation space, the
images of these elements are dense
(`TauCeti.CompatibleCouple.dense_simpleFunc_inter_of_norm_le_rpow_mul_rpow`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 (interpolation of Bochner spaces).
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V α : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [MeasurableSpace α] {μ : Measure α} {p₀ p₁ : ℝ≥0∞}

/-- Compatible endpoint functions have simple approximants with finite-measure support in the fibre
intersection. The first endpoint error tends to zero, the second is bounded by the norm of the
second function plus `1/n` (a vacuous bound at `n = 0`, where `1/n = ∞`), and every nontrivial
geometric mean of the errors tends to zero.
The measure is arbitrary, and the second endpoint exponent may be infinite. -/
theorem exists_simpleFunc_inter_tendsto_eLpNorm_sub
    (C : CompatibleCouple 𝕜 X₀ X₁ V) {f₀ : α → X₀} {f₁ : α → X₁}
    (hf₀ : MemLp f₀ p₀ μ) (hf₁ : MemLp f₁ p₁ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁)
    (hc : ∀ᵐ a ∂μ, C.embed₀ (f₀ a) = C.embed₁ (f₁ a)) :
    ∃ u : ℕ → SimpleFunc α C.inter,
      (∀ n, μ (support (u n)) < ∞) ∧
      Tendsto (fun n ↦ eLpNorm (fun a ↦ C.interFst (u n a) - f₀ a) p₀ μ) atTop (𝓝 0) ∧
      (∀ n, eLpNorm (fun a ↦ C.interSnd (u n a) - f₁ a) p₁ μ ≤
        eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦
        eLpNorm (fun a ↦ C.interFst (u n a) - f₀ a) p₀ μ ^ (1 - θ) *
        eLpNorm (fun a ↦ C.interSnd (u n a) - f₁ a) p₁ μ ^ θ) atTop (𝓝 0) := by
  classical
  obtain ⟨v, w, hvw, hs, hv, hw⟩ :=
    hf₀.exists_compatible_simpleFunc_tendsto_eLpNorm_sub hp₀ hp₀' hp₁
      hf₁.aestronglyMeasurable hc
  simp only [Pi.sub_def] at hv hw
  let lift : X₀ × X₁ → C.inter := fun z ↦ if h : z ∈ C.inter then ⟨z, h⟩ else 0
  let u (n : ℕ) : SimpleFunc α C.inter := (v n |>.pair (w n)).map lift
  have hu (n : ℕ) (a : α) : (u n a : X₀ × X₁) = (v n a, w n a) := by
    simp [u, lift, C.mem_inter_iff, hvw]
  have hfst (n : ℕ) (a : α) : C.interFst (u n a) = v n a := by
    rw [interFst_apply, hu]
  have hsnd (n : ℕ) (a : α) : C.interSnd (u n a) = w n a := by
    rw [interSnd_apply, hu]
  refine ⟨u, fun n ↦ ?_, ?_, ?_, fun θ hθ ↦ ?_⟩
  · have heq : support (u n) = support (v n) := by
      ext a
      simp only [mem_support, ← hfst]
      rw [← map_zero C.interFst]
      exact not_congr C.interFst_injective.eq_iff.symm
    rw [heq]
    exact (hs n).1
  · simpa only [hfst] using hv
  · simpa only [hsnd] using hw
  · simp only [hfst, hsnd]
    refine ENNReal.tendsto_rpow_mul_rpow_of_tendsto_zero hv ?_
      (ENNReal.add_ne_top.2 ⟨hf₁.eLpNorm_ne_top, ENNReal.one_ne_top⟩) (sub_pos.2 hθ.2) hθ.1.le
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hw n).trans (by gcongr; exact ENNReal.inv_le_one.2 (Nat.one_le_cast.2 hn))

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

/-- A pair of endpoint functions whose fibre embeddings agree almost everywhere represents an
element of the endpoint intersection of a Bochner couple whose upper endpoint is a subspace `P` of
`Lp X₁ p₁ μ`. The first function must be in `MemLp` for `p₀`, the subspace `P` must contain the
class of the second function, and the endpoint embeddings must identify a pair whenever its fibre
embeddings agree almost everywhere. The functions need not be simple; for instance, the
projections of any fibre-intersection-valued function with these properties are covered. -/
theorem exists_inter_ae_eq {f₀ : S → X₀} {f₁ : S → X₁} (h₀ : MemLp f₀ p₀ μ)
    (hP : ∃ g : P, (g.val : S → X₁) =ᵐ[μ] f₁)
    (hc : ∀ᵐ s ∂μ, C.embed₀ (f₀ s) = C.embed₁ (f₁ s))
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P),
      (∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) → D.embed₀ f = D.embed₁ g) :
    ∃ u : D.inter, (D.interFst u : S → X₀) =ᵐ[μ] f₀ ∧ ((D.interSnd u).val : S → X₁) =ᵐ[μ] f₁ := by
  obtain ⟨g, hg⟩ := hP
  have hu : (h₀.toLp f₀, g) ∈ D.inter := by
    refine D.mem_inter_iff.2 (hD _ _ ?_)
    filter_upwards [h₀.coeFn_toLp, hg, hc] with s hs₀ hs₁ hs
    rw [hs₀, hs₁, hs]
  refine ⟨⟨_, hu⟩, ?_, ?_⟩
  · simpa only [D.interFst_apply] using h₀.coeFn_toLp
  · simpa only [D.interSnd_apply] using hg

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
  obtain ⟨w, hw, hlim, hb, -⟩ := C.exists_simpleFunc_inter_tendsto_eLpNorm_sub
    (Lp.memLp (D.interFst u)) (Lp.memLp (D.interSnd u).val) (Fact.out : 1 ≤ p₀) hp₀
    (Fact.out : 1 ≤ p₁) ((hD _ _).1 (D.embed₀_interFst u))
  choose v h₀ h₁ using fun n ↦ C.exists_inter_ae_eq P D
    (SimpleFunc.memLp_of_finite_measure_preimage p₀ (SimpleFunc.finMeasSupp_iff.mp
      ((SimpleFunc.finMeasSupp_iff_support.mpr (hw n)).map (map_zero C.interFst))))
    (by simpa only [SimpleFunc.coe_map, comp_def] using hP (w n) (hw n))
    (.of_forall fun s ↦ C.embed₀_interFst (w n s)) fun f g ↦ (hD f g).2
  refine ⟨w, v, hw, h₀, h₁, ?_, ?_⟩
  · simp only [map_sub D.interFst]
    refine tendsto_iff_norm_sub_tendsto_zero.1 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)
    exact hlim.congr fun n ↦ eLpNorm_congr_ae ((h₀ n).symm.sub (EventuallyEq.refl _ _))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    have hbound : eLpNorm (fun s ↦ C.interSnd (w n s) - (D.interSnd u).val s) p₁ μ ≤
        eLpNorm (D.interSnd u).val p₁ μ + 1 :=
      (hb n).trans (add_le_add_right (ENNReal.inv_le_one.2 hn') _)
    calc ‖D.interSnd (v n - u)‖
        = dist (D.interSnd (v n)).val (D.interSnd u).val := by
          rw [map_sub D.interSnd, ← dist_eq_norm_sub, Subtype.dist_eq]
      _ = (eLpNorm (fun s ↦ C.interSnd (w n s) - (D.interSnd u).val s) p₁ μ).toReal := by
          rw [Lp.dist_def, eLpNorm_congr_ae ((h₁ n).sub (EventuallyEq.refl _ _)), Pi.sub_def]
      _ ≤ ‖D.interSnd u‖ + 1 := by
          rw [← Submodule.norm_coe, Lp.norm_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_le_add hbound (Lp.eLpNorm_ne_top _) ENNReal.one_ne_top

/-- **A simple core for interpolation-type maps.** Consider a couple of Bochner spaces as in
`TauCeti.CompatibleCouple.exists_simpleFunc_inter_tendsto_norm_interFst_sub`, and an additive map
`T` out of its endpoint intersection with dense range satisfying an interpolation inequality
`‖T u‖ ≤ c ‖u‖_{X₀} ^ (1 - θ) ‖u‖_{X₁} ^ θ` with `0 ≤ θ < 1`. Then the images under `T` of the
endpoint-intersection elements represented by finite-measure simple functions in the fibre
intersection are dense. The simple approximants converge in the first endpoint with bounded
errors in the second, which suffices by
`TauCeti.CompatibleCouple.tendsto_of_norm_le_rpow_mul_rpow`. -/
theorem dense_simpleFunc_inter_of_norm_le_rpow_mul_rpow {E F : Type*} [SeminormedAddCommGroup E]
    [FunLike F D.inter E] [AddMonoidHomClass F D.inter E] (T : F) (hT : DenseRange T)
    {θ c : ℝ} (hθ : θ ∈ Ico 0 1)
    (hTle : ∀ u, ‖T u‖ ≤ c * (‖D.interFst u‖ ^ (1 - θ) * ‖D.interSnd u‖ ^ θ)) (hp₀ : p₀ ≠ ∞)
    (hP : ∀ w : SimpleFunc S C.inter, μ (support w) < ∞ →
      ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) :
    Dense {z : E | ∃ (u : D.inter) (w : SimpleFunc S C.inter),
      μ (support w) < ∞ ∧
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) ∧
      T u = z} := by
  apply Dense.of_closure
  refine hT.mono ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, v, hw, h₀, h₁, hlim, hb⟩ :=
    C.exists_simpleFunc_inter_tendsto_norm_interFst_sub P D hp₀ hP hD u
  exact mem_closure_of_tendsto (D.tendsto_of_norm_le_rpow_mul_rpow T hθ hTle hlim hb)
    (Eventually.of_forall fun n ↦ ⟨v n, w n, hw n, h₀ n, h₁ n, rfl⟩)

end TauCeti.CompatibleCouple
