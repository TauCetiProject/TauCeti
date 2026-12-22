/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convolution.Young
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Group.Convolution.AlmostPeriods
import TauCeti.MeasureTheory.Group.Opposite
import TauCeti.Probability.Moments.MarcinkiewiczZygmund

/-!
# The Croot–Sisask lemma on almost periodicity of convolutions

Let `G` be a group carrying a `σ`-finite measure `μ` invariant under left translation and
inversion, and let `μ_A = (μ.real A)⁻¹ • A.indicator 1` be the normalised indicator of a
measurable set `A` with `0 < μ A < ∞`. Convolving `μ_A` with `f ∈ L^{2m}(μ)` averages the left
translates `x ↦ f (a⁻¹ * x)` over `a ∈ A`.

This file proves:

* **Empirical sampling estimate.** For `k ≥ 1` independent samples `a₁, …, aₖ` from the normalised
  restriction `(μ A)⁻¹ • μ.restrict A` (Mathlib's conditional measure `μ[|A]`),
  `𝔼 ‖k⁻¹ ∑ i, L_{a i} f - μ_A ⋆ₘ[μ] f‖_{2m}^{2m} ≤ (16m / k)^m ‖f‖_{2m}^{2m}`
  (`MeasureTheory.lintegral_eLpNorm_avg_sub_mconvolution_pow_le` and
  `MeasureTheory.integral_lpNorm_avg_sub_mconvolution_pow_le`), obtained by applying the
  Marcinkiewicz–Zygmund inequality pointwise and swapping the integrals by Tonelli's theorem.
* **The Croot–Sisask lemma in `L^{2m}`.** If `μ (S * A) ≤ K * μ A` and `0 < ε`, then a
  measurable subset `T ⊆ S` with `μ.real S / (2 * K ^ ⌈256m / ε²⌉₊) ≤ μ.real T` consists of
  `ε`-almost periods of `μ_A ⋆ₘ[μ] f` in `L^{2m}`: translating on the left by any `x ∈ T⁻¹ * T`
  moves `μ_A ⋆ₘ[μ] f` by at most `ε ‖f‖_{2m}`
  (`MeasureTheory.exists_subset_eLpNorm_mconvolution_sub_le`). Transporting to the opposite group
  yields the right-handed version (`MeasureTheory.exists_subset_eLpNorm_mconvolution_sub_le_right`)
  for `μ (A * S) ≤ K * μ A` and `x ∈ T * T⁻¹`.
* **The `L^∞` variant for triple convolutions.** Applying the `L^{2m}` lemma to `B.indicator 1`
  with `ε / e` and `m = ⌈max 1 (log (μ.real B / μ.real W))⌉₊`, then the pointwise Young inequality
  against `μ_W`, produces a subset `T ⊆ S` whose differences `T⁻¹ * T` translate
  `(μ_A ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ] μ_W` uniformly by at most `ε`
  (`MeasureTheory.exists_subset_norm_triple_mconvolution_sub_le`).

Iterated almost periods and averaging bounds live in
`TauCeti.MeasureTheory.Group.Convolution.AlmostPeriods`.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396, Proposition 3.3.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Lemma 4.3.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

namespace MeasureTheory

open Measure

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

section Helpers

variable {μ : Measure G}

private theorem pi_cond [SigmaFinite μ] (k : ℕ) {A : Set G} (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    Measure.pi (fun _ : Fin k ↦ μ[|A]) =
      (μ A)⁻¹ ^ k • (Measure.pi fun _ : Fin k ↦ μ).restrict (Set.univ.pi fun _ : Fin k ↦ A) := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  refine Measure.pi_eq fun s hs ↦ ?_
  have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ : Fin k ↦ A) =
      Set.univ.pi fun i ↦ s i ∩ A := by
    ext a; simp [forall_and]
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    hinter, Measure.pi_pi]
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs _), prod_mul_distrib, prod_const, card_fin]

private theorem eLpNorm_pow_eq_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m : ℕ} (hm : 1 ≤ m) {g : α → 𝕜} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g (2 * m) ν ^ (2 * m) = ∫⁻ x, ‖g x‖ₑ ^ (2 * m) ∂ν := by
  have hp0 : (2 * m : ℝ≥0∞) ≠ 0 := by positivity
  have hpt : (2 * m : ℝ≥0∞) ≠ ∞ := by finiteness
  have hcast : (2 * m : ℝ≥0∞).toReal = ((2 * m : ℕ) : ℝ) := by norm_cast
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, hcast, one_div_mul_cancel (by positivity), ENNReal.rpow_one]
  exact lintegral_congr fun x ↦ ENNReal.rpow_natCast _ (2 * m)

private theorem measurePreserving_inv_mul_right [Group G] [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (x : G) :
    MeasurePreserving (fun a : G ↦ a⁻¹ * x) μ μ := by
  simpa only [mul_inv_rev, inv_inv] using Measure.measurePreserving_mul_right_inv μ x⁻¹

private theorem isMulRightInvariant_of_left_inv [Group G] [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] : μ.IsMulRightInvariant :=
  ⟨fun g ↦ by
    have hcomp : (· * g) = Inv.inv ∘ (g⁻¹ * ·) ∘ Inv.inv := by ext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map measurable_inv ((measurable_const_mul g⁻¹).comp measurable_inv),
      ← Measure.map_map (measurable_const_mul g⁻¹) measurable_inv,
      Measure.map_inv_eq_self μ, (measurePreserving_mul_left μ g⁻¹).map_eq,
      Measure.map_inv_eq_self μ]⟩

private theorem memLp_comp_inv_mul_cond [Group G] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {A : Set G} (hA₀ : μ A ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) (x : G) :
    MemLp (fun a : G ↦ f (a⁻¹ * x)) (2 * m) μ[|A] := by
  have hmp := measurePreserving_inv_mul_right (μ := μ) x
  have hmeas : AEStronglyMeasurable (fun a : G ↦ f (a⁻¹ * x)) μ[|A] :=
    ((hf.aestronglyMeasurable.comp_measurePreserving hmp).mono_measure
      Measure.restrict_le_self).smul_measure _
  have hp0 : (2 * m : ℝ≥0∞) ≠ 0 := by positivity
  have hpt : (2 * m : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hcast : (2 * m : ℝ≥0∞).toReal = ((2 * m : ℕ) : ℝ) := by norm_cast
  have hle : ∫⁻ a, ‖f (a⁻¹ * x)‖ₑ ^ (2 * m : ℝ≥0∞).toReal ∂μ[|A] ≤
      (μ A)⁻¹ * ∫⁻ y, ‖f y‖ₑ ^ (2 * m : ℝ≥0∞).toReal ∂μ := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ((setLIntegral_le_lintegral A _).trans_eq ?_) _
    let e := (MeasurableEquiv.inv G).trans (MeasurableEquiv.mulRight x)
    have hme : MeasurableEmbedding (fun a : G ↦ a⁻¹ * x) := e.measurableEmbedding
    exact hmp.lintegral_comp_emb hme (fun y ↦ ‖f y‖ₑ ^ (2 * m : ℝ≥0∞).toReal)
  refine (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hA₀).lt_top ?_)).ne
  have hfin := hf.eLpNorm_lt_top
  rw [← ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < (2 * m : ℕ)),
    ENNReal.rpow_natCast, eLpNorm_pow_eq_lintegral hm hf.aestronglyMeasurable] at hfin
  simpa only [hcast, ENNReal.rpow_natCast] using hfin

private theorem stronglyMeasurable_integral_inv_mul [Group G] [MeasurableMul₂ G]
    [MeasurableInv G] {ν : Measure G} [SFinite ν] {f₀ : G → 𝕜} (hf₀m : Measurable f₀) :
    StronglyMeasurable (fun x : G ↦ ∫ y, f₀ (y⁻¹ * x) ∂ν) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : G ↦ f₀ (y⁻¹ * x)) :=
    hf₀m.stronglyMeasurable.comp_measurable (measurable_snd.inv.mul measurable_fst)
  exact h.integral_prod_right

/-- For a measurable representative `f₀` of `f`, the empirical average minus `μ_A ⋆ₘ[μ] f` agrees
`μ`-a.e. with that of `f₀`, and its `2m`-th power `L^{2m}` norm equals the corresponding lower
integral. -/
private theorem eLpNorm_avg_sub_mconvolution_pow_eq [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {A : Set G} (hA : MeasurableSet A)
    {m k : ℕ} (hm : 1 ≤ m) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    (a : Fin k → G) :
    eLpNorm (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) =
      ∫⁻ x, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) - ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂μ :=
  by
  have havg_eq :
      (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) =ᵐ[μ]
      fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) - ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
    filter_upwards [ae_all_iff.2 fun i : Fin k ↦
      (measurePreserving_mul_left μ (a i)⁻¹).quasiMeasurePreserving.ae hff₀] with x hx
    rw [mconvolution_normalizedIndicator_eq_cond hA hff₀ x]
    congr 2
    exact sum_congr rfl fun i _ ↦ hx i
  have hsm1 : Measurable (fun x : G ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) :=
    measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      hf₀m.comp (measurable_const_mul (a i)⁻¹))
  have : IsFiniteMeasure μ[|A] := by
    by_cases hA0 : μ A = 0
    · simp only [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hA0, smul_zero]; infer_instance
    · by_cases hA1 : μ A = ∞
      · simp only [ProbabilityTheory.cond, hA1, ENNReal.inv_top, zero_smul]; infer_instance
      · have := cond_isProbabilityMeasure_of_finite hA0 hA1; infer_instance
  have hsm2 := stronglyMeasurable_integral_inv_mul (ν := μ[|A]) hf₀m
  rw [eLpNorm_congr_ae havg_eq]
  exact eLpNorm_pow_eq_lintegral hm (hsm1.sub hsm2.measurable).aestronglyMeasurable

private theorem measurable_lintegral_avg_sub_conv [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [SigmaFinite μ] {A : Set G} (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (m k : ℕ)
    {f₀ : G → 𝕜} (hf₀m : Measurable f₀) :
    Measurable (fun a : Fin k → G ↦
      ∫⁻ x, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
        ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂μ) := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  have hsm1 : Measurable (fun p : (Fin k → G) × G ↦
      (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((p.1 i)⁻¹ * p.2)) :=
    measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      hf₀m.comp (((measurable_pi_apply i).comp measurable_fst).inv.mul measurable_snd))
  have hsm2 := stronglyMeasurable_integral_inv_mul (ν := μ[|A]) hf₀m
  exact ((hsm1.sub (hsm2.measurable.comp measurable_snd)).eNorm.pow_const
    (2 * m)).lintegral_prod_right'

end Helpers

/-! ### Empirical sampling from a set -/

section Sampling

/-- Power-mean inequality for `ℕ` exponents, deduced from
`Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`. -/
private theorem sum_pow_le_card_pow_mul_sum_pow {k m : ℕ} (hm : 1 ≤ m)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ i : Fin k, u i) ^ m ≤ (k : ℝ) ^ (m - 1) * ∑ i : Fin k, u i ^ m := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := u)
    (by exact_mod_cast hm : (1 : ℝ) ≤ m) (fun i _ ↦ hu i)
  have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  simpa only [card_fin, hsub, Real.rpow_natCast] using h

/-- Centering a random variable in `L^{2m}` increases its `2m`-th moment by at most `4 ^ m`. -/
private theorem lintegral_enorm_sub_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : ℕ} (hm : 1 ≤ m) {Z : Ω → 𝕜}
    (hZ : MemLp Z (2 * m) ν) :
    ∫⁻ a, ‖Z a - ∫ b, Z b ∂ν‖ₑ ^ (2 * m) ∂ν ≤ (4 : ℝ≥0∞) ^ m * ∫⁻ a, ‖Z a‖ₑ ^ (2 * m) ∂ν := by
  have hp0 : (2 * m : ℝ≥0∞) ≠ 0 := by positivity
  have h1p : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hμ0 : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  have heLp : eLpNorm (fun a ↦ Z a - ∫ b, Z b ∂ν) (2 * m) ν ≤ 2 * eLpNorm Z (2 * m) ν := by
    have htri : eLpNorm (fun a ↦ Z a - ∫ b, Z b ∂ν) (2 * m) ν ≤
        eLpNorm Z (2 * m) ν + eLpNorm (fun _ : Ω ↦ ∫ b, Z b ∂ν) (2 * m) ν := eLpNorm_sub_le h1p
    have hconst : eLpNorm (fun _ : Ω ↦ ∫ b, Z b ∂ν) (2 * m) ν ≤ eLpNorm Z (2 * m) ν := by
      calc eLpNorm (fun _ : Ω ↦ ∫ b, Z b ∂ν) (2 * m) ν
          = ‖∫ b, Z b ∂ν‖ₑ := by
            rw [eLpNorm_const _ hp0 hμ0, measure_univ, ENNReal.one_rpow, mul_one]
        _ ≤ ∫⁻ b, ‖Z b‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm Z
        _ = eLpNorm Z 1 ν := (eLpNorm_one_eq_lintegral_eNorm hZ.aestronglyMeasurable).symm
        _ ≤ eLpNorm Z (2 * m) ν := eLpNorm_le_eLpNorm_of_exponent_le h1p
    exact (htri.trans (add_le_add_right hconst _)).trans_eq (two_mul _).symm
  have hpow : eLpNorm (fun a ↦ Z a - ∫ b, Z b ∂ν) (2 * m) ν ^ (2 * m) ≤
      (2 * eLpNorm Z (2 * m) ν) ^ (2 * m) := pow_le_pow_left heLp (2 * m)
  have hsub_eq : eLpNorm (fun a ↦ Z a - ∫ b, Z b ∂ν) (2 * m) ν ^ (2 * m) =
      ∫⁻ a, ‖Z a - ∫ b, Z b ∂ν‖ₑ ^ (2 * m) ∂ν :=
    eLpNorm_pow_eq_lintegral hm (hZ.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hZ_eq := eLpNorm_pow_eq_lintegral hm hZ.aestronglyMeasurable
  have h4 : (2 : ℝ≥0∞) ^ (2 * m) = (4 : ℝ≥0∞) ^ m := by rw [pow_mul]; norm_num
  rw [mul_pow, h4, hsub_eq, hZ_eq] at hpow
  exact hpow

/-- Marcinkiewicz–Zygmund bound for `k` i.i.d. mean-zero random variables in `𝕜`. -/
private theorem integral_norm_sum_iid_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m k : ℕ} (hm : 1 ≤ m)
    {Y : Ω → 𝕜} (hY : MemLp Y (2 * m) ν) (hYmean : ∫ b, Y b ∂ν = 0) :
    ∫ a, ‖∑ i : Fin k, Y (a i)‖ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ ν) ≤
      (4 * (m : ℝ)) ^ m * (k : ℝ) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
  set P := Measure.pi (fun _ : Fin k ↦ ν)
  have hYi (i : Fin k) : MemLp (fun a : Fin k → Ω ↦ Y (a i)) (2 * m : ℕ) P := by
    exact_mod_cast hY.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ ν) i)
  have hsq_int : Integrable (fun a : Fin k → Ω ↦ ∑ i : Fin k, ‖Y (a i)‖ ^ (2 * m)) P :=
    integrable_finsetSum univ fun i _ ↦ (hYi i).integrable_norm_pow'
  have hsum_sq_int : Integrable (fun a : Fin k → Ω ↦ (∑ i : Fin k, ‖Y (a i)‖ ^ 2) ^ m) P :=
    (hsq_int.const_mul ((k : ℝ) ^ (m - 1))).mono'
      ((Finset.aestronglyMeasurable_fun_sum univ fun i _ ↦
        (hYi i).aestronglyMeasurable.norm.pow 2).pow m)
      (.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
        simpa only [← pow_mul] using
          sum_pow_le_card_pow_mul_sum_pow hm (fun i ↦ sq_nonneg ‖Y (a i)‖))
  have hmz : ∫ a, ‖∑ i : Fin k, Y (a i)‖ ^ (2 * m) ∂P ≤
      (4 * (m : ℝ)) ^ m * ∫ a, (∑ i : Fin k, ‖Y (a i)‖ ^ 2) ^ m ∂P := by
    let : MeasurableSpace 𝕜 := borel 𝕜
    have : BorelSpace 𝕜 := ⟨rfl⟩
    have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) :=
      fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
    have : TopologicalSpace.SeparableSpace 𝕜 :=
      hsurj.denseRange.separableSpace
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I)
    have : SecondCountableTopology 𝕜 := UniformSpace.secondCountable_of_separable 𝕜
    refine TauCeti.Probability.integral_norm_sum_pow_le_pow_mul_integral
      (ProbabilityTheory.iIndepFun_pi fun _ ↦ hY.aestronglyMeasurable.aemeasurable) univ
      (fun i _ ↦ ?_) m (fun i _ ↦ by exact_mod_cast hYi i)
    have hmap := (measurePreserving_eval (fun _ : Fin k ↦ ν) i).map_eq
    have heq := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      (hmap.symm ▸ hY.aestronglyMeasurable)
    rw [hmap] at heq; exact heq.symm.trans hYmean
  have hpm : ∫ a, (∑ i : Fin k, ‖Y (a i)‖ ^ 2) ^ m ∂P ≤
      (k : ℝ) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
    have heval (i : Fin k) : ∫ a, ‖Y (a i)‖ ^ (2 * m) ∂P = ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
      have hmap := (measurePreserving_eval (fun _ : Fin k ↦ ν) i).map_eq
      have heq := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
        (hmap.symm ▸ hY.aestronglyMeasurable.norm.pow (2 * m))
      rw [hmap] at heq; exact heq.symm
    calc ∫ a, (∑ i : Fin k, ‖Y (a i)‖ ^ 2) ^ m ∂P
        ≤ ∫ a, (k : ℝ) ^ (m - 1) * ∑ i : Fin k, ‖Y (a i)‖ ^ (2 * m) ∂P :=
          integral_mono hsum_sq_int (hsq_int.const_mul _) fun a ↦ by
            simpa only [← pow_mul] using
              sum_pow_le_card_pow_mul_sum_pow hm (fun i ↦ sq_nonneg ‖Y (a i)‖)
      _ = (k : ℝ) ^ (m - 1) * ((k : ℝ) * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν) := by
          rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ (hYi i).integrable_norm_pow']
          simp_rw [heval, sum_const, card_fin, nsmul_eq_mul]
      _ = (k : ℝ) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
          simp only [Nat.add_sub_cancel, pow_succ]; ring
  rw [mul_assoc]
  exact hmz.trans (mul_le_mul_of_nonneg_left hpm (by positivity))

private theorem lintegral_enorm_pow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {n : ℕ} {g : Ω → 𝕜} (hg : Integrable (fun x ↦ ‖g x‖ ^ n) ν) :
    ∫⁻ x, ‖g x‖ₑ ^ n ∂ν = ENNReal.ofReal (∫ x, ‖g x‖ ^ n ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ by positivity)]
  exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Lower-integral empirical sampling bound for a single random variable `Z ∈ L^{2m}(ν)`. -/
private theorem lintegral_enorm_avg_sub_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {Z : Ω → 𝕜} (hZ : MemLp Z (2 * m) ν) :
    ∫⁻ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - ∫ b, Z b ∂ν‖ₑ ^ (2 * m)
        ∂Measure.pi (fun _ : Fin k ↦ ν) ≤
      ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * ∫⁻ b, ‖Z b‖ₑ ^ (2 * m) ∂ν := by
  set P := Measure.pi (fun _ : Fin k ↦ ν)
  set c := ∫ b, Z b ∂ν
  set Y : Ω → 𝕜 := fun b ↦ Z b - c
  have hY : MemLp Y (2 * m) ν := hZ.sub (memLp_const c)
  have hYmean : ∫ b, Y b ∂ν = 0 := by
    have hZint := hZ.integrable (by exact_mod_cast (show 1 ≤ 2 * m by omega))
    simp [Y, integral_sub hZint (integrable_const c), c]
  have hnorm (a : Fin k → Ω) :
      ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c‖ ^ (2 * m) =
        ((k : ℝ) ^ (2 * m))⁻¹ * ‖∑ i : Fin k, Y (a i)‖ ^ (2 * m) := by
    have hk0 : (k : 𝕜) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hrew : (k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c = (k : 𝕜)⁻¹ * ∑ i : Fin k, Y (a i) := by
      simp only [Y, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hk0]
    rw [hrew, norm_mul, norm_inv, RCLike.norm_natCast, mul_pow, inv_pow]
  have hreal : ∫ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c‖ ^ (2 * m) ∂P ≤
      (4 * (m : ℝ) / k) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
    rw [integral_congr_ae (.of_forall hnorm), integral_const_mul]
    calc ((k : ℝ) ^ (2 * m))⁻¹ * ∫ a, ‖∑ i : Fin k, Y (a i)‖ ^ (2 * m) ∂P
        ≤ ((k : ℝ) ^ (2 * m))⁻¹ * ((4 * (m : ℝ)) ^ m * (k : ℝ) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν) :=
          mul_le_mul_of_nonneg_left (integral_norm_sum_iid_pow_le hm hY hYmean) (by positivity)
      _ = (4 * (m : ℝ) / k) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν := by
          rw [div_pow, show 2 * m = m + m by ring, pow_add]; field_simp
  have hlhs_int : Integrable (fun a ↦ ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c‖ ^ (2 * m)) P := by
    have hZsum : MemLp (fun a : Fin k → Ω ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c) (2 * m : ℕ) P :=
      by exact_mod_cast ((memLp_finsetSum univ fun i _ ↦
        hZ.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _).sub (memLp_const c)
    exact hZsum.integrable_norm_pow'
  have hYint : Integrable (fun b ↦ ‖Y b‖ ^ (2 * m)) ν :=
    (by exact_mod_cast hY : MemLp Y (2 * m : ℕ) ν).integrable_norm_pow'
  calc ∫⁻ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c‖ₑ ^ (2 * m) ∂P
      = ENNReal.ofReal (∫ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, Z (a i) - c‖ ^ (2 * m) ∂P) :=
        lintegral_enorm_pow_eq_ofReal_integral hlhs_int
    _ ≤ ENNReal.ofReal ((4 * (m : ℝ) / k) ^ m * ∫ b, ‖Y b‖ ^ (2 * m) ∂ν) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((4 * (m : ℝ) / k) ^ m) * ∫⁻ b, ‖Y b‖ₑ ^ (2 * m) ∂ν := by
        rw [ENNReal.ofReal_mul (by positivity), lintegral_enorm_pow_eq_ofReal_integral hYint]
    _ ≤ ENNReal.ofReal ((4 * (m : ℝ) / k) ^ m) * ((4 : ℝ≥0∞) ^ m * ∫⁻ b, ‖Z b‖ₑ ^ (2 * m) ∂ν) := by
        gcongr; exact lintegral_enorm_sub_integral_pow_le hm hZ
    _ = ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * ∫⁻ b, ‖Z b‖ₑ ^ (2 * m) ∂ν := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) ^ m = ENNReal.ofReal ((4 : ℝ) ^ m) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 3; ring

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- **Empirical sampling estimate in `L^{2m}`** (lower-integral form). Drawing `a₁, …, aₖ`
independently from the normalised restriction `(μ A)⁻¹ • μ.restrict A` approximates
`μ_A ⋆ₘ[μ] f` by the empirical average `k⁻¹ ∑ i, f (aᵢ⁻¹ * ·)` with expected `2m`-th power
`L^{2m}` error at most `(16m / k)^m ‖f‖_{2m}^{2m}`. -/
theorem lintegral_eLpNorm_avg_sub_mconvolution_pow_le
    {A : Set G} (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) :
    ∫⁻ a, eLpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x)
        (2 * m) μ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ (μ A)⁻¹ • μ.restrict A) ≤
      ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
  change ∫⁻ a, eLpNorm _ (2 * m) μ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ μ[|A]) ≤ _
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, mul_zero, pow_zero, ENNReal.ofReal_one, one_mul, lintegral_one]
    exact (measure_univ : P Set.univ = 1).le
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  set f₀ : G → 𝕜 := hf.aestronglyMeasurable.mk f
  have hff₀ : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀ : MemLp f₀ (2 * m) μ := hf.ae_eq hff₀
  have hmeas_g : Measurable (fun p : (Fin k → G) × G ↦
      ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((p.1 i)⁻¹ * p.2) - ∫ y, f₀ (y⁻¹ * p.2) ∂μ[|A]‖ₑ ^ (2 * m)) :=
    ((measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
        hf₀m.comp (((measurable_pi_apply i).comp measurable_fst).inv.mul measurable_snd))).sub
      ((stronglyMeasurable_integral_inv_mul (ν := μ[|A]) hf₀m).measurable.comp
        measurable_snd)).eNorm.pow_const (2 * m)
  have hmeas_f : Measurable (fun p : G × G ↦ ‖f₀ (p.1⁻¹ * p.2)‖ₑ ^ (2 * m)) :=
    (hf₀m.comp (measurable_fst.inv.mul measurable_snd)).eNorm.pow_const (2 * m)
  calc ∫⁻ a, eLpNorm
          (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) ∂P
      = ∫⁻ x, ∫⁻ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
          ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂P ∂μ :=
        (lintegral_congr fun a ↦ eLpNorm_avg_sub_mconvolution_pow_eq hA hm hff₀ hf₀m a).trans
          (lintegral_lintegral_swap hmeas_g.aemeasurable)
    _ ≤ ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * ∫⁻ x, ∫⁻ y, ‖f₀ (y⁻¹ * x)‖ₑ ^ (2 * m) ∂μ[|A] ∂μ :=
        by
          rw [← lintegral_const_mul _ hmeas_f.lintegral_prod_left']
          exact lintegral_mono fun x ↦ lintegral_enorm_avg_sub_integral_pow_le
            (ν := μ[|A]) (Z := fun y ↦ f₀ (y⁻¹ * x)) hm hk
            (memLp_comp_inv_mul_cond (μ := μ) hA₀ hm hf₀ x)
    _ = ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
        congr 1
        have hswap_m : AEMeasurable (Function.uncurry fun x y : G ↦ ‖f₀ (y⁻¹ * x)‖ₑ ^ (2 * m))
            (μ.prod μ[|A]) := (hmeas_f.comp measurable_swap).aemeasurable
        rw [lintegral_lintegral_swap hswap_m]
        have hinner (y : G) : ∫⁻ x, ‖f₀ (y⁻¹ * x)‖ₑ ^ (2 * m) ∂μ = ∫⁻ x, ‖f₀ x‖ₑ ^ (2 * m) ∂μ :=
          lintegral_mul_left_eq_self (fun x ↦ ‖f₀ x‖ₑ ^ (2 * m)) y⁻¹
        simp_rw [hinner]
        rw [lintegral_const, measure_univ, mul_one,
          ← eLpNorm_pow_eq_lintegral hm hf₀.aestronglyMeasurable, eLpNorm_congr_ae hff₀]

/-- **Empirical sampling estimate in `L^{2m}`** (Bochner-integral form). -/
theorem integral_lpNorm_avg_sub_mconvolution_pow_le
    {A : Set G} (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) :
    ∫ a, lpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x)
        (2 * m) μ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ (μ A)⁻¹ • μ.restrict A) ≤
      (16 * (m : ℝ) / k) ^ m * lpNorm f (2 * m) μ ^ (2 * m) := by
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  set F : (Fin k → G) → ℝ≥0∞ := fun a ↦ eLpNorm
      (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m)
  have hle := lintegral_eLpNorm_avg_sub_mconvolution_pow_le hA hA₀ hA₁ m hk hf
  have hRHS_ne_top : ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hf.eLpNorm_lt_top.ne)
  have hF_meas : AEMeasurable F P := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [F, Nat.cast_zero, mul_zero, pow_zero]; exact aemeasurable_const
    have hF_eq : F = fun a ↦ ∫⁻ x, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k,
        hf.aestronglyMeasurable.mk f ((a i)⁻¹ * x) -
        ∫ y, hf.aestronglyMeasurable.mk f (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂μ :=
      funext fun a ↦ eLpNorm_avg_sub_mconvolution_pow_eq hA
        (Nat.one_le_iff_ne_zero.2 hm0) hf.aestronglyMeasurable.ae_eq_mk
        hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable a
    rw [hF_eq]
    exact (measurable_lintegral_avg_sub_conv hA₀ hA₁ m k
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aemeasurable
  have hF_eq_lhs (a : Fin k → G) :
      (F a).toReal = lpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) := by
    simp only [F, ENNReal.toReal_pow, lpNorm]
  simp_rw [← hF_eq_lhs]
  change ∫ a, (F a).toReal ∂P ≤ _
  rw [integral_toReal hF_meas (ae_lt_top' hF_meas (hle.trans_lt hRHS_ne_top.lt_top).ne)]
  calc (∫⁻ a, F a ∂P).toReal
      ≤ (ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m)).toReal :=
        ENNReal.toReal_mono hRHS_ne_top hle
    _ = (16 * (m : ℝ) / k) ^ m * lpNorm f (2 * m) μ ^ (2 * m) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, lpNorm]

end Sampling

/-! ### The Croot–Sisask lemma in `L^{2m}` -/

section CrootSisask

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ]
  [μ.IsMulLeftInvariant]

omit [RCLike 𝕜] in
/-- Tonelli lower bound on the integral of fiber measures over `M^k`, where `S * A ⊆ M`. -/
private theorem lintegral_fiber_ge {A S M : Set G} (hS : MeasurableSet S) (hM : MeasurableSet M)
    (hSM : S * A ⊆ M) {k : ℕ} {B : Set (Fin k → G)} (hB : MeasurableSet B)
    (hBA : B ⊆ Set.univ.pi fun _ : Fin k ↦ A)
    (hB_meas : (2 : ℝ≥0∞)⁻¹ * μ A ^ k ≤ (Measure.pi fun _ : Fin k ↦ μ) B) :
    (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k ≤
      ∫⁻ b in Set.univ.pi fun _ : Fin k ↦ M, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B}
        ∂Measure.pi (fun _ : Fin k ↦ μ) := by
  set μk := Measure.pi (fun _ : Fin k ↦ μ)
  set Mk : Set (Fin k → G) := Set.univ.pi fun _ : Fin k ↦ M
  have hMk : MeasurableSet Mk := MeasurableSet.univ_pi fun _ ↦ hM
  have hind_meas : Measurable (fun p : G × (Fin k → G) ↦
      B.indicator (1 : (Fin k → G) → ℝ≥0∞) (fun i ↦ p.1⁻¹ * p.2 i)) :=
    (measurable_const.indicator hB).comp
      (Measurable.of_eval fun i ↦ measurable_fst.inv.mul
        ((measurable_pi_apply i).comp measurable_snd))
  have hφ_eq (b : Fin k → G) :
      μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} =
        ∫⁻ s in S, B.indicator (1 : (Fin k → G) → ℝ≥0∞) (fun i ↦ s⁻¹ * b i) ∂μ := by
    have hms : MeasurableSet {s : G | (fun i ↦ s⁻¹ * b i) ∈ B} :=
      hB.preimage (Measurable.of_eval fun i ↦ measurable_inv.mul_const (b i))
    have hsub : μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} =
        ∫⁻ s in S, {s : G | (fun i ↦ s⁻¹ * b i) ∈ B}.indicator 1 s ∂μ := by
      rw [lintegral_indicator_one hms, Measure.restrict_apply hms, Set.inter_comm]; rfl
    rw [hsub]
    exact lintegral_congr fun s ↦ by by_cases hs : (fun i ↦ s⁻¹ * b i) ∈ B <;> simp [hs]
  have hmp_pi (s : G) : MeasurePreserving (fun a : Fin k → G ↦ fun i ↦ s * a i) μk μk :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_mul_left μ s
  calc (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k
      = ∫⁻ _ in S, (2 : ℝ≥0∞)⁻¹ * μ A ^ k ∂μ := by rw [setLIntegral_const]; ring
    _ ≤ ∫⁻ _ in S, μk B ∂μ := lintegral_mono fun _ ↦ hB_meas
    _ = ∫⁻ s in S, ∫⁻ b in Mk,
          B.indicator (1 : (Fin k → G) → ℝ≥0∞) (fun i ↦ s⁻¹ * b i) ∂μk ∂μ := by
        refine setLIntegral_congr_fun hS fun s hs ↦ ?_
        have hmem (b : Fin k → G) (hb : (fun i ↦ s⁻¹ * b i) ∈ B) : b ∈ Mk := fun i _ ↦
          hSM ⟨s, hs, s⁻¹ * b i, hBA hb i trivial, mul_inv_cancel_left s (b i)⟩
        have hrest : ∫⁻ b in Mk, B.indicator (1 : (Fin k → G) → ℝ≥0∞) (fun i ↦ s⁻¹ * b i) ∂μk =
            ∫⁻ b, B.indicator (1 : (Fin k → G) → ℝ≥0∞) (fun i ↦ s⁻¹ * b i) ∂μk := by
          rw [← lintegral_indicator hMk]
          exact lintegral_congr fun b ↦ by
            by_cases hb : (fun i ↦ s⁻¹ * b i) ∈ B <;> simp [hb, hmem b]
        rw [hrest, ← lintegral_indicator_one hB]
        let e := MeasurableEquiv.piCongrRight fun _ : Fin k ↦ MeasurableEquiv.mulLeft s⁻¹
        have hme : MeasurableEmbedding (fun b : Fin k → G ↦ fun i ↦ s⁻¹ * b i) :=
          e.measurableEmbedding
        exact ((hmp_pi s⁻¹).lintegral_comp_emb hme _).symm
    _ = ∫⁻ b in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ∂μk := by
        simp_rw [hφ_eq]; exact lintegral_lintegral_swap hind_meas.aemeasurable

omit [RCLike 𝕜] in
/-- Pigeonhole step in Croot–Sisask: if `B ⊆ A^k` is measurable with `(μ A)^k / 2 ≤ μ_k B`, and
`μ (S * A) ≤ K * μ A`, then some fiber `{s ∈ S | (s⁻¹ * b i) ∈ B}` has measure at least
`μ.real S / (2 * K ^ k)`. -/
private theorem exists_fiber_measureReal_le {A S : Set G}
    (hS : MeasurableSet S) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hS₀ : μ S ≠ 0) (hS₁ : μ S ≠ ∞)
    {K : ℝ} (hK : 1 ≤ K) (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A) {k : ℕ}
    {B : Set (Fin k → G)} (hB : MeasurableSet B) (hBA : B ⊆ Set.univ.pi fun _ : Fin k ↦ A)
    (hB_meas : (2 : ℝ≥0∞)⁻¹ * μ A ^ k ≤ (Measure.pi fun _ : Fin k ↦ μ) B) :
    ∃ b : Fin k → G,
      μ.real S / (2 * K ^ k) ≤ μ.real {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} := by
  set μk := Measure.pi (fun _ : Fin k ↦ μ)
  set M := toMeasurable μ (S * A)
  have hM : MeasurableSet M := measurableSet_toMeasurable μ (S * A)
  have hSM : S * A ⊆ M := subset_toMeasurable μ (S * A)
  have hM_le : μ M ≤ ENNReal.ofReal K * μ A := by rw [measure_toMeasurable]; exact hSA
  have hM_ne_top : μ M ≠ ∞ :=
    (hM_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA₁.lt_top)).ne
  have hM_pos : μ M ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := nonempty_of_measure_ne_zero hS₀
    have hle : μ A ≤ μ M := by
      have := measure_mono (μ := μ)
        (show s₀ • A ⊆ M from fun _ ⟨a, ha, h⟩ ↦ hSM ⟨s₀, hs₀, a, ha, h⟩)
      rwa [measure_smul] at this
    exact (pos_iff_ne_zero.2 hA₀ |>.trans_le hle).ne'
  set Mk : Set (Fin k → G) := Set.univ.pi fun _ : Fin k ↦ M
  have hMk : MeasurableSet Mk := MeasurableSet.univ_pi fun _ ↦ hM
  have hMk_meas : μk Mk = μ M ^ k := by simp [μk, Mk, Measure.pi_pi]
  have hlower := lintegral_fiber_ge hS hM hSM hB hBA hB_meas
  set c : ℝ≥0∞ := ENNReal.ofReal (μ.real S / (2 * K ^ k))
  have hc_mul : c * μk Mk ≤ (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k := by
    rw [hMk_meas]
    have hK_pow : μ M ^ k ≤ ENNReal.ofReal (K ^ k) * μ A ^ k := by
      calc μ M ^ k ≤ (ENNReal.ofReal K * μ A) ^ k := pow_le_pow_left hM_le k
        _ = ENNReal.ofReal (K ^ k) * μ A ^ k := by rw [mul_pow, ENNReal.ofReal_pow (by positivity)]
    calc c * μ M ^ k ≤ c * (ENNReal.ofReal (K ^ k) * μ A ^ k) := by gcongr
      _ = ENNReal.ofReal (μ.real S / 2) * μ A ^ k := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
      _ = (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal hS₁,
            show ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num, mul_comm (μ S)]
  by_contra hno
  push Not at hno
  have hlt (b : Fin k → G) : μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} < c := by
    have hpos : 0 < μ.real S / (2 * K ^ k) := div_pos (ENNReal.toReal_pos hS₀ hS₁) (by positivity)
    have hφ_ne_top : μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ≠ ∞ :=
      (measure_mono (fun _ (hs : _ ∈ {s ∈ S | _}) ↦ hs.1)).trans_lt hS₁.lt_top |>.ne
    simpa only [c, ofReal_measureReal hφ_ne_top] using (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hno b)
  have hfi : ∫⁻ b in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ∂μk ≠ ∞ := by
    refine ((lintegral_mono fun b ↦ (hlt b).le).trans_lt ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [hMk_meas]; exact ENNReal.pow_lt_top hM_ne_top.lt_top)
  have hstrict : ∫⁻ b in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ∂μk < ∫⁻ _ in Mk, c ∂μk :=
    setLIntegral_strict_mono hMk (by rw [hMk_meas]; exact pow_ne_zero k hM_pos)
      measurable_const hfi (.of_forall fun b _ ↦ hlt b)
  rw [setLIntegral_const] at hstrict
  exact (hlower.trans_lt (hstrict.trans_le hc_mul)).false

variable [μ.IsInvInvariant]

/-- Bad-tuple probability bound via Markov's inequality and the empirical sampling estimate. -/
private theorem measure_bad_tuples_le {A : Set G} (hA : MeasurableSet A)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {f f₀ : G → 𝕜} (hf : MemLp f (2 * m) μ) (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    {ε : ℝ} (hε₀ : 0 < ε) (hconst : (16 * (m : ℝ) / k) ^ m ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m))
    (hf0 : eLpNorm f (2 * m) μ ≠ 0) :
    let g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
    let h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
    let t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
    Measure.pi (fun _ : Fin k ↦ μ[|A]) {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ} ≤ (2 : ℝ≥0∞)⁻¹ := by
  intro g₀ h₀ t
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  have hpow_eq (a : Fin k → G) : eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) =
      ∫⁻ x, ‖g₀ a x - h₀ x‖ₑ ^ (2 * m) ∂μ := by
    have h1 := eLpNorm_avg_sub_mconvolution_pow_eq hA hm hff₀ hf₀m a
    have heq : (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) =ᵐ[μ] g₀ a - h₀ := by
      filter_upwards [ae_all_iff.2 fun i : Fin k ↦
        (measurePreserving_mul_left μ (a i)⁻¹).quasiMeasurePreserving.ae hff₀] with x hx
      simp [g₀, h₀, mconvolution_normalizedIndicator_eq_cond hA hff₀ x,
        sum_congr rfl fun i _ ↦ hx i]
    rwa [eLpNorm_congr_ae heq] at h1
  have hmarkov : t ^ (2 * m) * P {a | t ^ (2 * m) ≤ eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m)} ≤
      ∫⁻ a, eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) ∂P := by
    simp_rw [hpow_eq]
    exact mul_meas_ge_le_lintegral₀
      (measurable_lintegral_avg_sub_conv hA₀ hA₁ m k hf₀m).aemeasurable _
  have htpow : t ^ (2 * m) = ENNReal.ofReal ((ε / 2) ^ (2 * m)) * eLpNorm f (2 * m) μ ^ (2 * m) :=
    by rw [mul_pow, ENNReal.ofReal_pow (by positivity)]
  have hbound : t ^ (2 * m) * P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ} ≤
      (2 : ℝ≥0∞)⁻¹ * t ^ (2 * m) :=
    calc t ^ (2 * m) * P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ}
        ≤ t ^ (2 * m) * P {a | t ^ (2 * m) ≤ eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m)} :=
          mul_le_mul_right (measure_mono fun _ ha ↦ by
            change t ^ (2 * m) ≤ _; exact pow_le_pow_left ha.le (2 * m)) _
      _ ≤ ∫⁻ a, eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) ∂P := hmarkov
      _ = ∫⁻ a, eLpNorm (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) ∂P :=
          lintegral_congr fun a ↦ by
            rw [hpow_eq a, ← eLpNorm_avg_sub_mconvolution_pow_eq hA hm hff₀ hf₀m a]
      _ ≤ ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) :=
          lintegral_eLpNorm_avg_sub_mconvolution_pow_le hA hA₀ hA₁ m hk hf
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (ε / 2) ^ (2 * m)) * eLpNorm f (2 * m) μ ^ (2 * m) := by
          gcongr
      _ = (2 : ℝ≥0∞)⁻¹ * t ^ (2 * m) := by
          rw [htpow, ENNReal.ofReal_mul (by norm_num), mul_assoc,
            show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  have ht0 : t ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hf0
  have ht1 : t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  rw [mul_comm (2 : ℝ≥0∞)⁻¹] at hbound
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ ht0) (ENNReal.pow_ne_top ht1)).1 hbound

/-- Good-tuple set probability lower bound `(1/2) ≤ P B`. -/
private theorem measure_good_tuples_ge {A : Set G} (hA : MeasurableSet A)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {f f₀ : G → 𝕜} (hf : MemLp f (2 * m) μ) (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    {ε : ℝ} (hε₀ : 0 < ε) (hconst : (16 * (m : ℝ) / k) ^ m ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m))
    (hf0 : eLpNorm f (2 * m) μ ≠ 0) :
    let g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
    let h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
    let t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
    (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi (fun _ : Fin k ↦ μ[|A])
      ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) := by
  intro g₀ h₀ t
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have hbad := measure_bad_tuples_le hA hA₀ hA₁ hm hk hf hff₀ hf₀m hε₀ hconst hf0
  have huniv : P (Set.univ.pi fun _ : Fin k ↦ A) = 1 := by
    rw [Measure.pi_pi]
    simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      Set.inter_self, ENNReal.inv_mul_cancel hA₀ hA₁, prod_const_one]
  have h1 : (1 : ℝ≥0∞) ≤
      P ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) +
        (2 : ℝ≥0∞)⁻¹ :=
    calc (1 : ℝ≥0∞) = P (Set.univ.pi fun _ : Fin k ↦ A) := huniv.symm
      _ ≤ P (((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) ∪
            {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ}) :=
          measure_mono fun a ha ↦
            (le_or_gt (eLpNorm (g₀ a - h₀) (2 * m) μ) t).imp (fun hle ↦ ⟨ha, hle⟩) id
      _ ≤ _ := (measure_union_le _ _).trans (by gcongr)
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  exact (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.2 (by norm_num))).1 (hhalf.symm ▸ h1)

omit [MeasurableInv G] [SigmaFinite μ] [μ.IsInvInvariant] in
/-- Triangle-inequality step for two points in the same Croot–Sisask fiber. -/
private theorem eLpNorm_comp_inv_mul_sub_le_of_good {k m : ℕ} (hm : 1 ≤ m)
    {f₀ h₀ : G → 𝕜} {b : Fin k → G} {s₁ s₂ : G} {t : ℝ≥0∞}
    (hs₁ : eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((s₁⁻¹ * b i)⁻¹ * x)) - h₀) (2 * m) μ ≤ t)
    (hs₂ : eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((s₂⁻¹ * b i)⁻¹ * x)) - h₀)
      (2 * m) μ ≤ t) :
    eLpNorm (fun y ↦ h₀ ((s₁⁻¹ * s₂)⁻¹ * y) - h₀ y) (2 * m) μ ≤ t + t := by
  have h1p : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  set g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
  set a₁ : Fin k → G := fun i ↦ s₁⁻¹ * b i
  set a₂ : Fin k → G := fun i ↦ s₂⁻¹ * b i
  have hrew : (fun y ↦ h₀ ((s₁⁻¹ * s₂)⁻¹ * y) - h₀ y) =
      fun y ↦ (h₀ (s₂⁻¹ * (s₁ * y)) - g₀ a₂ (s₂⁻¹ * (s₁ * y))) +
        (g₀ a₁ (s₁⁻¹ * (s₁ * y)) - h₀ (s₁⁻¹ * (s₁ * y))) := by
    ext y
    have hshift : g₀ a₂ (s₂⁻¹ * (s₁ * y)) = g₀ a₁ (s₁⁻¹ * (s₁ * y)) := by
      simp [g₀, a₁, a₂, mul_assoc]
    rw [hshift]; simp [mul_assoc]
  calc eLpNorm (fun y ↦ h₀ ((s₁⁻¹ * s₂)⁻¹ * y) - h₀ y) (2 * m) μ
      = eLpNorm (fun z ↦ (h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) +
          (g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z))) (2 * m) μ := by
        rw [hrew, ← eLpNorm_comp_mul_left_eq
          (fun z ↦ (h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) +
            (g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z))) (2 * m) s₁]
    _ ≤ eLpNorm (fun z ↦ h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) (2 * m) μ +
          eLpNorm (fun z ↦ g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z)) (2 * m) μ := eLpNorm_add_le h1p
    _ = eLpNorm (g₀ a₂ - h₀) (2 * m) μ + eLpNorm (g₀ a₁ - h₀) (2 * m) μ := by
        rw [show (fun z ↦ h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) = fun z ↦ (h₀ - g₀ a₂) (s₂⁻¹ * z)
              from rfl,
            show (fun z ↦ g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z)) = fun z ↦ (g₀ a₁ - h₀) (s₁⁻¹ * z)
              from rfl,
            eLpNorm_comp_mul_left_eq (h₀ - g₀ a₂), eLpNorm_comp_mul_left_eq (g₀ a₁ - h₀),
            eLpNorm_sub_comm]
    _ ≤ t + t := add_le_add hs₂ hs₁

omit [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- Measurability of the set of good `k`-tuples in `A ^ k`. -/
private theorem measurableSet_good_tuples {A : Set G} (hA : MeasurableSet A)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) {m k : ℕ} (hm : 1 ≤ m)
    {f₀ : G → 𝕜} (hf₀m : Measurable f₀) (t : ℝ≥0∞) :
    let g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
    let h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
    MeasurableSet ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) := by
  intro g₀ h₀
  refine (MeasurableSet.univ_pi fun _ ↦ hA).inter ?_
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  have hsm1 (a : Fin k → G) : Measurable (g₀ a) :=
    measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      hf₀m.comp (measurable_const_mul (a i)⁻¹))
  have hsm2 := stronglyMeasurable_integral_inv_mul (ν := μ[|A]) hf₀m
  have hset : {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t} =
      {a | ∫⁻ x, ‖g₀ a x - h₀ x‖ₑ ^ (2 * m) ∂μ ≤ t ^ (2 * m)} := by
    ext a
    have hpow_eq : eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) =
        ∫⁻ x, ‖g₀ a x - h₀ x‖ₑ ^ (2 * m) ∂μ :=
      eLpNorm_pow_eq_lintegral (ν := μ) hm ((hsm1 a).sub hsm2.measurable).aestronglyMeasurable
    change eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t ↔
      ∫⁻ x, ‖g₀ a x - h₀ x‖ₑ ^ (2 * m) ∂μ ≤ t ^ (2 * m)
    rw [← hpow_eq]
    exact (ENNReal.pow_le_pow_left_iff (by omega : 2 * m ≠ 0)).symm
  exact hset ▸ (measurable_lintegral_avg_sub_conv hA₀ hA₁ m k hf₀m) measurableSet_Iic

private theorem croot_sisask_const_le {m k : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε₀ : 0 < ε)
    (hk_real : 256 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ)) :
    (16 * (m : ℝ) / k) ^ m ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m) := by
  have hk_pos : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 256 * m / ε ^ 2).trans_le hk_real
  have hfrac : 16 * (m : ℝ) / k ≤ (ε / 2) ^ 2 / 4 := by
    rw [div_le_iff₀ hk_pos]
    calc 16 * (m : ℝ) = (ε / 2) ^ 2 / 4 * (256 * (m : ℝ) / ε ^ 2) := by field_simp; ring
      _ ≤ (ε / 2) ^ 2 / 4 * k := by gcongr
  calc (16 * (m : ℝ) / k) ^ m ≤ ((ε / 2) ^ 2 / 4) ^ m := pow_le_pow_left₀ (by positivity) hfrac m
    _ = (1 / 4 : ℝ) ^ m * (ε / 2) ^ (2 * m) := by
        rw [div_pow, ← pow_mul, one_div, inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m) :=
        mul_le_mul_of_nonneg_right
          ((pow_le_of_le_one (by norm_num) (by norm_num) (by omega)).trans (by norm_num))
          (by positivity)

/-- **The Croot–Sisask lemma in `L^{2m}`.** Let `A` and `S` be measurable sets of finite positive
measure with `μ (S * A) ≤ K * μ A` (`K ≥ 1`), let `m ≥ 1`, `f ∈ L^{2m}(μ)` and `ε > 0`, and
put `k = ⌈256 m / ε²⌉₊`. Then there is a measurable subset `T ⊆ S` with
`μ.real S / (2 * K ^ k) ≤ μ.real T` such that every `x ∈ T⁻¹ * T` satisfies
`‖L_x (μ_A ⋆ₘ[μ] f) - μ_A ⋆ₘ[μ] f‖_{2m} ≤ ε ‖f‖_{2m}`. -/
theorem exists_subset_eLpNorm_mconvolution_sub_le
    {A S : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hS₀ : μ S ≠ 0) (hS₁ : μ S ≠ ∞)
    {K : ℝ} (hK : 1 ≤ K) (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T,
        eLpNorm (fun y ↦ ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) (x⁻¹ * y) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  set k := ⌈256 * (m : ℝ) / ε ^ 2⌉₊
  have hk_real : 256 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 1 ≤ k := by
    exact_mod_cast ((by positivity : (0 : ℝ) < 256 * m / ε ^ 2).trans_le hk_real)
  have h1p : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  set h := (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f
  by_cases hf0 : eLpNorm f (2 * m) μ = 0
  · refine ⟨S, Set.Subset.rfl, hS,
      div_le_self measureReal_nonneg (by nlinarith [one_le_pow₀ hK (n := k)]), fun x _ ↦ ?_⟩
    have hμA_int : Integrable ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) μ :=
      ((integrable_indicator_iff hA).2 (integrableOn_const hA₁)).smul _
    have hh0 : eLpNorm h (2 * m) μ = 0 := by
      simpa only [hf0, mul_zero, nonpos_iff_eq_zero] using
        eLpNorm_mconvolution_le hμA_int.aestronglyMeasurable hf.aestronglyMeasurable h1p
    calc eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) (2 * m) μ
        ≤ eLpNorm (fun y ↦ h (x⁻¹ * y)) (2 * m) μ + eLpNorm h (2 * m) μ := eLpNorm_sub_le h1p
      _ = 0 := by rw [eLpNorm_comp_mul_left_eq, hh0, add_zero]
      _ ≤ _ := zero_le
  set f₀ := hf.aestronglyMeasurable.mk f
  have hff₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀m := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
  set h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
  set t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
  set B : Set (Fin k → G) := (Set.univ.pi fun _ : Fin k ↦ A) ∩
    {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}
  have hB : MeasurableSet B := measurableSet_good_tuples hA hA₀ hA₁ hm hf₀m t
  have hconst := croot_sisask_const_le hm hε₀ hk_real
  have hPB : (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi (fun _ : Fin k ↦ μ[|A]) B :=
    measure_good_tuples_ge hA hA₀ hA₁ hm hk hf hff₀ hf₀m hε₀ hconst hf0
  have hB_meas : (2 : ℝ≥0∞)⁻¹ * μ A ^ k ≤ (Measure.pi fun _ : Fin k ↦ μ) B := by
    rw [pi_cond k hA₀ hA₁, smul_apply, smul_eq_mul,
      Measure.restrict_apply hB, Set.inter_eq_left.2 Set.inter_subset_left] at hPB
    calc (2 : ℝ≥0∞)⁻¹ * μ A ^ k
        ≤ (μ A)⁻¹ ^ k * (Measure.pi fun _ : Fin k ↦ μ) B * μ A ^ k := by gcongr
      _ = (Measure.pi fun _ : Fin k ↦ μ) B := by
          rw [mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel hA₀ hA₁, one_pow, one_mul]
  obtain ⟨b, hb⟩ := exists_fiber_measureReal_le hS hA₀ hA₁ hS₀ hS₁ hK hSA hB Set.inter_subset_left
    hB_meas
  refine ⟨{s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B}, fun _ hs ↦ hs.1,
    hS.inter (hB.preimage (Measurable.of_eval fun i ↦ measurable_inv.mul_const (b i))), hb, ?_⟩
  rintro x ⟨s₁', hs₁', s₂, hs₂, rfl⟩
  have hs₁ : s₁'⁻¹ ∈ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} := Set.mem_inv.1 hs₁'
  rw [show s₁' = s₁'⁻¹⁻¹ from (inv_inv s₁').symm]
  have hh_eq (y : G) : h y = h₀ y := mconvolution_normalizedIndicator_eq_cond hA hff₀ y
  simp_rw [hh_eq]
  refine (eLpNorm_comp_inv_mul_sub_le_of_good hm hs₁.2.2 hs₂.2.2).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

omit [SigmaFinite μ] in
/-- Convolution with a normalised indicator read on the opposite group `Gᵐᵒᵖ`. -/
private theorem mconvolution_op_normalizedIndicator_apply {A : Set G} (f : G → 𝕜) (y : G) :
    let μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
    let Aop : Set Gᵐᵒᵖ := MulOpposite.op '' A
    ((μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μop] (f ∘ MulOpposite.unop))
        (MulOpposite.op y) =
      (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y := by
  intro μop Aop
  have he : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) :=
    .of_measurable_inverse measurable_mul_op
      (by rw [Set.range_eq_univ.2 MulOpposite.op_surjective]; exact MeasurableSet.univ)
      measurable_mul_unop MulOpposite.unop_op
  have hμop_real : μop.real Aop = μ.real A := by
    simp [measureReal_def, μop, Aop, he.map_apply, Set.preimage_image_eq _ MulOpposite.op_injective]
  rw [mconvolution_def, mconvolution_def, he.integral_map]
  simp only [Function.comp_apply]
  have hmp := measurePreserving_inv_mul_right (μ := μ) y
  let e_inv := (MeasurableEquiv.inv G).trans (MeasurableEquiv.mulRight y)
  have he_inv : MeasurableEmbedding (fun u : G ↦ u⁻¹ * y) := e_inv.measurableEmbedding
  rw [← hmp.integral_comp he_inv]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have harg : MulOpposite.unop ((MulOpposite.op (u⁻¹ * y))⁻¹ * MulOpposite.op y) = u := by
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, MulOpposite.unop_op]; group
  rw [harg, hμop_real]
  by_cases hu : u⁻¹ * y ∈ A
  · have hu' : MulOpposite.op (u⁻¹ * y) ∈ Aop := ⟨u⁻¹ * y, hu, rfl⟩
    rw [Pi.smul_apply, Pi.smul_apply, Set.indicator_of_mem hu', Set.indicator_of_mem hu,
      Pi.one_apply, Pi.one_apply, mul_comm]
  · have hu' : MulOpposite.op (u⁻¹ * y) ∉ Aop := by
      rintro ⟨w, hw, heq⟩; exact hu (MulOpposite.op_injective heq ▸ hw)
    rw [Pi.smul_apply, Pi.smul_apply, Set.indicator_of_notMem hu', Set.indicator_of_notMem hu,
      smul_zero, zero_mul, mul_zero]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
private theorem measurableEmbedding_op : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) :=
  .of_measurable_inverse measurable_mul_op
    (by rw [Set.range_eq_univ.2 MulOpposite.op_surjective]; exact MeasurableSet.univ)
    measurable_mul_unop MulOpposite.unop_op

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
private theorem sigmaFinite_map_op : SigmaFinite (μ.map MulOpposite.op) := ⟨⟨{
  set := fun n ↦ MulOpposite.op '' spanningSets μ n
  set_mem := fun _ ↦ trivial
  finite := fun n ↦ by
    rw [measurableEmbedding_op.map_apply, Set.preimage_image_eq _ MulOpposite.op_injective]
    exact measure_spanningSets_lt_top μ n
  spanning := Set.eq_univ_iff_forall.2 fun x ↦
    let ⟨n, hn⟩ := Set.mem_iUnion.1
      (by simp [iUnion_spanningSets] : x.unop ∈ ⋃ n, spanningSets μ n)
    Set.mem_iUnion.2 ⟨n, x.unop, hn, MulOpposite.op_unop x⟩ }⟩⟩

private theorem eLpNorm_op_sub_eq {A : Set G} (hA : MeasurableSet A) (hA₁ : μ A ≠ ∞)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) (t₁ t₂ : G) :
    let μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
    let Aop : Set Gᵐᵒᵖ := MulOpposite.op '' A
    let xop : Gᵐᵒᵖ := (MulOpposite.op t₁)⁻¹ * MulOpposite.op t₂
    let gop : Gᵐᵒᵖ → 𝕜 :=
      (μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μop] (f ∘ MulOpposite.unop)
    eLpNorm (fun z ↦ gop (xop⁻¹ * z) - gop z) (2 * m) μop =
      eLpNorm (fun y ↦ (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) (y * (t₁ * t₂⁻¹)) -
        (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y) (2 * m) μ := by
  intro μop Aop xop gop
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_left_inv
  have : MeasurableInv Gᵐᵒᵖ := ⟨measurable_mul_op.comp (measurable_inv.comp measurable_mul_unop)⟩
  have : μop.IsMulLeftInvariant := Measure.isMulLeftInvariant_map_op μ
  have : SigmaFinite μop := sigmaFinite_map_op
  have hAop : MeasurableSet Aop := measurableEmbedding_op.measurableSet_image.2 hA
  have hAop₁ : μop Aop ≠ ∞ := by
    rwa [measurableEmbedding_op.map_apply, Set.preimage_image_eq _ MulOpposite.op_injective]
  have h1p : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hm_op : AEStronglyMeasurable (f ∘ MulOpposite.unop) μop := by
    have hcomp : μop.map MulOpposite.unop = μ := by
      rw [Measure.map_map measurable_mul_unop measurable_mul_op]; simp [Function.comp_def]
    exact (hcomp ▸ hf.aestronglyMeasurable).comp_measurable measurable_mul_unop
  have hfop : MemLp (f ∘ MulOpposite.unop) (2 * m) μop := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le h1p).ne',
      eLpNorm_map_measure hm_op measurable_mul_op.aemeasurable]
    exact hf.eLpNorm_lt_top
  have hμA_int : Integrable ((μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜)) μop :=
    ((integrable_indicator_iff hAop).2 (integrableOn_const hAop₁)).smul _
  have hh_m := (hμA_int.memLp_mconvolution hfop h1p).aestronglyMeasurable
  rw [eLpNorm_map_measure (g := fun z ↦ gop (xop⁻¹ * z) - gop z)
    ((hh_m.comp_measurePreserving (measurePreserving_mul_left μop xop⁻¹)).sub hh_m)
    measurable_mul_op.aemeasurable]
  congr 1; ext y; simp only [Function.comp_apply, gop]
  have hL : xop⁻¹ * MulOpposite.op y = MulOpposite.op (y * (t₁ * t₂⁻¹)) := by
    simp only [xop, mul_inv_rev, inv_inv, ← MulOpposite.op_inv, ← MulOpposite.op_mul]
  rw [hL, mconvolution_op_normalizedIndicator_apply, mconvolution_op_normalizedIndicator_apply]

/-- **The right-handed Croot–Sisask lemma in `L^{2m}`.** Under `μ (A * S) ≤ K * μ A`, obtained
by transporting `MeasureTheory.exists_subset_eLpNorm_mconvolution_sub_le` to the opposite group
`Gᵐᵒᵖ`. -/
theorem exists_subset_eLpNorm_mconvolution_sub_le_right
    {A S : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hS₀ : μ S ≠ 0) (hS₁ : μ S ≠ ∞)
    {K : ℝ} (hK : 1 ≤ K) (hAS : μ (A * S) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T * T⁻¹,
        eLpNorm (fun y ↦ (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) (y * x) -
            (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_left_inv
  have : MeasurableInv Gᵐᵒᵖ := ⟨measurable_mul_op.comp (measurable_inv.comp measurable_mul_unop)⟩
  set μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
  have : μop.IsMulLeftInvariant := Measure.isMulLeftInvariant_map_op μ
  have : μop.IsInvInvariant := ⟨by
    rw [Measure.inv_def, Measure.map_map measurable_inv measurable_mul_op,
      show (Inv.inv : Gᵐᵒᵖ → Gᵐᵒᵖ) ∘ MulOpposite.op = MulOpposite.op ∘ Inv.inv from rfl,
      ← Measure.map_map measurable_mul_op measurable_inv, Measure.map_inv_eq_self μ]⟩
  have : SigmaFinite μop := sigmaFinite_map_op
  have he : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) := measurableEmbedding_op
  have hμop (E : Set G) : μop (MulOpposite.op '' E) = μ E := by
    rw [he.map_apply, Set.preimage_image_eq _ MulOpposite.op_injective]
  have hμop_real (E : Set G) : μop.real (MulOpposite.op '' E) = μ.real E := by
    simp [measureReal_def, hμop]
  set Aop := MulOpposite.op '' A; set Sop := MulOpposite.op '' S
  have hSAop : μop (Sop * Aop) ≤ ENNReal.ofReal K * μop Aop := by
    have hmul : Sop * Aop = MulOpposite.op '' (A * S) := by
      ext z; simp only [Set.mem_mul, Set.mem_image, Sop, Aop]
      exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a * s, ⟨a, ha, s, hs, rfl⟩, h⟩,
        fun ⟨_, ⟨a, ha, s, hs, rfl⟩, h⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, _, ⟨a, ha, rfl⟩, h⟩⟩
    rw [hmul, hμop, hμop]; exact hAS
  have hf_norm_eq : eLpNorm (f ∘ MulOpposite.unop) (2 * m) μop = eLpNorm f (2 * m) μ := by
    have hcomp : μop.map MulOpposite.unop = μ := by
      rw [Measure.map_map measurable_mul_unop measurable_mul_op]; simp [Function.comp_def]
    rw [eLpNorm_map_measure ((hcomp ▸ hf.aestronglyMeasurable).comp_measurable measurable_mul_unop)
      measurable_mul_op.aemeasurable]; rfl
  have hfop : MemLp (f ∘ MulOpposite.unop) (2 * m) μop := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by positivity), hf_norm_eq]; exact hf.eLpNorm_lt_top
  obtain ⟨Top, hTopS, hTop_meas, hTop_size, hTop_ap⟩ :=
    exists_subset_eLpNorm_mconvolution_sub_le (he.measurableSet_image.2 hA)
      (he.measurableSet_image.2 hS) (by rwa [hμop]) (by rwa [hμop]) (by rwa [hμop]) (by rwa [hμop])
      hK hSAop hm hfop hε₀
  set T : Set G := MulOpposite.unop '' Top
  have hTop_eq : MulOpposite.op '' T = Top := by
    ext z; exact ⟨fun ⟨_, ⟨w, hw, hw'⟩, hz'⟩ ↦ by simpa [← hz', ← hw'] using hw,
      fun hz ↦ ⟨z.unop, ⟨z, hz, rfl⟩, MulOpposite.op_unop z⟩⟩
  refine ⟨T, fun _ ⟨z, hz, h⟩ ↦ by obtain ⟨s, hs, h'⟩ := hTopS hz; rw [← h, ← h']; exact hs,
    (by ext g; simp only [T, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨z, hz, h⟩ ↦ by simpa [← h] using hz, fun hg ↦ ⟨MulOpposite.op g, hg, rfl⟩⟩ :
      T = MulOpposite.op ⁻¹' Top) ▸ measurable_mul_op hTop_meas,
    by rw [← hμop_real S, ← hμop_real T, hTop_eq]; exact hTop_size, ?_⟩
  · rintro x ⟨t₁, ht₁, t₂', ht₂', rfl⟩
    have ht₂ : t₂'⁻¹ ∈ T := Set.mem_inv.1 ht₂'
    rw [show t₂' = t₂'⁻¹⁻¹ from (inv_inv t₂').symm]
    have hxop_mem : (MulOpposite.op t₁)⁻¹ * MulOpposite.op t₂'⁻¹ ∈ Top⁻¹ * Top :=
      ⟨(MulOpposite.op t₁)⁻¹, Set.inv_mem_inv.2 (hTop_eq ▸ ⟨t₁, ht₁, rfl⟩),
        MulOpposite.op t₂'⁻¹, hTop_eq ▸ ⟨t₂'⁻¹, ht₂, rfl⟩, rfl⟩
    exact ((eLpNorm_op_sub_eq hA hA₁ hm hf t₁ t₂'⁻¹) ▸ hTop_ap _ hxop_mem).trans_eq
      (by rw [hf_norm_eq])

end CrootSisask

/-! ### `L^∞` almost periodicity of triple convolutions -/

section TripleConvolution

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

omit [μ.IsInvInvariant] in
/-- Pointwise associativity of the triple convolution `(μ_A ⋆ₘ[μ] 1_B) ⋆ₘ[μ] μ_W` for measurable
sets `A, B, W` of finite measure. -/
theorem mconvolution_indicator_assoc_apply {A B W : Set G} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hW : MeasurableSet W) (hA₁ : μ A ≠ ∞) (hB₁ : μ B ≠ ∞)
    (x : G) :
    (((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
        ((μ.real W)⁻¹ • W.indicator 1)) x =
      ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ]
        (B.indicator 1 ⋆ₘ[μ] ((μ.real W)⁻¹ • W.indicator 1))) x := by
  refine mconvolution_assoc_apply ?_
  have hμA_int : Integrable ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) μ :=
    ((integrable_indicator_iff hA).2 (integrableOn_const hA₁)).smul _
  have hB_int : Integrable (B.indicator (1 : G → 𝕜)) μ :=
    (integrable_indicator_iff hB).2 (integrableOn_const hB₁)
  have hW_meas : AEStronglyMeasurable
      (fun p : G × G ↦ ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) ((p.1 * p.2)⁻¹ * x))
      (μ.prod μ) :=
    (((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).comp
      (measurable_mul.inv.mul_const x)).aestronglyMeasurable
  exact (hμA_int.mul_prod hB_int).mul_bdd hW_meas (.of_forall fun p ↦ by
    change ‖(μ.real W)⁻¹ • W.indicator (1 : G → 𝕜) ((p.1 * p.2)⁻¹ * x)‖ ≤ (μ.real W)⁻¹
    by_cases hp : (p.1 * p.2)⁻¹ * x ∈ W
    · simp only [Set.indicator_of_mem hp, Pi.one_apply, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), le_refl]
    · simp only [Set.indicator_of_notMem hp, smul_zero, norm_zero, inv_nonneg.2 measureReal_nonneg])

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- Bound `‖1_B‖_{2m} * ‖μ_W‖_{(2m)'} ≤ e` whenever `log (μ.real B / μ.real W) ≤ m`. -/
private theorem eLpNorm_indicator_mul_normalized_le {B W : Set G}
    (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hB₁ : μ B ≠ ∞) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞)
    {m : ℕ} (hm : 1 ≤ m) (hlog : Real.log (μ.real B / μ.real W) ≤ (m : ℝ)) :
    let p : ℝ≥0∞ := 2 * m
    let q : ℝ≥0∞ := ENNReal.ofReal ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1))
    eLpNorm (B.indicator (1 : G → 𝕜)) p μ *
        eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) q μ ≤ ENNReal.ofReal (Real.exp 1) := by
  intro p q
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp_real : p.toReal = 2 * (m : ℝ) := by simp [p]
  have hq_real : q.toReal = (2 * (m : ℝ)) / (2 * (m : ℝ) - 1) :=
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))
  have hp0 : p ≠ 0 := by positivity
  have hpt : p ≠ ∞ := by finiteness
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by positivity) (by linarith))).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hB_norm : eLpNorm (B.indicator (1 : G → 𝕜)) p μ = μ B ^ (1 / p.toReal) := by
    have h := eLpNorm_indicator_const (μ := μ) (s := B) (c := (1 : 𝕜)) hB.nullMeasurableSet hp0 hpt
    change eLpNorm (B.indicator fun _ ↦ (1 : 𝕜)) p μ = μ B ^ (1 / p.toReal)
    rw [h]; simp only [eNorm_one, one_mul]
  have hW_norm : eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) q μ =
      (μ W)⁻¹ * μ W ^ (1 / q.toReal) := by
    rw [eLpNorm_const_smul]
    have h1 := eLpNorm_indicator_const (μ := μ) (s := W) (c := (1 : 𝕜)) hW.nullMeasurableSet hq0 hqt
    rw [show W.indicator (1 : G → 𝕜) = W.indicator (fun _ ↦ (1 : 𝕜)) from rfl, h1]
    have hcoeff : ‖(μ.real W)⁻¹‖ₑ = (μ W)⁻¹ := by
      rw [measureReal_def, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hW₀ hW₁), ENNReal.ofReal_toReal hW₁]
    simp only [eNorm_one, one_mul, hcoeff]
  rw [hB_norm, hW_norm]
  by_cases hB0 : μ B = 0
  · rw [hB0, ENNReal.zero_rpow_of_pos (by rw [hp_real]; positivity), zero_mul]; exact zero_le
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB₁
  have hWpos : 0 < μ.real W := ENNReal.toReal_pos hW₀ hW₁
  have hreal : (μ.real B) ^ (1 / p.toReal) * ((μ.real W)⁻¹ * (μ.real W) ^ (1 / q.toReal)) ≤
      Real.exp 1 := by
    have hexp : 1 / q.toReal = 1 - 1 / p.toReal := by rw [hp_real, hq_real]; field_simp
    have hW_pow : (μ.real W)⁻¹ * (μ.real W) ^ (1 / q.toReal) = (μ.real W) ^ (-(1 / p.toReal)) := by
      rw [hexp, Real.rpow_sub hWpos, Real.rpow_one, Real.rpow_neg hWpos.le]; field_simp
    rw [hW_pow, Real.rpow_neg hWpos.le, ← div_eq_mul_inv, ← Real.div_rpow hBpos.le hWpos.le,
      Real.rpow_def_of_pos (div_pos hBpos hWpos)]
    refine Real.exp_le_exp.2 ?_
    rw [hp_real]
    calc Real.log (μ.real B / μ.real W) * (1 / (2 * (m : ℝ)))
        ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hLHS : μ B ^ (1 / p.toReal) * ((μ W)⁻¹ * μ W ^ (1 / q.toReal)) =
      ENNReal.ofReal ((μ.real B) ^ (1 / p.toReal) *
        ((μ.real W)⁻¹ * (μ.real W) ^ (1 / q.toReal))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hBpos, ← ENNReal.ofReal_rpow_of_pos hWpos,
      ENNReal.ofReal_inv_of_pos hWpos, ofReal_measureReal hB₁, ofReal_measureReal hW₁]
  exact hLHS ▸ ENNReal.ofReal_le_ofReal hreal

omit [SigmaFinite μ] in
private theorem leftTranslate_sub_mconvolution_normalized {W : Set G} (hW : MeasurableSet W)
    {h : G → 𝕜} (hh : Integrable h μ) (x y : G) :
    (h ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) (x⁻¹ * y) -
        (h ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) y =
      ((fun z ↦ h (x⁻¹ * z) - h z) ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) y := by
  set μW : G → 𝕜 := (μ.real W)⁻¹ • W.indicator 1
  have hμW_meas : AEStronglyMeasurable μW μ :=
    ((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).aestronglyMeasurable
  have hint_bdd (u : G → 𝕜) (hu : Integrable u μ) : Integrable (fun z ↦ u z * μW (z⁻¹ * y)) μ :=
    hu.mul_bdd (hμW_meas.comp_measurePreserving (measurePreserving_inv_mul_right y))
      (.of_forall fun z ↦ by
        change ‖(μ.real W)⁻¹ • W.indicator (1 : G → 𝕜) (z⁻¹ * y)‖ ≤ (μ.real W)⁻¹
        by_cases hz : z⁻¹ * y ∈ W
        · simp only [Set.indicator_of_mem hz, Pi.one_apply, norm_smul, norm_one, mul_one,
            Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), le_refl]
        · simp only [Set.indicator_of_notMem hz, smul_zero, norm_zero,
            inv_nonneg.2 measureReal_nonneg])
  rw [congrFun (mconvolution_comp_mul_left (f := h) (g := μW) (μ := μ) x⁻¹) y]
  exact (sub_mconvolution_apply
    (hint_bdd _ ((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable hh))
    (hint_bdd _ hh)).symm

/-- **The `L^∞` Croot–Sisask lemma for triple convolutions.** For measurable `A, S, B, W` with
`0 < μ A, μ S, μ W < ∞`, `μ B < ∞`, `μ (S * A) ≤ K * μ A` (`K ≥ 1`), and `ε > 0`, set
`m = ⌈max 1 (log (μ.real B / μ.real W))⌉₊` and `k = ⌈256 e² m / ε²⌉₊`. Then there is a measurable
`T ⊆ S` with `μ.real S / (2 * K ^ k) ≤ μ.real T` such that every `x ∈ T⁻¹ * T` shifts
`(μ_A ⋆ₘ[μ] 1_B) ⋆ₘ[μ] μ_W` uniformly by at most `ε`. -/
theorem exists_subset_norm_triple_mconvolution_sub_le
    {A S B W : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hS₀ : μ S ≠ 0) (hS₁ : μ S ≠ ∞)
    (hB₁ : μ B ≠ ∞) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞)
    {K : ℝ} (hK : 1 ≤ K) (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {ε : ℝ} (hε₀ : 0 < ε) :
    let m := ⌈max (1 : ℝ) (Real.log (μ.real B / μ.real W))⌉₊
    let k := ⌈256 * Real.exp 1 ^ 2 * (m : ℝ) / ε ^ 2⌉₊
    let g := ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
      ((μ.real W)⁻¹ • W.indicator 1)
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ k) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T, ∀ y : G, ‖g (x⁻¹ * y) - g y‖ ≤ ε := by
  intro m k g
  have hm_real : max (1 : ℝ) (Real.log (μ.real B / μ.real W)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by exact_mod_cast (le_max_left _ _ |>.trans hm_real)
  have hlog : Real.log (μ.real B / μ.real W) ≤ (m : ℝ) := (le_max_right _ _).trans hm_real
  set ε' := ε / Real.exp 1
  have hε'₀ : 0 < ε' := by positivity
  have hk_eq : ⌈256 * (m : ℝ) / ε' ^ 2⌉₊ = k := by
    congr 1; simp only [ε', div_pow]; field_simp
  have hB_mem : MemLp (B.indicator (1 : G → 𝕜)) (2 * m) μ :=
    memLp_indicator_const (2 * m) hB.nullMeasurableSet (1 : 𝕜) (Or.inr hB₁)
  obtain ⟨T, hTS, hT_meas, hT_size, hT_ap⟩ :=
    exists_subset_eLpNorm_mconvolution_sub_le hA hS hA₀ hA₁ hS₀ hS₁ hK hSA hm hB_mem hε'₀
  refine ⟨T, hTS, hT_meas, hk_eq ▸ hT_size, fun x hx y ↦ ?_⟩
  set h := (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1
  set μW : G → 𝕜 := (μ.real W)⁻¹ • W.indicator 1
  have hh_int : Integrable h μ :=
    (((integrable_indicator_iff hA).2 (integrableOn_const hA₁)).smul _).mconvolution
      ((integrable_indicator_iff hB).2 (integrableOn_const hB₁))
  have hμW_meas : AEStronglyMeasurable μW μ :=
    ((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).aestronglyMeasurable
  set p : ℝ≥0∞ := 2 * m
  set q : ℝ≥0∞ := ENNReal.ofReal ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1))
  have : p.HolderConjugate q := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hconj : Real.HolderConjugate (2 * (m : ℝ)) ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) :=
      Real.holderConjugate_iff.2 ⟨by linarith, by field_simp; ring⟩
    rw [show p = ENNReal.ofReal (2 * (m : ℝ)) by simp [p]]
    exact hconj.ennrealOfReal
  have hnorm_enorm : ‖g (x⁻¹ * y) - g y‖ₑ ≤ ENNReal.ofReal ε := by
    rw [leftTranslate_sub_mconvolution_normalized hW hh_int x y]
    calc ‖((fun z ↦ h (x⁻¹ * z) - h z) ⋆ₘ[μ] μW) y‖ₑ
        ≤ eLpNorm (fun z ↦ h (x⁻¹ * z) - h z) p μ * eLpNorm μW q μ :=
          eNorm_mconvolution_le_eLpNorm_mul_eLpNorm
            ((hh_int.1.comp_measurePreserving (measurePreserving_mul_left μ x⁻¹)).sub hh_int.1)
            hμW_meas y
      _ ≤ ENNReal.ofReal ε' * (eLpNorm (B.indicator (1 : G → 𝕜)) p μ * eLpNorm μW q μ) := by
          rw [← mul_assoc]; gcongr; exact hT_ap x hx
      _ ≤ ENNReal.ofReal ε' * ENNReal.ofReal (Real.exp 1) := by
          gcongr; exact eLpNorm_indicator_mul_normalized_le hB hW hB₁ hW₀ hW₁ hm hlog
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp [ε', div_mul_cancel₀ _ (Real.exp_pos 1).ne']
  exact (ENNReal.ofReal_le_ofReal_iff hε₀.le).1 (by rwa [ofReal_norm])

end TripleConvolution

end MeasureTheory
