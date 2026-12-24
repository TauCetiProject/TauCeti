/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convolution.Young
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import TauCeti.MeasureTheory.Group.Action.Fiber
import TauCeti.MeasureTheory.Group.Convolution.AlmostPeriods
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Opposite
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.Probability.Moments.MarcinkiewiczZygmund

/-!
# The Croot–Sisask lemma on almost periodicity of convolutions

Let `G` be a group carrying a left-invariant measure `μ`, and let
`μ_A = (μ.real A)⁻¹ • A.indicator 1` be the normalised indicator of a measurable set `A` with
`0 < μ A < ∞`. Convolving `μ_A` with `f ∈ L^{2m}(μ)` averages the left translates
`x ↦ f (a⁻¹ * x)` over `a ∈ A`.

This file proves:

* **Empirical sampling estimate.** Assuming `s`-finiteness and left invariance of `μ`, for `k ≥ 1`
  independent samples `a₁, …, aₖ` from the normalised restriction `(μ A)⁻¹ • μ.restrict A`
  (Mathlib's conditional measure `μ[|A]`),
  `𝔼 ‖k⁻¹ ∑ i, L_{a i} f - μ_A ⋆ₘ[μ] f‖_{2m}^{2m} ≤ (16m / k)^m ‖f‖_{2m}^{2m}`
  (`MeasureTheory.lintegral_eLpNorm_avg_sub_mconvolution_pow_le` and
  `MeasureTheory.integral_lpNorm_avg_sub_mconvolution_pow_le`), obtained by applying the
  Marcinkiewicz–Zygmund inequality pointwise and swapping the integrals by Tonelli's theorem.
* **The Croot–Sisask lemma in `L^{2m}`.** Assuming `σ`-finiteness and left invariance of `μ`, for
  null-measurable `A` and `S` with `0 < μ A < ∞`, `m ≥ 1`, `μ (S * A) ≤ K * μ A`, and `0 < ε`,
  there is a measurable subset `T ⊆ S` with `μ.real S / (2 * K ^ ⌈256m / ε²⌉₊) ≤ μ.real T` such that
  every element of `T⁻¹ * T` is an `ε`-almost period of `μ_A ⋆ₘ[μ] f` in `L^{2m}`: translating on
  the left by any `x ∈ T⁻¹ * T` moves `μ_A ⋆ₘ[μ] f` by at most `ε ‖f‖_{2m}`
  (`MeasureTheory.exists_subset_eLpNorm_mconvolution_sub_le`). When `μ` is also inversion-invariant,
  transporting to the opposite group yields the right-handed version
  (`MeasureTheory.exists_subset_eLpNorm_mconvolution_sub_le_right`) for `μ (A * S) ≤ K * μ A` and
  `x ∈ T * T⁻¹`.
* **The `L^∞` variant for triple convolutions.** Assuming `μ` is also inversion-invariant, applying
  the `L^{2m}` lemma to `B.indicator 1` with `ε / e` and
  `m = ⌈max 1 (log (μ.real B / μ.real W))⌉₊`, then the pointwise Young inequality against `μ_W`,
  produces a subset `T ⊆ S` whose differences `T⁻¹ * T` translate
  `(μ_A ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ] μ_W` uniformly by at most `ε`
  (`MeasureTheory.exists_subset_norm_triple_mconvolution_sub_le`).

Normalised-indicator convolution formulas, iterated almost periods, and averaging bounds live in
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

private theorem avg_sub_mconvolution_ae_eq [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [μ.IsMulLeftInvariant] {A : Set G} (hA : NullMeasurableSet A μ)
    {k : ℕ} {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (a : Fin k → G) :
    (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) =ᵐ[μ]
      fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) - ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  filter_upwards [ae_all_iff.2 fun i : Fin k ↦
      (measurePreserving_mul_left μ (a i)⁻¹).quasiMeasurePreserving.ae hff₀] with x hx
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq hA hff₀ x]
  congr 2
  exact sum_congr rfl fun i _ ↦ hx i

private theorem measurable_avg_sub_cond [Mul G] [Inv G] [MeasurableMul₂ G] [MeasurableInv G]
    {A : Set G} (k : ℕ) {f₀ : G → 𝕜} (hf₀m : Measurable f₀) :
    Measurable (fun p : (Fin k → G) × G ↦
      (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((p.1 i)⁻¹ * p.2) -
        ∫ y, f₀ (y⁻¹ * p.2) ∂μ[|A]) :=
  (measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      hf₀m.comp (((measurable_pi_apply i).comp measurable_fst).inv.mul measurable_snd))).sub
    ((StronglyMeasurable.integral_prod_right (ν := μ[|A])
        (f := fun x y : G ↦ f₀ (y⁻¹ * x))
        (hf₀m.stronglyMeasurable.comp_measurable
          (measurable_snd.inv.mul measurable_fst))).measurable.comp measurable_snd)

private theorem measurable_eLpNorm_avg_sub_cond [Mul G] [Inv G] [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] {A : Set G} (p : ℝ≥0∞) (k : ℕ) {f₀ : G → 𝕜} (hf₀m : Measurable f₀) :
    Measurable (fun a : Fin k → G ↦
      eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) -
        fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) p μ) := by
  have hm := (measurable_avg_sub_cond (μ := μ) (A := A) k hf₀m).eNorm.eLpNorm_prod_right
    (ν := μ) (p := p)
  have heq : (fun a : Fin k → G ↦ eLpNorm (fun x ↦ ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
        ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ) p μ) =
      fun a : Fin k → G ↦ eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) -
        fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) p μ := by
    ext a
    have hmeas_a : Measurable (fun x : G ↦
        (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) - ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) :=
      (measurable_avg_sub_cond (μ := μ) (A := A) k hf₀m).comp measurable_prodMk_left
    exact eLpNorm_eNorm (p := p) (μ := μ) _ hmeas_a.aestronglyMeasurable
  exact heq ▸ hm

/-- For a measurable representative `f₀` of `f`, the `2m`-th power `L^{2m}` seminorm of the
empirical average minus `μ_A ⋆ₘ[μ] f` agrees with that of `f₀`. -/
private theorem eLpNorm_avg_sub_mconvolution_pow_eq [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [μ.IsMulLeftInvariant] {A : Set G} (hA : NullMeasurableSet A μ)
    {m k : ℕ} (hm : 1 ≤ m) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    (a : Fin k → G) :
    eLpNorm (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) =
      ∫⁻ x, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
        ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂μ := by
  rw [eLpNorm_congr_ae (avg_sub_mconvolution_ae_eq hA hff₀ a)]
  have hmeas_a : Measurable (fun x : G ↦
      (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) - ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) :=
    (measurable_avg_sub_cond (μ := μ) (A := A) k hf₀m).comp measurable_prodMk_left
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2 * m) (by omega)
      hmeas_a.aestronglyMeasurable).symm

end Helpers

/-! ### Empirical sampling from a set -/

section Sampling

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant]

private theorem lintegral_inv_mul_pow_eq {A : Set G} [IsProbabilityMeasure μ[|A]]
    {m : ℕ} (hm : 1 ≤ m) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀) :
    ∫⁻ x, ∫⁻ y, ‖f₀ (y⁻¹ * x)‖ₑ ^ (2 * m) ∂μ[|A] ∂μ = eLpNorm f (2 * m) μ ^ (2 * m) := by
  have h := MeasureTheory.lintegral_eq_lintegral_lintegral_of_measurePreserving
    (μ := μ) (ν := μ[|A]) (T := fun p : G × G ↦ p.2⁻¹ * p.1)
    (measurable_snd.inv.mul measurable_fst).aemeasurable
    (.of_forall fun y ↦ measurePreserving_mul_left μ y⁻¹)
    (f := fun x ↦ ‖f₀ x‖ₑ ^ (2 * m)) (hf₀m.eNorm.pow_const (2 * m)).aemeasurable
  rw [← h,
    TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2 * m) (by omega) hf₀m.aestronglyMeasurable,
    ← eLpNorm_congr_ae hff₀]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- **Empirical sampling estimate in `L^{2m}`** (lower-integral form). Drawing `a₁, …, aₖ`
independently from Mathlib's conditional measure `μ[|A]` (the normalised restriction
`(μ A)⁻¹ • μ.restrict A`) approximates `μ_A ⋆ₘ[μ] f` by the empirical average
`k⁻¹ ∑ i, f (aᵢ⁻¹ * ·)` with expected `2m`-th power `L^{2m}` error at most
`(16m / k)^m ‖f‖_{2m}^{2m}`. Only left invariance and `s`-finiteness of `μ` are required. -/
theorem lintegral_eLpNorm_avg_sub_mconvolution_pow_le
    {A : Set G} (hA : NullMeasurableSet A μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) :
    ∫⁻ a, eLpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x)
        (2 * m) μ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ μ[|A]) ≤
      ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, mul_zero, pow_zero, ENNReal.ofReal_one, one_mul, lintegral_one]
    exact (measure_univ : P Set.univ = 1).le
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  set f₀ : G → 𝕜 := hf.aestronglyMeasurable.mk f
  have hff₀ : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmeas_g : Measurable (fun p : (Fin k → G) × G ↦
      ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((p.1 i)⁻¹ * p.2) -
        ∫ y, f₀ (y⁻¹ * p.2) ∂μ[|A]‖ₑ ^ (2 * m)) :=
    (measurable_avg_sub_cond (μ := μ) (A := A) k hf₀m).eNorm.pow_const (2 * m)
  have hmeas_f : Measurable (fun p : G × G ↦ ‖f₀ (p.1⁻¹ * p.2)‖ₑ ^ (2 * m)) :=
    (hf₀m.comp (measurable_fst.inv.mul measurable_snd)).eNorm.pow_const (2 * m)
  have hslice_mem : ∀ᵐ x ∂μ, MemLp (fun y ↦ f₀ (y⁻¹ * x)) (2 * m) μ[|A] :=
    (((hf.ae_eq hff₀).comp_snd μ[|A]).comp_measurePreserving
      (measurePreserving_prod_inv_mul_swap μ μ[|A])).ae_memLp_prod_right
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
          refine lintegral_mono_ae (hslice_mem.mono fun x hZx ↦ ?_)
          have hsmul (a : Fin k → G) : (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) =
              (k : ℝ)⁻¹ • ∑ i : Fin k, f₀ ((a i)⁻¹ * x) := by
            rw [RCLike.real_smul_eq_coe_mul]; simp
          have : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
          have hpt := TauCeti.Probability.lintegral_enorm_avg_sub_integral_pow_le (E := 𝕜) hk hZx
          have hcongr : (∫⁻ a, ‖(k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
                ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂P) =
              ∫⁻ a, ‖(k : ℝ)⁻¹ • ∑ i : Fin k, f₀ ((a i)⁻¹ * x) -
                ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]‖ₑ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ μ[|A]) :=
            lintegral_congr fun a ↦ by rw [hsmul a]
          exact hcongr.trans_le hpt
    _ = ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) := by
        rw [lintegral_inv_mul_pow_eq hm hff₀ hf₀m]

/-- **Empirical sampling estimate in `L^{2m}`** (Bochner-integral form), drawing `a₁, …, aₖ`
independently from `μ[|A] = (μ A)⁻¹ • μ.restrict A`. Only left invariance and `s`-finiteness of
`μ` are required. -/
theorem integral_lpNorm_avg_sub_mconvolution_pow_le
    {A : Set G} (hA : NullMeasurableSet A μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {f : G → 𝕜} (hf : MemLp f (2 * m) μ) :
    ∫ a, lpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x)
        (2 * m) μ ^ (2 * m) ∂Measure.pi (fun _ : Fin k ↦ μ[|A]) ≤
      (16 * (m : ℝ) / k) ^ m * lpNorm f (2 * m) μ ^ (2 * m) := by
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  set F : (Fin k → G) → ℝ≥0∞ := fun a ↦ eLpNorm
      (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m)
  have hle : ∫⁻ a, F a ∂P ≤
      ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) :=
    lintegral_eLpNorm_avg_sub_mconvolution_pow_le hA hA₀ hA₁ m hk hf
  have hRHS_ne_top : ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hf.eLpNorm_lt_top.ne)
  have hF_meas : AEMeasurable F P := by
    have hF_eq : F = fun a ↦ eLpNorm
        ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, hf.aestronglyMeasurable.mk f ((a i)⁻¹ * x)) -
          fun x ↦ ∫ y, hf.aestronglyMeasurable.mk f (y⁻¹ * x) ∂μ[|A]) (2 * m) μ ^ (2 * m) :=
      funext fun a ↦ congrArg (· ^ (2 * m))
        (eLpNorm_congr_ae (avg_sub_mconvolution_ae_eq hA hf.aestronglyMeasurable.ae_eq_mk a))
    rw [hF_eq]
    exact ((measurable_eLpNorm_avg_sub_cond (μ := μ) (A := A) (2 * m) k
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).pow_const (2 * m)).aemeasurable
  have hF_eq_lhs (a : Fin k → G) :
      (F a).toReal = lpNorm
        (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
          ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) := by
    simp only [F, ENNReal.toReal_pow, lpNorm]
  simp_rw [← hF_eq_lhs]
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
private theorem lintegral_fiber_ge {A S M : Set G} (hS : MeasurableSet S)
    (hSM : S * A ⊆ M) {k : ℕ} {B : Set (Fin k → G)} (hB : MeasurableSet B)
    (hBA : B ⊆ Set.univ.pi fun _ : Fin k ↦ A)
    (hB_meas : (2 : ℝ≥0∞)⁻¹ * μ A ^ k ≤ (Measure.pi fun _ : Fin k ↦ μ) B) :
    (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k ≤
      ∫⁻ b in Set.univ.pi fun _ : Fin k ↦ M, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B}
        ∂Measure.pi (fun _ : Fin k ↦ μ) := by
  set μk := Measure.pi (fun _ : Fin k ↦ μ)
  set Mk : Set (Fin k → G) := Set.univ.pi fun _ : Fin k ↦ M
  have hsmul_apply (s : G) (b : Fin k → G) : s⁻¹ • b = fun i ↦ s⁻¹ * b i := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]
  have hg : MeasurableSet {u : G × (Fin k → G) | u.1⁻¹ • u.2 ∈ B} := by
    simp_rw [hsmul_apply]
    exact hB.preimage (Measurable.of_eval fun i ↦ measurable_fst.inv.mul
      ((measurable_pi_apply i).comp measurable_snd))
  have hmp_pi (s : G) : MeasurePreserving (s⁻¹ • ·) μk μk := by
    simpa only [hsmul_apply] using
      MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_mul_left μ s⁻¹
  have hsupp : Function.support (fun b : Fin k → G ↦ μ {s ∈ S | s⁻¹ • b ∈ B}) ⊆ Mk := by
    intro b hb
    rw [Function.mem_support] at hb
    obtain ⟨s, hs, hsb⟩ := nonempty_of_measure_ne_zero hb
    rw [hsmul_apply] at hsb
    exact fun i _ ↦ hSM ⟨s, hs, s⁻¹ * b i, hBA hsb i trivial, mul_inv_cancel_left s (b i)⟩
  calc (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k
      = (2 : ℝ≥0∞)⁻¹ * μ A ^ k * μ S := by ring
    _ ≤ μk B * μ S := mul_le_mul_left hB_meas _
    _ = ∫⁻ b, μ {s ∈ S | s⁻¹ • b ∈ B} ∂μk :=
        (lintegral_measure_smul_mem μ hg hmp_pi hB hS).symm
    _ = ∫⁻ b in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ∂μk := by
        simpa only [hsmul_apply] using (setLIntegral_eq_of_support_subset hsupp).symm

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
  have hM_le : μ M ≤ ENNReal.ofReal K * μ A := (measure_toMeasurable _).trans_le hSA
  have hM_ne_top : μ M ≠ ∞ :=
    (hM_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA₁.lt_top)).ne
  have hM_pos : μ M ≠ 0 := by
    have hle : μ A ≤ μ M :=
      (Measure.measure_le_measure_mul_of_nonempty (nonempty_of_measure_ne_zero hS₀)).trans
        (measure_mono hSM)
    exact (pos_iff_ne_zero.2 hA₀ |>.trans_le hle).ne'
  set Mk : Set (Fin k → G) := Set.univ.pi fun _ : Fin k ↦ M
  have hMk_meas : μk Mk = μ M ^ k := by simp [μk, Mk, Measure.pi_pi]
  have hlower := lintegral_fiber_ge hS hSM hB hBA hB_meas
  set c : ℝ≥0∞ := ENNReal.ofReal (μ.real S / (2 * K ^ k))
  have hc_mul : c * μk Mk ≤ (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k := by
    rw [hMk_meas]
    calc c * μ M ^ k ≤ c * (ENNReal.ofReal K * μ A) ^ k := by gcongr
      _ = ENNReal.ofReal (μ.real S / 2) * μ A ^ k := by
          rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
      _ = (2 : ℝ≥0∞)⁻¹ * μ S * μ A ^ k := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal hS₁,
            show ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num, mul_comm (μ S)]
  have hMk_pos : μk Mk ≠ 0 := by rw [hMk_meas]; exact pow_ne_zero k hM_pos
  have hMk_ne_top : μk Mk ≠ ∞ := by rw [hMk_meas]; exact ENNReal.pow_ne_top hM_ne_top
  have hfi : ∫⁻ b in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ∂μk ≠ ∞ :=
    ((lintegral_mono fun b ↦ measure_mono fun _ (hs : _ ∈ {s ∈ S | _}) ↦ hs.1).trans_lt
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top hS₁.lt_top hMk_ne_top.lt_top)).ne
  obtain ⟨b, _, havg⟩ :=
    exists_setLAverage_le hMk_pos (MeasurableSet.univ_pi fun _ ↦ hM).nullMeasurableSet hfi
  refine ⟨b, ?_⟩
  have hle_c : c ≤ μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} :=
    (ENNReal.mul_le_mul_iff_left hMk_pos hMk_ne_top).1 <|
      calc c * μk Mk ≤ ∫⁻ b' in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b' i) ∈ B} ∂μk :=
            hc_mul.trans hlower
        _ = μk Mk * ⨍⁻ b' in Mk, μ {s ∈ S | (fun i ↦ s⁻¹ * b' i) ∈ B} ∂μk :=
            (measure_mul_setLAverage _ hMk_ne_top).symm
        _ ≤ μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} * μk Mk := by
            rw [mul_comm]; exact mul_le_mul_left havg _
  have hφ_ne_top : μ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} ≠ ∞ :=
    (measure_mono fun _ (hs : _ ∈ {s ∈ S | _}) ↦ hs.1).trans_lt hS₁.lt_top |>.ne
  have hle_real := ENNReal.toReal_mono hφ_ne_top hle_c
  rwa [show c.toReal = μ.real S / (2 * K ^ k) from
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg (by positivity))] at hle_real

/-- Bad-tuple probability bound via Markov's inequality and the empirical sampling estimate. -/
private theorem measure_bad_tuples_le {A : Set G} (hA : MeasurableSet A)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) {m k : ℕ} (hk : 1 ≤ k)
    {f f₀ : G → 𝕜} (hf : MemLp f (2 * m) μ) (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    {ε : ℝ} (hε₀ : 0 < ε) (hconst : (16 * (m : ℝ) / k) ^ m ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m))
    (hf0 : eLpNorm f (2 * m) μ ≠ 0) :
    Measure.pi (fun _ : Fin k ↦ μ[|A])
      {a | ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ <
        eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) -
          fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) (2 * m) μ} ≤ (2 : ℝ≥0∞)⁻¹ := by
  set g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
  set h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
  set t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA₀ hA₁
  have hmarkov : t ^ (2 * m) * P {a | t ^ (2 * m) ≤ eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m)} ≤
      ∫⁻ a, eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) ∂P :=
    mul_meas_ge_le_lintegral₀
      ((measurable_eLpNorm_avg_sub_cond (μ := μ) (A := A) (2 * m) k hf₀m).pow_const
        (2 * m)).aemeasurable _
  have htpow : t ^ (2 * m) = ENNReal.ofReal ((ε / 2) ^ (2 * m)) * eLpNorm f (2 * m) μ ^ (2 * m) :=
    by rw [mul_pow, ENNReal.ofReal_pow (by positivity)]
  have hbound : t ^ (2 * m) * P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ} ≤
      (2 : ℝ≥0∞)⁻¹ * t ^ (2 * m) :=
    calc t ^ (2 * m) * P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ}
        ≤ t ^ (2 * m) * P {a | t ^ (2 * m) ≤ eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m)} :=
          mul_le_mul_right (measure_mono fun _ ha ↦ by
            simp only [Set.mem_ofPred_eq] at ha ⊢
            exact pow_le_pow_left ha.le (2 * m)) _
      _ ≤ ∫⁻ a, eLpNorm (g₀ a - h₀) (2 * m) μ ^ (2 * m) ∂P := hmarkov
      _ = ∫⁻ a, eLpNorm (fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f ((a i)⁻¹ * x) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x) (2 * m) μ ^ (2 * m) ∂P :=
          lintegral_congr fun a ↦
            congrArg (· ^ (2 * m))
              (eLpNorm_congr_ae (avg_sub_mconvolution_ae_eq hA.nullMeasurableSet hff₀ a)).symm
      _ ≤ ENNReal.ofReal ((16 * (m : ℝ) / k) ^ m) * eLpNorm f (2 * m) μ ^ (2 * m) :=
          lintegral_eLpNorm_avg_sub_mconvolution_pow_le hA.nullMeasurableSet hA₀ hA₁ m hk hf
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
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) {m k : ℕ} (hk : 1 ≤ k)
    {f f₀ : G → 𝕜} (hf : MemLp f (2 * m) μ) (hff₀ : f =ᵐ[μ] f₀) (hf₀m : Measurable f₀)
    {ε : ℝ} (hε₀ : 0 < ε) (hconst : (16 * (m : ℝ) / k) ^ m ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * m))
    (hf0 : eLpNorm f (2 * m) μ ≠ 0) :
    (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi (fun _ : Fin k ↦ μ[|A])
      ((Set.univ.pi fun _ : Fin k ↦ A) ∩
        {a | eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) -
          fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) (2 * m) μ ≤
            ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ}) := by
  set g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
  set h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
  set t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
  set P := Measure.pi (fun _ : Fin k ↦ μ[|A])
  have hbad : P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ} ≤ (2 : ℝ≥0∞)⁻¹ :=
    measure_bad_tuples_le hA hA₀ hA₁ hk hf hff₀ hf₀m hε₀ hconst hf0
  have huniv : P (Set.univ.pi fun _ : Fin k ↦ A) = 1 := by
    rw [Measure.pi_pi]
    simp [cond_apply_self hA₀ hA₁]
  have h1 : (1 : ℝ≥0∞) ≤
      P ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) +
        (2 : ℝ≥0∞)⁻¹ :=
    calc (1 : ℝ≥0∞) = P (Set.univ.pi fun _ : Fin k ↦ A) := huniv.symm
      _ ≤ P ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) +
            P ((Set.univ.pi fun _ : Fin k ↦ A) \ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) :=
          measure_le_inter_add_sdiff P _ _
      _ ≤ P ((Set.univ.pi fun _ : Fin k ↦ A) ∩ {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}) +
            P {a | t < eLpNorm (g₀ a - h₀) (2 * m) μ} :=
          add_le_add_right (measure_mono fun _ ha ↦ by
            simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at ha ⊢
            exact ha.2) _
      _ ≤ _ := add_le_add_right hbad _
  exact (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.2 (by norm_num))).1
    (ENNReal.inv_two_add_inv_two.symm ▸ h1)

omit [MeasurableInv G] [SigmaFinite μ] in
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
        rw [hrew, ← eLpNorm_mul_left_eq_self
          (fun z ↦ (h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) +
            (g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z))) (2 * m) s₁]
    _ ≤ eLpNorm (fun z ↦ h₀ (s₂⁻¹ * z) - g₀ a₂ (s₂⁻¹ * z)) (2 * m) μ +
          eLpNorm (fun z ↦ g₀ a₁ (s₁⁻¹ * z) - h₀ (s₁⁻¹ * z)) (2 * m) μ := eLpNorm_add_le h1p
    _ = eLpNorm (g₀ a₂ - h₀) (2 * m) μ + eLpNorm (g₀ a₁ - h₀) (2 * m) μ := by
        simp_rw [← Pi.sub_apply]
        rw [eLpNorm_mul_left_eq_self (h₀ - g₀ a₂), eLpNorm_mul_left_eq_self (g₀ a₁ - h₀),
          eLpNorm_sub_comm]
    _ ≤ t + t := add_le_add hs₂ hs₁

omit [μ.IsMulLeftInvariant] in
/-- Measurability of the set of good `k`-tuples in `A ^ k`. -/
private theorem measurableSet_good_tuples {A : Set G} (hA : MeasurableSet A)
    {m k : ℕ} {f₀ : G → 𝕜} (hf₀m : Measurable f₀) (t : ℝ≥0∞) :
    MeasurableSet ((Set.univ.pi fun _ : Fin k ↦ A) ∩
      {a | eLpNorm ((fun x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)) -
        fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]) (2 * m) μ ≤ t}) :=
  (MeasurableSet.univ_pi fun _ ↦ hA).inter
    ((measurable_eLpNorm_avg_sub_cond (μ := μ) (A := A) (2 * m) k hf₀m) measurableSet_Iic)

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

/-- Degenerate `‖f‖_{2m} = 0` branch of Croot–Sisask: `μ_A ⋆ₘ[μ] f` also has zero `L^{2m}` norm. -/
private theorem eLpNorm_mconvolution_sub_eq_zero {A : Set G}
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜}
    (hf0 : eLpNorm f (2 * m) μ = 0) (x : G) :
    eLpNorm (fun y ↦ ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) (x⁻¹ * y) -
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) y) (2 * m) μ = 0 := by
  have h1p : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hp0 : (2 * m : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le h1p).ne'
  have hf_ae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).1 hf0
  have hh_ae : ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) =ᵐ[μ] 0 := by
    simpa only [mconvolution_zero] using mconvolution_congr_ae .rfl hf_ae
  have hh0 : eLpNorm ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) (2 * m) μ = 0 :=
    (eLpNorm_eq_zero_iff hp0).2 hh_ae
  exact le_antisymm
    ((eLpNorm_sub_le h1p).trans_eq (by rw [eLpNorm_mul_left_eq_self, hh0, add_zero])) zero_le

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μ] [μ.IsMulLeftInvariant] in
/-- Equal-a.e. sets have equal-a.e. normalised indicator functions. -/
private theorem measureReal_inv_smul_indicator_one_ae_eq {s t : Set G} (h : s =ᵐ[μ] t) :
    (μ.real s)⁻¹ • s.indicator (1 : G → 𝕜) =ᵐ[μ] (μ.real t)⁻¹ • t.indicator 1 := by
  rw [show μ.real s = μ.real t by simp [measureReal_def, measure_congr h]]
  exact (indicator_ae_eq_of_ae_eq_set h).const_smul _

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μ] [μ.IsMulLeftInvariant] in
/-- Pointwise left-factor congruence of convolution under `μ`-a.e. equality. -/
private theorem mconvolution_congr_ae_left {u v f : G → 𝕜} (huv : u =ᵐ[μ] v) (y : G) :
    (u ⋆ₘ[μ] f) y = (v ⋆ₘ[μ] f) y := by
  rw [mconvolution_def, mconvolution_def]
  exact integral_congr_ae (huv.mono fun z hz ↦ by dsimp only; rw [hz])

omit [SigmaFinite μ] in
/-- Pointwise right-factor congruence of convolution under `μ`-a.e. equality. -/
private theorem mconvolution_congr_ae_right [μ.IsInvInvariant] {f u v : G → 𝕜} (huv : u =ᵐ[μ] v)
    (y : G) : (f ⋆ₘ[μ] u) y = (f ⋆ₘ[μ] v) y := by
  rw [mconvolution_def, mconvolution_def]
  exact integral_congr_ae
    (((Measure.measurePreserving_inv_mul_right μ y).quasiMeasurePreserving.ae huv).mono
      fun z hz ↦ by dsimp only; rw [hz])

/-- Measurable-set case of `exists_subset_eLpNorm_mconvolution_sub_le`. -/
private theorem exists_subset_eLpNorm_mconvolution_sub_le_of_measurable
    {A S : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    {K : ℝ} (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T,
        eLpNorm (fun y ↦ ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) (x⁻¹ * y) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  -- Degenerate case `μ.real S = 0` (`μ S = 0` or `μ S = ∞`).
  by_cases hSr : μ.real S = 0
  · exact ⟨∅, Set.empty_subset S, MeasurableSet.empty, by simp [hSr], by simp⟩
  have ⟨hS₀, hS₁⟩ : μ S ≠ 0 ∧ μ S ≠ ∞ := by
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, not_or] at hSr
  have hK : 1 ≤ K := Measure.one_le_of_measure_mul_le hA₀ hA₁ (nonempty_of_measure_ne_zero hS₀) hSA
  set k := ⌈256 * (m : ℝ) / ε ^ 2⌉₊
  have hk_real : 256 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 1 ≤ k := by
    exact_mod_cast ((by positivity : (0 : ℝ) < 256 * m / ε ^ 2).trans_le hk_real)
  -- Degenerate case `‖f‖_{2m} = 0`: take `T = S`.
  by_cases hf0 : eLpNorm f (2 * m) μ = 0
  · exact ⟨S, Set.Subset.rfl, hS,
      div_le_self measureReal_nonneg (by nlinarith [one_le_pow₀ hK (n := k)]),
      fun x _ ↦ (eLpNorm_mconvolution_sub_eq_zero hm hf0 x).trans_le zero_le⟩
  -- Good `k`-tuples in `A ^ k` approximating `μ_A ⋆ₘ[μ] f` to within `ε ‖f‖_{2m} / 2`.
  set f₀ := hf.aestronglyMeasurable.mk f; have hff₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀m := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set g₀ : (Fin k → G) → G → 𝕜 := fun a x ↦ (k : 𝕜)⁻¹ * ∑ i : Fin k, f₀ ((a i)⁻¹ * x)
  set h₀ : G → 𝕜 := fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A]
  set t : ℝ≥0∞ := ENNReal.ofReal (ε / 2) * eLpNorm f (2 * m) μ
  set B : Set (Fin k → G) := (Set.univ.pi fun _ : Fin k ↦ A) ∩
    {a | eLpNorm (g₀ a - h₀) (2 * m) μ ≤ t}
  have hB : MeasurableSet B := measurableSet_good_tuples hA hf₀m t
  have hPB : (2 : ℝ≥0∞)⁻¹ ≤ Measure.pi (fun _ : Fin k ↦ μ[|A]) B :=
    measure_good_tuples_ge hA hA₀ hA₁ hk hf hff₀ hf₀m hε₀
      (croot_sisask_const_le hm hε₀ hk_real) hf0
  -- Pigeonhole over translates of `B` gives a large fiber `T ⊆ S`.
  obtain ⟨b, hb⟩ := exists_fiber_measureReal_le hS hA₀ hA₁ hS₀ hS₁ hK hSA hB Set.inter_subset_left
    (by
      rw [Measure.pi_eq_pow_mul_pi_cond_of_subset_univ_pi μ hA₁ Set.inter_subset_left,
        Fintype.card_fin, mul_comm]
      gcongr)
  have hh_eq : (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f = h₀ :=
    funext (measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq
      hA.nullMeasurableSet hff₀)
  refine ⟨{s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B}, fun _ hs ↦ hs.1,
    hS.inter (hB.preimage (Measurable.of_eval fun i ↦ measurable_inv.mul_const (b i))), hb, ?_⟩
  rintro x ⟨s₁', hs₁', s₂, hs₂, rfl⟩
  have hs₁ : s₁'⁻¹ ∈ {s ∈ S | (fun i ↦ s⁻¹ * b i) ∈ B} := Set.mem_inv.1 hs₁'
  rw [show s₁' = s₁'⁻¹⁻¹ from (inv_inv s₁').symm, hh_eq]
  exact (eLpNorm_comp_inv_mul_sub_le_of_good hm hs₁.2.2 hs₂.2.2).trans_eq
    (by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- **The Croot–Sisask lemma in `L^{2m}`.** Let `A` and `S` be null-measurable sets with
`0 < μ A < ∞`, satisfying `μ (S * A) ≤ K * μ A`; let `m ≥ 1`, `f ∈ L^{2m}(μ)` and `ε > 0`, and put
`k = ⌈256 m / ε²⌉₊`. Then there is a measurable subset `T ⊆ S` with
`μ.real S / (2 * K ^ k) ≤ μ.real T` such that every `x ∈ T⁻¹ * T` satisfies
`‖L_x (μ_A ⋆ₘ[μ] f) - μ_A ⋆ₘ[μ] f‖_{2m} ≤ ε ‖f‖_{2m}`. Only left invariance and `σ`-finiteness of
`μ` are required; if `μ S = 0` or `μ S = ∞`, `T = ∅` satisfies the statement since
`μ.real S = 0`. -/
theorem exists_subset_eLpNorm_mconvolution_sub_le
    {A S : Set G} (hA : NullMeasurableSet A μ) (hS : NullMeasurableSet S μ)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    {K : ℝ} (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T,
        eLpNorm (fun y ↦ ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) (x⁻¹ * y) -
            ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  obtain ⟨A₀, hA₀A, hA₀m, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨S₀, hS₀S, hS₀m, hS₀ae⟩ := hS.exists_measurable_subset_ae_eq
  have hA_eq : μ A₀ = μ A := measure_congr hA₀ae
  have hS_eq : μ S₀ = μ S := measure_congr hS₀ae
  have hSA₀ : μ (S₀ * A₀) ≤ ENNReal.ofReal K * μ A₀ :=
    (measure_mono (Set.mul_subset_mul hS₀S hA₀A)).trans (hA_eq.symm ▸ hSA)
  obtain ⟨T, hTS₀, hTm, hTsize, hTap⟩ :=
    exists_subset_eLpNorm_mconvolution_sub_le_of_measurable hA₀m hS₀m
      (hA_eq.symm ▸ hA₀) (hA_eq.symm ▸ hA₁) hSA₀ hm hf hε₀
  refine ⟨T, hTS₀.trans hS₀S, hTm,
    by simpa only [measureReal_def, hS_eq] using hTsize, fun x hx ↦ ?_⟩
  simpa only [mconvolution_congr_ae_left (measureReal_inv_smul_indicator_one_ae_eq hA₀ae)]
    using hTap x hx

variable [μ.IsInvInvariant]

omit [SigmaFinite μ] in
private theorem eLpNorm_op_sub_eq {A : Set G} (t₁ t₂ : G) (m : ℕ) (f : G → 𝕜) :
    eLpNorm (fun z ↦
      (((μ.map MulOpposite.op).real (MulOpposite.op '' A))⁻¹ •
          (MulOpposite.op '' A).indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μ.map MulOpposite.op]
          (f ∘ MulOpposite.unop)) (((MulOpposite.op t₁)⁻¹ * MulOpposite.op t₂)⁻¹ * z) -
      (((μ.map MulOpposite.op).real (MulOpposite.op '' A))⁻¹ •
          (MulOpposite.op '' A).indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μ.map MulOpposite.op]
          (f ∘ MulOpposite.unop)) z) (2 * m) (μ.map MulOpposite.op) =
      eLpNorm (fun y ↦ (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) (y * (t₁ * t₂⁻¹)) -
        (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y) (2 * m) μ := by
  set μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
  set Aop : Set Gᵐᵒᵖ := MulOpposite.op '' A
  set xop : Gᵐᵒᵖ := (MulOpposite.op t₁)⁻¹ * MulOpposite.op t₂
  set gop : Gᵐᵒᵖ → 𝕜 :=
    (μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μop] (f ∘ MulOpposite.unop)
  rw [measurableEmbedding_mul_op.eLpNorm_map_measure]
  congr 1; ext y; simp only [Function.comp_apply, gop]
  have hL : xop⁻¹ * MulOpposite.op y = MulOpposite.op (y * (t₁ * t₂⁻¹)) := by
    simp only [xop, mul_inv_rev, inv_inv, ← MulOpposite.op_inv, ← MulOpposite.op_mul]
  have hop_apply (y : G) : gop (MulOpposite.op y) =
      (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y := by
    have hμop_real : μop.real Aop = μ.real A := by
      simp only [measureReal_def, μop, Aop, measurableEmbedding_mul_op.map_apply_image]
    have hcomp_ind : (μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) =
        ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) ∘ MulOpposite.unop := by
      ext z; obtain ⟨u, rfl⟩ := MulOpposite.op_surjective z
      simp only [Function.comp_apply, MulOpposite.unop_op, Pi.smul_apply, hμop_real]
      congr 1
      simpa only [Pi.one_comp] using
        Set.indicator_image MulOpposite.op_injective (s := A) (f := (1 : Gᵐᵒᵖ → 𝕜)) (x := u)
    simpa only [gop, hcomp_ind] using
      mconvolution_map_op_apply (μ := μ) f ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y
  rw [hL]
  exact congrArg₂ Sub.sub (hop_apply _) (hop_apply _)

/-- Measurable-set case of `exists_subset_eLpNorm_mconvolution_sub_le_right`. -/
private theorem exists_subset_eLpNorm_mconvolution_sub_le_right_of_measurable
    {A S : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    {K : ℝ} (hAS : μ (A * S) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T * T⁻¹,
        eLpNorm (fun y ↦ (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) (y * x) -
            (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  have : μ.IsMulRightInvariant := Measure.isMulRightInvariant_of_isInvInvariant μ
  set μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
  have : μop.IsMulLeftInvariant := Measure.isMulLeftInvariant_map_op μ
  have he : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) := measurableEmbedding_mul_op
  have : SigmaFinite μop := he.sigmaFinite_map
  have hμop (E : Set G) : μop (MulOpposite.op '' E) = μ E :=
    he.map_apply_image μ E
  have hμop_real (E : Set G) : μop.real (MulOpposite.op '' E) = μ.real E := by
    simp [measureReal_def, hμop]
  set Aop := MulOpposite.op '' A; set Sop := MulOpposite.op '' S
  have hSAop : μop (Sop * Aop) ≤ ENNReal.ofReal K * μop Aop := by
    rw [← Set.image_op_mul, hμop, hμop]; exact hAS
  have hf_norm_eq : eLpNorm (f ∘ MulOpposite.unop) (2 * m) μop = eLpNorm f (2 * m) μ :=
    he.eLpNorm_map_measure
  have hfop : MemLp (f ∘ MulOpposite.unop) (2 * m) μop := he.memLp_map_measure_iff.2 hf
  obtain ⟨Top, hTopS, hTop_meas, hTop_size, hTop_ap⟩ :=
    exists_subset_eLpNorm_mconvolution_sub_le_of_measurable (he.measurableSet_image.2 hA)
      (he.measurableSet_image.2 hS) (by rwa [hμop]) (by rwa [hμop])
      hSAop hm hfop hε₀
  set T : Set G := MulOpposite.op ⁻¹' Top
  have hTop_eq : MulOpposite.op '' T = Top :=
    Set.image_preimage_eq Top MulOpposite.op_surjective
  refine ⟨T, fun g hg ↦ ?_, measurable_mul_op hTop_meas,
    by rw [← hμop_real S, ← hμop_real T, hTop_eq]; exact hTop_size, ?_⟩
  · obtain ⟨s, hs, hsg⟩ := hTopS hg
    exact MulOpposite.op_injective hsg ▸ hs
  · rintro x ⟨t₁, ht₁, t₂', ht₂', rfl⟩
    have ht₂ : t₂'⁻¹ ∈ T := Set.mem_inv.1 ht₂'
    rw [show t₂' = t₂'⁻¹⁻¹ from (inv_inv t₂').symm]
    have hxop_mem : (MulOpposite.op t₁)⁻¹ * MulOpposite.op t₂'⁻¹ ∈ Top⁻¹ * Top :=
      ⟨(MulOpposite.op t₁)⁻¹, Set.inv_mem_inv.2 (hTop_eq ▸ ⟨t₁, ht₁, rfl⟩),
        MulOpposite.op t₂'⁻¹, hTop_eq ▸ ⟨t₂'⁻¹, ht₂, rfl⟩, rfl⟩
    rw [← eLpNorm_op_sub_eq (μ := μ) t₁ t₂'⁻¹ m f]
    exact (hTop_ap _ hxop_mem).trans_eq (by rw [hf_norm_eq])

/-- **The right-handed Croot–Sisask lemma in `L^{2m}`.** Let `A` and `S` be null-measurable sets
with `0 < μ A < ∞`, satisfying `μ (A * S) ≤ K * μ A`; let `m ≥ 1`, `f ∈ L^{2m}(μ)` and `ε > 0`, and
put `k = ⌈256 m / ε²⌉₊`. Then there is a measurable subset `T ⊆ S` with
`μ.real S / (2 * K ^ k) ≤ μ.real T` such that every `x ∈ T * T⁻¹` satisfies
`‖R_x (f ⋆ₘ[μ] μ_A) - f ⋆ₘ[μ] μ_A‖_{2m} ≤ ε ‖f‖_{2m}`. If `μ S = 0` or `μ S = ∞`, `T = ∅` satisfies
the statement since `μ.real S = 0`. -/
theorem exists_subset_eLpNorm_mconvolution_sub_le_right
    {A S : Set G} (hA : NullMeasurableSet A μ) (hS : NullMeasurableSet S μ)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    {K : ℝ} (hAS : μ (A * S) ≤ ENNReal.ofReal K * μ A)
    {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜} (hf : MemLp f (2 * m) μ)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T * T⁻¹,
        eLpNorm (fun y ↦ (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) (y * x) -
            (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y) (2 * m) μ ≤
          ENNReal.ofReal ε * eLpNorm f (2 * m) μ := by
  obtain ⟨A₀, hA₀A, hA₀m, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨S₀, hS₀S, hS₀m, hS₀ae⟩ := hS.exists_measurable_subset_ae_eq
  have hA_eq : μ A₀ = μ A := measure_congr hA₀ae
  have hS_eq : μ S₀ = μ S := measure_congr hS₀ae
  have hAS₀ : μ (A₀ * S₀) ≤ ENNReal.ofReal K * μ A₀ :=
    (measure_mono (Set.mul_subset_mul hA₀A hS₀S)).trans (hA_eq.symm ▸ hAS)
  obtain ⟨T, hTS₀, hTm, hTsize, hTap⟩ :=
    exists_subset_eLpNorm_mconvolution_sub_le_right_of_measurable hA₀m hS₀m
      (hA_eq.symm ▸ hA₀) (hA_eq.symm ▸ hA₁) hAS₀ hm hf hε₀
  refine ⟨T, hTS₀.trans hS₀S, hTm,
    by simpa only [measureReal_def, hS_eq] using hTsize, fun x hx ↦ ?_⟩
  simpa only [mconvolution_congr_ae_right (measureReal_inv_smul_indicator_one_ae_eq hA₀ae)]
    using hTap x hx

end CrootSisask

/-! ### `L^∞` almost periodicity of triple convolutions -/

section TripleConvolution

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- Bound `‖1_B‖_{2m} * ‖μ_W‖_{(2m)'} ≤ e` whenever `log (μ.real B / μ.real W) ≤ m`. -/
private theorem eLpNorm_indicator_mul_normalized_le {B W : Set G}
    (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hB₁ : μ B ≠ ∞) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞)
    {m : ℕ} (hm : 1 ≤ m) (hlog : Real.log (μ.real B / μ.real W) ≤ (m : ℝ)) :
    eLpNorm (B.indicator (1 : G → 𝕜)) (2 * m) μ *
        eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) (2 * m : ℝ≥0∞).conjExponent μ ≤
      ENNReal.ofReal (Real.exp 1) := by
  set p : ℝ≥0∞ := 2 * m
  set q : ℝ≥0∞ := p.conjExponent
  have hp_real : p.toReal = 2 * (m : ℝ) := by simp [p]
  have hp1 : (1 : ℝ≥0∞) < p := by dsimp [p]; norm_cast; omega
  have hp0 : p ≠ 0 := by positivity
  have hpt : p ≠ ∞ := by finiteness
  have hq0 : q ≠ 0 := (zero_lt_one.trans (ENNReal.one_lt_conjExponent hpt)).ne'
  have hB_norm : eLpNorm (B.indicator (1 : G → 𝕜)) p μ = μ B ^ (1 / p.toReal) := by
    rw [Pi.one_def,
      eLpNorm_indicator_const (μ := μ) (s := B) (c := (1 : 𝕜)) hB.nullMeasurableSet hp0 hpt]
    simp only [eNorm_one, one_mul]
  have hW_norm : eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) q μ =
      (μ W)⁻¹ * μ W ^ (1 / q.toReal) :=
    eLpNorm_measureReal_inv_smul_indicator_one hW.nullMeasurableSet hW₀ hq0
  rw [hB_norm, hW_norm]
  by_cases hB0 : μ B = 0
  · rw [hB0, ENNReal.zero_rpow_of_pos (by rw [hp_real]; positivity), zero_mul]; exact zero_le
  have hBpos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB₁
  have hWpos : 0 < μ.real W := ENNReal.toReal_pos hW₀ hW₁
  have hreal : (μ.real B) ^ (1 / p.toReal) * ((μ.real W)⁻¹ * (μ.real W) ^ (1 / q.toReal)) ≤
      Real.exp 1 := by
    have hexp : 1 / q.toReal = 1 - 1 / p.toReal := by
      simpa only [one_div] using ENNReal.inv_toReal_conjExponent hp1.le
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

/-- Measurable-set case of `exists_subset_norm_triple_mconvolution_sub_le`. -/
private theorem exists_subset_norm_triple_mconvolution_sub_le_of_measurable
    {A S B W : Set G} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hW : MeasurableSet W)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (hB₁ : μ B ≠ ∞) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞)
    {K : ℝ} (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S /
          (2 * K ^ ⌈256 * Real.exp 1 ^ 2 *
            (⌈max (1 : ℝ) (Real.log (μ.real B / μ.real W))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T, ∀ y : G,
        ‖(((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
            ((μ.real W)⁻¹ • W.indicator 1)) (x⁻¹ * y) -
          (((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
            ((μ.real W)⁻¹ • W.indicator 1)) y‖ ≤ ε := by
  set m := ⌈max (1 : ℝ) (Real.log (μ.real B / μ.real W))⌉₊
  set k := ⌈256 * Real.exp 1 ^ 2 * (m : ℝ) / ε ^ 2⌉₊
  set g := ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
    ((μ.real W)⁻¹ • W.indicator 1)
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
    exists_subset_eLpNorm_mconvolution_sub_le_of_measurable hA hS hA₀ hA₁ hSA hm hB_mem hε'₀
  refine ⟨T, hTS, hT_meas, hk_eq ▸ hT_size, fun x hx y ↦ ?_⟩
  set h := (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1
  set μW : G → 𝕜 := (μ.real W)⁻¹ • W.indicator 1
  have hh_int : Integrable h μ :=
    (((integrable_indicator_iff hA).2 (integrableOn_const hA₁)).smul _).mconvolution
      ((integrable_indicator_iff hB).2 (integrableOn_const hB₁))
  have hμW_meas : AEStronglyMeasurable μW μ :=
    ((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).aestronglyMeasurable
  have hμW_slice : AEStronglyMeasurable (fun z ↦ μW (z⁻¹ * y)) μ :=
    (((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).comp
      (measurable_inv.mul_const y)).aestronglyMeasurable
  have hμW_bdd : ∀ᵐ z ∂μ, ‖μW (z⁻¹ * y)‖ ≤ (μ.real W)⁻¹ :=
    .of_forall fun z ↦ norm_measureReal_inv_smul_indicator_one_le W (z⁻¹ * y)
  set p : ℝ≥0∞ := 2 * m
  set q : ℝ≥0∞ := p.conjExponent
  have : p.HolderConjugate q := .conjExponent (by simp only [p]; norm_cast; omega)
  have hnorm_enorm : ‖g (x⁻¹ * y) - g y‖ₑ ≤ ENNReal.ofReal ε := by
    rw [mconvolution_comp_mul_left_sub
      (((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable hh_int).mul_bdd
        hμW_slice hμW_bdd)
      (hh_int.mul_bdd hμW_slice hμW_bdd)]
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

/-- **The `L^∞` Croot–Sisask lemma for triple convolutions.** For null-measurable `A, S, B, W`
with `0 < μ A, μ W < ∞`, `μ B < ∞`, `μ (S * A) ≤ K * μ A`, and `ε > 0`, set
`m = ⌈max 1 (log (μ.real B / μ.real W))⌉₊` and `k = ⌈256 e² m / ε²⌉₊`. Then there is a measurable
`T ⊆ S` with `μ.real S / (2 * K ^ k) ≤ μ.real T` such that every `x ∈ T⁻¹ * T` shifts
`(μ_A ⋆ₘ[μ] 1_B) ⋆ₘ[μ] μ_W` uniformly by at most `ε`. If `μ S = 0` or `μ S = ∞`, `T = ∅` satisfies
the statement since `μ.real S = 0`. -/
theorem exists_subset_norm_triple_mconvolution_sub_le
    {A S B W : Set G} (hA : NullMeasurableSet A μ) (hS : NullMeasurableSet S μ)
    (hB : NullMeasurableSet B μ) (hW : NullMeasurableSet W μ)
    (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (hB₁ : μ B ≠ ∞) (hW₀ : μ W ≠ 0) (hW₁ : μ W ≠ ∞)
    {K : ℝ} (hSA : μ (S * A) ≤ ENNReal.ofReal K * μ A)
    {ε : ℝ} (hε₀ : 0 < ε) :
    ∃ T ⊆ S, MeasurableSet T ∧
      μ.real S /
          (2 * K ^ ⌈256 * Real.exp 1 ^ 2 *
            (⌈max (1 : ℝ) (Real.log (μ.real B / μ.real W))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ μ.real T ∧
      ∀ x ∈ T⁻¹ * T, ∀ y : G,
        ‖(((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
            ((μ.real W)⁻¹ • W.indicator 1)) (x⁻¹ * y) -
          (((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
            ((μ.real W)⁻¹ • W.indicator 1)) y‖ ≤ ε := by
  obtain ⟨A₀, hA₀A, hA₀m, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨S₀, hS₀S, hS₀m, hS₀ae⟩ := hS.exists_measurable_subset_ae_eq
  obtain ⟨B₀, _, hB₀m, hB₀ae⟩ := hB.exists_measurable_subset_ae_eq
  obtain ⟨W₀, _, hW₀m, hW₀ae⟩ := hW.exists_measurable_subset_ae_eq
  have hA_eq : μ A₀ = μ A := measure_congr hA₀ae
  have hS_eq : μ S₀ = μ S := measure_congr hS₀ae
  have hB_eq : μ B₀ = μ B := measure_congr hB₀ae
  have hW_eq : μ W₀ = μ W := measure_congr hW₀ae
  have hSA₀ : μ (S₀ * A₀) ≤ ENNReal.ofReal K * μ A₀ :=
    (measure_mono (Set.mul_subset_mul hS₀S hA₀A)).trans (hA_eq.symm ▸ hSA)
  obtain ⟨T, hTS₀, hTm, hTsize, hTap⟩ :=
    exists_subset_norm_triple_mconvolution_sub_le_of_measurable (𝕜 := 𝕜) hA₀m hS₀m hB₀m hW₀m
      (hA_eq.symm ▸ hA₀) (hA_eq.symm ▸ hA₁) (hB_eq.symm ▸ hB₁)
      (hW_eq.symm ▸ hW₀) (hW_eq.symm ▸ hW₁) hSA₀ hε₀
  have hinner : ((μ.real A₀)⁻¹ • A₀.indicator (1 : G → 𝕜) ⋆ₘ[μ] B₀.indicator 1) =
      ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) :=
    funext fun z ↦
      (mconvolution_congr_ae_left (measureReal_inv_smul_indicator_one_ae_eq hA₀ae) z).trans
        (mconvolution_congr_ae_right (indicator_ae_eq_of_ae_eq_set hB₀ae) z)
  refine ⟨T, hTS₀.trans hS₀S, hTm,
    by simpa only [measureReal_def, hS_eq, hB_eq, hW_eq] using hTsize, fun x hx y ↦ ?_⟩
  simpa only [hinner, mconvolution_congr_ae_right (measureReal_inv_smul_indicator_one_ae_eq hW₀ae)]
    using hTap x hx y

end TripleConvolution

end MeasureTheory
