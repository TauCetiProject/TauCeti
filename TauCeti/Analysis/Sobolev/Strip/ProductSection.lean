/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.TwoVector
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Pairings of sections of the strip with product sections

Let `𝕜` be `ℝ` or `ℂ`, `V` an inner product space over `𝕜` and `η : ℝ × ℝ → V` a section of the
trivial bundle over the strip `ℝ × [0, 1]`, locally integrable for
`TauCeti.StripSobolev.stripMeasure`, as every section in `Lᵠ`, `1 ≤ q ≤ ∞`, is. Its slice pairing
with a path `ψ : ℝ → V` is the function `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. This file shows how slice
pairings compute the pairings of `η` with product sections `φ(s) ψ(t)`, bounds their growth, and
shows for real square integrable `η` that the slice pairings with the members of a Hilbert basis of
`L²((0, 1], V)` determine `η`. These are the steps of separation of variables by which an operator
`∂s + B` on the strip or the cylinder, with `B` diagonalizable on the segments `{s} × [0, 1]`, is
shown to have dense range. The statements specific to loops on the cylinder are in
`TauCeti.Analysis.Sobolev.Cylinder.Slice.Basic`.

## Main results

* `TauCeti.StripSobolev.integrable_abs_mul_norm`: `|φ(s)| ‖η‖` is integrable on the strip for `φ`
  continuous with compact support.
* `TauCeti.StripSobolev.integrable_mul_smul` and
  `TauCeti.StripSobolev.integral_mul_smul_eq_integral_smul_slice`: the product of `η` with a scalar
  product section `φ(s) ψ(t)` is integrable on the strip, and Fubini's theorem for it.
* `TauCeti.StripSobolev.integrable_re_inner_smul`: the pairing of `η` with a product section
  `φ(s) ψ(t)` is integrable on the strip.
* `TauCeti.StripSobolev.abs_integral_re_inner_smul_le`: the pairing of `η` with `φ(s) ψ(t)` is at
  most `B ∫ |φ(s)| ‖η‖` in absolute value when `‖ψ‖ ≤ B` on `[0, 1]`.
* `TauCeti.StripSobolev.integral_re_inner_smul_eq_integral_mul_slice`: Fubini's theorem for the
  pairing of `η` with a product section `φ(s) ψ(t)`.
* `TauCeti.StripSobolev.integrableOn_slice_re_inner` and
  `TauCeti.StripSobolev.locallyIntegrable_slice_re_inner`: the slice pairing with a continuous path
  is locally integrable.
* `TauCeti.StripSobolev.integral_abs_slice_re_inner_le`: the integral of the absolute value of the
  slice pairing over `[a, b]` is at most `B ∫_{[a, b] × [0, 1]} ‖η‖` when `‖ψ‖ ≤ B` on `[0, 1]`.
* `TauCeti.StripSobolev.ae_eq_zero_of_forall_slice_inner_ae_eq_zero`: if the slice pairings of a
  real `η` with the members of a Hilbert basis of `L²((0, 1], V)` vanish almost everywhere, then
  `η` vanishes almost everywhere.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

/-- The product of `|φ(s)|`, for `φ` continuous with compact support, with the norm of a locally
integrable section `η` of the strip is integrable on the strip. -/
theorem integrable_abs_mul_norm {E : Type*} [NormedAddCommGroup E] {η : ℝ × ℝ → E}
    (hη : LocallyIntegrable η stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z ↦ |φ z.1| * ‖η z‖) stripMeasure := by
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  -- On the window `[-R, R] × [0, 1]`, `|φ| ≤ C`; off it the function vanishes on the strip.
  have hK : IntegrableOn (fun z ↦ |φ z.1| * ‖η z‖) (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
      stripMeasure :=
    ((hη.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)).norm.const_mul C).mono'
      ((hφ.comp continuous_fst).abs.aestronglyMeasurable.mul
        hη.aestronglyMeasurable.norm).restrict
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by simpa using hC z.1) (norm_nonneg _))
  refine hK.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzK
  have hR' : R ≤ ‖z.1‖ := by
    rw [Real.norm_eq_abs]
    by_contra h
    exact hzK ⟨abs_le.1 (not_le.1 h).le, hz.2⟩
  simp [hR _ hR']

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ × ℝ → E}

/-- The product of a locally integrable section `η` of the strip with a scalar product section
`φ(s) ψ(t)`, for `φ` continuous with compact support and `ψ` continuous, is integrable on the
strip. -/
theorem integrable_mul_smul (hη : LocallyIntegrable η stripMeasure) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun z ↦ (φ z.1 * ψ z.2) • η z) stripMeasure := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hψ.continuousOn
  refine ((integrable_abs_mul_norm hη hφ hφc).const_mul B).mono'
    (((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)).aestronglyMeasurable.smul
      hη.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  rw [norm_smul, norm_mul, Real.norm_eq_abs, mul_comm |φ z.1|, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB z.2 hz.2) (by positivity)

/-- **Fubini for scalar product sections.** Integrating `η` against `φ(s) ψ(t)` over the strip,
for `φ` continuous with compact support and `ψ` continuous, integrates `φ` against the slice
integrals `s ↦ ∫₀¹ ψ(t) η(s, t)`. -/
theorem integral_mul_smul_eq_integral_smul_slice
    (hη : LocallyIntegrable η stripMeasure) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ z, (φ z.1 * ψ z.2) • η z ∂stripMeasure =
      ∫ s, φ s • ∫ t in Icc (0 : ℝ) 1, ψ t • η (s, t) := by
  have hint := integrable_mul_smul hη hφ hφc hψ
  rw [stripMeasure_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [mul_smul]
  exact integral_smul _ _

end Scalar

section RCLike

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {η : ℝ × ℝ → V}

/-- `|Re ⟪r • v, w⟫| ≤ B (|r| ‖w‖)` whenever `‖v‖ ≤ B`, for a real scalar `r`. -/
private theorem abs_re_inner_smul_le [NormedSpace ℝ V] {r : ℝ} {v w : V} {B : ℝ}
    (hv : ‖v‖ ≤ B) : |RCLike.re (inner 𝕜 (r • v) w)| ≤ B * (|r| * ‖w‖) := by
  rw [← mul_assoc]
  refine abs_re_inner_le_mul_norm_of_norm_le (𝕜 := 𝕜) w ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

/-- The pairing of `η` with a product section `φ(s) ψ(t)`, for `φ` continuous with compact support
and `ψ` continuous, is integrable on the strip. -/
theorem integrable_re_inner_smul [NormedSpace ℝ V] (hη : LocallyIntegrable η stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ψ : ℝ → V}
    (hψ : Continuous ψ) :
    Integrable (fun z ↦ RCLike.re (inner 𝕜 (φ z.1 • ψ z.2) (η z))) stripMeasure := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hψ.continuousOn
  refine ((integrable_abs_mul_norm hη hφ hφc).const_mul B).mono'
    (((hφ.comp continuous_fst).smul (hψ.comp continuous_snd)).aestronglyMeasurable.inner
      (𝕜 := 𝕜) hη.aestronglyMeasurable).re ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  rw [Real.norm_eq_abs]
  exact abs_re_inner_smul_le (hB z.2 hz.2)

/-- The pairing of `η` with a product section `φ(s) ψ(t)`, for `φ` continuous with compact support
and `‖ψ‖ ≤ B` on `[0, 1]`, is at most `B ∫ |φ(s)| ‖η‖` in absolute value. -/
theorem abs_integral_re_inner_smul_le [NormedSpace ℝ V] (hη : LocallyIntegrable η stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ψ : ℝ → V} {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ ≤ B) :
    |∫ z, RCLike.re (inner 𝕜 (φ z.1 • ψ z.2) (η z)) ∂stripMeasure| ≤
      B * ∫ z, |φ z.1| * ‖η z‖ ∂stripMeasure := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_abs_mul_norm hη hφ hφc).const_mul B) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  rw [Real.norm_eq_abs]
  exact abs_re_inner_smul_le (hB z.2 hz.2)

/-- **Fubini for product sections.** Pairing `η` with `φ(s) ψ(t)` over the strip, for `φ`
continuous with compact support and `ψ` continuous, integrates `φ` against the slice pairing
`s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. -/
theorem integral_re_inner_smul_eq_integral_mul_slice [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    (hη : LocallyIntegrable η stripMeasure) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ψ : ℝ → V} (hψ : Continuous ψ) :
    ∫ z, RCLike.re (inner 𝕜 (φ z.1 • ψ z.2) (η z)) ∂stripMeasure =
      ∫ s, φ s * ∫ t in Icc (0 : ℝ) 1, RCLike.re (inner 𝕜 (ψ t) (η (s, t))) := by
  have hint := integrable_re_inner_smul (𝕜 := 𝕜) hη hφ hφc hψ
  rw [stripMeasure_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hre (r : ℝ) (x y : V) : RCLike.re (inner 𝕜 (r • x) y) = r * RCLike.re (inner 𝕜 x y) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_left, RCLike.smul_re]
  simp only [hre]
  exact integral_const_mul _ _

/-- The pairing `Re ⟪ψ(t), η(s, t)⟫` with a path `ψ` bounded by `B` on `[0, 1]` is integrable on
`[a, b] × [0, 1]`, and bounded there by `B ‖η‖`. -/
private theorem integrable_re_inner_prod_Icc (hη : LocallyIntegrable η stripMeasure) {ψ : ℝ → V}
    (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ ≤ B) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ RCLike.re (inner 𝕜 (ψ z.2) (η z)))
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ᵐ z ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1)),
        ‖RCLike.re (inner 𝕜 (ψ z.2) (η z))‖ ≤ B * ‖η z‖ := by
  have hη' := integrable_prod_Icc_of_locallyIntegrable hη a b
  have hbound : ∀ᵐ z ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1)),
      ‖RCLike.re (inner 𝕜 (ψ z.2) (η z))‖ ≤ B * ‖η z‖ := by
    rw [← stripMeasure_restrict_prod_Icc]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]
    exact abs_re_inner_le_mul_norm_of_norm_le _ (hB _ hz.2)
  exact ⟨(hη'.norm.const_mul B).mono' ((hψ.comp continuous_snd).aestronglyMeasurable.inner
    (𝕜 := 𝕜) hη'.aestronglyMeasurable).re hbound, hbound⟩

/-- The slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` of `η` with a continuous `ψ` bounded on
`[0, 1]` is integrable on every interval `[a, b]`. -/
theorem integrableOn_slice_re_inner (hη : LocallyIntegrable η stripMeasure) {ψ : ℝ → V}
    (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ ≤ B) (a b : ℝ) :
    IntegrableOn (fun s ↦ ∫ t in Icc (0 : ℝ) 1, RCLike.re (inner 𝕜 (ψ t) (η (s, t)))) (Icc a b) :=
  (integrable_re_inner_prod_Icc hη hψ hB a b).1.integral_prod_left

/-- **Growth of the slice pairing.** If `‖ψ‖ ≤ B` on `[0, 1]`, the integral over `[a, b]` of the
absolute value of the slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` is at most
`B ∫_{[a, b] × [0, 1]} ‖η‖`. -/
theorem integral_abs_slice_re_inner_le (hη : LocallyIntegrable η stripMeasure) {ψ : ℝ → V}
    (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ ≤ B) (a b : ℝ) :
    ∫ s in Icc a b, |∫ t in Icc (0 : ℝ) 1, RCLike.re (inner 𝕜 (ψ t) (η (s, t)))| ≤
      B * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖η z‖ ∂stripMeasure := by
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))
  obtain ⟨hg, hgB⟩ := integrable_re_inner_prod_Icc (𝕜 := 𝕜) hη hψ hB a b
  have hη' := integrable_prod_Icc_of_locallyIntegrable hη a b
  rw [stripMeasure_restrict_prod_Icc]
  calc ∫ s in Icc a b, |∫ t in Icc (0 : ℝ) 1, RCLike.re (inner 𝕜 (ψ t) (η (s, t)))|
      ≤ ∫ s in Icc a b, ∫ t in Icc (0 : ℝ) 1, ‖RCLike.re (inner 𝕜 (ψ t) (η (s, t)))‖ :=
        integral_mono hg.integral_prod_left.abs hg.norm.integral_prod_left fun s ↦ by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
    _ = ∫ z, ‖RCLike.re (inner 𝕜 (ψ z.2) (η z))‖ ∂μ := (integral_prod _ hg.norm).symm
    _ ≤ ∫ z, B * ‖η z‖ ∂μ := integral_mono_ae hg.norm (hη'.norm.const_mul B) hgB
    _ = B * ∫ z, ‖η z‖ ∂μ := integral_const_mul _ _

/-- The slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` of `η` with a continuous path `ψ` is locally
integrable. -/
theorem locallyIntegrable_slice_re_inner (hη : LocallyIntegrable η stripMeasure) {ψ : ℝ → V}
    (hψ : Continuous ψ) :
    LocallyIntegrable fun s ↦ ∫ t in Icc (0 : ℝ) 1, RCLike.re (inner 𝕜 (ψ t) (η (s, t))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  refine locallyIntegrable_iff.2 fun k hk ↦ ?_
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  refine (integrableOn_slice_re_inner hη hψ hB (-|R|) |R|).mono_set fun x hx ↦ ?_
  have := hR hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact ⟨by linarith [neg_abs_le x, le_abs_self R], by linarith [le_abs_self x, le_abs_self R]⟩

end RCLike

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {η : ℝ × ℝ → V}

/-- **Vanishing slice pairings force vanishing.** Let `b` be a Hilbert basis of
`L²((0, 1], V)`. If the slice pairings `s ↦ ∫₀¹ ⟪b i (t), η(s, t)⟫` of `η` with all the `b i`
vanish almost everywhere, then `η` vanishes almost everywhere on the strip: the index set is
countable since `L²` is separable, so for almost every `s` the slice `η(s, ·)` is square integrable
and orthogonal to every `b i`, hence zero, and Fubini's theorem applies. -/
theorem ae_eq_zero_of_forall_slice_inner_ae_eq_zero [SecondCountableTopology V]
    (hη : MemLp η 2 stripMeasure) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp V 2 μ₁))
    (hb : ∀ i, (fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪(b i : ℝ → V) t, η (s, t)⟫) =ᵐ[volume] 0) :
    η =ᵐ[stripMeasure] 0 := by
  have hν : volume.restrict (Icc (0 : ℝ) 1) = μ₁ :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hηp : MemLp η 2 ((volume : Measure ℝ).prod μ₁) := by
    rw [← hν, ← stripMeasure_eq_prod]
    exact hη
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : Countable ι := b.orthonormal.countable_of_separableSpace
  -- For almost every `s` the slice is square integrable and orthogonal to the basis.
  have hfin : ∀ᵐ s, ∀ᵐ t ∂μ₁, η (s, t) = 0 := by
    filter_upwards [hηp.ae_memLp_prod_right, ae_all_iff.2 hb] with s hs hsb
    have h0 : hs.toLp _ = 0 := b.eq_zero_of_forall_inner_eq_zero fun i ↦ by
      rw [real_inner_comm, L2.inner_def]
      calc ∫ t, ⟪(b i : ℝ → V) t, hs.toLp _ t⟫ ∂μ₁
          = ∫ t, ⟪(b i : ℝ → V) t, η (s, t)⟫ ∂μ₁ :=
            integral_congr_ae (hs.coeFn_toLp.mono fun t ht ↦
              congrArg (fun v ↦ ⟪(b i : ℝ → V) t, v⟫) ht)
        _ = 0 := (setIntegral_congr_set Ioc_ae_eq_Icc).trans (by simpa using hsb i)
    filter_upwards [hs.coeFn_toLp, Lp.coeFn_zero V 2 μ₁] with t h1 h2
    rw [← h1, h0, h2, Pi.zero_apply]
  refine ae_eq_zero_of_ae_ae_eq_zero hη.aestronglyMeasurable ?_
  rw [hν]
  exact hfin

end TauCeti.StripSobolev
