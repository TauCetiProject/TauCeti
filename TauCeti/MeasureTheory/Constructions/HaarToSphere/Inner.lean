/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Absolute moments of a linear functional over the unit sphere

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`, let `σ` be
the surface measure that it induces on the unit sphere `S`, and let `p` be a real number. The
integral `∫_S |⟪w, v⟫|^p dσ(v)` depends only on `‖w‖`, because `σ` is invariant under linear
isometries. So it is `‖w‖^p A`, where `A` is its value at any unit vector. It is positive for
`w ≠ 0`, and finite for `p ≥ 0`. In dimension `n`, `A = σ(S) / n` for `p = 2`, and `A < σ(S)` for
`p > 0` and `n ≥ 2`. Averaging over directions in this way recovers the length of a
vector from its components, and bounds for a function on `E` from bounds along lines.

For a continuous linear functional `L`, this says that `∫_S |L v|^p dσ(v) = ‖L‖^p A`. For linear
maps with values in other normed spaces the formula can fail. If `L` is a linear isometry, `n ≥ 2`
and `p > 0`, then `‖L v‖ = 1` for every unit vector `v`, so the integral is `σ(S)`, whereas
`‖L‖^p A = A < σ(S)`.

For `w ≠ 0` the functional `⟪w, ·⟫` vanishes at almost no direction: the great subsphere orthogonal
to `w` is `σ`-null.

## Main results

* `MeasureTheory.Measure.ae_toSphere_inner_ne_zero`: for `w ≠ 0`, almost every direction `v`
  satisfies `⟪w, v⟫ ≠ 0`.
* `TauCeti.lintegral_toSphere_eNorm_inner_rpow_congr`: the integral depends only on `‖w‖`.
* `TauCeti.lintegral_toSphere_eNorm_inner_rpow`: it is `‖w‖^p` times its value at a unit vector;
  `TauCeti.lintegral_toSphere_eNorm_apply_rpow` is the form for a continuous linear functional.
* `TauCeti.lintegral_toSphere_eNorm_inner_rpow_ne_zero`,
  `TauCeti.lintegral_toSphere_eNorm_inner_rpow_ne_top`: it is positive for `w ≠ 0`, and finite for
  `p ≥ 0`.
* `TauCeti.lintegral_toSphere_eNorm_inner_sq`: for `p = 2` it is `‖w‖² σ(S) / n`.
* `TauCeti.lintegral_sphere_eNorm_inner_rpow_lt`: for `p > 0`, `n ≥ 2` and `w ≠ 0` it is less than
  the bound `‖w‖^p σ(S)` given by the Cauchy–Schwarz inequality. This holds for every finite measure
  `σ` on the sphere that is positive on nonempty open sets.
* `TauCeti.eNorm_rpow_mul_lintegral_sphere_lt_lintegral_linearIsometry`: the formula for linear
  functionals fails for linear isometries.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ} {e : E}

/-- The great subsphere orthogonal to a nonzero vector `w` is null for the surface measure: almost
every direction `v` satisfies `⟪w, v⟫ ≠ 0`. -/
theorem _root_.MeasureTheory.Measure.ae_toSphere_inner_ne_zero (μ : Measure E)
    [μ.IsAddHaarMeasure] {w : E} (hw : w ≠ 0) :
    ∀ᵐ v : sphere (0 : E) 1 ∂μ.toSphere, ⟪w, (v : E)⟫ ≠ 0 := by
  have : Nontrivial E := nontrivial_of_ne w 0 hw
  have hnull : ∀ᵐ z ∂μ, ⟪z, w⟫ ≠ 0 := by simpa [ae_iff] using μ.addHaar_setOf_inner_eq hw 0
  filter_upwards [μ.ae_toSphere_ae_Ioi_of_ae hnull] with v hv h
  -- Otherwise the whole ray of direction `v` would lie in the hyperplane orthogonal to `w`.
  have hray : ∀ᵐ t : ℝ, t ∉ Ioi 0 :=
    hv.mono fun t ht h0 ↦ ht h0 (by rw [real_inner_smul_left, real_inner_comm, h, mul_zero])
  simpa using measure_eq_zero_iff_ae_notMem.2 hray

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_eNorm_inner_rpow (p : ℝ) (w : E) :
    Continuous fun v : sphere (0 : E) 1 ↦ ‖⟪w, (v : E)⟫‖ₑ ^ p := by
  fun_prop

/-- The integral of `|⟪w, v⟫|^p` over the unit sphere depends only on the norm of `w`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_congr (p : ℝ) {w w' : E} (h : ‖w‖ = ‖w'‖) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂μ.toSphere =
      ∫⁻ v : sphere (0 : E) 1, ‖⟪w', (v : E)⟫‖ₑ ^ p ∂μ.toSphere := by
  -- The reflection `R` with `R w = w'` preserves the surface measure.
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (w - w'))ᗮ.reflection
  have hR : R w = w' := Submodule.reflection_sub h
  have hσ := R.map_toSphere μ
  rw [R.map_addHaar μ] at hσ
  conv_rhs => rw [← hσ]
  rw [lintegral_map (continuous_eNorm_inner_rpow p w').measurable
    (R.continuous.measurable.subtype_map _)]
  refine lintegral_congr fun v ↦ ?_
  rw [← hR, Subtype.map_coe, R.inner_map_map]

/-- The integral of `|⟪w, v⟫|^p` over the unit sphere is `‖w‖^p` times its value at any unit
vector `e`. -/
theorem lintegral_toSphere_eNorm_inner_rpow (p : ℝ) (he : ‖e‖ = 1) (w : E) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂μ.toSphere =
      ‖w‖ₑ ^ p *
        ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂μ.toSphere := by
  rw [lintegral_toSphere_eNorm_inner_rpow_congr p (w' := ‖w‖ • e) (by simp [norm_smul, he]),
    ← lintegral_const_mul _ (continuous_eNorm_inner_rpow p e).measurable]
  simp only [real_inner_smul_left, eNorm_mul, eNorm_norm,
    ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top]

/-- The integral of `|L v|^p` over the unit sphere, for a continuous linear functional `L`, is
`‖L‖^p` times the integral of `|⟪e, v⟫|^p`, for any unit vector `e`. -/
theorem lintegral_toSphere_eNorm_apply_rpow (p : ℝ) (he : ‖e‖ = 1) (L : E →L[ℝ] ℝ) :
    ∫⁻ v : sphere (0 : E) 1, ‖L v‖ₑ ^ p ∂μ.toSphere =
      ‖L‖ₑ ^ p *
        ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂μ.toSphere := by
  simpa only [InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.eNorm_map] using
    lintegral_toSphere_eNorm_inner_rpow p he ((InnerProductSpace.toDual ℝ E).symm L)

/-- The integral of `|⟪e, v⟫|^p` over the unit sphere is positive for `e ≠ 0`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_ne_zero (p : ℝ) (he : e ≠ 0) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂μ.toSphere ≠ 0 := by
  have hc := continuous_eNorm_inner_rpow p e
  rw [Ne, lintegral_eq_zero_iff hc.measurable, hc.ae_eq_iff_eq _ continuous_zero]
  intro h
  -- The integrand is `‖e‖^p` at the unit vector in the direction of `e`.
  have hin : ⟪e, ‖e‖⁻¹ • e⟫ = ‖e‖ := by
    rw [real_inner_comm, real_inner_inv_norm_smul_self]
  simpa [hin, he] using congrFun h ⟨‖e‖⁻¹ • e, by simp [norm_smul, he]⟩

/-- The integral of `|⟪w, v⟫|^p` over the unit sphere is finite for `p ≥ 0`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_ne_top (hp : 0 ≤ p) (w : E) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂μ.toSphere ≠ ⊤ := by
  refine (lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ ‖w‖ₑ ^ p) fun v ↦
    ENNReal.rpow_le_rpow ?_ hp) ?_).ne
  · have hv : ‖(v : E)‖ₑ = 1 := by simp [← ofReal_norm]
    simpa [hv] using eNorm_inner_le_eNorm (𝕜 := ℝ) w (v : E)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp eNorm_ne_top) (measure_lt_top _ _)

omit [FiniteDimensional ℝ E] in
/-- **Second moments of the surface measure**: the integral of `⟪w, v⟫²` over the unit sphere of a
space of dimension `n` is `‖w‖² / n` times the area of the sphere. -/
theorem lintegral_toSphere_eNorm_inner_sq (w : E) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ 2 ∂μ.toSphere =
      ‖w‖ₑ ^ 2 / Module.finrank ℝ E * μ.toSphere univ := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · -- The surface measure is defined with the factor `n`.
    have h0 : μ.toSphere = 0 := by
      rw [← Measure.measure_univ_eq_zero, μ.toSphere_apply_univ', hn, Nat.cast_zero, zero_mul]
    simp [h0]
  have := Module.finite_of_finrank_pos hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hc (e : E) : Continuous fun v : sphere (0 : E) 1 ↦ ‖⟪e, (v : E)⟫‖ₑ ^ (2 : ℝ) :=
    continuous_eNorm_inner_rpow 2 e
  -- The squares of the coordinates in an orthonormal basis have equal integrals and sum `1`.
  have hsum : Module.finrank ℝ E *
      ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ (2 : ℝ) ∂μ.toSphere = μ.toSphere univ := by
    let b := stdOrthonormalBasis ℝ E
    calc _ = ∑ i, ∫⁻ v : sphere (0 : E) 1, ‖⟪b i, (v : E)⟫‖ₑ ^ (2 : ℝ) ∂μ.toSphere := by
          rw [Finset.sum_congr rfl fun i _ ↦ lintegral_toSphere_eNorm_inner_rpow_congr 2
            ((b.norm_eq_one i).trans he.symm), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∫⁻ v : sphere (0 : E) 1, ∑ i, ‖⟪b i, (v : E)⟫‖ₑ ^ (2 : ℝ) ∂μ.toSphere :=
          (lintegral_finsetSum _ fun i _ ↦ (hc (b i)).measurable).symm
      _ = ∫⁻ _ : sphere (0 : E) 1, 1 ∂μ.toSphere := by
          refine lintegral_congr fun v ↦ ?_
          have h := b.sum_sq_norm_inner_right (v : E)
          rw [norm_eq_of_mem_sphere, one_pow] at h
          simp only [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, h, ENNReal.ofReal_one]
      _ = μ.toSphere univ := by simp
  have h := lintegral_toSphere_eNorm_inner_rpow (μ := μ) 2 he w
  simp only [ENNReal.rpow_two] at h hsum
  rw [h, ← hsum, ENNReal.div_eq_inv_mul, mul_comm _ (‖w‖ₑ ^ 2), mul_assoc,
    ENNReal.inv_mul_cancel_left (by simpa using hn.ne') (by simp)]

section FullSupport

variable {σ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- In dimension at least two, possibly infinite, the integral of `|⟪w, v⟫|^p` over the unit sphere,
for `p > 0` and `w ≠ 0`, is less than `‖w‖^p` times the measure of the sphere. This holds for every
finite measure on the sphere that is positive on nonempty open sets, in particular for the surface
measure of an additive Haar measure. In dimension one the two are equal. -/
theorem lintegral_sphere_eNorm_inner_rpow_lt (hE : 1 < Module.rank ℝ E) (hp : 0 < p) {w : E}
    (hw : w ≠ 0) :
    ∫⁻ v, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂σ < ‖w‖ₑ ^ p * σ univ := by
  have hle (v : sphere (0 : E) 1) : ‖⟪w, (v : E)⟫‖ₑ ^ p ≤ ‖w‖ₑ ^ p := by
    have hv : ‖(v : E)‖ₑ = 1 := by simp [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (by simpa [hv] using eNorm_inner_le_eNorm (𝕜 := ℝ) w (v : E)) hp.le
  have hfin : ∫⁻ _, ‖w‖ₑ ^ p ∂σ ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) (measure_ne_top _ _)
  -- The integrand vanishes at a unit vector orthogonal to `w`.
  obtain ⟨e, he, hwe⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank hE w
  rw [← lintegral_const]
  refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt aemeasurable_const
    (ne_top_of_le_ne_top hfin (lintegral_mono hle)) (.of_forall hle) fun h ↦ ?_
  have h' := congrFun (((continuous_eNorm_inner_rpow p w).ae_eq_iff_eq _ continuous_const).1
    (h.mono fun _ ↦ not_not.1)) ⟨e, by simpa using he⟩
  exact (ENNReal.rpow_pos (eNorm_pos.2 hw) eNorm_ne_top).ne (by simpa [hwe, hp] using h')

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For `p > 0` and a linear isometry `L` of a space `E` of dimension at least two, the integral of
`‖L v‖^p` over the unit sphere is larger than `‖L‖^p` times the integral of `|⟪e, v⟫|^p`, for any
unit vector `e`. This holds for every finite measure on the sphere that is positive on nonempty open
sets. For a linear functional and the surface measure of an additive Haar measure, the two are equal
(`TauCeti.lintegral_toSphere_eNorm_apply_rpow`). -/
theorem eNorm_rpow_mul_lintegral_sphere_lt_lintegral_linearIsometry {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (hE : 1 < Module.rank ℝ E) (hp : 0 < p)
    (he : ‖e‖ = 1) (L : E →ₗᵢ[ℝ] F) :
    ‖L.toContinuousLinearMap‖ₑ ^ p * ∫⁻ v, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂σ < ∫⁻ v, ‖L v‖ₑ ^ p ∂σ := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have hL : ‖L.toContinuousLinearMap‖ₑ = 1 := by simp [← ofReal_norm, L.norm_toContinuousLinearMap]
  have hv (v : sphere (0 : E) 1) : ‖L v‖ₑ = 1 := by simp [← ofReal_norm]
  have he' : ‖e‖ₑ = 1 := by simp [← ofReal_norm, he]
  simpa [hL, hv, he'] using lintegral_sphere_eNorm_inner_rpow_lt (σ := σ) hE hp
    (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero))

end FullSupport

end TauCeti
