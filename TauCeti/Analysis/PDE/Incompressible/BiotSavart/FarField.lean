/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The far field of a planar Biot–Savart velocity

In an oriented Euclidean plane with Biot–Savart kernel `K x = J x / (2π ‖x‖²)`
(`Orientation.biotSavartKernel`), let `ω` be an integrable vorticity supported in the closed ball
of radius `R` about the origin, and let `u = ω ⋆ K` be its velocity. Far from the support, `u`
looks like the field of a point vortex of strength `∫ ω`: for `‖x‖ ≥ 2R`,

`‖u x - (∫ ω) K x‖ ≤ R ‖ω‖₁ / (π ‖x‖²)`.

Since `‖K x‖ = 1 / (2π ‖x‖)` and `x ↦ ‖x‖⁻¹` is not square integrable near infinity in the plane,
while `x ↦ ‖x‖⁻²` is, the velocity of a bounded compactly supported vorticity has finite energy
exactly when the total vorticity vanishes.

## Main results

* `Orientation.norm_convolution_biotSavartKernel_sub_integral_smul_le`: the quantitative far-field
  bound above.
* `Orientation.isBigO_convolution_biotSavartKernel_sub_integral_smul`: for compactly supported
  integrable `ω`, `u x - (∫ ω) K x = O(‖x‖⁻²)` as `‖x‖ → ∞`.
* `Orientation.not_memLp_restrict_compl_closedBall_smul_biotSavartKernel`: a point vortex of
  nonzero strength has infinite energy outside every ball.
* `Orientation.integral_eq_zero_of_memLp_convolution_biotSavartKernel`: if `u` is square
  integrable, then `∫ ω = 0`.
* `Orientation.memLp_convolution_biotSavartKernel_iff`: for bounded compactly supported `ω`,
  `u ∈ L²` if and only if `∫ ω = 0`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.1.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real ContinuousLinearMap Function Asymptotics Filter
open scoped Convolution Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω : E → ℝ} {R M : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `y` in the support of `ω` and `‖x‖ ≥ 2R`, the kernel `K (x - y)` differs from `K x` by
at most `R / (π ‖x‖²)`. -/
private lemma norm_smul_biotSavartKernel_sub_le (hsupp : support ω ⊆ closedBall 0 R) {x : E}
    (hx : 2 * R ≤ ‖x‖) (y : E) :
    ‖ω y • (o.biotSavartKernel (x - y) - o.biotSavartKernel x)‖ ≤
      R / (π * ‖x‖ ^ 2) * ‖ω y‖ := by
  by_cases hy : ω y = 0
  · simp [hy]
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hsupp hy)
  have h := o.norm_biotSavartKernel_sub_le (a := x) (b := x - y) (by
    rw [sub_sub_cancel]
    linarith)
  rw [sub_sub_cancel] at h
  rw [norm_smul, norm_sub_rev, mul_comm]
  gcongr
  exact h.trans (by gcongr)

/-- **The far field of a planar Biot–Savart velocity.** Let `ω` be integrable and supported in
the closed ball of radius `R` about the origin. For `‖x‖ ≥ 2R`, the velocity `u = ω ⋆ K` differs
from the field `(∫ ω) K x` of a point vortex of the same total vorticity by at most
`R ‖ω‖₁ / (π ‖x‖²)`. -/
theorem norm_convolution_biotSavartKernel_sub_integral_smul_le (hω : Integrable ω)
    (hsupp : support ω ⊆ closedBall 0 R) {x : E} (hx : 2 * R ≤ ‖x‖) :
    ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (∫ y, ω y) • o.biotSavartKernel x‖ ≤
      R * (∫ y, ‖ω y‖) / (π * ‖x‖ ^ 2) := by
  have hdiff : Integrable fun y ↦ ω y • (o.biotSavartKernel (x - y) - o.biotSavartKernel x) :=
    (hω.norm.const_mul _).mono'
      (hω.aestronglyMeasurable.smul (by fun_prop : Measurable fun y ↦
        o.biotSavartKernel (x - y) - o.biotSavartKernel x).aestronglyMeasurable)
      (.of_forall (o.norm_smul_biotSavartKernel_sub_le hsupp hx))
  have hconst : Integrable fun y ↦ ω y • o.biotSavartKernel x := hω.smul_const _
  have hconv : Integrable fun y ↦ ω y • o.biotSavartKernel (x - y) :=
    (hdiff.add hconst).congr (.of_forall fun y ↦ by simp [smul_sub])
  have heq : (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (∫ y, ω y) • o.biotSavartKernel x =
      ∫ y, ω y • (o.biotSavartKernel (x - y) - o.biotSavartKernel x) := by
    simp_rw [smul_sub]
    rw [integral_sub hconv hconst, convolution_lsmul, integral_smul_const]
  rw [heq, mul_div_right_comm, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hω.norm.const_mul _)
    (.of_forall (o.norm_smul_biotSavartKernel_sub_le hsupp hx))

/-- For a compactly supported integrable vorticity `ω`, the velocity `u = ω ⋆ K` is the field of a
point vortex of strength `∫ ω` up to `O(‖x‖⁻²)` as `‖x‖ → ∞`. -/
theorem isBigO_convolution_biotSavartKernel_sub_integral_smul (hω : Integrable ω)
    (hc : HasCompactSupport ω) :
    (fun x ↦ (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (∫ y, ω y) • o.biotSavartKernel x)
      =O[cocompact E] fun x ↦ (‖x‖ ^ 2)⁻¹ := by
  obtain ⟨R, -, hR⟩ := hc.exists_pos_le_norm
  have hsupp : support ω ⊆ closedBall 0 R := fun y hy ↦
    mem_closedBall_zero_iff.2 (not_le.1 fun h ↦ hy (hR y h)).le
  refine .of_bound (R * (∫ y, ‖ω y‖) / π) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * R)] with x hx
  refine (o.norm_convolution_biotSavartKernel_sub_integral_smul_le hω hsupp hx).trans_eq ?_
  rw [norm_inv, norm_pow, norm_norm, div_mul_eq_div_div, div_eq_mul_inv _ (‖x‖ ^ 2)]

/-- A compactly supported integrable vorticity lies in a ball of some radius `R ≥ 1`, and for
`‖x‖ ≥ 2R` its velocity differs from the point vortex by at most a multiple of `(1 + ‖x‖)⁻²`, a
function that is square integrable in the plane. -/
private lemma exists_norm_convolution_biotSavartKernel_sub_integral_smul_le (hω : Integrable ω)
    (hc : HasCompactSupport ω) :
    ∃ R, 1 ≤ R ∧ ∀ x : E, 2 * R ≤ ‖x‖ →
      ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (∫ y, ω y) • o.biotSavartKernel x‖ ≤
        4 * R * (∫ y, ‖ω y‖) / π * ((1 + ‖x‖) ^ 2)⁻¹ := by
  obtain ⟨R₀, -, hR₀⟩ := hc.exists_pos_le_norm
  set R := max R₀ 1
  have hsupp : support ω ⊆ closedBall 0 R := fun y hy ↦ mem_closedBall_zero_iff.2
    ((not_le.1 fun h ↦ hy (hR₀ y h)).le.trans (le_max_left _ _))
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := by linarith
  calc _ ≤ R * (∫ y, ‖ω y‖) / (π * ‖x‖ ^ 2) :=
        o.norm_convolution_biotSavartKernel_sub_integral_smul_le hω hsupp hx
    _ = R * (∫ y, ‖ω y‖) / π * (‖x‖ ^ 2)⁻¹ := by ring
    _ ≤ R * (∫ y, ‖ω y‖) / π * ((1 + ‖x‖) ^ 2 / 4)⁻¹ := by
        gcongr
        nlinarith
    _ = 4 * R * (∫ y, ‖ω y‖) / π * ((1 + ‖x‖) ^ 2)⁻¹ := by rw [inv_div]; ring

/-- **A point vortex has infinite energy near infinity.** For `c ≠ 0`, the velocity `c K` of a
point vortex of strength `c` is not square integrable outside any closed ball about the origin, for
any additive Haar measure: its energy density `c² / (4π² ‖x‖²)` is not integrable at infinity in
the plane. -/
theorem not_memLp_restrict_compl_closedBall_smul_biotSavartKernel {μ : Measure E}
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (ρ : ℝ) :
    ¬ MemLp (fun x ↦ c • o.biotSavartKernel x) 2 (μ.restrict (closedBall 0 ρ)ᶜ) := by
  -- The proof is adapted from that of `Orientation.not_memLp_lambOseenVelocity` in
  -- `TauCeti.Analysis.PDE.Incompressible.LambOseen`: compare the energy density with the
  -- Japanese bracket `(1 + ‖x‖²)⁻¹`, which is not integrable in the plane.
  intro hK
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  -- Shrink the region to the complement of a ball of nonnegative radius, which avoids the pole.
  set r := max ρ 0
  replace hK := hK.mono_measure (Measure.restrict_mono_set μ
    (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left ρ 0))))
  have hsq := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  have hcont : Continuous fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun y ↦
      Or.inl (by positivity : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0)
  -- Off the ball, the bracket `(1 + ‖x‖²)⁻¹` is dominated by the energy density of the vortex.
  have hbound : ∀ x ∈ (closedBall (0 : E) r)ᶜ, ‖(1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)‖ ≤
      4 * π ^ 2 / c ^ 2 * ‖c • o.biotSavartKernel x‖ ^ 2 := by
    intro x hx
    have hxr : r < ‖x‖ := by simpa using hx
    have hx0 : 0 < ‖x‖ := (le_max_right ρ 0).trans_lt hxr
    have hexp : -(2 : ℝ) / 2 = -1 := by norm_num
    have hdens : 4 * π ^ 2 / c ^ 2 * ‖c • o.biotSavartKernel x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
      rw [norm_smul, o.norm_biotSavartKernel, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      norm_num
    rw [Real.norm_of_nonneg (by positivity), hexp, rpow_neg_one, hdens]
    gcongr
    linarith
  have hbracket : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)) μ := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) r), integrableOn_union]
    refine ⟨hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _), ?_⟩
    exact (hsq.const_mul _).mono' hcont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl hbound)
  -- But the bracket at the critical exponent `2 = dim E` is not integrable.
  have h2 := (TauCeti.integrable_rpow_neg_one_add_norm_sq_iff μ).1 hbracket
  rw [(Fact.out : Module.finrank ℝ E = 2)] at h2
  norm_num at h2

/-- **A finite-energy Biot–Savart velocity has zero total vorticity.** If `ω` is integrable and
compactly supported and its velocity `ω ⋆ K` is square integrable for some additive Haar measure,
then `∫ ω = 0`: otherwise the velocity decays only like `|∫ ω| / (2π ‖x‖)`. -/
theorem integral_eq_zero_of_memLp_convolution_biotSavartKernel {μ : Measure E}
    [μ.IsAddHaarMeasure] (hω : Integrable ω) (hc : HasCompactSupport ω)
    (hu : MemLp (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) 2 μ) : ∫ y, ω y = 0 := by
  obtain ⟨R, -, hfar⟩ := o.exists_norm_convolution_biotSavartKernel_sub_integral_smul_le hω hc
  set c := ∫ y, ω y
  set F := (closedBall (0 : E) (2 * R))ᶜ
  by_contra hc0
  -- On `F` the velocity differs from the point vortex `c K` by a square integrable field.
  have hdiff : MemLp (fun x ↦ (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - c • o.biotSavartKernel x) 2
      (μ.restrict F) := by
    refine ((TauCeti.memLp_two_one_add_norm_rpow_neg μ (r := 2) (by
      rw [(Fact.out : Module.finrank ℝ E = 2)]; norm_num)).restrict F).of_le_mul
      (c := 4 * R * (∫ y, ‖ω y‖) / π)
      ((hu.restrict F).aestronglyMeasurable.sub
        (o.measurable_biotSavartKernel.const_smul c).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_closedBall.compl).2 (.of_forall fun x hx ↦ ?_))
    have hx : 2 * R ≤ ‖x‖ := (by simpa [F] using hx : 2 * R < ‖x‖).le
    rw [Real.norm_of_nonneg (by positivity), rpow_neg (by positivity), rpow_two]
    exact hfar x hx
  -- So the point vortex itself would be square integrable on `F`.
  exact o.not_memLp_restrict_compl_closedBall_smul_biotSavartKernel hc0 (2 * R)
    (((hu.restrict F).sub hdiff).ae_eq (.of_forall fun x ↦ by simp))

/-- **A Biot–Savart velocity with zero total vorticity has finite energy.** If `ω` is integrable,
bounded and compactly supported with `∫ ω = 0`, then its velocity `ω ⋆ K` is square integrable for
every additive Haar measure: it is bounded, and it decays like `‖x‖⁻²`. -/
theorem memLp_convolution_biotSavartKernel_of_integral_eq_zero {μ : Measure E}
    [μ.IsAddHaarMeasure] (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M) (hc : HasCompactSupport ω)
    (h0 : ∫ y, ω y = 0) : MemLp (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) 2 μ := by
  obtain ⟨R, hR, hfar⟩ := o.exists_norm_convolution_biotSavartKernel_sub_integral_smul_le hω hc
  set A := ∫ y, ‖ω y‖
  set B := √(2 * A * M / π)
  have hB : 0 ≤ B := sqrt_nonneg _
  refine (TauCeti.memLp_two_one_add_norm_rpow_neg μ (r := 2) (by
    rw [(Fact.out : Module.finrank ℝ E = 2)]; norm_num)).of_le_mul
    (c := 4 * R * A / π + B * (1 + 2 * R) ^ 2)
    (o.logLipschitzWith_convolution_biotSavartKernel hω hM).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), rpow_neg (by positivity), rpow_two]
  rcases le_or_gt (2 * R) ‖x‖ with hx | hx
  · -- Far from the support the velocity decays like `‖x‖⁻²`, since `∫ ω = 0`.
    have h := hfar x hx
    rw [h0, zero_smul, sub_zero] at h
    exact h.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · -- Near the support the velocity is bounded by `B`.
    have hle : (1 + ‖x‖) ^ 2 ≤ (1 + 2 * R) ^ 2 := by gcongr
    rw [le_mul_inv_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle hB
    have hA : 0 ≤ 4 * R * A / π := by positivity
    nlinarith [o.norm_convolution_biotSavartKernel_le hω hM x]

/-- **The planar velocity of a bounded compactly supported vorticity has finite energy exactly
when the total vorticity vanishes.** For `ω` integrable, bounded and compactly supported, its
velocity `ω ⋆ K` is square integrable, for any additive Haar measure, if and only if
`∫ ω = 0`. -/
theorem memLp_convolution_biotSavartKernel_iff {μ : Measure E} [μ.IsAddHaarMeasure]
    (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M) (hc : HasCompactSupport ω) :
    MemLp (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) 2 μ ↔ ∫ y, ω y = 0 :=
  ⟨o.integral_eq_zero_of_memLp_convolution_biotSavartKernel hω hc,
    o.memLp_convolution_biotSavartKernel_of_integral_eq_zero hω hM hc⟩

end Orientation
