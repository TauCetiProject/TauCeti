/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ArgumentPrinciple
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Complex.Polynomial.ProdSub
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Logarithm
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.MeasureTheory.Integral.Bochner.BoundedOverlap
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform bounds for the core integrals of a holomorphic pair

Let `(i b, α)` be a holomorphic pair on the plane, `∂bar_a α = 0`, with zero divisor `D` of degree
`m`, and let `Θ = i F_a + d(χ(|α|²) τ)` be its cutoff current. The Newton variance of `Θ(1, i)` and
the errors of its moments are bounded by integrals over the core `{|α|² ≤ c}`, of the form

`∫_{|α|² ≤ c} w (log c - log |α|²)`  with `w ≥ 0`

(`TauCeti.SeibergWitten.integral_norm_eval_prod_sq_mul_cutoffCurrent_apply_one_I_le`,
`TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_sub_le`). This file bounds these
core integrals by `O(ρ²)` when the core lies within distance `ρ` of the zeros, the curvature
satisfies `i F_a(1, i) = -db(1, i) ≤ κ` with `κ ρ²` bounded, and `|α|²` is bounded.

In Taubes's analysis of the Seiberg–Witten equations at large parameter, near a pseudoholomorphic
curve, the slices of a solution have curvature `O(ε⁻²)` and core within `K ε` of the zeros, where
`ε` is the ratio of the vortex scale to the size of the zero set in the normal direction. So `ρ = K
ε`, and for holomorphic pairs the moments of the slices are those of the zeros up to `O(ε²)`. The
constants depend on the degree, the radius of the disc containing the core and the bounds for `κ ρ²`
and `|α|²`, but not on the distances between the zeros: collisions, clusters and every intermediate
scale of separation are included.

**The core integral.** Off the zeros `Δ log |α|² = 2 db(1, i) ≥ -2κ`, and the zeros of `α` only help
in the mean-value inequality
(`TauCeti.mul_log_le_setIntegral_ball_add_of_neg_le_laplacian_log`), so

`∫_{B_R(p)} log |α|² ≥ π R² (log |α(p)|² - κ R² / 4)`

for every `p` with `α(p) ≠ 0`
(`TauCeti.SeibergWitten.mul_log_norm_sq_sub_le_setIntegral_ball_of_covariantDBar_eq_zero`). The core
is covered by `m` discs of radius `ρ`, whose total area is less than that of a disc of radius
`(m + 1) ρ`. So each of them is contained in a disc of radius `(m + 2) ρ` whose centre `p` is off
the core, and there `log |α(p)|² > log c`. Summing over the discs gives

`∫_{|α|² ≤ c} w (log c - log |α|²) ≤ B m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)`

for `0 ≤ w ≤ B` and `|α|² ≤ M` (`TauCeti.SeibergWitten.setIntegral_mul_log_sub_log_norm_sq_le`). No
lower bound for `|α|` near its zeros is needed.

**The Newton variance.** The compact moment lemma
(`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`) uses the Newton
variance against the positive part of the slice. It exceeds the signed one by the integral against
the negative part, so it is `O(ρ²)` plus a multiple of the negative mass
(`TauCeti.SeibergWitten.integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_cutoffCurrent_le`).
Together, a slice with small `ρ` and small negative mass is close to the counting measure of the
zeros of `α` in the bounded-Lipschitz distance, uniformly over all such pairs
(`TauCeti.SeibergWitten.exists_forall_abs_integral_cutoffCurrent_mul_sub_sum_le`).

## Main results

* `TauCeti.SeibergWitten.mul_log_norm_sq_sub_le_setIntegral_ball_of_covariantDBar_eq_zero`: the
  mean-value inequality for `log |α|²` across the zeros of `α`.
* `TauCeti.SeibergWitten.setIntegral_mul_log_sub_log_norm_sq_le`: the uniform bound of the core
  integrals.
* `TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_sub_le_mul`,
  `TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_sub_le_mul`: the
  errors of the moments and of the mixed moments are `O(ρ²)`.
* `TauCeti.SeibergWitten.integral_norm_eval_prod_sq_mul_cutoffCurrent_apply_one_I_le_mul`,
  `TauCeti.SeibergWitten.integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_cutoffCurrent_le`:
  the signed Newton variance is `O(ρ²)`, and the one against the positive part is `O(ρ²)` plus a
  multiple of the negative mass.
* `TauCeti.SeibergWitten.exists_forall_abs_integral_cutoffCurrent_mul_sub_sum_le`: uniform
  quantization of the slices of holomorphic pairs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Metric MeasureTheory Polynomial Set InnerProductSpace Laplacian
open scoped Topology ContDiff Real

namespace TauCeti.SeibergWitten

variable {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {α : ℂ → ℂ} {χ : ℝ → ℝ} {c κ M R ρ : ℝ} {p : ℂ} {U : Set ℂ}

/-! ### The mean-value inequality for `log |α|²` -/

/-- The hypotheses of the mean-value inequality for the logarithm hold for `|α|²`, when `α` is
holomorphic for a connection with `db(1, i) ≥ -κ`: off the zeros, `Δ log |α|² = 2 db(1, i)`. -/
private theorem neg_le_laplacian_log_norm_sq (hU : IsOpen U)
    (hα : ∀ z ∈ U, ContDiffAt ℝ 2 α z)
    (hdbar : ∀ z ∈ U, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z ∈ U, -κ ≤ extDeriv b z ![1, I]) :
    ∀ z ∈ U, 0 < ‖α z‖ ^ 2 → -(2 * κ) ≤ Δ (fun w ↦ Real.log (‖α w‖ ^ 2)) z := by
  intro z hz hαz
  rw [laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I (hα z hz)
    (by simpa using hαz.ne') (eventually_of_mem (hU.mem_nhds hz) hdbar)]
  linarith [hκ z hz]

/-- **The zeros of a holomorphic section have measure zero.** Let `α` be a `C²` section, holomorphic
for the connection `i b` on a neighbourhood `U` of the closed disc of radius `R` about `p`, with
curvature bounded on one side, `db(1, i) ≥ -κ`. If `α p ≠ 0`, then `α ≠ 0` almost everywhere on the
disc. -/
private theorem ae_ne_zero_ball (hU : IsOpen U) (hRU : closedBall p R ⊆ U)
    (hα : ∀ z ∈ U, ContDiffAt ℝ 2 α z)
    (hdbar : ∀ z ∈ U, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z ∈ U, -κ ≤ extDeriv b z ![1, I]) (hp : α p ≠ 0) :
    ∀ᵐ z ∂volume.restrict (ball p R), α z ≠ 0 :=
  (ae_pos_ball_of_neg_le_laplacian_log hU hRU
    (fun z hz ↦ (ContDiffAt.norm_sq ℝ (hα z hz)).continuousAt.continuousWithinAt)
    (fun z hz _ ↦ ContDiffAt.norm_sq ℝ (hα z hz)) (neg_le_laplacian_log_norm_sq hU hα hdbar hκ)
    (by positivity)).mono fun z hz ↦ by simpa using hz.ne'

/-- **Integrability of `log |α|²`.** Let `α` be a `C²` section, holomorphic for the connection `i b`
on a neighbourhood `U` of the closed disc of radius `R` about `p`, with curvature bounded on one
side, `db(1, i) ≥ -κ`. If `α p ≠ 0`, then `log |α|²` is integrable on the disc. -/
theorem integrableOn_log_norm_sq_ball_of_covariantDBar_eq_zero (hU : IsOpen U)
    (hRU : closedBall p R ⊆ U) (hα : ∀ z ∈ U, ContDiffAt ℝ 2 α z)
    (hdbar : ∀ z ∈ U, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z ∈ U, -κ ≤ extDeriv b z ![1, I]) (hp : α p ≠ 0) :
    IntegrableOn (fun z ↦ Real.log (‖α z‖ ^ 2)) (ball p R) :=
  integrableOn_log_ball_of_neg_le_laplacian_log hU hRU
    (fun z hz ↦ (ContDiffAt.norm_sq ℝ (hα z hz)).continuousAt.continuousWithinAt)
    (fun z hz _ ↦ ContDiffAt.norm_sq ℝ (hα z hz)) (neg_le_laplacian_log_norm_sq hU hα hdbar hκ)
    (by positivity)

/-- **The mean-value inequality for `log |α|²`.** Under the hypotheses of
`TauCeti.SeibergWitten.integrableOn_log_norm_sq_ball_of_covariantDBar_eq_zero`,

`∫_{B_R(p)} log |α|² ≥ π R² (log |α(p)|² - κ R² / 4)`.

The zeros of `α` in the disc enter with a favourable sign, so the bound depends neither on their
number nor on their positions. -/
theorem mul_log_norm_sq_sub_le_setIntegral_ball_of_covariantDBar_eq_zero (hU : IsOpen U)
    (hRU : closedBall p R ⊆ U) (hα : ∀ z ∈ U, ContDiffAt ℝ 2 α z)
    (hdbar : ∀ z ∈ U, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z ∈ U, -κ ≤ extDeriv b z ![1, I]) (hp : α p ≠ 0) (hR : 0 ≤ R) :
    π * R ^ 2 * (Real.log (‖α p‖ ^ 2) - κ * R ^ 2 / 4) ≤
      ∫ z in ball p R, Real.log (‖α z‖ ^ 2) := by
  have h := mul_log_le_setIntegral_ball_add_of_neg_le_laplacian_log hU hRU
    (fun z hz ↦ (ContDiffAt.norm_sq ℝ (hα z hz)).continuousAt.continuousWithinAt)
    (fun z hz _ ↦ ContDiffAt.norm_sq ℝ (hα z hz)) (neg_le_laplacian_log_norm_sq hU hα hdbar hκ)
    (by positivity : 0 < ‖α p‖ ^ 2)
  rw [Complex.finrank_real_complex, Complex.volume_real_ball _ hR] at h
  push_cast at h
  linarith

/-! ### The core integral -/

/-- The part in a disc of the core integral, when the centre of the disc lies off the core. -/
private theorem setIntegral_inter_ball_sub_log_norm_sq_le (hα : ContDiff ℝ 2 α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hc : 0 < c) (hM : ∀ z, normSq (α z) ≤ M)
    (hp : c < normSq (α p)) (hR : 0 ≤ R) :
    ∫ z in {z | normSq (α z) ≤ c} ∩ ball p R, (Real.log c - Real.log (‖α z‖ ^ 2)) ≤
      π * R ^ 2 * (Real.log (M / c) + κ * R ^ 2 / 4) := by
  have hp₀ : α p ≠ 0 := normSq_pos.1 (hc.trans hp)
  have hcM : c < M := hp.trans_le (hM p)
  have hint := integrableOn_log_norm_sq_ball_of_covariantDBar_eq_zero isOpen_univ
    (subset_univ (closedBall p R))
    (fun z _ ↦ hα.contDiffAt) (fun z _ ↦ hdbar z) (fun z _ ↦ hκ z) hp₀
  have hmean := mul_log_norm_sq_sub_le_setIntegral_ball_of_covariantDBar_eq_zero isOpen_univ
    (subset_univ (closedBall p R))
    (fun z _ ↦ hα.contDiffAt) (fun z _ ↦ hdbar z) (fun z _ ↦ hκ z) hp₀ hR
  have hSm : MeasurableSet {z | normSq (α z) ≤ c} :=
    (isClosed_le (continuous_normSq.comp hα.continuous) continuous_const).measurableSet
  have hVfin : volume (ball p R) ≠ ⊤ := measure_ball_lt_top.ne
  have hconst (t : ℝ) : ∫ _ in ball p R, t = π * R ^ 2 * t := by
    rw [setIntegral_const, Complex.volume_real_ball _ hR, smul_eq_mul]
  have hgint : IntegrableOn (fun z ↦ Real.log c - Real.log (‖α z‖ ^ 2)) (ball p R) :=
    (integrableOn_const hVfin).sub hint
  rw [inter_comm, ← setIntegral_indicator hSm]
  -- On the disc, `1_core (log c - log |α|²) ≤ log M - log |α|²`.
  calc _ ≤ ∫ z in ball p R, (Real.log M - Real.log (‖α z‖ ^ 2)) := by
        refine setIntegral_mono (hgint.indicator hSm) ((integrableOn_const hVfin).sub hint)
          fun z ↦ ?_
        have hlog : Real.log c ≤ Real.log M := Real.log_le_log hc hcM.le
        by_cases hz : normSq (α z) ≤ c
        · rw [indicator_of_mem (show z ∈ {z | normSq (α z) ≤ c} from hz)]
          exact sub_le_sub_right hlog _
        · rw [indicator_of_notMem (show z ∉ {z | normSq (α z) ≤ c} from hz), sub_nonneg,
            ← normSq_eq_norm_sq]
          exact Real.log_le_log (hc.trans (not_le.1 hz)) (hM z)
    _ ≤ _ := by
        rw [integral_sub (integrableOn_const hVfin) hint, hconst,
          Real.log_div (hc.trans hcM).ne' hc.ne']
        have hle : Real.log c ≤ Real.log (‖α p‖ ^ 2) := by
          rw [← normSq_eq_norm_sq]
          exact Real.log_le_log hc hp.le
        nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ π * R ^ 2)]

/-- A section whose core is covered by `m` discs of radius `ρ` leaves the core within distance
`(m + 1) ρ` of every point, because the disc of that radius has a larger area. -/
private theorem exists_mem_ball_lt_normSq (hρ : 0 < ρ) {D : Multiset ℂ}
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (a : ℂ) :
    ∃ q ∈ ball a ((Multiset.card D + 1) * ρ), c < normSq (α q) := by
  by_contra! h
  have hsub : ball a ((Multiset.card D + 1) * ρ) ⊆ ⋃ a ∈ D.toFinset, closedBall a ρ := fun z hz ↦ by
    simpa using hcore z (h z hz)
  have hr : 0 ≤ (Multiset.card D + 1) * ρ := by positivity
  have h₁ := (measureReal_mono (μ := volume) hsub
    (measure_biUnion_lt_top D.toFinset.finite_toSet
      fun a _ ↦ measure_closedBall_lt_top).ne).trans (measureReal_biUnion_finset_le _ _)
  simp only [Complex.volume_real_ball _ hr, Complex.volume_real_closedBall _ hρ.le,
    Finset.sum_const, nsmul_eq_mul] at h₁
  have hcard : (D.toFinset.card : ℝ) ≤ Multiset.card D := by exact_mod_cast D.toFinset_card_le
  have h₂ : π * ((Multiset.card D + 1) * ρ) ^ 2 ≤ Multiset.card D * (π * ρ ^ 2) :=
    h₁.trans (by gcongr)
  rw [mul_pow, mul_left_comm] at h₂
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity : 0 < π * ρ ^ 2)
  nlinarith [(Multiset.card D).cast_nonneg (α := ℝ)]

/-- A core covered by `m` discs of radius `ρ` is covered by `m` discs of radius `(m + 2) ρ` whose
centres lie off the core. -/
private theorem exists_subset_biUnion_ball (hρ : 0 < ρ) {D : Multiset ℂ}
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) :
    ∃ q : ℂ → ℂ, (∀ a, c < normSq (α (q a))) ∧ {z | normSq (α z) ≤ c} ⊆
      ⋃ a ∈ D.toFinset, {z | normSq (α z) ≤ c} ∩ ball (q a) ((Multiset.card D + 2) * ρ) := by
  choose q hq hqc using exists_mem_ball_lt_normSq (α := α) hρ hcore
  refine ⟨q, hqc, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, hza⟩ := hcore z hz
  refine mem_iUnion₂.2 ⟨a, Multiset.mem_toFinset.2 ha, hz, mem_ball.2 ?_⟩
  calc dist z (q a) ≤ dist z a + dist (q a) a := dist_triangle_right _ _ _
    _ < ρ + (Multiset.card D + 1) * ρ := add_lt_add_of_le_of_lt hza (mem_ball.1 (hq a))
    _ = (Multiset.card D + 2) * ρ := by ring

/-- **The core integral of a holomorphic section is `O(ρ²)`.** Let `α` be a `C²` section of the
trivial line over the plane, holomorphic for a connection `i b` with `db(1, i) ≥ -κ`, and let
`|α|² ≤ M`. Suppose that every point of the core `{|α|² ≤ c}`, `c > 0`, lies within distance `ρ` of
one of the `m` points of a multiset `D`. Then for every weight `w` with values in `[0, B]` on the
core,

`∫_{|α|² ≤ c} w (log c - log |α|²) ≤ B m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)`.

At the scale `ρ = K ε` of a solution with curvature `κ = O(ε⁻²)` the right side is `O(ε²)`, with a
constant that does not depend on the distances between the points of `D`. -/
theorem setIntegral_mul_log_sub_log_norm_sq_le (hα : ContDiff ℝ 2 α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hc : 0 < c) (hM : ∀ z, normSq (α z) ≤ M)
    (hρ : 0 < ρ) {D : Multiset ℂ} (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ)
    {w : ℂ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw₀ : ∀ z, normSq (α z) ≤ c → 0 ≤ w z)
    (hwB : ∀ z, normSq (α z) ≤ c → w z ≤ B) :
    ∫ z in {z | normSq (α z) ≤ c}, w z * (Real.log c - Real.log (‖α z‖ ^ 2)) ≤
      B * (Multiset.card D * (π * ((Multiset.card D + 2) * ρ) ^ 2 *
        (Real.log (M / c) + κ * ((Multiset.card D + 2) * ρ) ^ 2 / 4))) := by
  set S := {z | normSq (α z) ≤ c}
  set r := (Multiset.card D + 2) * ρ
  set g : ℂ → ℝ := fun z ↦ Real.log c - Real.log (‖α z‖ ^ 2)
  have hr : 0 ≤ r := by positivity
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_normSq.comp hα.continuous) continuous_const).measurableSet
  obtain ⟨q, hqc, hcover⟩ := exists_subset_biUnion_ball (α := α) hρ hcore
  have hq₀ (a : ℂ) : α (q a) ≠ 0 := normSq_pos.1 (hc.trans (hqc a))
  have hgint (a : ℂ) : IntegrableOn g (S ∩ ball (q a) r) :=
    ((integrableOn_const measure_ball_lt_top.ne).sub
      (integrableOn_log_norm_sq_ball_of_covariantDBar_eq_zero isOpen_univ (subset_univ _)
        (fun z _ ↦ hα.contDiffAt) (fun z _ ↦ hdbar z) (fun z _ ↦ hκ z) (hq₀ a))).mono_set
          inter_subset_right
  -- `log c - log |α|² ≥ 0` on the core, off the zeros of `α`.
  have hg₀ : ∀ᵐ z ∂volume.restrict (⋃ a ∈ D.toFinset, S ∩ ball (q a) r), 0 ≤ g z := by
    refine (ae_restrict_biUnion_finset_iff _ _ _).2 fun a _ ↦ ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (ae_ne_zero_ball isOpen_univ (subset_univ _) (fun z _ ↦ hα.contDiffAt) (fun z _ ↦ hdbar z)
        (fun z _ ↦ hκ z) (hq₀ a)),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem hSm)] with z hz hzS
    simp only [g]
    rw [← normSq_eq_norm_sq, sub_nonneg]
    exact Real.log_le_log (normSq_pos.2 hz) hzS
  have hgS := ae_restrict_of_ae_restrict_of_subset hcover hg₀
  have hC (a : ℂ) := setIntegral_inter_ball_sub_log_norm_sq_le hα hdbar hκ hc hM (hqc a) hr
  calc ∫ z in S, w z * g z ≤ ∫ z in S, B * g z := by
        refine integral_mono_of_nonneg ?_
          ((integrableOn_finset_iUnion.2 fun a _ ↦ hgint a).mono_set hcover |>.const_mul B) ?_
        · filter_upwards [hgS, ae_restrict_mem hSm] with z hz hzS using mul_nonneg (hw₀ z hzS) hz
        · filter_upwards [hgS, ae_restrict_mem hSm] with z hz hzS
            using mul_le_mul_of_nonneg_right (hwB z hzS) hz
    _ = B * ∫ z in S, g z := integral_const_mul _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        refine (setIntegral_le_sum_setIntegral_of_subset_biUnion hcover (fun a _ ↦ hgint a)
          hg₀).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hC a).trans ?_)
        rw [nsmul_eq_mul]
        rcases D.toFinset.eq_empty_or_nonempty with hD | ⟨a, ha⟩
        · simp [Multiset.toFinset_eq_empty.1 hD]
        · -- The bound on one disc is nonnegative, because the integral over it is.
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast D.toFinset_card_le)
            (le_trans (integral_nonneg_of_ae ?_) (hC a))
          exact ae_restrict_of_ae_restrict_of_subset
            (subset_biUnion_of_mem (u := fun a ↦ S ∩ ball (q a) r) (Finset.mem_coe.2 ha)) hg₀

/-! ### Newton variance and moments of the cutoff current -/

section CutoffCurrent

variable {D : Multiset ℂ}

/-- A cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c > 0`. -/
private theorem pos_of_cutoff (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi c)) : 0 < c := by
  refine (nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁).lt_of_ne fun h ↦ ?_
  subst h
  obtain ⟨t, ht, ht₀⟩ := ((hχ₀.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact zero_ne_one (ht.symm.trans (hχ₁ ht₀))

/-- A core within distance `ρ` of points `a` with `‖a‖ + ρ ≤ R` lies in the disc of radius `R`
about `0`. -/
private theorem norm_le_of_core (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) {z : ℂ} (hz : normSq (α z) ≤ c) :
    ‖z‖ ≤ R := by
  obtain ⟨a, ha, hza⟩ := hcore z hz
  linarith [hDR a ha, norm_le_norm_add_norm_sub' z a, dist_eq_norm z a]

/-- A section whose core lies in a disc is in the vacuum region `|α|² > c` near infinity. -/
private theorem eventually_cocompact_lt_normSq (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) :
    ∀ᶠ z in cocompact ℂ, c < normSq (α z) := by
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz
  exact not_le.1 fun h ↦ hz (mem_closedBall_zero_iff.2 (norm_le_of_core hDR hcore h))

/-- **The moment errors of a holomorphic section are `O(ρ²)`.** Let `Θ` be the cutoff current of a
section `α` holomorphic for the connection `i b`, with zero divisor `D` of degree `m`,
`db(1, i) ≥ -κ` and `|α|² ≤ M`, for a cutoff `χ` with values in `[0, 1]` that is `0` near `0` and
`1` on `(c, ∞)`. Suppose that every point with `|α|² ≤ c` lies within distance `ρ` of a zero of
`α`, and that the zeros lie at distance at least `ρ` from the complement of the disc of radius `R`.
If `h` is a smooth complex weight with `‖Δh‖ ≤ B` on the core `{|α|² ≤ c}`, then

`‖∫ Θ(1, i) h - 2π ∑_{a ∈ D} h(a)‖
  ≤ (B / 2) m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)`. -/
theorem norm_integral_cutoffCurrent_apply_one_I_smul_sub_le_mul (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hM : ∀ z, normSq (α z) ≤ M)
    (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (hχI : ∀ t, χ t ∈ Icc 0 1) (hρ : 0 < ρ)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R)
    {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) {B : ℝ} (hB : 0 ≤ B)
    (hhB : ∀ z, normSq (α z) ≤ c → ‖Δ h z‖ ≤ B) :
    ‖(∫ z, cutoffCurrent χ b α z ![1, I] • h z) - 2 * π * (D.map h).sum‖ ≤
      2⁻¹ * (B * (Multiset.card D * (π * ((Multiset.card D + 2) * ρ) ^ 2 *
        (Real.log (M / c) + κ * ((Multiset.card D + 2) * ρ) ^ 2 / 4)))) :=
  (norm_integral_cutoffCurrent_apply_one_I_smul_sub_le hb hα hdbar hD hχ hχ₀ hc hχ₁
    (eventually_cocompact_lt_normSq hDR hcore) hχI hh).trans <|
    mul_le_mul_of_nonneg_left (setIntegral_mul_log_sub_log_norm_sq_le
      (contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity hb hα hdbar hD) hdbar hκ
      (pos_of_cutoff hχ₀ hχ₁) hM hρ hcore hB (fun _ _ ↦ norm_nonneg _) hhB) (by norm_num)

/-- **The mixed-moment errors of a holomorphic section are `O(ρ²)`.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_sub_le_mul`, for every `l`,

`‖∫ Θ(1, i) zˡ \bar z - 2π ∑_{a ∈ D} aˡ \bar a‖
  ≤ 2 l Rˡ⁻¹ m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)`. -/
theorem norm_integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_sub_le_mul
    (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hM : ∀ z, normSq (α z) ≤ M)
    (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (hχI : ∀ t, χ t ∈ Icc 0 1) (hρ : 0 < ρ)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R)
    (l : ℕ) :
    ‖(∫ z, cutoffCurrent χ b α z ![1, I] • (z ^ l * conj z)) -
        2 * π * (D.map fun a ↦ a ^ l * conj a).sum‖ ≤
      2 * l * (R ^ (l - 1) * (Multiset.card D * (π * ((Multiset.card D + 2) * ρ) ^ 2 *
        (Real.log (M / c) + κ * ((Multiset.card D + 2) * ρ) ^ 2 / 4)))) := by
  refine (norm_integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_sub_le hb hα hdbar hD hχ hχ₀ hc
    hχ₁ (eventually_cocompact_lt_normSq hDR hcore) hχI l).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ z, normSq (α z) ≤ c → ‖z‖ ^ (l - 1) ≤ B) :=
    setIntegral_mul_log_sub_log_norm_sq_le
      (contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity hb hα hdbar hD) hdbar hκ
      (pos_of_cutoff hχ₀ hχ₁) hM hρ hcore hB (fun _ _ ↦ by positivity) hwB
  rcases D.empty_or_exists_mem with rfl | ⟨a, ha⟩
  · -- Without zeros the core is empty.
    simpa using h le_rfl fun z hz ↦ by simpa using hcore z hz
  · have hR : 0 ≤ R := by linarith [hDR a ha, norm_nonneg a]
    exact h (by positivity) fun z hz ↦
      pow_le_pow_left₀ (norm_nonneg z) (norm_le_of_core hDR hcore hz) _

/-- **The signed Newton variance of a holomorphic section is `O(ρ²)`.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_sub_le_mul`, for
`P = ∏_{a ∈ D} (X - a)`,

`∫ ‖P(z)‖² Θ(1, i)
  ≤ 2 ((4R)ᵐ / (2R))² m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)`. -/
theorem integral_norm_eval_prod_sq_mul_cutoffCurrent_apply_one_I_le_mul (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hM : ∀ z, normSq (α z) ≤ M)
    (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (hχI : ∀ t, χ t ∈ Icc 0 1) (hρ : 0 < ρ)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R) :
    ∫ z, ‖(D.map fun a ↦ X - C a).prod.eval z‖ ^ 2 * cutoffCurrent χ b α z ![1, I] ≤
      2 * (((4 * R) ^ Multiset.card D / (2 * R)) ^ 2 *
        (Multiset.card D * (π * ((Multiset.card D + 2) * ρ) ^ 2 *
          (Real.log (M / c) + κ * ((Multiset.card D + 2) * ρ) ^ 2 / 4)))) := by
  refine (integral_norm_eval_prod_sq_mul_cutoffCurrent_apply_one_I_le hb hα hdbar hD hχ hχ₀ hc hχ₁
    (eventually_cocompact_lt_normSq hDR hcore) hχI).trans ?_
  refine mul_le_mul_of_nonneg_left (setIntegral_mul_log_sub_log_norm_sq_le
    (contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity hb hα hdbar hD) hdbar hκ
    (pos_of_cutoff hχ₀ hχ₁) hM hρ hcore (sq_nonneg _) (fun _ _ ↦ sq_nonneg _) fun z hz ↦ ?_)
    zero_le_two
  -- On the core, `z` lies within `2R` of every zero, and Cauchy's estimate bounds `P'`.
  obtain ⟨a, ha, -⟩ := hcore z hz
  have hR : 0 < R := by linarith [hDR a ha, norm_nonneg a]
  have hz' := norm_le_of_core hDR hcore hz
  have h := norm_deriv_prod_sub_le (s := D) (z₀ := z) (by positivity : 0 < 2 * R) fun a ha ↦ by
    linarith [norm_sub_le z a, hDR a ha]
  rw [← funext (Polynomial.eval_multiset_prod_X_sub_C D), Polynomial.deriv,
    show 2 * (2 * R) = 4 * R by ring] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The cutoff current vanishes outside the disc of radius `R`. -/
private theorem cutoffCurrent_apply_one_I_eq_zero (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ₁ : EqOn χ 1 (Ioi c)) (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ)
    (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) :
    cutoffCurrent χ b α z ![1, I] = 0 := by
  rw [cutoffCurrent_eq_zero_of_lt hα.contDiffAt hχ₀ hχ₁ (not_le.1 fun h ↦
    hz (mem_closedBall_zero_iff.2 (norm_le_of_core hDR hcore h))), zero_apply]

/-- The Newton polynomial of degree `|D|` of the slice of the cutoff current on the disc of radius
`R` is `∏_{a ∈ D} (X - a)`. -/
private theorem newtonPolynomial_slice_cutoffCurrent (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R)
    (hint : IntegrableOn (fun z ↦ cutoffCurrent χ b α z ![1, I]) (closedBall 0 R)) :
    newtonPolynomial (fun k ↦
        ∫ z, z ^ k ∂posSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R -
          ∫ z, z ^ k ∂negSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R)
        (Multiset.card D) = (D.map fun a ↦ X - C a).prod := by
  rw [← newtonPolynomial_integral_cutoffCurrent_apply_one_I_smul_pow hb hα hdbar hD hχ hχ₀ hc hχ₁
    (eventually_cocompact_lt_normSq hDR hcore)]
  congr 1
  funext k
  rw [integral_posSliceMeasure_sub_integral_negSliceMeasure hint (continuous_pow k).continuousOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [cutoffCurrent_apply_one_I_eq_zero (contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity
        hb hα hdbar hD) hχ₀ hχ₁ hcore hDR hz, zero_smul], Complex.real_smul]
  push_cast
  rfl

/-- **The Newton variance of the slice of a holomorphic section.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_integral_cutoffCurrent_apply_one_I_smul_sub_le_mul`, let `μ⁺` and `μ⁻`
be the positive and negative parts of the normalized slice `Θ(1, i) / 2π` on the disc of radius
`R`, and let `P` be the Newton polynomial of degree `m` of its moments. Then

`∫ ‖P‖² dμ⁺ ≤ π⁻¹ ((4R)ᵐ / (2R))² m π ((m + 2) ρ)² (log (M / c) + κ ((m + 2) ρ)² / 4)
  + (2R)²ᵐ μ⁻(ℂ)`.

This is the integral against the positive part that the compact moment lemma
(`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`) asks to be small. -/
theorem integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_cutoffCurrent_le
    (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0)
    (hκ : ∀ z, -κ ≤ extDeriv b z ![1, I]) (hM : ∀ z, normSq (α z) ≤ M)
    (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (hχI : ∀ t, χ t ∈ Icc 0 1) (hρ : 0 < ρ)
    (hcore : ∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) (hDR : ∀ a ∈ D, ‖a‖ + ρ ≤ R) :
    ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ z, z ^ k ∂posSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R -
          ∫ z, z ^ k ∂negSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R)
        (Multiset.card D)).eval w‖ ^ 2 ∂posSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R ≤
      π⁻¹ * (((4 * R) ^ Multiset.card D / (2 * R)) ^ 2 *
        (Multiset.card D * (π * ((Multiset.card D + 2) * ρ) ^ 2 *
          (Real.log (M / c) + κ * ((Multiset.card D + 2) * ρ) ^ 2 / 4)))) +
      ((2 * R) ^ Multiset.card D) ^ 2 *
        (negSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R).real univ := by
  have hα₂ := contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity hb hα hdbar hD
  set f : ℂ → ℝ := fun z ↦ cutoffCurrent χ b α z ![1, I]
  have hint : IntegrableOn f (closedBall 0 R) :=
    ((continuous_eval_const _).comp (continuous_cutoffCurrent hα₂ (hb.of_le one_le_two) hχ
      hχ₀)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [newtonPolynomial_slice_cutoffCurrent hb hα hdbar hD hχ hχ₀ hc hχ₁ hcore hDR hint]
  set P := (D.map fun a ↦ X - C a).prod
  have hPc : Continuous fun w ↦ ‖P.eval w‖ ^ 2 := P.continuous.norm.pow 2
  -- The difference of the integrals against `μ⁺` and `μ⁻` is the signed Newton variance.
  have hdiff := integral_posSliceMeasure_sub_integral_negSliceMeasure hint hPc.continuousOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp only [f, cutoffCurrent_apply_one_I_eq_zero hα₂ hχ₀ hχ₁ hcore hDR hz, zero_smul]] at hdiff
  simp only [smul_eq_mul, mul_comm (f _)] at hdiff
  have hsigned := integral_norm_eval_prod_sq_mul_cutoffCurrent_apply_one_I_le_mul hb hα hdbar hκ hM
    hD hχ hχ₀ hc hχ₁ hχI hρ hcore hDR
  -- `‖P‖ ≤ (2R)ᵐ` on the disc.
  have := isFiniteMeasure_negSliceMeasure hint
  have hneg := norm_integral_le_of_measure_compl_eq_zero (μ := negSliceMeasure f R)
    (h := fun w ↦ ‖P.eval w‖ ^ 2) (C := ((2 * R) ^ Multiset.card D) ^ 2)
    negSliceMeasure_compl_closedBall fun w hw ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Polynomial.eval_multiset_prod_X_sub_C]
      exact D.norm_prod_map_le_pow_card _ fun a ha ↦ by
        linarith [norm_sub_le w a, hDR a ha, mem_closedBall_zero_iff.1 hw]
  have hneg' := (le_abs_self _).trans hneg
  have h := mul_le_mul_of_nonneg_left hsigned (by positivity : 0 ≤ (2 * π)⁻¹)
  rw [← hdiff] at h
  have h2 (t : ℝ) : (2 * π)⁻¹ * (2 * t) = π⁻¹ * t := by field_simp
  rw [h2] at h
  linarith

/-- The bound of the core integral is at most a multiple of `ρ²` when `κ ρ² ≤ A` and `M ≤ Q c`. -/
private theorem core_bound_le {A Q : ℝ} (hc : 0 < c) (hcM : c < M) (hMQ : M ≤ Q * c)
    (hκρ : κ * ρ ^ 2 ≤ A) (m : ℕ) :
    m * (π * ((m + 2) * ρ) ^ 2 * (Real.log (M / c) + κ * ((m + 2) * ρ) ^ 2 / 4)) ≤
      m * (π * (m + 2) ^ 2 * |Real.log Q + A * (m + 2) ^ 2 / 4|) * ρ ^ 2 := by
  have hlog : Real.log (M / c) + κ * ((m + 2) * ρ) ^ 2 / 4 ≤
      |Real.log Q + A * (m + 2) ^ 2 / 4| := by
    refine le_trans ?_ (le_abs_self _)
    have h₁ : Real.log (M / c) ≤ Real.log Q :=
      Real.log_le_log (div_pos (hc.trans hcM) hc) ((div_le_iff₀ hc).2 hMQ)
    have h₂ := mul_le_mul_of_nonneg_right hκρ (sq_nonneg ((m : ℝ) + 2))
    linarith
  calc _ ≤ m * (π * ((m + 2) * ρ) ^ 2 * |Real.log Q + A * (m + 2) ^ 2 / 4|) := by gcongr
    _ = _ := by ring

/-- **Uniform quantization of the slices of holomorphic sections.** Fix a degree `m`, a radius `R`,
bounds `A` and `Q`, and an accuracy `ε > 0`. There is a `δ > 0` with the following property. Let
`Θ` be the cutoff current of a section `α` holomorphic for the connection `i b`, with zero divisor
`D` of degree `m`, `db(1, i) ≥ -κ` and `|α|² ≤ M`, for a cutoff `χ` with values in `[0, 1]` that is
`0` near `0` and `1` on `(c, ∞)`, with `M ≤ Q c`. Suppose that every point with `|α|² ≤ c` lies
within distance `ρ` of a zero of `α`, that `‖a‖ + ρ ≤ R` for every zero `a`, and that `κ ρ² ≤ A`.
If `ρ ≤ δ` and the negative part of the normalized slice `Θ(1, i) / 2π` has mass at most `δ`, then

`|(2π)⁻¹ ∫ Θ(1, i) φ - ∑_{a ∈ D} φ(a)| ≤ ε`

for every `1`-Lipschitz function `φ` with `|φ| ≤ 1`. The `δ` depends neither on the section nor on
the distances between its zeros, which may collide or separate at any rate as `ρ → 0`. -/
theorem exists_forall_abs_integral_cutoffCurrent_mul_sub_sum_le (m : ℕ) (R A Q : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {α : ℂ → ℂ} {χ : ℝ → ℝ} {c κ M ρ : ℝ}
      {D : Multiset ℂ}, ContDiff ℝ 2 b → Differentiable ℝ α →
      (∀ z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α z = 0) →
      (∀ z, -κ ≤ extDeriv b z ![1, I]) → (∀ z, normSq (α z) ≤ M) →
      IsZeroMultiplicity α (D.count ·) → Multiset.card D = m → ContDiff ℝ 1 χ → χ =ᶠ[𝓝 0] 0 →
      c < 1 → EqOn χ 1 (Ioi c) → (∀ t, χ t ∈ Icc 0 1) → M ≤ Q * c → 0 < ρ →
      (∀ z, normSq (α z) ≤ c → ∃ a ∈ D, dist z a ≤ ρ) → (∀ a ∈ D, ‖a‖ + ρ ≤ R) →
      κ * ρ ^ 2 ≤ A → ρ ≤ δ →
      (negSliceMeasure (fun z ↦ cutoffCurrent χ b α z ![1, I]) R).real univ ≤ δ →
      ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → (∀ z, |φ z| ≤ 1) →
        |(2 * π)⁻¹ * (∫ z, cutoffCurrent χ b α z ![1, I] * φ z) - (D.map φ).sum| ≤ ε := by
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le m R hε
  -- The Newton variance is at most `K₁ ρ² + K₂ μ⁻(ℂ)`.
  set K₁ := π⁻¹ * (((4 * R) ^ m / (2 * R)) ^ 2 * (m * (π * (m + 2) ^ 2 *
    |Real.log Q + A * (m + 2) ^ 2 / 4|))) with hK₁_def
  set K₂ := ((2 * R) ^ m) ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨min (min 1 δ₀) (δ₀ / (K₁ + K₂ + 1)), by positivity, ?_⟩
  intro b α χ c κ M ρ D hb hα hdbar hκ hM hD hDm hχ hχ₀ hc hχ₁ hχI hMQ hρ hcore hDR hκρ hρδ hneg
    φ hφ hφ₁
  have hα₂ := contDiff_of_covariantDBar_eq_zero_of_isZeroMultiplicity hb hα hdbar hD
  have hvac := eventually_cocompact_lt_normSq hDR hcore
  have hzero {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) : cutoffCurrent χ b α z ![1, I] = 0 :=
    cutoffCurrent_apply_one_I_eq_zero hα₂ hχ₀ hχ₁ hcore hDR hz
  have hint : IntegrableOn (fun z ↦ cutoffCurrent χ b α z ![1, I]) (closedBall 0 R) :=
    ((continuous_eval_const _).comp (continuous_cutoffCurrent hα₂ (hb.of_le one_le_two) hχ
      hχ₀)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  -- The mass of the slice is the number of zeros.
  have hmass := measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure hint
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hzero hz,
    integral_cutoffCurrent_apply_one_I hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac,
    inv_mul_cancel_left₀ (by positivity), hDm] at hmass
  -- The Newton variance is small.
  have hvar := integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_cutoffCurrent_le hb hα hdbar
    hκ hM hD hχ hχ₀ hc hχ₁ hχI hρ hcore hDR
  have hvar' : π⁻¹ * (((4 * R) ^ m / (2 * R)) ^ 2 * (m * (π * ((m + 2) * ρ) ^ 2 *
      (Real.log (M / c) + κ * ((m + 2) * ρ) ^ 2 / 4)))) ≤ K₁ * ρ ^ 2 := by
    obtain ⟨q, -, hq⟩ := exists_mem_ball_lt_normSq (α := α) hρ hcore 0
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (core_bound_le
      (pos_of_cutoff hχ₀ hχ₁) (hq.trans_le (hM q)) hMQ hκρ m) (by positivity))
        (by positivity)).trans_eq ?_
    rw [hK₁_def]
    ring
  set δ := min (min 1 δ₀) (δ₀ / (K₁ + K₂ + 1))
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδK : δ * (K₁ + K₂ + 1) ≤ δ₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hρ₂ : ρ ^ 2 ≤ δ := by nlinarith
  have hroots := newtonPolynomial_slice_cutoffCurrent hb hα hdbar hD hχ hχ₀ hc hχ₁ hcore hDR hint
  rw [hDm] at hvar hroots
  have hδ₀' : K₁ * δ + K₂ * δ ≤ δ₀ := by linarith [hρ.trans_le hρδ]
  have h := hmain _ hint hmass (hneg.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hvar.trans ((add_le_add (hvar'.trans (mul_le_mul_of_nonneg_left hρ₂ hK₁))
      (mul_le_mul_of_nonneg_left hneg hK₂)).trans hδ₀')) φ hφ hφ₁
  rwa [hroots, roots_multiset_prod_X_sub_C, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun z hz ↦ by rw [hzero hz, zero_mul]] at h

end CutoffCurrent

end TauCeti.SeibergWitten
