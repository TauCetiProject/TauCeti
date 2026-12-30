/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ConservationLaws.EntropyAdmissible
public import TauCeti.NumericalAnalysis.ConservationLaws.SchemeApprox
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The Lax–Wendroff theorem

A conservative scheme for `∂ₜu + ∂ₓf(u) = 0` with mesh ratio `μ = Δt / Δx > 0`, started from the
cell averages of a locally integrable datum `u₀`, gives an approximate solution
`TauCeti.schemeApprox p q F μ Δx u₀` for each mesh width `Δx`. The Lax–Wendroff theorem says that
if the numerical flux `F` is continuous and consistent with `f`, and if the approximations are
uniformly bounded for `t ≥ 0` and converge in `L¹((0, T) × [-R, R])`, for all `T` and `R`, to a
measurable function `u` as `Δx → 0⁺`, then `u` is a weak solution with datum `u₀`. In the entropy
version the computed values lie in a bounded set `I`, and the scheme satisfies on data in `I` a
discrete entropy inequality for `η`, with a numerical entropy flux consistent with `q`. If `η` is
continuous on the closure of `I`, and the numerical entropy flux on the stencil values there, then
the limit `u` is admissible for `(η, q)`.

No bound on the total variation of the approximations is assumed. The mesh widths may be indexed
by any nontrivial filter.

## Main results

* `TauCeti.isWeakConservationLaw_of_tendsto_schemeApprox`: the Lax–Wendroff theorem.
* `TauCeti.isEntropyAdmissible_of_tendsto_schemeApprox`: its entropy version.

## Implementation notes

On `t ≥ 0` the discrete scheme is an identity between translates of functions on the plane, by
`(μ Δx, 0)` and `(0, Δx)`. So the summation by parts is translation invariance of Lebesgue measure,
and the differences fall on the test function itself rather than on its cell averages. The discrete
weak form so obtained passes to the limit by dominated convergence along a sequence of mesh widths
for which the approximate solution and its translates by the offsets of the stencil converge
almost everywhere.

## References

* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter IV, Theorem 1.1, p. 219.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, Theorem 12.1, p. 240, and (12.37)–(12.38), p. 243.
* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem 3.4, p. 105.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

section SummationByParts

variable {φ : ℝ × ℝ → ℝ} {A B : ℝ × ℝ → ℝ} {C τ h : ℝ}

/-- The test function translated in time, with the time clamped at `0`, against a function that
does not depend on time in the first time step: the first step splits off. -/
private theorem setIntegral_mul_clamp (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hA : Measurable A) (hC : ∀ z, |A z| ≤ C) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    IntegrableOn (fun z ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ici 0 ×ˢ univ) ∧
      ∫ z in Ici 0 ×ˢ univ, A z * φ (max (z.1 - τ) 0, z.2) =
        τ * (∫ x, φ (0, x) * A (0, x)) + ∫ z in Ici τ ×ˢ univ, φ (z - (τ, 0)) * A z := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hsplit : (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) = Ico 0 τ ×ˢ univ ∪ Ici τ ×ˢ univ := by
    rw [← union_prod, Ico_union_Ici_eq_Ici hτ]
  have hdisj : Disjoint (Ico 0 τ ×ˢ univ : Set (ℝ × ℝ)) (Ici τ ×ˢ univ) :=
    Disjoint.set_prod_left (disjoint_left.2 fun _ ht ht' ↦ (mem_Ico.1 ht).2.not_ge ht') _ _
  have hms : MeasurableSet (Ico 0 τ ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ico.prod .univ
  have hms' : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ici.prod .univ
  have hlayer : EqOn (fun z : ℝ × ℝ ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ (1 : ℝ) * (φ (0, z.2) * A (0, z.2))) (Ico 0 τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [hA0 t ht x, max_eq_right (sub_nonpos.2 ht.2.le)]
    ring
  have hrest : EqOn (fun z : ℝ × ℝ ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ φ (z - (τ, 0)) * A z) (Ici τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht)), Prod.mk_sub_mk, sub_zero]
    ring
  have hφ0 : Integrable fun x ↦ φ (0, x) * A (0, x) :=
    ((hφ.comp (by fun_prop)).integrable_of_hasCompactSupport (hφs.comp_prodMk_right 0)).mul_bdd
      (hA.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun x ↦ hC _)
  have i1 : IntegrableOn (fun z : ℝ × ℝ ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ico 0 τ ×ˢ univ) := by
    refine IntegrableOn.congr_fun ?_ hlayer.symm hms
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).mul_prod hφ0
  have i2 : IntegrableOn (fun z : ℝ × ℝ ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ici τ ×ˢ univ) :=
    (((hφ.integrable_of_hasCompactSupport hφs).comp_sub_right _).mul_bdd hA.aestronglyMeasurable
      (.of_forall hC)).integrableOn.congr_fun hrest.symm hms'
  rw [hsplit]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union hdisj hms' i1 i2, setIntegral_congr_fun hms hlayer,
    setIntegral_congr_fun hms' hrest, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun x ↦ φ (0, x) * A (0, x))]
  simp [hτ]

/-- Summation by parts in time over `t ≥ 0`, for one step `τ`. -/
private theorem setIntegral_mul_comp_add_time_sub (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hA : Measurable A) (hC : ∀ z, |A z| ≤ C) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    ∫ z in Ici 0 ×ˢ univ, φ z * (A (z + (τ, 0)) - A z) =
      -(∫ z in Ici 0 ×ˢ univ, A z * (φ z - φ (max (z.1 - τ) 0, z.2)))
        - τ * ∫ x, φ (0, x) * A (0, x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφs
  have i1 : Integrable fun z ↦ A z * φ z := hφi.bdd_mul hA.aestronglyMeasurable (.of_forall hC)
  have i2 : Integrable fun z ↦ φ z * A (z + (τ, 0)) :=
    hφi.mul_bdd (hA.comp (measurable_add_const _)).aestronglyMeasurable (.of_forall fun z ↦ hC _)
  have h1 : ∫ z in Ici 0 ×ˢ univ, φ z * A (z + (τ, 0)) =
      ∫ z in Ici τ ×ˢ univ, φ (z - (τ, 0)) * A z := by
    have := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (τ, 0)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun z ↦ φ (z - (τ, 0)) * A z) (Ici τ ×ˢ univ)
    have hpre : (· + ((τ, 0) : ℝ × ℝ)) ⁻¹' (Ici τ ×ˢ univ) = Ici 0 ×ˢ univ := by ext; simp
    simpa only [hpre, add_sub_cancel_right] using this
  obtain ⟨i3, h2⟩ := setIntegral_mul_clamp hφ hφs hA hC hτ hA0
  simp only [mul_sub, mul_comm (φ _) (A _)] at i2 h1 h2 ⊢
  rw [integral_sub i2.integrableOn i1.integrableOn, integral_sub i1.integrableOn i3, h1, h2]
  ring

/-- Summation by parts in space over `t ≥ 0`, for one step `h`. -/
private theorem setIntegral_mul_sub_comp_sub_space (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hB : Measurable B) (hC : ∀ z, |B z| ≤ C) (h : ℝ) :
    ∫ z in Ici 0 ×ˢ univ, φ z * (B z - B (z - (0, h))) =
      -∫ z in Ici 0 ×ˢ univ, B z * (φ (z + (0, h)) - φ z) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφs
  have i1 : Integrable fun z ↦ φ z * B z :=
    hφi.mul_bdd hB.aestronglyMeasurable (.of_forall hC)
  have i2 : Integrable fun z ↦ φ z * B (z - (0, h)) :=
    hφi.mul_bdd (hB.comp (measurable_sub_const _)).aestronglyMeasurable (.of_forall fun z ↦ hC _)
  have i3 : Integrable fun z ↦ φ (z + (0, h)) * B z :=
    (hφi.comp_add_right _).mul_bdd hB.aestronglyMeasurable (.of_forall hC)
  have h1 : ∫ z in Ici 0 ×ˢ univ, φ (z + (0, h)) * B z =
      ∫ z in Ici 0 ×ˢ univ, φ z * B (z - (0, h)) := by
    have := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (0, h)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun z ↦ φ z * B (z - (0, h))) (Ici 0 ×ˢ univ)
    have hpre : (· + ((0, h) : ℝ × ℝ)) ⁻¹' (Ici 0 ×ˢ univ) = Ici 0 ×ˢ univ := by ext; simp
    simpa only [hpre, add_sub_cancel_right] using this
  simp only [mul_sub, mul_comm (B _) (φ _)]
  rw [integral_sub i1.integrableOn i2.integrableOn,
    integral_sub i3.integrableOn i1.integrableOn, h1]
  ring

/-- A grid function in time and space, evaluated in the cell of `(t, x)`, is measurable. -/
private theorem measurable_gridCell_apply (c : ℕ → ℤ → ℝ) (τ h : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ c ⌊z.1 / τ⌋₊ ⌊z.2 / h⌋ :=
  (measurable_of_countable fun z : ℕ × ℤ ↦ c z.1 z.2).comp
    ((measurable_fst.div_const _).nat_floor.prodMk (measurable_snd.div_const _).floor)

/-- **Summation by parts on a space-time grid.** For bounded grid functions `a n` and `b n`, one
for each time level `n`, the integral over `t ≥ 0` of a test function `φ` against
`(a (n + 1) j - a n j) + μ (b n j - b n (j - 1))`, taken on the cell `(n, j)` of `(t, x)`, equals
`-μ Δx` times the discrete weak form, in which the differences fall on `φ`. -/
private theorem neg_inv_mul_setIntegral_eq {a b : ℕ → ℤ → ℝ} {μ : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) (ha : ∀ n j, |a n j| ≤ C)
    (hb : ∀ n j, |b n j| ≤ C) :
    -(μ * h)⁻¹ * ∫ z in Ici 0 ×ˢ univ, φ z *
        (a (⌊z.1 / (μ * h)⌋₊ + 1) ⌊z.2 / h⌋ - a ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ +
          μ * (b ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ - b ⌊z.1 / (μ * h)⌋₊ (⌊z.2 / h⌋ - 1))) =
      (∫ z in Ici 0 ×ˢ univ, a ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ *
          ((φ z - φ (max (z.1 - μ * h) 0, z.2)) / (μ * h))) +
        (∫ z in Ici 0 ×ˢ univ, b ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ * ((φ (z + (0, h)) - φ z) / h)) +
          ∫ x, φ (0, x) * a 0 ⌊x / h⌋ := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hτ : 0 < μ * h := mul_pos hμ hh
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφs
  have hAm := measurable_gridCell_apply a (μ * h) h
  have hBm := measurable_gridCell_apply b (μ * h) h
  have hT := setIntegral_mul_comp_add_time_sub hφ hφs hAm (fun z ↦ ha _ _) hτ.le
    fun t ht x ↦ by
      simp only [zero_div, Nat.floor_zero]
      rw [Nat.floor_eq_zero.2 ((div_lt_one hτ).2 ht.2)]
  have hS := setIntegral_mul_sub_comp_sub_space hφ hφs hBm (fun z ↦ hb _ _) h
  -- On `t ≥ 0` the grid differences are translation differences.
  have hE : EqOn (fun z : ℝ × ℝ ↦ φ z *
        (a (⌊z.1 / (μ * h)⌋₊ + 1) ⌊z.2 / h⌋ - a ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ +
          μ * (b ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ - b ⌊z.1 / (μ * h)⌋₊ (⌊z.2 / h⌋ - 1))))
      (fun z ↦ φ z * (a ⌊(z + (μ * h, 0)).1 / (μ * h)⌋₊ ⌊(z + (μ * h, 0)).2 / h⌋ -
          a ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋) +
        μ * (φ z * (b ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ -
          b ⌊(z - (0, h)).1 / (μ * h)⌋₊ ⌊(z - (0, h)).2 / h⌋))) (Ici 0 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have h1 : ⌊(t + μ * h) / (μ * h)⌋₊ = ⌊t / (μ * h)⌋₊ + 1 := by
      rw [add_div, div_self hτ.ne', Nat.floor_add_one (div_nonneg ht hτ.le)]
    have h2 : ⌊(x - h) / h⌋ = ⌊x / h⌋ - 1 := by rw [sub_div, div_self hh.ne', Int.floor_sub_one]
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, h1, h2]
    ring
  have i1 : Integrable fun z : ℝ × ℝ ↦ φ z * (a ⌊(z + (μ * h, 0)).1 / (μ * h)⌋₊
      ⌊(z + (μ * h, 0)).2 / h⌋ - a ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋) :=
    hφi.mul_bdd ((hAm.comp (measurable_add_const _)).sub hAm).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_sub_le _ _).trans (add_le_add (ha _ _) (ha _ _)))
  have i2 : Integrable fun z : ℝ × ℝ ↦ φ z * (b ⌊z.1 / (μ * h)⌋₊ ⌊z.2 / h⌋ -
      b ⌊(z - (0, h)).1 / (μ * h)⌋₊ ⌊(z - (0, h)).2 / h⌋) :=
    hφi.mul_bdd (hBm.sub (hBm.comp (measurable_sub_const _))).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _)))
  rw [setIntegral_congr_fun (measurableSet_Ici.prod .univ) hE,
    integral_add i1.integrableOn (i2.integrableOn.const_mul μ), integral_const_mul, hT, hS]
  simp only [mul_div_assoc', integral_div, zero_div, Nat.floor_zero]
  field_simp
  ring

end SummationByParts

section Limit

variable {φ : ℝ × ℝ → ℝ}

/-- Convergence of one term of the discrete weak form: bounded functions `w m` converging almost
everywhere on `t ≥ 0`, against bounded factors `Q m` that vanish outside a ball. -/
private theorem tendsto_setIntegral_mul_quotient {w Q : ℕ → ℝ × ℝ → ℝ} {ω g : ℝ × ℝ → ℝ}
    {C L r : ℝ} (hw : ∀ m, Measurable (w m)) (hQ : ∀ m, Measurable (Q m))
    (hC : ∀ᶠ m in atTop, ∀ z, |w m z| ≤ C)
    (hL : ∀ᶠ m in atTop, ∀ z ∈ (Ici 0 ×ˢ univ : Set (ℝ × ℝ)), |Q m z| ≤ L)
    (hr : ∀ᶠ m in atTop, ∀ z ∈ (Ici 0 ×ˢ univ : Set (ℝ × ℝ)), r < ‖z‖ → Q m z = 0)
    (hwω : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ), Tendsto (w · z) atTop (𝓝 (ω z)))
    (hQg : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ), Tendsto (Q · z) atTop (𝓝 (g z))) :
    Tendsto (fun m ↦ ∫ z in Ici 0 ×ˢ univ, w m z * Q m z) atTop
      (𝓝 (∫ z in Ici 0 ×ˢ univ, ω z * g z)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall 0 r).indicator fun _ ↦ C * L) ?_ ?_ ?_ ?_
  · exact .of_forall fun m ↦ ((hw m).mul (hQ m)).aestronglyMeasurable
  · filter_upwards [hC, hL, hr] with m h1 h2 h3
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod .univ)] with z hz
    by_cases hzr : z ∈ Metric.closedBall 0 r
    · rw [indicator_of_mem hzr, norm_mul]
      exact mul_le_mul (h1 z) (h2 z hz) (norm_nonneg _) ((abs_nonneg _).trans (h1 z))
    · rw [indicator_of_notMem hzr, h3 z hz (by simpa using hzr), mul_zero, norm_zero]
  · exact ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).restrict
  · filter_upwards [hwω, hQg] with z h1 h2 using h1.mul h2

/-- The backward time quotients of a differentiable function, with the time clamped at `0`. -/
private theorem tendsto_time_quotient (hφ : Differentiable ℝ φ) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ : Set (ℝ × ℝ)),
      Tendsto (fun m ↦ (φ z - φ (max (z.1 - τ m) 0, z.2)) / τ m) atTop
        (𝓝 (fderiv ℝ φ z (1, 0))) := by
  have hae : (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) =ᵐ[volume] Ioi 0 ×ˢ univ :=
    Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm .rfl
  rw [Measure.restrict_congr_set hae]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod .univ)]
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hd := (hasDerivAt_slice_left (hφ (t, x))).tendsto_slope_zero_left
  have hneg : Tendsto (fun m ↦ -τ m) atTop (𝓝[<] 0) := by
    simpa [Function.comp_def] using tendsto_neg_nhdsGT.comp hτ
  refine (hd.comp hneg).congr' ?_
  filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin hτ).eventually_lt_const ht] with m hm
  simp only [Function.comp_apply, smul_eq_mul, max_eq_left (sub_nonneg.2 hm.le), inv_neg,
    ← sub_eq_add_neg]
  ring

/-- The forward space quotients of a function at a point of differentiability. -/
private theorem tendsto_space_quotient {z : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ z)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) :
    Tendsto (fun m ↦ (φ (z + (0, h m)) - φ z) / h m) atTop (𝓝 (fderiv ℝ φ z (0, 1))) := by
  have hd := (hasDerivAt_slice_right (a := z.1) (t := z.2) hφ).tendsto_slope_zero_right
  refine (hd.comp hh).congr fun m ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, Prod.add_def, add_zero]
  ring

/-- The half-plane `t ≥ 0` carries the same restricted measure as `t > 0`. -/
private theorem restrict_Ici_prod_univ :
    (volume : Measure (ℝ × ℝ)).restrict (Ici 0 ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    restrict_Ioi_eq_restrict_Ici]

/-- An integral over the half-plane `t ≥ 0`, as an iterated integral. -/
private theorem setIntegral_Ici_prod_univ_eq {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ici 0 ×ˢ univ)) :
    ∫ z in Ici 0 ×ˢ univ, f z = ∫ t in Ioi 0, ∫ x, f (t, x) := by
  rw [IntegrableOn, restrict_Ici_prod_univ] at hf
  rw [restrict_Ici_prod_univ]
  exact integral_prod _ hf

/-- A partial derivative of a test function times an almost everywhere limit of bounded measurable
functions is integrable on `t ≥ 0`. -/
private theorem integrableOn_mul_fderiv_of_tendsto (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {w : ℕ → ℝ × ℝ → ℝ} {ω : ℝ × ℝ → ℝ} {C : ℝ} (hw : ∀ m, Measurable (w m))
    (hC : ∀ᶠ m in atTop, ∀ z, |w m z| ≤ C)
    (hwω : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ), Tendsto (w · z) atTop (𝓝 (ω z)))
    (v : ℝ × ℝ) : IntegrableOn (fun z ↦ fderiv ℝ φ z v * ω z) (Ici 0 ×ˢ univ) := by
  refine (((hφ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport (hφs.fderiv_apply ℝ v)).integrableOn.mul_bdd
      (c := C) (aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hw m).aestronglyMeasurable)
        hwω) ?_
  filter_upwards [hwω] with z hz
  exact le_of_tendsto hz.norm (hC.mono fun m hm ↦ hm z)

/-- The time and space quotients of a test function, for steps at most `1`, are bounded and vanish
outside a ball, uniformly in the steps. -/
private theorem exists_bound_quotients (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∃ L r : ℝ, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ (Ici 0 ×ˢ univ : Set (ℝ × ℝ)),
      (|(φ z - φ (max (z.1 - τ) 0, z.2)) / τ| ≤ L ∧ |(φ (z + (0, τ)) - φ z) / τ| ≤ L) ∧
      (r < ‖z‖ → (φ z - φ (max (z.1 - τ) 0, z.2)) / τ = 0 ∧ (φ (z + (0, τ)) - φ z) / τ = 0) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφs hφ one_ne_zero
  obtain ⟨r, hr⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  have hr' {z : ℝ × ℝ} (hz : r < ‖z‖) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz.not_ge (by simpa using hr h)
  refine ⟨L, r + 1, fun τ hτ z hz ↦ ?_⟩
  have hdt : dist z (max (z.1 - τ) 0, z.2) ≤ τ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have hz0 : 0 ≤ z.1 := hz.1
    refine max_le (abs_le.2 ⟨?_, ?_⟩) hτ.1.le
    · linarith [max_le (sub_le_self z.1 hτ.1.le) hz0, hτ.1]
    · linarith [le_max_left (z.1 - τ) 0]
  have hdx : dist (z + (0, τ)) z ≤ τ := by
    rw [dist_self_add_left, Prod.norm_mk, norm_zero, Real.norm_of_nonneg hτ.1.le,
      max_eq_right hτ.1.le]
  -- Two points at distance at most `τ` have values differing by at most `L τ`, and both lie
  -- outside the support when one is far from it.
  have hq {y y' : ℝ × ℝ} (hy : dist y y' ≤ τ) : |(φ y - φ y') / τ| ≤ L := by
    rw [abs_div, abs_of_pos hτ.1, div_le_iff₀ hτ.1]
    exact (hL.dist_le_mul y y').trans (by gcongr)
  have hq0 {y : ℝ × ℝ} (hy : dist z y ≤ τ) (hz : r + 1 < ‖z‖) : φ z = 0 ∧ φ y = 0 := by
    refine ⟨hr' (by linarith), hr' ?_⟩
    have := norm_le_norm_add_norm_sub' z y
    rw [← dist_eq_norm] at this
    linarith [hτ.2]
  refine ⟨⟨hq hdt, hq hdx⟩, fun hzr ↦ ⟨?_, ?_⟩⟩
  · rw [(hq0 hdt hzr).1, (hq0 hdt hzr).2, sub_zero, zero_div]
  · have := hq0 ((dist_comm _ _).trans_le hdx) hzr
    rw [this.1, this.2, sub_zero, zero_div]

/-- **The discrete weak form converges.** For grid functions `a m n` and `b m n` bounded uniformly
in the refinement `m`, the time level `n` and the cell, whose values in the cells of `(t, x)`
converge almost everywhere on `t ≥ 0` to `α` and `β`, and those of `a m 0` to `γ`, the left side of
the summation by parts converges to the weak form of `α`, `β` and `γ`. -/
private theorem tendsto_neg_inv_mul_setIntegral (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {a b : ℕ → ℕ → ℤ → ℝ} {h : ℕ → ℝ} {μ C : ℝ} {α β : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} (hμ : 0 < μ)
    (hh : Tendsto h atTop (𝓝[>] 0)) (ha : ∀ᶠ m in atTop, ∀ n j, |a m n j| ≤ C)
    (hb : ∀ᶠ m in atTop, ∀ n j, |b m n j| ≤ C)
    (haα : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ),
      Tendsto (fun m ↦ a m ⌊z.1 / (μ * h m)⌋₊ ⌊z.2 / h m⌋) atTop (𝓝 (α z)))
    (hbβ : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ),
      Tendsto (fun m ↦ b m ⌊z.1 / (μ * h m)⌋₊ ⌊z.2 / h m⌋) atTop (𝓝 (β z)))
    (haγ : ∀ᵐ x, Tendsto (fun m ↦ a m 0 ⌊x / h m⌋) atTop (𝓝 (γ x))) :
    Tendsto (fun m ↦ -(μ * h m)⁻¹ * ∫ z in Ici 0 ×ˢ univ, φ z *
        (a m (⌊z.1 / (μ * h m)⌋₊ + 1) ⌊z.2 / h m⌋ - a m ⌊z.1 / (μ * h m)⌋₊ ⌊z.2 / h m⌋ +
          μ * (b m ⌊z.1 / (μ * h m)⌋₊ ⌊z.2 / h m⌋ -
            b m ⌊z.1 / (μ * h m)⌋₊ (⌊z.2 / h m⌋ - 1)))) atTop
      (𝓝 ((∫ t in Ioi 0, ∫ x,
        (fderiv ℝ φ (t, x) (1, 0) * α (t, x) + fderiv ℝ φ (t, x) (0, 1) * β (t, x))) +
          ∫ x, φ (0, x) * γ x)) := by
  have hhpos : ∀ᶠ m in atTop, 0 < h m := hh.eventually eventually_mem_nhdsWithin
  have hτ : Tendsto (fun m ↦ μ * h m) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_nhds_of_tendsto_nhdsWithin hh).const_mul μ,
      hhpos.mono fun m hm ↦ mul_pos hμ hm⟩
  have ham (m : ℕ) := measurable_gridCell_apply (a m) (μ * h m) (h m)
  have hbm (m : ℕ) := measurable_gridCell_apply (b m) (μ * h m) (h m)
  obtain ⟨L, r, hLr⟩ := exists_bound_quotients hφ hφs
  have hτ1 : ∀ᶠ m in atTop, μ * h m ∈ Ioc (0 : ℝ) 1 := hτ.eventually (Ioc_mem_nhdsGT one_pos)
  have hh1 : ∀ᶠ m in atTop, h m ∈ Ioc (0 : ℝ) 1 := hh.eventually (Ioc_mem_nhdsGT one_pos)
  have hφm := hφ.continuous.measurable
  have hT := tendsto_setIntegral_mul_quotient ham (fun m ↦ (hφm.sub (hφm.comp
      (((measurable_fst.sub_const _).max measurable_const).prodMk measurable_snd))).div_const
        (μ * h m)) (ha.mono fun m hm z ↦ hm _ _) (hτ1.mono fun m hm z hz ↦ (hLr _ hm z hz).1.1)
    (hτ1.mono fun m hm z hz hzr ↦ ((hLr _ hm z hz).2 hzr).1) haα
    (tendsto_time_quotient (hφ.differentiable one_ne_zero) hτ)
  have hS := tendsto_setIntegral_mul_quotient hbm (fun m ↦ ((hφm.comp
      (measurable_add_const _)).sub hφm).div_const (h m)) (hb.mono fun m hm z ↦ hm _ _)
    (hh1.mono fun m hm z hz ↦ (hLr _ hm z hz).1.2)
    (hh1.mono fun m hm z hz hzr ↦ ((hLr _ hm z hz).2 hzr).2) hbβ
    (.of_forall fun z ↦ tendsto_space_quotient (hφ.differentiable one_ne_zero z) hh)
  -- the initial term
  have hφ0 : Integrable fun x ↦ φ (0, x) := (hφ.continuous.comp
    (by fun_prop)).integrable_of_hasCompactSupport (hφs.comp_prodMk_right 0)
  have h0 : Tendsto (fun m ↦ ∫ x, φ (0, x) * a m 0 ⌊x / h m⌋) atTop
      (𝓝 (∫ x, φ (0, x) * γ x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖φ (0, x)‖ * C)
      (.of_forall fun m ↦ hφ0.aestronglyMeasurable.mul ((measurable_of_countable
        (a m 0)).comp (measurable_id.div_const _).floor).aestronglyMeasurable)
      (ha.mono fun m hm ↦ .of_forall fun x ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hm _ _) (norm_nonneg _))) (hφ0.norm.mul_const _)
      (haγ.mono fun x hx ↦ hx.const_mul _)
  have i1 := integrableOn_mul_fderiv_of_tendsto hφ hφs ham (ha.mono fun m hm z ↦ hm _ _) haα (1, 0)
  have i2 := integrableOn_mul_fderiv_of_tendsto hφ hφs hbm (hb.mono fun m hm z ↦ hm _ _) hbβ (0, 1)
  have hfub := (setIntegral_Ici_prod_univ_eq (i1.add i2)).symm
  simp only [Pi.add_apply] at hfub
  rw [hfub, integral_add i1 i2]
  simp only [mul_comm (fderiv ℝ φ _ _)]
  refine ((hT.add hS).add h0).congr' ?_
  filter_upwards [hhpos, ha, hb] with m hm h1 h2
  exact (neg_inv_mul_setIntegral_eq hμ hm hφ.continuous hφs h1 h2).symm

end Limit

section Scheme

variable {ι : Type*} {l : Filter ι} {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ}
  {u₀ : ℝ → ℝ} {Δx : ι → ℝ} {u : ℝ → ℝ → ℝ} {I : Set ℝ}

/-- Convergence of the approximate solutions on the boxes `(0, T) × [-R, R]` is convergence in
`L¹_loc` of the plane of their extensions by `0` to `t < 0`. -/
private theorem tendsto_setLIntegral_indicator_sub
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    Tendsto (fun k ↦ ∫⁻ z in K,
      ‖(Ici 0 ×ˢ univ).indicator (Function.uncurry (schemeApprox p q F μ (Δx k) u₀)) z -
        (Ici 0 ×ˢ univ).indicator (Function.uncurry u) z‖ₑ) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim (R + 1) R)
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hsub : (Ici 0 ×ˢ univ) ∩ K ⊆ Ico 0 (R + 1) ×ˢ Icc (-R) R := by
    rintro ⟨t, x⟩ ⟨⟨ht, -⟩, hz⟩
    have := hR hz
    rw [mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at this
    exact ⟨⟨ht, by linarith⟩, this.2⟩
  have hm : AEMeasurable
      (fun z : ℝ × ℝ ↦ ‖schemeApprox p q F μ (Δx k) u₀ z.1 z.2 - u z.1 z.2‖ₑ)
      ((volume.restrict (Ioo 0 (R + 1))).prod (volume.restrict (Icc (-R) R))) :=
    ((measurable_uncurry_schemeApprox p q F μ (Δx k) u₀).aestronglyMeasurable.sub
      (hu.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ Ioo_subset_Ioi_self)
        Measure.restrict_le_self))).eNorm
  calc _ = ∫⁻ z in K, (Ici 0 ×ˢ univ).indicator
          (fun z ↦ ‖schemeApprox p q F μ (Δx k) u₀ z.1 z.2 - u z.1 z.2‖ₑ) z := by
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) <;> simp [hz, Function.uncurry_def]
    _ ≤ ∫⁻ z in Ico 0 (R + 1) ×ˢ Icc (-R) R,
          ‖schemeApprox p q F μ (Δx k) u₀ z.1 z.2 - u z.1 z.2‖ₑ := by
        rw [setLIntegral_indicator (measurableSet_Ici.prod .univ)]
        exact lintegral_mono_set hsub
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, lintegral_prod _ hm]

/-- A limit in `L¹_loc` of approximate solutions, extended by `0` to `t < 0`, is locally
integrable. -/
private theorem locallyIntegrable_indicator_of_tendsto [l.NeBot]
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) :
    LocallyIntegrable ((Ici 0 ×ˢ univ).indicator (Function.uncurry u)) := by
  have hH : MeasurableSet (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ici.prod .univ
  have hvm : AEStronglyMeasurable ((Ici 0 ×ˢ univ).indicator (Function.uncurry u)) :=
    (aestronglyMeasurable_indicator_iff hH).2 (by rwa [restrict_Ici_prod_univ])
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨k, hk⟩ := ((tendsto_setLIntegral_indicator_sub hu hlim hK).eventually_lt_const
    ENNReal.zero_lt_top).exists
  have h2 := ((locallyIntegrable_uncurry_schemeApprox p q F μ (Δx k) u₀
    (ν := volume)).indicator hH).integrableOn_isCompact hK
  have h1 : IntegrableOn _ K := ⟨h2.aestronglyMeasurable.sub hvm.restrict, hk⟩
  exact (h2.sub h1).congr (.of_forall fun z ↦ sub_sub_cancel _ _)

/-- Convergence in `L¹_loc` of the plane persists under translations that tend to `0`. -/
private theorem tendsto_setLIntegral_comp_add_sub {w : ι → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {c : ι → ℝ × ℝ} (hv : LocallyIntegrable v)
    (hlim : ∀ K, IsCompact K → Tendsto (fun i ↦ ∫⁻ z in K, ‖w i z - v z‖ₑ) l (𝓝 0))
    (hc : Tendsto c l (𝓝 0)) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    Tendsto (fun i ↦ ∫⁻ z in K, ‖w i (z + c i) - v z‖ₑ) l (𝓝 0) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- The ball `L` contains `K` and its translates by vectors of norm at most `1`.
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set L : Set (ℝ × ℝ) := Metric.closedBall 0 (R + 1)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hvL : MemLp (L.indicator v) 1 volume := memLp_one_iff_integrable.2
    ((hv.integrableOn_isCompact hL).integrable_indicator hL.measurableSet)
  have hsum := (hlim L hL).add ((hvL.tendsto_eLpNorm_comp_add_sub ENNReal.one_ne_top).comp hc)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc.norm.eventually_le_const (by simp : ‖(0 : ℝ × ℝ)‖ < 1)] with i hi
  have hm : AEStronglyMeasurable (fun z ↦ L.indicator v (z + c i) - L.indicator v z) :=
    (hvL.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume (c i))).sub hvL.aestronglyMeasurable
  calc ∫⁻ z in K, ‖w i (z + c i) - v z‖ₑ
      ≤ ∫⁻ z in (· + c i) ⁻¹' L ∩ L, ‖w i (z + c i) - v z‖ₑ :=
        lintegral_mono_set fun z hz ↦ ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans
          (add_le_add (mem_closedBall_zero_iff.1 (hR hz)) hi)),
          Metric.closedBall_subset_closedBall (by linarith) (hR hz)⟩
    _ ≤ ∫⁻ z in (· + c i) ⁻¹' L ∩ L, ‖w i (z + c i) - v (z + c i)‖ₑ +
          ‖L.indicator v (z + c i) - L.indicator v z‖ₑ := by
        refine setLIntegral_mono' ((measurable_add_const _ hL.measurableSet).inter
          hL.measurableSet) fun z hz ↦ ?_
        rw [indicator_of_mem (mem_preimage.1 hz.1), indicator_of_mem hz.2]
        exact eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ = (∫⁻ z in (· + c i) ⁻¹' L ∩ L, ‖w i (z + c i) - v (z + c i)‖ₑ) +
          ∫⁻ z in (· + c i) ⁻¹' L ∩ L, ‖L.indicator v (z + c i) - L.indicator v z‖ₑ :=
        lintegral_add_right' _ hm.eNorm.restrict
    _ ≤ (∫⁻ z in L, ‖w i z - v z‖ₑ) +
          eLpNorm (fun z ↦ L.indicator v (z + c i) - L.indicator v z) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm, ← (measurePreserving_add_right volume
          (c i)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
            (fun z ↦ ‖w i z - v z‖ₑ) L]
        exact add_le_add (lintegral_mono_set inter_subset_left) (setLIntegral_le_lintegral _ _)

/-- The vectors of the values of the approximate solution, extended by `0` to `t < 0`, at the
points of the stencil converge in `L¹_loc` to the constant vectors of the values of the limit. -/
private theorem tendsto_setLIntegral_stencil_sub (hΔx : Tendsto Δx l (𝓝 0))
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    Tendsto (fun k ↦ ∫⁻ z in K, ‖(fun i : Fin (p + q + 1) ↦
        (Ici 0 ×ˢ univ).indicator (Function.uncurry (schemeApprox p q F μ (Δx k) u₀))
          (z + (0, (i - p) * Δx k))) -
      fun _ ↦ (Ici 0 ×ˢ univ).indicator (Function.uncurry u) z‖ₑ) l (𝓝 0) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hv := locallyIntegrable_indicator_of_tendsto hu hlim
  have hc (i : Fin (p + q + 1)) : Tendsto (fun k ↦ ((0, (i - p) * Δx k) : ℝ × ℝ)) l (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds (hΔx.const_mul ((i : ℝ) - p))
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    tendsto_setLIntegral_comp_add_sub hv
      (fun K hK ↦ tendsto_setLIntegral_indicator_sub hu hlim hK) (hc i) hK
  rw [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ ?_
  have hm (i : Fin (p + q + 1)) : AEMeasurable (fun z ↦
      ‖(Ici 0 ×ˢ univ).indicator (Function.uncurry (schemeApprox p q F μ (Δx k) u₀))
        (z + (0, (i - p) * Δx k)) - (Ici 0 ×ˢ univ).indicator (Function.uncurry u) z‖ₑ)
      (volume.restrict K) :=
    ((((measurable_uncurry_schemeApprox p q F μ (Δx k) u₀).indicator
      (measurableSet_Ici.prod .univ)).comp (measurable_add_const _)).aestronglyMeasurable.sub
        hv.aestronglyMeasurable).eNorm.restrict
  rw [← lintegral_finsetSum' _ fun i _ ↦ hm i]
  refine lintegral_mono fun z ↦ ?_
  rw [← eDist_eq_eNorm_sub]
  refine edist_pi_le_iff.2 fun i ↦ ?_
  rw [eDist_eq_eNorm_sub]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun i : Fin (p + q + 1) ↦
    ‖(Ici 0 ×ˢ univ).indicator (Function.uncurry (schemeApprox p q F μ (Δx k) u₀))
      (z + (0, (i - p) * Δx k)) - (Ici 0 ×ˢ univ).indicator (Function.uncurry u) z‖ₑ)
    (Finset.mem_univ i)

/-- Along some sequence of mesh widths the approximate solutions, and their translates by the
offsets of the stencil, converge almost everywhere on `t ≥ 0`. -/
private theorem exists_seq_ae_tendsto_stencil [l.NeBot] [l.IsCountablyGenerated]
    (hΔx : Tendsto Δx l (𝓝 0))
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ),
      ∀ i : Fin (p + q + 1), Tendsto (fun m ↦ schemeApprox p q F μ (Δx (ns m)) u₀ z.1
        (z.2 + (i - p) * Δx (ns m))) atTop (𝓝 (u z.1 z.2)) := by
  have hH : MeasurableSet (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ici.prod .univ
  obtain ⟨ms, hms⟩ := l.exists_seq_tendsto
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub
    (fun m ↦ (Measurable.of_eval fun i : Fin (p + q + 1) ↦ ((measurable_uncurry_schemeApprox p q F
      μ (Δx (ms m)) u₀).indicator hH).comp
        (measurable_add_const (0, ((i : ℝ) - p) * Δx (ms m)))).aestronglyMeasurable)
    ((continuous_pi fun _ ↦ continuous_id).comp_aestronglyMeasurable
      (locallyIntegrable_indicator_of_tendsto hu hlim).aestronglyMeasurable)
    fun K hK ↦ (tendsto_setLIntegral_stencil_sub hΔx hu hlim hK).comp hms
  refine ⟨ms ∘ ns, hms.comp hns.tendsto_atTop, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hH] with z hz hzH i
  have h := tendsto_pi_nhds.1 hz i
  rw [id, indicator_of_mem hzH] at h
  refine h.congr fun m ↦ ?_
  have hmem : z + (0, (i - p) * Δx (ms (ns m))) ∈ (Ici 0 ×ˢ univ : Set (ℝ × ℝ)) := by
    simpa using hzH
  simp only [Function.comp_apply, indicator_of_mem hmem, Function.uncurry_def, Prod.fst_add,
    Prod.snd_add, add_zero]

/-- Every bound that all the computed values satisfy passes to the limit, in the form of
membership in a closure. -/
private theorem ae_mem_closure_of_tendsto_stencil {ns : ℕ → ι} (hns : Tendsto ns atTop l)
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I)
    (hst : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ), ∀ i : Fin (p + q + 1),
      Tendsto (fun m ↦ schemeApprox p q F μ (Δx (ns m)) u₀ z.1 (z.2 + (i - p) * Δx (ns m))) atTop
        (𝓝 (u z.1 z.2))) :
    ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ : Set (ℝ × ℝ)), u z.1 z.2 ∈ closure I := by
  filter_upwards [hst] with z hz
  refine mem_closure_of_tendsto (hz 0) ((hns.eventually hI).mono fun m hm ↦ ?_)
  rw [schemeApprox_def]
  exact hm _ _

/-- Where the approximate solutions converge at all the points of the stencil, the numerical fluxes
converge to the flux with which they are consistent. -/
private theorem ae_tendsto_numericalFlux {G : (Fin (p + q + 1) → ℝ) → ℝ} {g : ℝ → ℝ}
    (hG : ContinuousOn G (univ.pi fun _ ↦ closure I)) (hGg : IsConsistentFlux G g) {ns : ℕ → ι}
    (hns : Tendsto ns atTop l)
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I)
    (hst : ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ), ∀ i : Fin (p + q + 1),
      Tendsto (fun m ↦ schemeApprox p q F μ (Δx (ns m)) u₀ z.1 (z.2 + (i - p) * Δx (ns m))) atTop
        (𝓝 (u z.1 z.2))) :
    ∀ᵐ z ∂volume.restrict (Ici 0 ×ˢ univ : Set (ℝ × ℝ)), Tendsto (fun m ↦ numericalFlux p q G
      ((conservativeUpdate p q F μ)^[⌊z.1 / (μ * Δx (ns m))⌋₊] (cellAverage (Δx (ns m)) u₀))
        ⌊z.2 / Δx (ns m)⌋) atTop (𝓝 (g (u z.1 z.2))) := by
  filter_upwards [hst, ae_mem_closure_of_tendsto_stencil hns hI hst] with z hz hzI
  simp only [numericalFlux_def]
  rw [← isConsistentFlux_iff.1 hGg]
  refine (hG _ fun _ _ ↦ hzI).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_pi_nhds.2 fun i ↦ ?_, (hns.eventually hI).mono fun m hm i _ ↦
      subset_closure (hm _ _)⟩)
  refine (hz i).congr fun m ↦ ?_
  have := schemeApprox_add_intCast_mul (p := p) (q := q) (F := F) (μ := μ) (Δx := Δx (ns m)) u₀
    z.1 z.2 (i - p)
  push_cast at this
  rw [this]
  exact congrArg _ (by ring)

/-- The composition of a function continuous on the closure of the set of computed values with the
initial cell averages converges almost everywhere. -/
private theorem ae_tendsto_comp_cellAverage {η : ℝ → ℝ} (hη : ContinuousOn η (closure I))
    (hu₀ : LocallyIntegrable u₀ volume) (hΔx : Tendsto Δx l (𝓝[>] 0))
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I) :
    ∀ᵐ x, Tendsto (fun k ↦ η (cellAverage (Δx k) u₀ ⌊x / Δx k⌋)) l (𝓝 (η (u₀ x))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact .of_forall fun _ ↦ tendsto_bot
  filter_upwards [hu₀.ae_tendsto_finiteVolumeReconstruction_cellAverage] with x hx
  have hx' := hx.comp hΔx
  simp only [Function.comp_def, finiteVolumeReconstruction_def] at hx'
  have hmem : ∀ᶠ k in l, cellAverage (Δx k) u₀ ⌊x / Δx k⌋ ∈ I := hI.mono fun k hk ↦ hk 0 _
  exact (hη _ (mem_closure_of_tendsto hx' hmem)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hx', hmem.mono fun k hk ↦ subset_closure hk⟩)

/-- The entropy production of the scheme over one time step in the cell of `z = (t, x)`, for the
entropy `η` and the numerical entropy flux `G`. -/
private noncomputable def entropyProduction (p q : ℕ) (F G : (Fin (p + q + 1) → ℝ) → ℝ)
    (η : ℝ → ℝ) (μ h : ℝ) (u₀ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  η ((conservativeUpdate p q F μ)^[⌊z.1 / (μ * h)⌋₊ + 1] (cellAverage h u₀) ⌊z.2 / h⌋) -
      η ((conservativeUpdate p q F μ)^[⌊z.1 / (μ * h)⌋₊] (cellAverage h u₀) ⌊z.2 / h⌋) +
    μ * (numericalFlux p q G
        ((conservativeUpdate p q F μ)^[⌊z.1 / (μ * h)⌋₊] (cellAverage h u₀)) ⌊z.2 / h⌋ -
      numericalFlux p q G
        ((conservativeUpdate p q F μ)^[⌊z.1 / (μ * h)⌋₊] (cellAverage h u₀)) (⌊z.2 / h⌋ - 1))

/-- Along some sequence of mesh widths, the entropy production of the scheme, tested against `φ`
and divided by `-μ Δx`, converges to the weak entropy residual of the limit. -/
private theorem exists_seq_tendsto_weakForm [l.NeBot] [l.IsCountablyGenerated]
    {G : (Fin (p + q + 1) → ℝ) → ℝ} {η g : ℝ → ℝ} (hIb : Bornology.IsBounded I)
    (hη : ContinuousOn η (closure I)) (hG : ContinuousOn G (univ.pi fun _ ↦ closure I))
    (hGg : IsConsistentFlux G g) (hμ : 0 < μ) (hu₀ : LocallyIntegrable u₀ volume)
    (hΔx : Tendsto Δx l (𝓝[>] 0))
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I)
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ Tendsto (fun m ↦ -(μ * Δx (ns m))⁻¹ *
        ∫ z in Ici 0 ×ˢ univ, φ z * entropyProduction p q F G η μ (Δx (ns m)) u₀ z) atTop
      (𝓝 ((∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * η (u t x) +
        fderiv ℝ φ (t, x) (0, 1) * g (u t x))) + ∫ x, φ (0, x) * η (u₀ x))) := by
  have hcpt : IsCompact (closure I) := hIb.isCompact_closure
  obtain ⟨C₁, hC₁⟩ := hcpt.exists_bound_of_continuousOn hη
  obtain ⟨C₂, hC₂⟩ := (isCompact_univ_pi fun _ ↦ hcpt).exists_bound_of_continuousOn hG
  obtain ⟨ns, hns, hst⟩ :=
    exists_seq_ae_tendsto_stencil (tendsto_nhds_of_tendsto_nhdsWithin hΔx) hu hlim
  -- The entropy is itself a consistent flux, which reads off one value of the stencil.
  have hηG : ContinuousOn (fun w : Fin (p + q + 1) → ℝ ↦ η (w ⟨p, by lia⟩))
      (univ.pi fun _ ↦ closure I) :=
    hη.comp (continuous_apply _).continuousOn fun w hw ↦ hw _ (mem_univ _)
  have hcons : IsConsistentFlux (fun w : Fin (p + q + 1) → ℝ ↦ η (w ⟨p, by lia⟩)) η :=
    isConsistentFlux_iff.2 fun _ ↦ rfl
  have hlimη := ae_tendsto_numericalFlux hηG hcons hns hI hst
  simp only [numericalFlux_def, sub_add_cancel] at hlimη
  refine ⟨ns, hns, ?_⟩
  simp only [entropyProduction]
  exact tendsto_neg_inv_mul_setIntegral (C := max C₁ C₂)
    (a := fun m n j ↦ η ((conservativeUpdate p q F μ)^[n] (cellAverage (Δx (ns m)) u₀) j))
    (b := fun m n j ↦ numericalFlux p q G
      ((conservativeUpdate p q F μ)^[n] (cellAverage (Δx (ns m)) u₀)) j)
    (α := fun z ↦ η (u z.1 z.2)) (β := fun z ↦ g (u z.1 z.2)) (γ := fun x ↦ η (u₀ x))
    hφ hφs hμ (hΔx.comp hns)
    ((hns.eventually hI).mono fun m hm n j ↦
      (hC₁ _ (subset_closure (hm n j))).trans (le_max_left _ _))
    ((hns.eventually hI).mono fun m hm n j ↦ by
      rw [numericalFlux_def]
      exact (hC₂ _ fun i _ ↦ subset_closure (hm n _)).trans (le_max_right _ _))
    hlimη (ae_tendsto_numericalFlux hG hGg hns hI hst)
    ((ae_tendsto_comp_cellAverage hη hu₀ hΔx hI).mono fun x hx ↦ hx.comp hns)

/-- The hypotheses of the limit theorems along a filter `l` hold along a countably generated filter
that is coarser than `l`, since they are countably many convergence statements. -/
private theorem exists_isCountablyGenerated_tendsto (hΔx : Tendsto Δx l (𝓝[>] 0))
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I)
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) :
    ∃ l' : Filter ι, l ≤ l' ∧ l'.IsCountablyGenerated ∧ Tendsto Δx l' (𝓝[>] 0) ∧
      (∀ᶠ k in l', ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I) ∧
      ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
        ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l' (𝓝 0) := by
  set J : ℝ → ℝ → ι → ℝ≥0∞ := fun T R k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
    ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ
  refine ⟨comap Δx (𝓝[>] 0) ⊓
      𝓟 {k | ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I} ⊓
      ⨅ n : ℕ, comap (J n n) (𝓝 0),
    le_inf (le_inf hΔx.le_comap (le_principal_iff.2 hI)) (le_iInf fun n ↦ (hlim n n).le_comap),
    inferInstance, tendsto_comap.mono_left (inf_le_left.trans inf_le_left),
    mem_inf_of_left (mem_inf_of_right (mem_principal_self _)), fun T R ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max T R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ n))) (fun _ ↦ zero_le) fun k ↦ ?_
  refine (lintegral_mono_set (Ioo_subset_Ioo_right ((le_max_left _ _).trans hn))).trans
    (lintegral_mono fun t ↦ lintegral_mono_set ?_)
  have hRn := (le_max_right T R).trans hn
  exact Icc_subset_Icc (neg_le_neg hRn) hRn

end Scheme

section Theorems

variable {ι : Type*} {l : Filter ι} [l.NeBot] {p q : ℕ}
  {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ} {u₀ : ℝ → ℝ} {Δx : ι → ℝ} {u : ℝ → ℝ → ℝ}

/-- **The Lax–Wendroff theorem, entropy version.** Let `μ > 0`, let `u₀` be locally integrable, and
let the mesh widths `Δx k` tend to `0⁺`. Suppose that eventually all values computed by the
conservative scheme with flux `F` from the cell averages of `u₀` lie in a bounded set `I`, and that
on data with values in `I` the scheme satisfies the discrete entropy inequality
`η (v_j^{n+1}) ≤ η (v_j^n) - μ (G_{j+1/2} - G_{j-1/2})`, where `η` is continuous on the closure of
`I` and the numerical entropy flux `G` is consistent with `qf` and continuous on the stencil values
in the closure of `I`. If the approximate solutions converge to a measurable `u` in
`L¹((0, T) × [-R, R])` for all `T` and `R`, then `u` with datum `u₀` satisfies the entropy
inequality for `(η, qf)`.

No regularity or consistency of `F` is needed, since `F` enters through the discrete entropy
inequality only. -/
theorem isEntropyAdmissible_of_tendsto_schemeApprox {G : (Fin (p + q + 1) → ℝ) → ℝ}
    {η qf : ℝ → ℝ} {I : Set ℝ}
    (hIb : Bornology.IsBounded I) (hη : ContinuousOn η (closure I))
    (hG : ContinuousOn G (univ.pi fun _ ↦ closure I)) (hGcons : IsConsistentFlux G qf)
    (hμ : 0 < μ)
    (hent : ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → ∀ j, η (conservativeUpdate p q F μ v j) ≤
      η (v j) - μ * (numericalFlux p q G v j - numericalFlux p q G v (j - 1)))
    (hu₀ : LocallyIntegrable u₀ volume) (hΔx : Tendsto Δx l (𝓝[>] 0))
    (hI : ∀ᶠ k in l, ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ I)
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) :
    IsEntropyAdmissible η qf u₀ u := by
  obtain ⟨l', hl, _, hΔx, hI, hlim⟩ := exists_isCountablyGenerated_tendsto hΔx hI hlim
  have : l'.NeBot := .mono ‹_› hl
  refine isEntropyAdmissible_iff.2 fun φ hφ hφs hφ0 ↦ ?_
  obtain ⟨ns, hns, h⟩ :=
    exists_seq_tendsto_weakForm hIb hη hG hGcons hμ hu₀ hΔx hI hu hlim hφ hφs
  refine ge_of_tendsto h ?_
  filter_upwards [hns.eventually hI, (hΔx.comp hns).eventually eventually_mem_nhdsWithin]
    with m hm hpos
  rw [neg_mul, ← mul_neg, ← integral_neg]
  refine mul_nonneg (inv_nonneg.2 (mul_pos hμ hpos).le) (integral_nonneg fun z ↦ ?_)
  have hstep := hent _ (hm ⌊z.1 / (μ * Δx (ns m))⌋₊) ⌊z.2 / Δx (ns m)⌋
  rw [← mul_neg]
  refine mul_nonneg (hφ0 z) ?_
  rw [entropyProduction, Function.iterate_succ_apply']
  linarith

/-- **The Lax–Wendroff theorem.** Let the numerical flux `F` be continuous and consistent with `f`,
let `μ > 0`, let `u₀` be locally integrable, and let the mesh widths `Δx k` tend to `0⁺`. If the
approximate solutions of the conservative scheme started from the cell averages of `u₀` are
eventually bounded by one constant for `t ≥ 0`, and converge to a measurable `u` in
`L¹((0, T) × [-R, R])` for all `T` and `R`, then `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with
datum `u₀`. No bound on the total variation is assumed. -/
theorem isWeakConservationLaw_of_tendsto_schemeApprox {f : ℝ → ℝ} (hF : Continuous F)
    (hcons : IsConsistentFlux F f) (hμ : 0 < μ) (hu₀ : LocallyIntegrable u₀ volume)
    (hΔx : Tendsto Δx l (𝓝[>] 0)) {C : ℝ}
    (hbd : ∀ᶠ k in l, ∀ t x, 0 ≤ t → |schemeApprox p q F μ (Δx k) u₀ t x| ≤ C)
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume))
    (hlim : ∀ T R : ℝ, Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ∫⁻ x in Icc (-R) R,
      ‖schemeApprox p q F μ (Δx k) u₀ t x - u t x‖ₑ) l (𝓝 0)) :
    IsWeakConservationLaw f u₀ u := by
  have hI : ∀ᶠ k in l, ∀ n j,
      (conservativeUpdate p q F μ)^[n] (cellAverage (Δx k) u₀) j ∈ Icc (-C) C := by
    filter_upwards [hbd, hΔx.eventually eventually_mem_nhdsWithin] with k hk hpos
    exact (forall_schemeApprox_mem_iff (mul_pos hμ hpos).le).1 fun t x ht ↦ abs_le.1 (hk t x ht)
  obtain ⟨l', hl, _, hΔx, hI, hlim⟩ := exists_isCountablyGenerated_tendsto hΔx hI hlim
  have : l'.NeBot := .mono ‹_› hl
  refine isWeakConservationLaw_iff.2 ⟨hu₀, hu, ⟨C, ?_⟩, fun φ hφ hφs ↦ ?_⟩
  · obtain ⟨ns, hns, hst⟩ :=
      exists_seq_ae_tendsto_stencil (tendsto_nhds_of_tendsto_nhdsWithin hΔx) hu hlim
    have h := ae_mem_closure_of_tendsto_stencil hns hI hst
    rw [isClosed_Icc.closure_eq, restrict_Ici_prod_univ] at h
    exact h.mono fun z hz ↦ abs_le.2 hz
  · obtain ⟨ns, -, h⟩ := exists_seq_tendsto_weakForm (η := fun v ↦ v) (Metric.isBounded_Icc _ _)
      continuousOn_id hF.continuousOn hcons hμ hu₀ hΔx hI hu hlim hφ hφs
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun m ↦ ?_)
    simp [entropyProduction, Function.iterate_succ_apply', conservativeUpdate_def]

end Theorems

end TauCeti
