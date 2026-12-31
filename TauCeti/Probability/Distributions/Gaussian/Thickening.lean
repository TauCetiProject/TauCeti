/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Order.Interval.Set.Disjoint
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntervalShift
import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Gaussian measure of thickenings on the line

Write `γ = gaussianReal 0 1` for the standard Gaussian measure on `ℝ` and `Φ` for its distribution
function. The **Borell–Sudakov–Tsirelson inequality** on the line says that half-lines have the
least Gaussian measure after enlargement: if `A ⊆ ℝ` is any set, `a` is real with
`Φ(a) ≤ γ(A)` and `r > 0`, then the open `r`-thickening of `A` satisfies

`γ(A + (-r, r)) ≥ Φ(a + r)`

(`TauCeti.Probability.ofReal_cdf_add_le_gaussianReal_thickening`). For a set that is not
measurable, `γ(A)` is its outer measure. The closed `r`-thickening satisfies the same bound for
every real `r` (`TauCeti.Probability.ofReal_cdf_add_le_gaussianReal_cthickening`), and the half-line
`(-∞, a)` attains equality (`TauCeti.Probability.gaussianReal_thickening_Iio`).

## Proof

Replace `A` by its closure, which has the same open thickenings, and approximate it from inside by a
compact set `K` and then `K` by a finite set `S` whose closed `ε`-thickening contains `K`. For a
finite set `S` let `G(t) = γ(S + [-t, t])`. At time `t ≥ 0`, the set `S + [-t, t]` is a finite
union of pairwise disjoint closed intervals `[a_q, b_q]`
(`Finset.exists_pairwiseDisjoint_Icc_and_biUnion_Icc_eq`).
For small `h > 0` the enlarged intervals `(a_q - h, b_q + h)` stay pairwise disjoint and lie in
`S + [-(t + h), t + h]`, so the right lower Dini derivative of `G` at `t` is at least
`∑_q (φ(a_q) + φ(b_q))`. This is at least `∑_q I(γ[a_q, b_q]) ≥ I(G(t))`, by the interval
inequality `I(Φ(b) - Φ(a)) < φ(a) + φ(b)` and subadditivity of the Gaussian isoperimetric function
`I = φ ∘ Φ⁻¹`. As `I(Φ(x)) = φ(x)`, a fencing argument compares `G` with `t ↦ Φ(a + t)`, whose
derivative is the critical speed.

## References

* C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975), 207–216,
  Theorem 3.1.
* V. N. Sudakov, B. S. Tsirelson, *Extremal properties of half-spaces for spherically invariant
  measures*, Zap. Nauchn. Sem. LOMI 41 (1974), 14–24, Theorem 1.
* M. Ledoux, *Concentration of measure and logarithmic Sobolev inequalities*, Séminaire de
  Probabilités XXXIII, Lecture Notes in Math. 1709 (1999), 120–216, inequality (1.5).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped ENNReal

namespace TauCeti.Probability

/-- The closed `t`-thickening of a finite set `S` is a finite union of pairwise disjoint nonempty
closed intervals. -/
private theorem exists_pairwiseDisjoint_Icc_eq_cthickening (S : Finset ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Q : Finset (ℝ × ℝ), (∀ q ∈ Q, q.1 ≤ q.2) ∧
      (Q : Set (ℝ × ℝ)).PairwiseDisjoint (fun q => Icc q.1 q.2) ∧
      cthickening t (S : Set ℝ) = ⋃ q ∈ Q, Icc q.1 q.2 := by
  obtain ⟨Q, hQle, hQd, hQU⟩ :=
    Finset.exists_pairwiseDisjoint_Icc_and_biUnion_Icc_eq (S.image fun x => (x - t, x + t))
  refine ⟨Q, hQle, hQd, ?_⟩
  rw [hQU, Finset.set_biUnion_finset_image, cthickening_eq_biUnion_closedBall _ ht,
    S.finite_toSet.isClosed.closure_eq]
  simp only [Real.closedBall_eq_Icc, Finset.mem_coe]

/-- Growing the radius of the closed thickening of a finite set `S` from `t` to `t'` adds at most
`2 |S| K (t' - t)` to its standard Gaussian mass, where `K` is a Lipschitz constant of `Φ`. -/
private theorem measureReal_cthickening_le_add (S : Finset ℝ) {K : NNReal}
    (hK : LipschitzWith K (cdf (gaussianReal 0 1))) {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') :
    (gaussianReal 0 1).real (cthickening t' (S : Set ℝ)) ≤
      (gaussianReal 0 1).real (cthickening t (S : Set ℝ)) + 2 * S.card * K * (t' - t) := by
  -- An interval `[u, v]` has Gaussian mass at most `K (v - u)`.
  have hIcc : ∀ u v, u ≤ v → (gaussianReal 0 1).real (Icc u v) ≤ K * (v - u) := fun u v huv => by
    rw [measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero huv Ioo_subset_Icc_self subset_rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
    have := hK.dist_le_mul v u
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 huv)] at this
    exact (le_abs_self _).trans this
  -- Each interval `[x - t', x + t']` adds at most `[x - t', x - t]` and `[x + t, x + t']`.
  have hsub : cthickening t' (S : Set ℝ) ⊆ cthickening t (S : Set ℝ) ∪
      ⋃ x ∈ S, (Icc (x - t') (x - t) ∪ Icc (x + t) (x + t')) := by
    rw [cthickening_eq_biUnion_closedBall _ (ht.trans htt'), cthickening_eq_biUnion_closedBall _ ht,
      S.finite_toSet.isClosed.closure_eq]
    simp only [subset_def, mem_union, mem_iUnion₂, Real.closedBall_eq_Icc, mem_Icc, Finset.mem_coe]
    rintro y ⟨x, hx, h₁, h₂⟩
    by_cases hl : y < x - t
    · exact Or.inr ⟨x, hx, Or.inl ⟨h₁, hl.le⟩⟩
    by_cases hr : x + t < y
    · exact Or.inr ⟨x, hx, Or.inr ⟨hr.le, h₂⟩⟩
    exact Or.inl ⟨x, hx, not_lt.1 hl, not_lt.1 hr⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have : ∀ x ∈ S, (gaussianReal 0 1).real (Icc (x - t') (x - t) ∪ Icc (x + t) (x + t')) ≤
      2 * K * (t' - t) := fun x _ => by
    refine (measureReal_union_le _ _).trans ?_
    have h₁ := hIcc (x - t') (x - t) (by linarith)
    have h₂ := hIcc (x + t) (x + t') (by linarith)
    linarith
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The standard Gaussian mass of the closed `t`-thickening of a finite set `S` is Lipschitz in
`t ≥ 0`, hence continuous there. -/
private theorem continuousOn_measureReal_cthickening (S : Finset ℝ) :
    ContinuousOn (fun t => (gaussianReal 0 1).real (cthickening t (S : Set ℝ))) (Ici 0) := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (cdf (gaussianReal 0 1)) :=
    ⟨_, lipschitzWith_cdf_gaussianReal 0 one_ne_zero⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := 2 * S.card * K) fun t ht t' ht' => ?_).continuousOn
  wlog htt' : t ≤ t' generalizing t t'
  · rw [dist_comm, dist_comm t]
    exact this t' ht' t ht (le_of_not_ge htt')
  have hmono := measureReal_mono (μ := gaussianReal 0 1) (cthickening_mono htt' (S : Set ℝ))
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 htt')]
  have := measureReal_cthickening_le_add S hK ht htt'
  push_cast
  linarith

/-- If finitely many nonempty closed intervals `[a_q, b_q]` are pairwise disjoint, then for small
`h > 0` the `h`-thickening of their union has standard Gaussian mass at least
`∑_q (Φ(b_q + h) - Φ(a_q - h))`, since the enlarged intervals `(a_q - h, b_q + h)` stay pairwise
disjoint. -/
private theorem exists_pos_sum_cdf_sub_le_measureReal_thickening {Q : Finset (ℝ × ℝ)}
    (hQle : ∀ q ∈ Q, q.1 ≤ q.2) (hQd : (Q : Set (ℝ × ℝ)).PairwiseDisjoint fun q => Icc q.1 q.2) :
    ∃ δ > 0, ∀ h ∈ Ioo 0 δ,
      ∑ q ∈ Q, (cdf (gaussianReal 0 1) (q.2 + h) - cdf (gaussianReal 0 1) (q.1 - h)) ≤
        (gaussianReal 0 1).real (thickening h (⋃ q ∈ Q, Icc q.1 q.2)) := by
  obtain ⟨δ, hδ, hδd⟩ := TauCeti.exists_thickenings_pairwiseDisjoint
    (fun q : Q => Icc q.val.1 q.val.2) (fun _ => isCompact_Icc)
    fun q q' hqq' => hQd q.property q'.property (Subtype.coe_ne_coe.2 hqq')
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hI : ∀ q ∈ Q, thickening h (Icc q.1 q.2) = Ioo (q.1 - h) (q.2 + h) :=
    fun q hq => Real.thickening_Icc hh.1 (hQle q hq)
  have hdisj : (Q : Set (ℝ × ℝ)).PairwiseDisjoint (fun q => Ioo (q.1 - h) (q.2 + h)) := by
    intro q hq q' hq' hqq'
    rw [Function.onFun, ← hI q hq, ← hI q' hq']
    exact (hδd (i := ⟨q, hq⟩) (j := ⟨q', hq'⟩) fun h => hqq' (congrArg Subtype.val h)).mono
      (thickening_mono hh.2.le _) (thickening_mono hh.2.le _)
  calc ∑ q ∈ Q, (cdf (gaussianReal 0 1) (q.2 + h) - cdf (gaussianReal 0 1) (q.1 - h))
        = (gaussianReal 0 1).real (⋃ q ∈ Q, Ioo (q.1 - h) (q.2 + h)) := by
        rw [measureReal_biUnion_finset hdisj fun _ _ => measurableSet_Ioo]
        exact Finset.sum_congr rfl fun q hq => by
          simpa using (measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
            (by linarith [hQle q hq, hh.1]) subset_rfl Ioo_subset_Icc_self).symm
    _ ≤ (gaussianReal 0 1).real (thickening h (⋃ q ∈ Q, Icc q.1 q.2)) :=
        measureReal_mono (iUnion₂_subset fun q hq => hI q hq ▸ thickening_subset_of_subset h
          (subset_biUnion_of_mem (u := fun q : ℝ × ℝ => Icc q.1 q.2) hq))

/-- **Right lower Dini bound.** For a finite set `S` and `t ≥ 0`, the right difference quotients of
`G(s) = γ(S + [-s, s])` at `t` are eventually larger than any number below `I(G(t))`, where `I` is
the Gaussian isoperimetric function. -/
private theorem eventually_lt_slope_measureReal_cthickening (S : Finset ℝ) {t r : ℝ} (ht : 0 ≤ t)
    (hr : r < gaussianIsoperimetricProfile
      ((gaussianReal 0 1).real (cthickening t (S : Set ℝ)))) :
    ∀ᶠ z in 𝓝[>] t,
      r < slope (fun s => (gaussianReal 0 1).real (cthickening s (S : Set ℝ))) t z := by
  set Φ := cdf (gaussianReal 0 1)
  set G := fun s => (gaussianReal 0 1).real (cthickening s (S : Set ℝ))
  -- Write `S + [-t, t]` as a finite union of pairwise disjoint nonempty closed intervals.
  obtain ⟨Q, hQle, hQd, hC⟩ := exists_pairwiseDisjoint_Icc_eq_cthickening S ht
  have hG : G t = ∑ q ∈ Q, (Φ q.2 - Φ q.1) := by
    simp only [G, hC]
    rw [measureReal_biUnion_finset hQd fun _ _ => measurableSet_Icc]
    exact Finset.sum_congr rfl fun q hq => by
      simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (hQle q hq)
        Ioo_subset_Icc_self subset_rfl
  -- The lower barrier `Ψ(z) = ∑_q γ(a_q - (z - t), b_q + (z - t))` has derivative
  -- `∑_q (φ(a_q) + φ(b_q)) ≥ I(G(t))` at `t`.
  set Ψ : ℝ → ℝ := fun z => ∑ q ∈ Q, (Φ (q.2 + (z - t)) - Φ (q.1 - (z - t)))
  have hΨt : Ψ t = G t := by simp [Ψ, hG]
  have hΨ : HasDerivAt Ψ (∑ q ∈ Q, (gaussianPDFReal 0 1 q.2 + gaussianPDFReal 0 1 q.1)) t := by
    refine HasDerivAt.fun_sum fun q _ => ?_
    have h₂ := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q.2 + (t - t))).comp t
      (((hasDerivAt_id t).sub_const t).const_add q.2)
    have h₁ := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q.1 - (t - t))).comp t
      (((hasDerivAt_id t).sub_const t).const_sub q.1)
    convert h₂.sub h₁ using 1
    · funext z
      simp [Φ]
    · simp
  have hL : gaussianIsoperimetricProfile (G t) ≤
      ∑ q ∈ Q, (gaussianPDFReal 0 1 q.2 + gaussianPDFReal 0 1 q.1) := by
    rw [hG]
    refine (gaussianIsoperimetricProfile_sum_le Q fun q hq =>
      sub_nonneg.2 (monotone_cdf _ (hQle q hq))).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [add_comm]
    exact (gaussianIsoperimetricProfile_cdf_sub_cdf_lt q.1 q.2).le
  -- For `0 < z - t < δ` the enlarged intervals lie in `S + [-z, z]`, so `Ψ(z) ≤ G(z)`.
  obtain ⟨δ, hδ, hδΨ⟩ := exists_pos_sum_cdf_sub_le_measureReal_thickening hQle hQd
  have hlow : ∀ z ∈ Ioo t (t + δ), Ψ z ≤ G z := fun z hz => by
    have hh : 0 < z - t := sub_pos.2 hz.1
    refine (hδΨ (z - t) ⟨hh, by linarith [hz.2]⟩).trans (measureReal_mono ?_)
    rw [← hC, thickening_cthickening hh ht, sub_add_cancel]
    exact thickening_subset_cthickening _ _
  have hslope : ∀ᶠ z in 𝓝[>] t, r < slope Ψ t z :=
    ((hasDerivAt_iff_tendsto_slope.1 hΨ).mono_left
      (nhdsWithin_mono _ fun _ hz => ne_of_gt hz)).eventually (lt_mem_nhds (hr.trans_le hL))
  filter_upwards [hslope, Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with z hz hzδ
  refine hz.trans_le ?_
  rw [slope_def_field, slope_def_field, hΨt]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hlow z hzδ) _) (sub_pos.2 hzδ.1).le

/-- **Borell–Sudakov–Tsirelson for finite sets.** If `S` is finite, `0 ≤ t₀ ≤ t₁` and
`Φ(a) ≤ γ(S + [-t₀, t₀])`, then `Φ(a + (t₁ - t₀)) ≤ γ(S + [-t₁, t₁])`. -/
private theorem cdf_add_le_measureReal_cthickening (S : Finset ℝ) {a t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀)
    (h₀₁ : t₀ ≤ t₁) (ha : cdf (gaussianReal 0 1) a ≤ (gaussianReal 0 1).real (cthickening t₀ S)) :
    cdf (gaussianReal 0 1) (a + (t₁ - t₀)) ≤ (gaussianReal 0 1).real (cthickening t₁ S) := by
  set Φ := cdf (gaussianReal 0 1)
  set G := fun s => (gaussianReal 0 1).real (cthickening s (S : Set ℝ))
  have hΦ : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  -- Fence `-G` from above by `-Φ(a + (1 - ε)(· - t₀))`, which moves at the strictly subcritical
  -- speed `(1 - ε) φ`.
  have key : ∀ ε ∈ Ioo (0 : ℝ) 1, Φ (a + (1 - ε) * (t₁ - t₀)) ≤ G t₁ := by
    intro ε hε
    have hB' : ∀ x, HasDerivAt (fun s => -Φ (a + (1 - ε) * (s - t₀)))
        (-(gaussianPDFReal 0 1 (a + (1 - ε) * (x - t₀)) * (1 - ε))) x := fun x => by
      have := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a + (1 - ε) * (x - t₀))).comp x
        ((((hasDerivAt_id x).sub_const t₀).const_mul (1 - ε)).const_add a)).neg
      convert this using 1
      · funext s
        simp [Φ]
      · simp
    have := image_le_of_liminf_slope_right_lt_deriv_boundary (f := fun s => -G s)
      (f' := fun s => -gaussianIsoperimetricProfile (G s)) (a := t₀) (b := t₁)
      (((continuousOn_measureReal_cthickening S).mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.2 h₀))).neg)
      (fun x hx r hr => (eventually_lt_slope_measureReal_cthickening S (h₀.trans hx.1)
        (r := -r) (by linarith)).frequently.mono fun z hz => by rw [slope_neg]; linarith)
      (by simpa using ha) hB' (fun x _ hx => by
        have hx' : G x = Φ (a + (1 - ε) * (x - t₀)) := neg_inj.1 hx
        rw [hx', gaussianIsoperimetricProfile_cdf]
        have := gaussianPDFReal_pos 0 1 (a + (1 - ε) * (x - t₀)) one_ne_zero
        nlinarith [hε.1])
      (right_mem_Icc.2 h₀₁)
    exact neg_le_neg_iff.1 this
  have hlim : Tendsto (fun ε => Φ (a + (1 - ε) * (t₁ - t₀))) (𝓝[>] 0)
      (𝓝 (Φ (a + (t₁ - t₀)))) := by
    have : Continuous fun ε : ℝ => Φ (a + (1 - ε) * (t₁ - t₀)) := hΦ.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) key)

/-- **The Borell–Sudakov–Tsirelson inequality on the line.** Let `γ` be the standard Gaussian
measure on `ℝ` and `Φ` its distribution function. If `A ⊆ ℝ` is any set and `a` is real with
`Φ(a) ≤ γ(A)`, then for every `r > 0` the open `r`-thickening of `A` has Gaussian measure at least
`Φ(a + r)`. For a non-measurable `A`, `γ(A)` is its outer measure. -/
theorem ofReal_cdf_add_le_gaussianReal_thickening {A : Set ℝ} {a r : ℝ}
    (hA : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ gaussianReal 0 1 A) (hr : 0 < r) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤ gaussianReal 0 1 (thickening r A) := by
  set Φ := cdf (gaussianReal 0 1)
  have hΦ : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  -- For `0 < ε < r / 2`, approximate `closure A` from inside by a compact set and that by a finite
  -- `ε`-net, and apply the finite case from radius `ε` to radius `r - ε`.
  have key : ∀ ε ∈ Ioo 0 (r / 2), Φ (a + r - 3 * ε) ≤ (gaussianReal 0 1).real (thickening r A) := by
    intro ε hε
    have hC : ENNReal.ofReal (Φ (a - ε)) < gaussianReal 0 1 (closure A) :=
      ((ENNReal.ofReal_lt_ofReal_iff (cdf_gaussianReal_pos 0 one_ne_zero a)).2
        (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith [hε.1]))).trans_le
        (hA.trans (measure_mono subset_closure))
    obtain ⟨K, hKC, hK, hKμ⟩ :=
      isClosed_closure.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hC
    obtain ⟨S, hSK, hSfin, hKS⟩ := hK.finite_cover_balls hε.1
    lift S to Finset ℝ using hSfin
    have h₁ : Φ (a - ε) ≤ (gaussianReal 0 1).real (cthickening ε (S : Set ℝ)) := by
      have hsub : K ⊆ cthickening ε (S : Set ℝ) :=
        hKS.trans ((thickening_eq_biUnion_ball (X := ℝ)).symm.subset.trans
          (thickening_subset_cthickening _ _))
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact hKμ.le.trans (measure_mono hsub)
    have h₂ := cdf_add_le_measureReal_cthickening S hε.1.le (by linarith [hε.2] : ε ≤ r - ε) h₁
    calc Φ (a + r - 3 * ε) = Φ (a - ε + (r - ε - ε)) := by ring_nf
      _ ≤ (gaussianReal 0 1).real (cthickening (r - ε) (S : Set ℝ)) := h₂
      _ ≤ (gaussianReal 0 1).real (thickening r A) := by
        refine measureReal_mono ((cthickening_subset_thickening' hr (by linarith [hε.1]) _).trans
          ((thickening_subset_of_subset r (hSK.trans hKC)).trans thickening_closure.subset))
  have hlim : Tendsto (fun ε => Φ (a + r - 3 * ε)) (𝓝[>] 0) (𝓝 (Φ (a + r))) := by
    have : Continuous fun ε : ℝ => Φ (a + r - 3 * ε) := hΦ.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal
    (le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT (half_pos hr)) key))

/-- **The Borell–Sudakov–Tsirelson inequality on the line, closed form.** If `A ⊆ ℝ` and `a` is
real with `Φ(a) ≤ γ(A)`, then for every real `r` the closed `r`-thickening of `A` has standard
Gaussian measure at least `Φ(a + r)`. For `r ≤ 0` the closed thickening is the closure of `A`. -/
theorem ofReal_cdf_add_le_gaussianReal_cthickening {A : Set ℝ} {a : ℝ}
    (hA : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ gaussianReal 0 1 A) (r : ℝ) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤ gaussianReal 0 1 (cthickening r A) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [cthickening_of_nonpos hr]
    exact (ENNReal.ofReal_le_ofReal (monotone_cdf _ (by linarith))).trans
      (hA.trans (measure_mono subset_closure))
  · exact (ofReal_cdf_add_le_gaussianReal_thickening hA hr).trans
      (measure_mono (thickening_subset_cthickening r A))

/-- Half-lines are extremal in the Borell–Sudakov–Tsirelson inequality on the line: for `r > 0`
the open `r`-thickening of `(-∞, a)` is `(-∞, a + r)`, of standard Gaussian measure `Φ(a + r)`,
while `(-∞, a)` itself has measure `Φ(a)`. -/
theorem gaussianReal_thickening_Iio (a : ℝ) {r : ℝ} (hr : 0 < r) :
    gaussianReal 0 1 (thickening r (Iio a)) = ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) := by
  have hT : thickening r (Iio a) = Iio (a + r) := by
    ext x
    simp only [mem_thickening_iff, mem_Iio, Real.dist_eq, abs_sub_lt_iff]
    refine ⟨fun ⟨z, hz, h₁, _⟩ => by linarith, fun hx => ?_⟩
    by_cases hxa : x < a
    · exact ⟨x, hxa, by simpa using hr, by simpa using hr⟩
    · exact ⟨(x - r + a) / 2, by linarith, by linarith, by linarith⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hT, measure_congr Iio_ae_eq_Iic, ofReal_cdf]

end TauCeti.Probability
