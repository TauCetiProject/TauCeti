/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Continuity of the ADM mass

Let `g k` be a family of metric coefficients on the exterior of a ball in `ℝⁿ`, indexed by `k`
along a filter `l`, and `g₀` further coefficients. The ADM mass of `g k` is the limit `m k` of its
normalized flux `TauCeti.normalizedCoordinateFlux (g k) r` as `r → ∞`, which exists for
coefficients of order `t > (n - 2) / 2` with integrable scalar curvature
(`TauCeti.exists_tendsto_normalizedCoordinateFlux_of_integrableAtFilter`). This file shows that the
mass depends continuously on the coefficients: `m k` tends to the mass `m₀` of `g₀` when

* the `g k` are `O₂(|x|^(-t))`-close to `δ` uniformly in `k`: they are `C²` outside a fixed ball
  and `|∂^α (g k)_ij - ∂^α δ_ij| ≤ C |x|^(-t-|α|)` there for `|α| ≤ 2`, with constants independent
  of `k`;
* their coordinate scalar curvatures converge in `L¹` outside the ball;
* their first derivatives converge locally uniformly to those of `g₀` outside the ball

(`TauCeti.tendsto_of_eventually_tendsto_normalizedCoordinateFlux`). For `g₀` itself of order `t`,
these conditions hold when `g k - g₀` tends to zero in the weighted `C²` norm of order `t` and the
scalar curvature of `g k` tends to that of `g₀` in `L¹`, so the mass is continuous on the space of
coefficients of order `t > (n - 2) / 2` with integrable scalar curvature. Together with its
additivity (`TauCeti.tendsto_normalizedCoordinateFlux_add`) and homogeneity
(`TauCeti.normalizedCoordinateFlux_smul`), the mass is a continuous affine function of the metric.

## The argument

The mass minus the flux at radius `r` is the normalized integral of the linearized scalar curvature
over `|x| > r` (`TauCeti.tendsto_normalizedCoordinateFlux_of_integrableOn`), which is the
coordinate scalar curvature minus a quadratic remainder. This remainder is `O(|x|^(-2t-2))` along
the product of `l` with the cobounded filter
(`TauCeti.isBigO_prod_coordinateScalarCurvature_sub_linearizedScalarCurvature`), so it is bounded
by `C' |x|^(-2t-2)` uniformly in `k`
(`TauCeti.exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le`), and
`2t + 2 > n` makes this integrable at infinity. With the `L¹` convergence of the scalar curvatures,
the tails of these integrals are small uniformly in `k`: the flux converges to the mass uniformly
in `k` (`TauCeti.tendstoUniformlyOnFilter_normalizedCoordinateFlux`). At each fixed radius, the
first derivatives converge uniformly on the compact sphere, so the flux of `g k` tends to that of
`g₀` (`TauCeti.tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn`), and the two limits can be
interchanged (`TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto`).

## Main results

* `TauCeti.exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le`: the quadratic
  remainder of the scalar curvature is `O(|x|^(-2t-2))` uniformly along a family with uniform
  `O₂(|x|^(-t))` bounds.
* `TauCeti.tendstoUniformlyOnFilter_normalizedCoordinateFlux`: under these bounds and `L¹`
  convergence of the scalar curvatures, the flux tends to the mass uniformly along the family.
* `TauCeti.tendsto_of_eventually_tendsto_normalizedCoordinateFlux`: **continuity of the mass**.

## References

* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Lemma 9.4 and
  Theorem 9.6.
* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §4.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Asymptotics Bornology Module
open scoped Topology

namespace TauCeti

variable {n : ℕ}

variable {ι : Type*} {l : Filter ι} {g : ι → EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
  {t R C : ℝ}

/-- **A uniform bound on the quadratic part of the scalar curvature.** Let `g k` be a family of
metric coefficients which, for `k` eventually along `l`, are `C²` outside the ball of radius `R`
and satisfy `|∂^α (g k)_ij - ∂^α δ_ij| ≤ C |x|^(-t-|α|)` there for `|α| ≤ 2`, with constants
`t > 0`, `R` and `C` independent of `k`. Then there are constants `C'` and `R'`, also independent
of `k`, such that eventually along `l` the coordinate scalar curvature of `g k` differs from its
linearized scalar curvature by at most `C' |x|^(-2t-2)` outside the ball of radius `R'`. -/
theorem exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le (ht : 0 < t)
    (hg : ∀ᶠ k in l, ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g k y i j) (closedBall 0 R)ᶜ)
    (hC : ∀ᶠ k in l, ∀ a ≤ 2, ∀ i j, ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ‖iteratedFDeriv ℝ a (fun y ↦ g k y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) x‖ ≤
        C * ‖x‖ ^ (-t - a)) :
    ∃ C' R', ∀ᶠ k in l, ∀ x : EuclideanSpace ℝ (Fin n), R' < ‖x‖ →
      |coordinateScalarCurvature (g k) x - linearizedScalarCurvature (g k) x| ≤
        C' * ‖x‖ ^ (-2 * t - 2) := by
  -- Along `l ×ˢ cobounded`, the coefficients are `C²` near the point and obey the bounds there.
  have hR := isBounded_def.1 (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R))
  have hO := isBigO_prod_coordinateScalarCurvature_sub_linearizedScalarCurvature ht
    ((hg.prod_mk hR).mono fun p ⟨hg, hx⟩ i j ↦
      (hg i j).contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hx))
    fun a ha i j ↦ .of_bound C ((hC.prod_mk hR).mono fun p ⟨hC, hx⟩ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hC a ha i j p.2 hx)
  obtain ⟨C', hC'⟩ := hO.bound
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hC'
  obtain ⟨R', -, hR'⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1 hQ
  refine ⟨C', R', hP.mono fun k hk x hx ↦ ?_⟩
  have h := hPQ hk (hR' (by simpa using hx))
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)] at h

variable {m : ι → ℝ} {s : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Let coefficients `g` be `C²` with integrable coordinate scalar curvature outside the ball of
radius `R`, let `s` be integrable there, and suppose the quadratic remainder of the scalar curvature
is bounded by `b` outside the ball of radius `R₁ ≥ R`, where `|s| + b` is integrable. If the flux of
`g` tends to `m₀`, then for `r > R₁`, `m₀` differs from the flux at `r` by at most the `L¹`
distance of the scalar curvature to `s` plus the tail of `|s| + b` beyond `r`, divided by
`2 (n - 1) |Sⁿ⁻¹|`. -/
private lemma abs_sub_normalizedCoordinateFlux_le
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {R₁ r m₀ : ℝ} (hRR₁ : R ≤ R₁) (hR₁r : R₁ < r) (hr : 0 ≤ r)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) (closedBall 0 R)ᶜ)
    (hS : IntegrableOn (coordinateScalarCurvature g) (closedBall 0 R)ᶜ)
    (hs : IntegrableOn s (closedBall 0 R)ᶜ)
    (hb : IntegrableOn (fun x ↦ |s x| + b x) (closedBall 0 R₁)ᶜ)
    (hQ : ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ,
      |coordinateScalarCurvature g x - linearizedScalarCurvature g x| ≤ b x)
    (hm : Tendsto (normalizedCoordinateFlux g) atTop (𝓝 m₀)) :
    |m₀ - normalizedCoordinateFlux g r| ≤
      ((∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          |coordinateScalarCurvature g x - s x|) +
        ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ, (|s x| + b x)) /
        |2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1)| := by
  have hR₁ : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hRR₁)
  have hr₁ : (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ ⊆ (closedBall 0 R₁)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hR₁r.le)
  -- The quadratic remainder, dominated by `|s| + b`, and so the linearized scalar curvature are
  -- integrable outside the ball of radius `R₁`.
  have hQi : IntegrableOn (fun x ↦ coordinateScalarCurvature g x -
      linearizedScalarCurvature g x) (closedBall 0 R₁)ᶜ :=
    Integrable.mono' hb ((hS.mono_set hR₁).aestronglyMeasurable.sub
        (measurable_linearizedScalarCurvature _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun x hx ↦ by
        rw [Real.norm_eq_abs]; linarith [hQ x hx, abs_nonneg (s x)])
  have hL : IntegrableOn (linearizedScalarCurvature g) (closedBall 0 R₁)ᶜ :=
    ((hS.mono_set hR₁).sub hQi).congr_fun (fun x _ ↦ sub_sub_cancel _ _)
      measurableSet_closedBall.compl
  have hSs : IntegrableOn (fun x ↦ |coordinateScalarCurvature g x - s x|) (closedBall 0 R)ᶜ :=
    (hS.sub hs).abs
  -- Beyond `r`, `|L| ≤ |S - s| + |s| + |S - L| ≤ |S - s| + (|s| + b)`.
  have hint : |∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
      linearizedScalarCurvature g x| ≤
        (∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          |coordinateScalarCurvature g x - s x|) +
        ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ, (|s x| + b x) := by
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hL.mono_set hr₁).abs
      ((hSs.mono_set (hr₁.trans hR₁)).add (hb.mono_set hr₁)) measurableSet_closedBall.compl
      fun x hx ↦ ?_).trans ((integral_add (hSs.mono_set (hr₁.trans hR₁))
        (hb.mono_set hr₁)).le.trans (add_le_add_left (setIntegral_mono_set hSs
          (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ (hr₁.trans hR₁))) _)))
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hQ x (hr₁ hx))
    rw [Pi.add_apply, abs_le]
    constructor <;>
      linarith [neg_abs_le (coordinateScalarCurvature g x - s x),
        le_abs_self (coordinateScalarCurvature g x - s x), neg_abs_le (s x), le_abs_self (s x)]
  -- The mass minus the flux at `r` is the normalized integral of `L` beyond `r`.
  rw [tendsto_nhds_unique hm (tendsto_normalizedCoordinateFlux_of_integrableOn hr hR₁r
    (fun i j ↦ (hg i j).mono hR₁) hL), add_sub_cancel_left, abs_div]
  exact div_le_div_of_nonneg_right hint (abs_nonneg _)

/-- **The flux tends to the mass uniformly along a family.** Let `g k` be a family of metric
coefficients which, for `k` eventually along `l`, are `C²` outside the ball of radius `R` and
satisfy `|∂^α (g k)_ij - ∂^α δ_ij| ≤ C |x|^(-t-|α|)` there for `|α| ≤ 2`, with constants
`t > (n - 2) / 2`, `R` and `C` independent of `k`, and whose coordinate scalar curvatures are
integrable outside the ball and converge in `L¹` there to a function `s`. If the normalized flux of
`g k` tends to `m k` as the radius tends to infinity, then it does so uniformly in `k`, eventually
along `l`. -/
theorem tendstoUniformlyOnFilter_normalizedCoordinateFlux (htn : (n : ℝ) < 2 * t + 2)
    (hg : ∀ᶠ k in l, ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g k y i j) (closedBall 0 R)ᶜ)
    (hC : ∀ᶠ k in l, ∀ a ≤ 2, ∀ i j, ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ‖iteratedFDeriv ℝ a (fun y ↦ g k y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) x‖ ≤
        C * ‖x‖ ^ (-t - a))
    (hS : ∀ᶠ k in l, IntegrableOn (coordinateScalarCurvature (g k)) (closedBall 0 R)ᶜ)
    (hs : IntegrableOn s (closedBall 0 R)ᶜ)
    (hSs : Tendsto (fun k ↦ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      |coordinateScalarCurvature (g k) x - s x|) l (𝓝 0))
    (hm : ∀ᶠ k in l, Tendsto (normalizedCoordinateFlux (g k)) atTop (𝓝 (m k))) :
    TendstoUniformlyOnFilter (fun r k ↦ normalizedCoordinateFlux (g k) r) m atTop l := by
  rcases le_or_gt n 1 with hn | hn
  · -- In dimension at most one the flux vanishes, and so do the masses.
    refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦ (hm.prod_inr atTop).mono fun p hp ↦ ?_
    have h₀ : normalizedCoordinateFlux (g p.2) = fun _ ↦ 0 :=
      funext (normalizedCoordinateFlux_eq_zero_of_le_one hn _)
    rw [h₀] at hp ⊢
    rw [tendsto_nhds_unique hp tendsto_const_nhds, dist_self]
    exact hε
  have ht : 0 < t := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨C', R', hQ⟩ :=
    exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le ht hg hC
  -- The bound `C' |x|^(-2t-2)` on the quadratic remainder is integrable outside a ball.
  obtain ⟨U, hU, hUi⟩ := integrableAtFilter_norm_rpow_cobounded
    (E := EuclideanSpace ℝ (Fin n)) (mu := volume) (s := -2 * t - 2)
    (by rw [finrank_euclideanSpace_fin]; linarith)
  obtain ⟨R₂, -, hR₂⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1 hU
  set R₁ := max (max R R') (max R₂ 0)
  have hRR₁ : R ≤ R₁ := by simp [R₁]
  have hR'R₁ : R' ≤ R₁ := by simp [R₁]
  have hR₂R₁ : R₂ ≤ R₁ := by simp [R₁]
  have h0R₁ : 0 ≤ R₁ := by simp [R₁]
  have hR₁ (ρ : ℝ) (hρ : ρ ≤ R₁) :
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ ⊆ (closedBall 0 ρ)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hρ)
  have hb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ |s x| + C' * ‖x‖ ^ (-2 * t - 2))
      (closedBall 0 R₁)ᶜ :=
    (IntegrableOn.mono_set hs.abs (hR₁ R hRR₁)).add
      ((hUi.mono_set ((hR₁ R₂ hR₂R₁).trans hR₂)).const_mul C')
  -- The tails of the bound tend to zero.
  have hT : Tendsto (fun r ↦ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
      (|s x| + C' * ‖x‖ ^ (-2 * t - 2))) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume)
      (s := fun r : ℝ ↦ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ)
      (fun r ↦ measurableSet_closedBall.compl)
      (fun r r' hr ↦ compl_subset_compl.2 (closedBall_subset_closedBall hr)) ⟨R₁, hb⟩
    have hI : (⋂ r : ℝ, (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx ↦ (mem_iInter.1 hx ‖x‖) (by simp)
    simpa [hI] using h
  -- The distance from the mass to the flux at `r` is bounded by the sum of the `L¹` distance of
  -- the scalar curvature to `s`, which is small eventually along `l`, and of the tail beyond `r`.
  refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦ ?_
  have hB := (((hSs.comp tendsto_snd).add (hT.comp tendsto_fst)).div_const
    |2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1)|).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [(eventually_gt_atTop R₁).prod_mk (hg.and (hS.and (hm.and hQ))), hB]
    with p ⟨hr, hgk, hSk, hmk, hQk⟩ hp
  rw [Real.dist_eq]
  refine (abs_sub_normalizedCoordinateFlux_le hRR₁ hr (h0R₁.trans hr.le) hgk hSk hs hb
    (fun x hx ↦ hQk x (hR'R₁.trans_lt
      (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx))) hmk).trans_lt ?_
  simpa using hp

/-- **Continuity of the ADM mass.** Let `g k` be a family of metric coefficients which, for `k`
eventually along `l`, are `C²` outside the ball of radius `R` and satisfy
`|∂^α (g k)_ij - ∂^α δ_ij| ≤ C |x|^(-t-|α|)` there for `|α| ≤ 2`, with constants
`t > (n - 2) / 2`, `R` and `C` independent of `k`, and whose coordinate scalar curvatures are
integrable outside the ball and converge in `L¹` there. Suppose that the first derivatives of the
`g k` converge locally uniformly outside the ball to those of coefficients `g₀`. If `g k` has mass
`m k` and `g₀` has mass `m₀`, that is, their normalized fluxes tend to these values as the radius
tends to infinity, then `m k` tends to `m₀`. -/
theorem tendsto_of_eventually_tendsto_normalizedCoordinateFlux
    {g₀ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {m₀ : ℝ} (htn : (n : ℝ) < 2 * t + 2)
    (hg : ∀ᶠ k in l, ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g k y i j) (closedBall 0 R)ᶜ)
    (hC : ∀ᶠ k in l, ∀ a ≤ 2, ∀ i j, ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ‖iteratedFDeriv ℝ a (fun y ↦ g k y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) x‖ ≤
        C * ‖x‖ ^ (-t - a))
    (hS : ∀ᶠ k in l, IntegrableOn (coordinateScalarCurvature (g k)) (closedBall 0 R)ᶜ)
    (hs : IntegrableOn s (closedBall 0 R)ᶜ)
    (hSs : Tendsto (fun k ↦ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      |coordinateScalarCurvature (g k) x - s x|) l (𝓝 0))
    (hD : ∀ i j, TendstoLocallyUniformlyOn (fun k x ↦ fderiv ℝ (fun y ↦ g k y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ g₀ y i j) x) l (closedBall 0 R)ᶜ)
    (hm : ∀ᶠ k in l, Tendsto (normalizedCoordinateFlux (g k)) atTop (𝓝 (m k)))
    (hm₀ : Tendsto (normalizedCoordinateFlux g₀) atTop (𝓝 m₀)) :
    Tendsto m l (𝓝 m₀) :=
  (tendstoUniformlyOnFilter_normalizedCoordinateFlux htn hg hC hS hs hSs hm
    ).tendsto_of_eventually_tendsto
    ((eventually_gt_atTop R).mono fun r hr ↦ tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn
      fun i j ↦ (tendstoLocallyUniformlyOn_iff_forall_isCompact isClosed_closedBall.isOpen_compl).1
        (hD i j) _ (fun x hx ↦ by
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_sphere_zero_iff_norm.1 hx]
          exact hr) (isCompact_sphere 0 r)) hm₀

end TauCeti
