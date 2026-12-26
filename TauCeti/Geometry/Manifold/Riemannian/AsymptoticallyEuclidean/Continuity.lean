/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.PiL2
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
* their first derivatives converge uniformly to those of `g₀` outside the ball

(`TauCeti.tendsto_of_eventually_tendsto_normalizedCoordinateFlux`). For `g₀` itself of order `t`,
these conditions hold when `g k - g₀` tends to zero in the weighted `C²` norm of order `t` and the
scalar curvature of `g k` tends to that of `g₀` in `L¹`, so the mass is continuous on the space of
coefficients of order `t > (n - 2) / 2` with integrable scalar curvature. Together with its
additivity (`TauCeti.tendsto_normalizedCoordinateFlux_add`) and homogeneity
(`TauCeti.normalizedCoordinateFlux_smul`), the mass is a continuous affine function of the metric.

## The argument

The mass minus the flux at radius `r` is the normalized integral of the linearized scalar curvature
over `|x| > r` (`TauCeti.tendsto_normalizedCoordinateFlux_of_integrableOn`), which is the
coordinate scalar curvature minus a quadratic remainder. Applying the jet estimate
`TauCeti.Manifold.isBigO_scalarCurvatureOfJet_sub` along the product of `l` with the cobounded
filter bounds the remainder by `C' |x|^(-2t-2)` uniformly in `k`
(`TauCeti.exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le`), and
`2t + 2 > n` makes this integrable at infinity. With the `L¹` convergence of the scalar curvatures,
the tails of these integrals are small uniformly in `k`: the flux converges to the mass uniformly
in `k` (`TauCeti.tendstoUniformlyOnFilter_normalizedCoordinateFlux`). At each fixed radius, the
flux of `g k` tends to that of `g₀` by the uniform convergence of the first derivatives on the
sphere (`TauCeti.tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn`), and the two limits can
be interchanged (`TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto`).

## Main results

* `TauCeti.exists_abs_coordinateScalarCurvature_sub_linearizedScalarCurvature_le`: the quadratic
  remainder of the scalar curvature is `O(|x|^(-2t-2))` uniformly along a family with uniform
  `O₂(|x|^(-t))` bounds.
* `TauCeti.tendstoUniformlyOnFilter_normalizedCoordinateFlux`: under these bounds and `L¹`
  convergence of the scalar curvatures, the flux tends to the mass uniformly along the family.
* `TauCeti.tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn`: the flux at a fixed radius is
  continuous for uniform convergence of the first derivatives on the sphere.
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

/-- The second-order jet of a function `C²` at `x` is bounded by the derivatives of order at most
`2` of its difference from a constant. -/
private lemma abs_jet_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {c C t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (hC : ∀ a ≤ 2, ‖iteratedFDeriv ℝ a (fun y ↦ f y - c) x‖ ≤ C * ‖x‖ ^ (-t - a)) (k m : Fin n) :
    |f x - c| ≤ C * ‖x‖ ^ (-t) ∧
      |fderiv ℝ f x (EuclideanSpace.single k 1)| ≤ C * ‖x‖ ^ (-t - 1) ∧
      |fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single m 1)| ≤ C * ‖x‖ ^ (-t - 2) := by
  have hd : fderiv ℝ (fun y ↦ f y - c) = fderiv ℝ f := funext fun y ↦ fderiv_sub_const c
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨by simpa using hC 0 (by norm_num), ?_, ?_⟩
  · refine (Real.norm_eq_abs _ ▸ (fderiv ℝ f x).le_opNorm _).trans ?_
    simpa [hd] using hC 1 (by norm_num)
  · rw [fderiv_clm_apply_const_apply hD]
    refine (Real.norm_eq_abs _ ▸ (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _).trans ?_
    have h2 := hC 2 le_rfl
    rw [← norm_iteratedFDeriv_fderiv, hd, norm_iteratedFDeriv_one] at h2
    simpa using h2

/-- Both quadratic terms of the scalar curvature of coefficients of order `t` are of order
`2t + 2`: for `x > 0`, `x^(-t) x^(-t-2) + (x^(-t-1))² = 2 x^(-2t-2)`. -/
private lemma rpow_mul_rpow_add_sq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x ^ (-t) * x ^ (-t - 2) + (x ^ (-t - 1)) ^ 2 = 2 * x ^ (-2 * t - 2) := by
  rw [← Real.rpow_add hx, ← Real.rpow_mul_natCast hx.le]
  ring_nf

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
  set L := l ×ˢ cobounded (EuclideanSpace ℝ (Fin n))
  -- Along `l ×ˢ cobounded`, the coefficients are `C²` near the point and obey the bounds there.
  have hev : ∀ᶠ p in L, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g p.1 y i j) p.2 ∧ ∀ k m,
      |g p.1 p.2 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ C * ‖p.2‖ ^ (-t) ∧
      |fderiv ℝ (fun y ↦ g p.1 y i j) p.2 (EuclideanSpace.single k 1)| ≤ C * ‖p.2‖ ^ (-t - 1) ∧
      |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g p.1 z i j) y (EuclideanSpace.single k 1)) p.2
        (EuclideanSpace.single m 1)| ≤ C * ‖p.2‖ ^ (-t - 2) := by
    filter_upwards [(hg.and hC).prod_mk
      (isBounded_def.1 (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)))]
      with p ⟨⟨hg, hC⟩, hx⟩ i j
    have hf := (hg i j).contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hx)
    exact ⟨hf, abs_jet_le hf fun a ha ↦ hC a ha i j p.2 hx⟩
  have hnorm (s : ℝ) (p : ι × EuclideanSpace ℝ (Fin n)) : ‖‖p.2‖ ^ s‖ = ‖p.2‖ ^ s :=
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  have hga (i j : Fin n) : (fun p ↦ (Matrix.of (fun i j ↦ g p.1 p.2 i j) - 1) i j) =O[L]
      fun p ↦ ‖p.2‖ ^ (-t) :=
    .of_bound C (hev.mono fun p hp ↦ by simpa [hnorm] using ((hp i j).2 i i).1)
  have hdg (k i j : Fin n) : (fun p ↦ fderiv ℝ (fun y ↦ g p.1 y i j) p.2
      (EuclideanSpace.single k 1)) =O[L] fun p ↦ ‖p.2‖ ^ (-t - 1) :=
    .of_bound C (hev.mono fun p hp ↦ by simpa [hnorm] using ((hp i j).2 k k).2.1)
  have hddg (m k i j : Fin n) : (fun p ↦ fderiv ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ g p.1 z i j) y (EuclideanSpace.single k 1)) p.2
      (EuclideanSpace.single m 1)) =O[L] fun p ↦ ‖p.2‖ ^ (-t - 2) :=
    .of_bound C (hev.mono fun p hp ↦ by simpa [hnorm] using ((hp i j).2 k m).2.2)
  have hsymm : ∀ᶠ p in L, ∀ m k i j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g p.1 z i j) y (EuclideanSpace.single k 1)) p.2
          (EuclideanSpace.single m 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g p.1 z i j) y (EuclideanSpace.single m 1)) p.2
          (EuclideanSpace.single k 1) :=
    hev.mono fun p hp m k i j ↦ fderiv_fderiv_apply_comm (hp i j).1 (by simp) _ _
  -- The Gram matrices tend to the identity, since `|x|^(-t) → 0`.
  have h0 : Tendsto (fun p : ι × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ ^ (-t)) L (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht).comp (tendsto_norm_cobounded_atTop.comp tendsto_snd)
  have htend : Tendsto (fun p ↦ Matrix.of fun i j ↦ g p.1 p.2 i j) L (𝓝 1) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
      simpa using tendsto_sub_nhds_zero_iff.1 ((hga i j).trans_tendsto h0)
  obtain ⟨C', hC'⟩ := (Manifold.isBigO_scalarCurvatureOfJet_sub htend hga hdg hddg hsymm).bound
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hC'
  obtain ⟨R', -, hR'⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1 hQ
  refine ⟨2 * C', max R' 0, hP.mono fun k hk x hx ↦ ?_⟩
  have hx₀ : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have h := hPQ hk (hR' (by simpa using (le_max_left _ _).trans_lt hx))
  have habs (s : ℝ) : |‖x‖ ^ s| = ‖x‖ ^ s := abs_of_nonneg (Real.rpow_nonneg hx₀.le s)
  simp only [Real.norm_eq_abs, habs, rpow_mul_rpow_add_sq hx₀] at h
  rw [coordinateScalarCurvature_def, linearizedScalarCurvature_def]
  refine h.trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]
  ring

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
  have hR₁ (ρ : ℝ) (hρ : ρ ≤ R₁) :
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ ⊆ (closedBall 0 ρ)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hρ)
  have hb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ |s x| + C' * ‖x‖ ^ (-2 * t - 2))
      (closedBall 0 R₁)ᶜ :=
    (IntegrableOn.mono_set hs.abs (hR₁ R ((le_max_left _ _).trans (le_max_left _ _)))).add
      ((hUi.mono_set ((hR₁ R₂ ((le_max_left _ _).trans (le_max_right _ _))).trans
        hR₂)).const_mul C')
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
  refine (abs_sub_normalizedCoordinateFlux_le ((le_max_left _ _).trans (le_max_left _ _)) hr
    ((le_max_right R₂ 0).trans (le_max_right _ _) |>.trans hr.le) hgk hSk hs hb
    (fun x hx ↦ hQk x (((le_max_right _ _).trans (le_max_left _ _)).trans_lt
      (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx))) hmk).trans_lt ?_
  simpa using hp

/-- The flux densities of two sets of coefficients differ at `x` by at most the sum of the norms
of the differences of the first derivatives of their entries `g_ij` and `g_ii` there. -/
private lemma abs_coordinateFluxIntegrand_sub_le
    (g g₀ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |coordinateFluxIntegrand g x - coordinateFluxIntegrand g₀ x| ≤
      ∑ j, ∑ i, (‖fderiv ℝ (fun y ↦ g y i j) x - fderiv ℝ (fun y ↦ g₀ y i j) x‖ +
        ‖fderiv ℝ (fun y ↦ g y i i) x - fderiv ℝ (fun y ↦ g₀ y i i) x‖) := by
  rw [coordinateFluxIntegrand_def, coordinateFluxIntegrand_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hx : |x j / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_norm]
    exact div_le_one_of_le₀ (EuclideanSpace.abs_apply_le_norm x j) (norm_nonneg _)
  rw [← sub_mul, ← Finset.sum_sub_distrib, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hx).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  have h₁ := (fderiv ℝ (fun y ↦ g y i j) x - fderiv ℝ (fun y ↦ g₀ y i j) x).le_opNorm
    (EuclideanSpace.single i 1)
  have h₂ := (fderiv ℝ (fun y ↦ g y i i) x - fderiv ℝ (fun y ↦ g₀ y i i) x).le_opNorm
    (EuclideanSpace.single j 1)
  simp only [_root_.sub_apply, Real.norm_eq_abs] at h₁ h₂
  simp only [PiLp.norm_single, norm_one, mul_one] at h₁ h₂
  refine (le_of_eq (congrArg abs (by ring))).trans ((abs_sub _ _).trans (add_le_add h₁ h₂))

/-- If the first derivatives of the coefficients `g k` converge uniformly on a set `S` to those of
`g₀`, then so do their flux densities. -/
private lemma eventually_norm_coordinateFluxIntegrand_sub_le
    {g₀ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i j, TendstoUniformlyOn (fun k x ↦ fderiv ℝ (fun y ↦ g k y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ g₀ y i j) x) l S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ x ∈ S, ‖coordinateFluxIntegrand (g k) x - coordinateFluxIntegrand g₀ x‖ ≤ ε := by
  have hε' : 0 < ε / (2 * n ^ 2 + 1) := by positivity
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    Metric.tendstoUniformlyOn_iff.1 (hD i j) _ hε'] with k hk x hx
  have hb (i j : Fin n) : ‖fderiv ℝ (fun y ↦ g k y i j) x - fderiv ℝ (fun y ↦ g₀ y i j) x‖ ≤
      ε / (2 * n ^ 2 + 1) := by
    rw [← dist_eq_norm, dist_comm]; exact (hk i j x hx).le
  rw [Real.norm_eq_abs]
  refine (abs_coordinateFluxIntegrand_sub_le _ _ x).trans ?_
  calc _ ≤ ∑ j : Fin n, ∑ i : Fin n, (ε / (2 * n ^ 2 + 1) + ε / (2 * n ^ 2 + 1)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ add_le_add (hb i j) (hb i i)
    _ = 2 * n ^ 2 * (ε / (2 * n ^ 2 + 1)) := by simp; ring
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- **Continuity of the flux at a fixed radius.** If the first derivatives of the coefficients
`g k` converge uniformly on the sphere of radius `r` to those of `g₀`, then the normalized flux of
`g k` at radius `r` tends to that of `g₀`. -/
theorem tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn
    {g₀ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {r : ℝ}
    (hD : ∀ i j, TendstoUniformlyOn (fun k x ↦ fderiv ℝ (fun y ↦ g k y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ g₀ y i j) x) l (sphere 0 r)) :
    Tendsto (fun k ↦ normalizedCoordinateFlux (g k) r) l (𝓝 (normalizedCoordinateFlux g₀ r)) := by
  have hμ : μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) r) < ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using
      euclideanHausdorffMeasure_sphere_lt_top (0 : EuclideanSpace ℝ (Fin n)) r
  -- The flux densities converge uniformly on the sphere.
  have hF {ε : ℝ} (hε : 0 < ε) := eventually_norm_coordinateFluxIntegrand_sub_le hD hε
  simp only [normalizedCoordinateFlux_def]
  refine Tendsto.div_const ?_ _
  by_cases h₀ : IntegrableOn (coordinateFluxIntegrand g₀) (sphere 0 r) μHE[n - 1]
  · -- The differences are bounded, hence integrable, and their integrals are small.
    have hint : ∀ᶠ k in l, IntegrableOn (fun x ↦ coordinateFluxIntegrand (g k) x -
        coordinateFluxIntegrand g₀ x) (sphere 0 r) μHE[n - 1] := by
      filter_upwards [hF one_pos] with k hk
      exact Measure.integrableOn_of_bounded hμ.ne
        ((measurable_coordinateFluxIntegrand _).sub
          (measurable_coordinateFluxIntegrand _)).aestronglyMeasurable
        (ae_restrict_of_forall_mem isClosed_sphere.measurableSet hk)
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hε' : 0 < ε / ((μHE[n - 1]).real (sphere (0 : EuclideanSpace ℝ (Fin n)) r) + 1) := by
      positivity
    filter_upwards [hint, hF hε'] with k hk hk'
    rw [Real.dist_eq, ← integral_sub ((hk.add h₀).congr_fun (fun x _ ↦ sub_add_cancel _ _)
      isClosed_sphere.measurableSet) h₀]
    refine (norm_setIntegral_le_of_norm_le_const_ae hμ
      (ae_restrict_of_forall_mem isClosed_sphere.measurableSet hk')).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [measureReal_nonneg (μ := μHE[n - 1]) (s := sphere (0 : EuclideanSpace ℝ (Fin n)) r)]
  · -- Otherwise the flux densities of the `g k` are eventually not integrable either, and all the
    -- integrals vanish.
    have hnot : ∀ᶠ k in l,
        ¬IntegrableOn (coordinateFluxIntegrand (g k)) (sphere 0 r) μHE[n - 1] := by
      filter_upwards [hF one_pos] with k hk hgk
      refine h₀ ((hgk.sub (Measure.integrableOn_of_bounded hμ.ne
        ((measurable_coordinateFluxIntegrand _).sub
          (measurable_coordinateFluxIntegrand _)).aestronglyMeasurable
        (ae_restrict_of_forall_mem isClosed_sphere.measurableSet hk))).congr_fun
        (fun x _ ↦ sub_sub_cancel _ _) isClosed_sphere.measurableSet)
    rw [integral_undef h₀]
    exact tendsto_const_nhds.congr' (hnot.mono fun k hk ↦ (integral_undef hk).symm)

/-- **Continuity of the ADM mass.** Let `g k` be a family of metric coefficients which, for `k`
eventually along `l`, are `C²` outside the ball of radius `R` and satisfy
`|∂^α (g k)_ij - ∂^α δ_ij| ≤ C |x|^(-t-|α|)` there for `|α| ≤ 2`, with constants
`t > (n - 2) / 2`, `R` and `C` independent of `k`, and whose coordinate scalar curvatures are
integrable outside the ball and converge in `L¹` there. Suppose that the first derivatives of the
`g k` converge uniformly outside the ball to those of coefficients `g₀`. If `g k` has mass `m k`
and `g₀` has mass `m₀`, that is, their normalized fluxes tend to these values as the radius tends
to infinity, then `m k` tends to `m₀`. -/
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
    (hD : ∀ i j, TendstoUniformlyOn (fun k x ↦ fderiv ℝ (fun y ↦ g k y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ g₀ y i j) x) l (closedBall 0 R)ᶜ)
    (hm : ∀ᶠ k in l, Tendsto (normalizedCoordinateFlux (g k)) atTop (𝓝 (m k)))
    (hm₀ : Tendsto (normalizedCoordinateFlux g₀) atTop (𝓝 m₀)) :
    Tendsto m l (𝓝 m₀) :=
  (tendstoUniformlyOnFilter_normalizedCoordinateFlux htn hg hC hS hs hSs hm
    ).tendsto_of_eventually_tendsto
    ((eventually_gt_atTop R).mono fun r hr ↦ tendsto_normalizedCoordinateFlux_of_tendstoUniformlyOn
      fun i j ↦ (hD i j).mono fun x hx ↦ by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_sphere_zero_iff_norm.1 hx]
        exact hr) hm₀

end TauCeti
