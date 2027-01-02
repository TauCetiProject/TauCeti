/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Monotonicity.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Bound
import TauCeti.Topology.Instances.ENNReal

/-!
# Densities of varifolds on a Riemannian manifold

Let `V` be a `k`-varifold on a Riemannian manifold `M` and `x ∈ M`. If the total first variation
of `V` is controlled by its weight on the small geodesic balls about `x`,
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then the `k`-dimensional density

`Θ^k(‖V‖, x) = lim_{ρ ↓ 0} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)`

exists (`TauCeti.grassmannBundle.hasDensity_upperDensity`), and it is finite when `V` is finite on
compact sets (`TauCeti.grassmannBundle.upperDensity_lt_top`). In particular the density of a
stationary varifold exists and is finite at every point of `M`.

This follows from the Riemannian monotonicity formula
`TauCeti.grassmannBundle.monotoneOn_exp_mul_densityRatio`: on a normal ball `B_ρ₀(x)` on which
the sectional curvatures are at most `κ`, with `√κ ρ₀ ≤ π / 2`, the ratio
`e^{(Λ + k √κ) ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing in `ρ ∈ (0, ρ₀)`, so it has a limit as
`ρ ↓ 0`, and the exponential factor tends to `1`. The same monotonicity bounds the density by
each of these ratios (`TauCeti.grassmannBundle.upperDensity_le_exp_mul_densityRatio`). Such normal
balls exist, with one radius and one curvature bound for all centres near a given point: normal
balls have a uniform radius near each point
(`TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball`), and the sectional curvatures
are bounded above on compact sets
(`CovariantDerivative.exists_sectionalCurvature_le_of_isCompact`). So the existence theorems need
no hypothesis on the curvature or on the normal balls.

Monotonicity also controls how the density varies. If `‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B`
inside an open set `U`, then the density is upper semicontinuous on `U`
(`TauCeti.grassmannBundle.limsup_upperDensity_le`). Hence, if the density is at least `1` almost
everywhere on `U`, as for integral varifolds, it is at least `1` at every point of the support of
`‖V‖` in `U` (`TauCeti.grassmannBundle.one_le_upperDensity_of_mem_support`), and the mass of the
balls about such a point is bounded below
(`TauCeti.grassmannBundle.le_weight_eball_of_mem_support`).
The Euclidean counterparts are in `TauCeti/Geometry/MeasureTheory/Varifold/Density.lean`.

The manifold need not be connected, and `B_ρ(x)` is `Metric.eball x (ENNReal.ofReal ρ)` for the
extended Riemannian distance, as in the monotonicity formula.

## Main results

* `TauCeti.grassmannBundle.upperDensity_le_exp_mul_densityRatio`: on a normal ball with radial
  curvatures at most `κ`, `Θ^{*k}(‖V‖, x) ≤ e^{(Λ + k √κ) ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)`.
* `TauCeti.grassmannBundle.hasDensity_upperDensity`: the density exists at every point where
  `‖δV‖ ≤ Λ ‖V‖` on all small balls.
* `TauCeti.grassmannBundle.upperDensity_lt_top`: it is finite there, when `V` is finite on compact
  sets.
* `TauCeti.grassmannBundle.IsStationary.hasDensity_upperDensity`,
  `TauCeti.grassmannBundle.IsStationary.upperDensity_lt_top`: the density of a stationary varifold
  exists and is finite at every point.
* `TauCeti.grassmannBundle.limsup_upperDensity_le`,
  `TauCeti.grassmannBundle.upperSemicontinuousOn_upperDensity`: upper semicontinuity of the density
  where `‖δV‖ ≤ Λ ‖V‖` on balls.
* `TauCeti.grassmannBundle.le_weight_eball_of_le_upperDensity`: on a normal ball as above,
  `‖V‖(B_ρ(x)) ≥ e^{-(Λ + k √κ) ρ} θ ω_k ρᵏ` whenever `θ ≤ Θ^{*k}(‖V‖, x)`.
* `TauCeti.grassmannBundle.one_le_upperDensity_of_mem_support`,
  `TauCeti.grassmannBundle.le_weight_eball_of_mem_support`: if moreover `Θ^{*k}(‖V‖, ·) ≥ 1` holds
  `‖V‖`-almost everywhere on `U`, then `Θ^{*k}(‖V‖, x) ≥ 1` on `spt ‖V‖ ∩ U`, and
  `‖V‖(B_ρ(x)) ≥ e^{-(Λ + k √κ) ρ} ω_k ρᵏ` for the normal balls `B_ρ₀(x) ⊆ U` above and
  `0 < ρ < ρ₀`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 17.8, 17.9 and 40.5 (the Euclidean case).
* C. Scharrer, *Some geometric inequalities for varifolds on Riemannian manifolds based on
  monotonicity identities*, Ann. Global Anal. Geom. (2022), arXiv 2105.13211v2, Lemma 3.3 and
  Remark 3.4.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Real Topology

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {k : ℕ} {x : M} {Λ : ℝ≥0} {V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}

/-! ### The density on a normal ball -/

section NormalBall

variable {U : Set (TangentSpace I x)} {ρ₀ κ : ℝ}

/-- **The density is bounded by the mass ratios.** Let the ball `B_ρ₀(x)` be a normal ball, let
the sectional curvatures at its points of the planes containing the radial direction be at most
`κ`, and let `√κ ρ₀ ≤ π / 2`. If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then
`Θ^{*k}(‖V‖, x) ≤ e^{(Λ + k √κ) ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every `0 < ρ < ρ₀`. -/
theorem upperDensity_le_exp_mul_densityRatio (h : IsNormalDomain I M x U) (hU : ball 0 ρ₀ ⊆ U)
    (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ)
    (hκρ : √κ * ρ₀ ≤ π / 2)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t)))
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤
      ENNReal.ofReal (Real.exp ((Λ + k * √κ) * ρ)) * (weight V).densityRatio k x ρ := by
  rw [Measure.upperDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ.1] with σ hσ
  calc (weight V).densityRatio k x σ
      ≤ ENNReal.ofReal (Real.exp ((Λ + k * √κ) * σ)) * (weight V).densityRatio k x σ :=
        le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
          (Real.one_le_exp (mul_nonneg (by positivity) hσ.1.le)))
    _ ≤ _ := monotoneOn_exp_mul_densityRatio h hU hK hκρ hδ ⟨hσ.1, hσ.2.trans hρ.2⟩ hρ hσ.2.le

/-- **The density of a stationary varifold is bounded by its mass ratios.** Under the hypotheses
of `TauCeti.grassmannBundle.upperDensity_le_exp_mul_densityRatio` on the normal ball `B_ρ₀(x)`, if
`V` is stationary, then `Θ^{*k}(‖V‖, x) ≤ e^{k √κ ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every
`0 < ρ < ρ₀`. -/
theorem IsStationary.upperDensity_le_exp_mul_densityRatio (hV : IsStationary I V)
    (h : IsNormalDomain I M x U) (hU : ball 0 ρ₀ ⊆ U)
    (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ)
    (hκρ : √κ * ρ₀ ≤ π / 2) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤
      ENNReal.ofReal (Real.exp (k * √κ * ρ)) * (weight V).densityRatio k x ρ := by
  simpa using grassmannBundle.upperDensity_le_exp_mul_densityRatio h hU hK hκρ (Λ := 0)
    (fun t _ ↦ by simp [hV.firstVariationMass_eq_zero]) hρ

end NormalBall

/-! ### Existence and finiteness of the density -/

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] in
/-- Every point `x` has a neighbourhood whose points `y` are the centres of normal balls `B_ρ₀(y)`
of one radius `ρ₀ ≤ ε`, on which the sectional curvatures are at most one `κ` with
`√κ ρ₀ ≤ π / 2`. -/
private theorem exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le (x : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ε ∧ √κ * ρ₀ ≤ π / 2 ∧ ∀ᶠ y in 𝓝 x,
      IsNormalDomain I M y (ball 0 ρ₀) ∧
      ∀ q ∈ eball y (.ofReal ρ₀), ∀ a b : TangentSpace I q, LinearIndependent ℝ ![a, b] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a b ≤ κ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A uniform normal radius `r` near `x`, and a curvature bound `κ` on a compact
  -- neighbourhood `K ⊇ B_d(x)` of `x`.
  obtain ⟨r, hr, W, hW, hWn⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) x
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨κ, -, hsec⟩ := exists_sectionalCurvature_le_of_isCompact
    (isMetricCompatible_leviCivitaConnection I) hK
  obtain ⟨e, he, heK⟩ := EMetric.mem_nhds_iff.1 hKx
  obtain ⟨d, -, hd, hde⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 hd
  set ρ₀ := min (min r ε) (min (d / 2) (π / 2 / (√κ + 1)))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hr hε) (lt_min (half_pos hd0) (by positivity))
  have hs : 0 ≤ √κ := Real.sqrt_nonneg κ
  refine ⟨ρ₀, κ, hρ₀, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
  · calc √κ * ρ₀ ≤ √κ * (π / 2 / (√κ + 1)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ π / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, hs]
  filter_upwards [hW, eball_mem_nhds x (ENNReal.ofReal_pos.2 (half_pos hd0))] with y hyW hy
  refine ⟨(hWn y hyW).1.ball (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) hρ₀,
    fun q hq ↦ hsec q (heK ?_)⟩
  -- The point `q` lies within `ρ₀ + d / 2 ≤ d` of `x`.
  calc edist q x ≤ edist q y + edist y x := edist_triangle _ _ _
    _ < .ofReal ρ₀ + .ofReal (d / 2) := ENNReal.add_lt_add hq hy
    _ ≤ .ofReal (d / 2) + .ofReal (d / 2) := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    _ = .ofReal d := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ < e := hde

omit [IsRiemannianManifold I M] [BorelSpace M] in
/-- Near a point `x` at which `‖δV‖ ≤ Λ ‖V‖` on all small balls, there is a normal ball `B_ρ₀(x)`
satisfying the hypotheses of the monotonicity formula on which the bound holds on every ball
about `x`. -/
private theorem exists_isNormalDomain_ball_forall_firstVariationMass_le
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ IsNormalDomain I M x (ball 0 ρ₀) ∧
      (∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
        LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) q a
            (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ) ∧
      √κ * ρ₀ ≤ π / 2 ∧
      ∀ t ∈ Ioo 0 ρ₀, firstVariationMass I V (eball x (.ofReal t)) ≤
        Λ * weight V (eball x (.ofReal t)) := by
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hδ
  obtain ⟨ρ₀, κ, hρ₀, hρ₀u, hκρ, hev⟩ :=
    exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le (I := I) x hu
  obtain ⟨h, hsec⟩ := hev.self_of_nhds
  exact ⟨ρ₀, κ, hρ₀, h, fun q hq _ a ha ↦ hsec q hq a _ ha, hκρ,
    fun t ht ↦ hut ⟨ht.1, ht.2.trans_le hρ₀u⟩⟩

/-- The factor `e^{Ls}` tends to `1` as `s ↓ 0`. -/
private theorem tendsto_ofReal_exp_mul_nhdsGT (L : ℝ) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (L * s))) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (Real.exp (L * s)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Existence of the density** (Simon, *Lectures on Geometric Measure Theory*, 40.5, on a
Riemannian manifold). If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then the
`k`-dimensional density `Θ^k(‖V‖, x)` of the weight exists. It is finite when `V` is finite on
compact sets, by `TauCeti.grassmannBundle.upperDensity_lt_top`. -/
theorem hasDensity_upperDensity
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    (weight V).HasDensity k x ((weight V).upperDensity k x) := by
  obtain ⟨ρ₀, κ, hρ₀, h, hK, hκρ, hδ⟩ := exists_isNormalDomain_ball_forall_firstVariationMass_le hδ
  set L : ℝ := Λ + k * √κ
  -- The weighted ratio is monotone, so it has a limit at `0⁺`; the weight `e^{Lρ}` tends to `1`.
  have hg := (monotoneOn_exp_mul_densityRatio (k := k) h subset_rfl hK hκρ hδ
    ).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hρ₀) (OrderBot.bddBelow _)
  have hL := ENNReal.Tendsto.mul (tendsto_ofReal_exp_mul_nhdsGT (-L)) (Or.inl one_ne_zero) hg
    (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hL
  have hd : (weight V).HasDensity k x _ := Measure.hasDensity_iff.2 <| hL.congr fun ρ ↦ by
    rw [neg_mul, ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul]
  rwa [hd.upperDensity_eq]

/-- **Finiteness of the density.** If `V` is finite on compact sets and
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then `Θ^{*k}(‖V‖, x) < ∞`. -/
theorem upperDensity_lt_top [IsFiniteMeasureOnCompacts V]
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    (weight V).upperDensity k x < ⊤ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- The weight is finite on a small ball about `x`.
  obtain ⟨s, hs, hfin⟩ := (weight V).finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := EMetric.mem_nhds_iff.1 hs
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨ρ₀, κ, hρ₀, h, hK, hκρ, hδ⟩ := exists_isNormalDomain_ball_forall_firstVariationMass_le hδ
  set ρ := min (ρ₀ / 2) r
  have hρ : ρ ∈ Ioo 0 ρ₀ :=
    ⟨lt_min (half_pos hρ₀) (ENNReal.ofReal_pos.1 hr), (min_le_left _ _).trans_lt (half_lt_self hρ₀)⟩
  have hball : weight V (eball x (.ofReal ρ)) ≠ ⊤ := ne_top_of_le_ne_top hfin.ne <|
    measure_mono <| (eball_subset_eball (ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans <|
      (eball_subset_eball hrε.le).trans hεs
  refine (upperDensity_le_exp_mul_densityRatio h subset_rfl hK hκρ hδ hρ).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [Measure.densityRatio_def]
  exact ENNReal.div_lt_top hball (unitBallVolume_mul_ofReal_pow_ne_zero k hρ.1)

/-- **The density of a stationary varifold exists** at every point. -/
theorem IsStationary.hasDensity_upperDensity (hV : IsStationary I V) (x : M) :
    (weight V).HasDensity k x ((weight V).upperDensity k x) :=
  grassmannBundle.hasDensity_upperDensity (Λ := 0) (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

/-- **The density of a stationary varifold is finite** at every point, when the varifold is
finite on compact sets. -/
theorem IsStationary.upperDensity_lt_top [IsFiniteMeasureOnCompacts V] (hV : IsStationary I V)
    (x : M) : (weight V).upperDensity k x < ⊤ :=
  grassmannBundle.upperDensity_lt_top (Λ := 0) (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

/-! ### Upper semicontinuity of the density and the lower mass bound -/

section Semicontinuity

variable {U : Set M}

/-- At a point where `‖δV‖ ≤ Λ ‖V‖` on all small balls, `e^{Ls} ‖V‖(B_s(x)) / (ω_k sᵏ)` tends to
the density `Θ^k(‖V‖, x)` as `s ↓ 0`, for every real `L`. -/
private theorem tendsto_exp_mul_densityRatio (L : ℝ)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    Tendsto (fun s ↦ ENNReal.ofReal (Real.exp (L * s)) * (weight V).densityRatio k x s) (𝓝[>] 0)
      (𝓝 ((weight V).upperDensity k x)) := by
  simpa using ENNReal.Tendsto.mul (tendsto_ofReal_exp_mul_nhdsGT L) (Or.inl one_ne_zero)
    (Measure.hasDensity_iff.1 (hasDensity_upperDensity hδ)) (Or.inr ENNReal.one_ne_top)

/-- Let `‖δV‖ ≤ Λ ‖V‖` on all small balls about `x`. If, for every `t ∈ (0, 1)`,
`A ≤ t⁻ᵐ e^{Ls} ‖V‖(B_s(x)) / (ω_k sᵏ)` for all small `s > 0`, then `A ≤ Θ^{*k}(‖V‖, x)`. -/
private theorem le_upperDensity_of_forall
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t)))
    {A : ℝ≥0∞} {L : ℝ} {m : ℕ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝[>] 0, A ≤
      ENNReal.ofReal ((t ^ m)⁻¹) *
        (ENNReal.ofReal (Real.exp (L * s)) * (weight V).densityRatio k x s)) :
    A ≤ (weight V).upperDensity k x := by
  -- First let `s ↓ 0` for a fixed `t`, then let `t ↑ 1`.
  have hA (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      A ≤ ENNReal.ofReal ((t ^ m)⁻¹) * (weight V).upperDensity k x :=
    ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_exp_mul_densityRatio L hδ)
      (Or.inr ENNReal.ofReal_ne_top)) (h t ht)
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul m fun c hc ↦ ?_
  have hc0 : 0 < c := one_pos.trans hc
  simpa only [inv_pow, inv_inv, ENNReal.ofReal_pow hc0.le] using
    hA c⁻¹ ⟨inv_pos.2 hc0, inv_lt_one_of_one_lt₀ hc⟩

/-- Let `B_ρ₀(y)` be a normal ball satisfying the hypotheses of the monotonicity formula, with
`‖δV‖ ≤ Λ ‖V‖` on the balls about `y` of radius less than `ρ₀`. If `t ∈ (0, 1)`, `s > 0`,
`t² s < ρ₀` and `d(y, x) < t (1 - t) s`, then
`Θ^{*k}(‖V‖, y) ≤ t⁻²ᵏ e^{(Λ + k √κ) s} ‖V‖(B_s(x)) / (ω_k sᵏ)`: the ball of radius `t² s` about
`y` lies in the ball of radius `t s` about `x`. -/
private theorem upperDensity_le_of_edist_lt {y : M} {V' : Set (TangentSpace I y)} {ρ₀ κ : ℝ}
    (h : IsNormalDomain I M y V') (hV' : ball 0 ρ₀ ⊆ V')
    (hK : ∀ q ∈ eball y (.ofReal ρ₀), q ≠ y → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun z ↦ (edist y z).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun z ↦ (edist y z).toReal) q) ≤ κ)
    (hκρ : √κ * ρ₀ ≤ π / 2)
    (hδ : ∀ r ∈ Ioo 0 ρ₀, firstVariationMass I V (eball y (.ofReal r)) ≤
      Λ * weight V (eball y (.ofReal r)))
    {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : 0 < s) (htsρ : t * t * s < ρ₀)
    (hy : edist y x < .ofReal (t * (1 - t) * s)) :
    (weight V).upperDensity k y ≤ ENNReal.ofReal ((t ^ (2 * k))⁻¹) *
      (ENNReal.ofReal (Real.exp ((Λ + k * √κ) * s)) * (weight V).densityRatio k x s) := by
  have ht0 := ht.1
  have htts : t * t * s ∈ Ioo 0 ρ₀ := ⟨by positivity, htsρ⟩
  have hts : t * s ≤ s := mul_le_of_le_one_left hs.le ht.2.le
  have htts_s : t * t * s ≤ s :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0.le ht.2.le) hs.le).trans hts
  have hsub : eball y (.ofReal (t * t * s)) ⊆ eball x (.ofReal (t * s)) := by
    refine eball_subset ?_ hy.ne_top
    calc edist y x + .ofReal (t * t * s) ≤ .ofReal (t * (1 - t) * s) + .ofReal (t * t * s) := by
          gcongr
      _ = .ofReal (t * s) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg ht0.le (sub_pos.2 ht.2).le) hs.le)
            (by positivity)]
          ring_nf
  calc (weight V).upperDensity k y
      ≤ ENNReal.ofReal (Real.exp ((Λ + k * √κ) * (t * t * s))) *
          (weight V).densityRatio k y (t * t * s) :=
        upperDensity_le_exp_mul_densityRatio h hV' hK hκρ hδ htts
    _ ≤ ENNReal.ofReal (Real.exp ((Λ + k * √κ) * s)) *
          (weight V (eball x (.ofReal (t * s))) /
            (unitBallVolume k * ENNReal.ofReal (t * t * s) ^ k)) := by
        rw [Measure.densityRatio_def]
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp ((Λ + k * √κ) * s)) *
          (ENNReal.ofReal ((s / (t * t * s)) ^ k) * (weight V).densityRatio k x s) := by
        gcongr
        exact Measure.measure_div_le_ofReal_div_pow_mul_densityRatio _ k
          (eball_subset_eball (ENNReal.ofReal_le_ofReal hts)) htts.1
    _ = _ := by
        rw [div_mul_cancel_right₀ hs.ne', ← inv_pow, pow_mul, sq, mul_inv, mul_left_comm]

/-- **Upper semicontinuity of the density** (Simon, *Lectures on Geometric Measure Theory*, 17.8,
for rectifiable varifolds in Euclidean space). Let `U` be open, with
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B ⊆ U`. Then `lim sup_{y → x} Θ^k(‖V‖, y) ≤ Θ^k(‖V‖, x)` at
every `x ∈ U`. The density exists at every point of `U`, by
`TauCeti.grassmannBundle.hasDensity_upperDensity`. -/
theorem limsup_upperDensity_le (hU : IsOpen U)
    (hδ : ∀ y t, eball y (.ofReal t) ⊆ U →
      firstVariationMass I V (eball y (.ofReal t)) ≤ Λ * weight V (eball y (.ofReal t)))
    (hx : x ∈ U) :
    limsup (fun y ↦ (weight V).upperDensity k y) (𝓝 x) ≤ (weight V).upperDensity k x := by
  obtain ⟨e, he, heU⟩ := EMetric.isOpen_iff.1 hU x hx
  obtain ⟨R, -, hR, hRe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hR0 : 0 < R := ENNReal.ofReal_pos.1 hR
  have hRU : eball x (.ofReal R) ⊆ U := (eball_subset_eball hRe.le).trans heU
  -- Normal balls of one radius `ρ₀ ≤ R / 2`, with one curvature bound, about the points near `x`.
  obtain ⟨ρ₀, κ, hρ₀, hρ₀R, hκρ, hev⟩ :=
    exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le (I := I) x (half_pos hR0)
  have hδx : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t)) := by
    filter_upwards [Ioo_mem_nhdsGT hR0] with t ht using
      hδ x t ((eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2.le)).trans hRU)
  refine le_upperDensity_of_forall (m := 2 * k) (L := Λ + k * √κ) hδx fun t ht ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₀ (half_pos hR0))] with s hs
  have hs0 := hs.1
  have hsρ : s < ρ₀ := hs.2.trans_le (min_le_left _ _)
  have hsR : s < R / 2 := hs.2.trans_le (min_le_right _ _)
  have ht' : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, eball_mem_nhds x (ENNReal.ofReal_pos.2 (mul_pos ht' hs0))] with y hy hyx
  obtain ⟨hn, hsec⟩ := hy
  have hyx' : edist y x < .ofReal (t * (1 - t) * s) := hyx
  refine upperDensity_le_of_edist_lt hn subset_rfl (fun q hq _ a ha ↦ hsec q hq a _ ha) hκρ
    (fun r hr ↦ hδ y r ?_) ht hs0 ?_ hyx'
  · -- The ball `B_r(y)` lies in `B_R(x)`, since `d(y, x) + r < s + ρ₀ < R`.
    refine (eball_subset ?_ hyx'.ne_top).trans hRU
    have h1 : t * (1 - t) * s ≤ s := mul_le_of_le_one_left hs0.le (by nlinarith [ht.1, ht.2])
    calc edist y x + .ofReal r ≤ .ofReal (R / 2) + .ofReal (R / 2) := by
          gcongr
          · exact hyx'.le.trans (ENNReal.ofReal_le_ofReal (h1.trans hsR.le))
          · exact hr.2.le.trans hρ₀R
      _ = .ofReal R := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · calc t * t * s ≤ s := mul_le_of_le_one_left hs0.le (by nlinarith [ht.1, ht.2])
      _ < ρ₀ := hsρ

/-- **Upper semicontinuity of the density**, in the language of semicontinuous functions: if
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B` inside an open set `U`, then `Θ^k(‖V‖, ·)` is upper
semicontinuous on `U`. -/
theorem upperSemicontinuousOn_upperDensity (hU : IsOpen U)
    (hδ : ∀ y t, eball y (.ofReal t) ⊆ U →
      firstVariationMass I V (eball y (.ofReal t)) ≤ Λ * weight V (eball y (.ofReal t))) :
    UpperSemicontinuousOn (fun y ↦ (weight V).upperDensity k y) U :=
  upperSemicontinuousOn_iff_limsup_le.2 fun _ hx ↦
    (limsup_le_limsup_of_le nhdsWithin_le_nhds).trans (limsup_upperDensity_le hU hδ hx)

/-- **The lower mass bound from a lower density bound.** Under the hypotheses of
`TauCeti.grassmannBundle.upperDensity_le_exp_mul_densityRatio` on the normal ball `B_ρ₀(x)`, if
`θ ≤ Θ^{*k}(‖V‖, x)`, then `‖V‖(B_ρ(x)) ≥ e^{-(Λ + k √κ) ρ} θ ω_k ρᵏ` for every `0 < ρ < ρ₀`. -/
theorem le_weight_eball_of_le_upperDensity {V' : Set (TangentSpace I x)} {ρ₀ κ : ℝ}
    (h : IsNormalDomain I M x V') (hV' : ball 0 ρ₀ ⊆ V')
    (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ)
    (hκρ : √κ * ρ₀ ≤ π / 2)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t)))
    {θ : ℝ≥0∞} (hθ : θ ≤ (weight V).upperDensity k x) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    ENNReal.ofReal (Real.exp (-((Λ + k * √κ) * ρ))) * θ *
        (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤ weight V (eball x (.ofReal ρ)) := by
  have hθ' := hθ.trans (upperDensity_le_exp_mul_densityRatio h hV' hK hκρ hδ hρ)
  rw [Measure.densityRatio_def, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (unitBallVolume_mul_ofReal_pow_ne_zero k hρ.1))
      (Or.inl (unitBallVolume_mul_ofReal_pow_ne_top k ρ))] at hθ'
  calc ENNReal.ofReal (Real.exp (-((Λ + k * √κ) * ρ))) * θ *
        (unitBallVolume k * ENNReal.ofReal ρ ^ k)
      = ENNReal.ofReal (Real.exp (-((Λ + k * √κ) * ρ))) *
          (θ * (unitBallVolume k * ENNReal.ofReal ρ ^ k)) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (-((Λ + k * √κ) * ρ))) *
          (ENNReal.ofReal (Real.exp ((Λ + k * √κ) * ρ)) * weight V (eball x (.ofReal ρ))) := by
        gcongr
    _ = weight V (eball x (.ofReal ρ)) := ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul _ _

/-- **The density is at least `1` on the support** (Simon, *Lectures on Geometric Measure
Theory*, 17.9, for rectifiable varifolds in Euclidean space). Let `U` be open, with
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every
`y ∈ U`, as for an integral varifold. Then `Θ^{*k}(‖V‖, x) ≥ 1` at every point `x` of `U` in the
support of `‖V‖`. -/
theorem one_le_upperDensity_of_mem_support (hU : IsOpen U)
    (hδ : ∀ y t, eball y (.ofReal t) ⊆ U →
      firstVariationMass I V (eball y (.ofReal t)) ≤ Λ * weight V (eball y (.ofReal t)))
    (h1 : ∀ᵐ y ∂weight V, y ∈ U → 1 ≤ (weight V).upperDensity k y)
    (hx : x ∈ (weight V).support) (hxU : x ∈ U) : 1 ≤ (weight V).upperDensity k x := by
  refine le_trans (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
    (limsup_upperDensity_le hU hδ hxU)
  -- Every open neighbourhood `s` of `x` meets `U` in a set of positive weight, so it contains a
  -- point of `U` where the density is at least `1`.
  rw [(nhds_basis_opens x).frequently_iff]
  rintro s ⟨hxs, hs⟩
  have hpos : weight V (s ∩ U) ≠ 0 := ((Measure.mem_support_iff_forall x).1 hx _
    (inter_mem (hs.mem_nhds hxs) (hU.mem_nhds hxU))).ne'
  obtain ⟨y, hy, hy1⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae h1)
  exact ⟨y, hy.1, hy1 hy.2⟩

/-- **The lower mass bound on the support** (Simon, *Lectures on Geometric Measure Theory*,
17.9(1), for rectifiable varifolds in Euclidean space). Let `U` be open, with
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every
`y ∈ U`. Let `x` be in the support of `‖V‖`, and let `B_ρ₀(x) ⊆ U` be a normal ball on which the
sectional curvatures of the planes containing the radial direction are at most `κ`, with
`√κ ρ₀ ≤ π / 2`. Then `‖V‖(B_ρ(x)) ≥ e^{-(Λ + k √κ) ρ} ω_k ρᵏ` for every `0 < ρ < ρ₀`. -/
theorem le_weight_eball_of_mem_support (hU : IsOpen U)
    (hδ : ∀ y t, eball y (.ofReal t) ⊆ U →
      firstVariationMass I V (eball y (.ofReal t)) ≤ Λ * weight V (eball y (.ofReal t)))
    (h1 : ∀ᵐ y ∂weight V, y ∈ U → 1 ≤ (weight V).upperDensity k y)
    (hx : x ∈ (weight V).support) {V' : Set (TangentSpace I x)} {ρ₀ κ : ℝ}
    (h : IsNormalDomain I M x V') (hV' : ball 0 ρ₀ ⊆ V')
    (hK : ∀ q ∈ eball x (.ofReal ρ₀), q ≠ x → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist x y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a (mgradient I (fun y ↦ (edist x y).toReal) q) ≤ κ)
    (hκρ : √κ * ρ₀ ≤ π / 2) (hρ₀ : eball x (.ofReal ρ₀) ⊆ U) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    ENNReal.ofReal (Real.exp (-((Λ + k * √κ) * ρ))) * (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤
      weight V (eball x (.ofReal ρ)) := by
  have hxU : x ∈ U := hρ₀ (mem_eball_self (ENNReal.ofReal_pos.2 (hρ.1.trans hρ.2)))
  simpa using le_weight_eball_of_le_upperDensity h hV' hK hκρ
    (fun t ht ↦ hδ x t ((eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2.le)).trans hρ₀))
    (one_le_upperDensity_of_mem_support hU hδ h1 hx hxU) hρ

end Semicontinuity

end TauCeti.grassmannBundle
