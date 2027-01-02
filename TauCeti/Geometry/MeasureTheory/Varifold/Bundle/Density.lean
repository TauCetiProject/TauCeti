/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Monotonicity.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.CurvatureBound
import TauCeti.MeasureTheory.Measure.Support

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
each of these ratios (`TauCeti.grassmannBundle.upperDensity_le_exp_mul_densityRatio`). These
consequences of monotonicity hold for any measure, and are taken from
`TauCeti/Geometry/MeasureTheory/Density.lean`
(`MeasureTheory.Measure.hasDensity_upperDensity_of_monotoneOn` and the lemmas after it). Such
normal balls exist, with one radius and one curvature bound for all centres near a given point
(`TauCeti.Manifold.exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le`). So the
existence theorems need no hypothesis on the curvature or on the normal balls.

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
  `‖V‖`-almost everywhere on `U`, then `Θ^{*k}(‖V‖, x) ≥ 1` on `spt ‖V‖ ∩ U` for open `U`, and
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
      ENNReal.ofReal (Real.exp ((Λ + k * √κ) * ρ)) * (weight V).densityRatio k x ρ :=
  Measure.upperDensity_le_exp_mul_densityRatio_of_monotoneOn
    (monotoneOn_exp_mul_densityRatio h hU hK hκρ hδ) hρ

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

/-- **Existence of the density** (Simon, *Lectures on Geometric Measure Theory*, 40.5, on a
Riemannian manifold). If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then the
`k`-dimensional density `Θ^k(‖V‖, x)` of the weight exists. It is finite when `V` is finite on
compact sets, by `TauCeti.grassmannBundle.upperDensity_lt_top`. -/
theorem hasDensity_upperDensity
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass I V (eball x (.ofReal t)) ≤
      Λ * weight V (eball x (.ofReal t))) :
    (weight V).HasDensity k x ((weight V).upperDensity k x) := by
  obtain ⟨ρ₀, κ, hρ₀, h, hK, hκρ, hδ⟩ := exists_isNormalDomain_ball_forall_firstVariationMass_le hδ
  exact Measure.hasDensity_upperDensity_of_monotoneOn hρ₀
    (monotoneOn_exp_mul_densityRatio h subset_rfl hK hκρ hδ)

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
  -- The weighted density ratio is monotone about each such point `y`.
  obtain ⟨ρ₀, κ, hρ₀, hρ₀R, hκρ, hev⟩ :=
    exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le (I := I) x (half_pos hR0)
  refine Measure.limsup_upperDensity_le_of_eventually_monotoneOn (L := Λ + k * √κ) hρ₀ ?_
  filter_upwards [hev, eball_mem_nhds x (ENNReal.ofReal_pos.2 (half_pos hR0))] with y hy hyx
  obtain ⟨hn, hsec⟩ := hy
  have hyx' : edist y x < .ofReal (R / 2) := hyx
  refine monotoneOn_exp_mul_densityRatio hn subset_rfl (fun q hq _ a ha ↦ hsec q hq a _ ha) hκρ
    fun r hr ↦ hδ y r ((eball_subset ?_ hyx'.ne_top).trans hRU)
  -- The ball `B_r(y)` lies in `B_R(x)`, since `d(y, x) + r < R / 2 + ρ₀ ≤ R`.
  calc edist y x + .ofReal r ≤ .ofReal (R / 2) + .ofReal (R / 2) := by
        gcongr
        exact hr.2.le.trans hρ₀R
    _ = .ofReal R := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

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
        (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤ weight V (eball x (.ofReal ρ)) :=
  Measure.le_measure_eball_of_le_upperDensity_of_monotoneOn
    (monotoneOn_exp_mul_densityRatio h hV' hK hκρ hδ) hθ hρ

/-- **The density is at least `1` on the support** (Simon, *Lectures on Geometric Measure
Theory*, 17.9, for rectifiable varifolds in Euclidean space). Let `U` be open, with
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every
`y ∈ U`, as for an integral varifold. Then `Θ^{*k}(‖V‖, x) ≥ 1` at every point `x` of `U` in the
support of `‖V‖`. -/
theorem one_le_upperDensity_of_mem_support (hU : IsOpen U)
    (hδ : ∀ y t, eball y (.ofReal t) ⊆ U →
      firstVariationMass I V (eball y (.ofReal t)) ≤ Λ * weight V (eball y (.ofReal t)))
    (h1 : ∀ᵐ y ∂weight V, y ∈ U → 1 ≤ (weight V).upperDensity k y)
    (hx : x ∈ (weight V).support) (hxU : x ∈ U) : 1 ≤ (weight V).upperDensity k x :=
  Measure.le_of_mem_support_of_ae_le_of_limsup_le hx (hU.mem_nhds hxU) h1
    (limsup_upperDensity_le hU hδ hxU)

/-- **The lower mass bound on the support** (Simon, *Lectures on Geometric Measure Theory*,
17.9(1), for rectifiable varifolds in Euclidean space). Let `‖δV‖(B) ≤ Λ ‖V‖(B)` for every
ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every `y ∈ U`. Let `x` be in the support
of `‖V‖`, and let `B_ρ₀(x) ⊆ U` be a normal ball on which the sectional curvatures of the planes
containing the radial direction are at most `κ`, with `√κ ρ₀ ≤ π / 2`. Then
`‖V‖(B_ρ(x)) ≥ e^{-(Λ + k √κ) ρ} ω_k ρᵏ` for every `0 < ρ < ρ₀`. -/
theorem le_weight_eball_of_mem_support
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
  -- Apply the density bound on the open ball `B_ρ₀(x)`.
  simpa using le_weight_eball_of_le_upperDensity h hV' hK hκρ
    (fun t ht ↦ hδ x t ((eball_subset_eball (ENNReal.ofReal_le_ofReal ht.2.le)).trans hρ₀))
    (one_le_upperDensity_of_mem_support isOpen_eball (fun y t h ↦ hδ y t (h.trans hρ₀))
      (h1.mono fun y hy hyB ↦ hy (hρ₀ hyB)) hx
      (mem_eball_self (ENNReal.ofReal_pos.2 (hρ.1.trans hρ.2)))) hρ

end Semicontinuity

end TauCeti.grassmannBundle
