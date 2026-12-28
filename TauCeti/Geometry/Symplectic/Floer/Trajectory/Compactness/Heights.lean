/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Measure.HeavyWindow
import TauCeti.MeasureTheory.Measure.Strip
import TauCeti.Order.Filter.AtTopBot.Cluster
import TauCeti.Topology.MetricSpace.Infsep

/-!
# The heights of the levels of breaking Floer cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, `H` a `C²` Hamiltonian, `1`-periodic in time, with finitely many
`1`-periodic orbits, each isolated at `t = 0`, as for a nondegenerate Hamiltonian
(`TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`),
and `J_t` almost complex structures. Sizes in `M` are measured through an injective immersion
`e : M → F` into a finite-dimensional normed space, such as a Whitney embedding, with respect to
which the structures are uniformly tame.

When a sequence of Floer cylinders `u_k` breaks, the levels of the limit are read at heights
`σ_k`, and between two consecutive levels the cylinders run along a neck. This file chooses the
heights where the energy concentrates, so that along the necks no window of a fixed length
carries much energy, and shows that this is enough for the levels to fit together: no bound on
the total energy of a neck is needed. The results are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Orbits are apart.** Distinct orbits start at distinct points of `M`, by isolation, and there
  are finitely many, so their starting points are uniformly apart
  (`Set.Finite.exists_pos_forall_eq_of_dist_lt`).
* **A neck without concentrated energy stays near one orbit.** For every `ε > 0` there are
  `δ > 0` and a length `ℓ > 0` such that every Floer solution `u` on a window `(a, b) × ℝ`, of
  period one in `t`, whose energy over `(s, s + ℓ) × [0, 1]` is less than `δ` for every
  subwindow `(s, s + ℓ)` of `(a, b)`, stays within `ε` of a single `1`-periodic orbit on
  `[a + ℓ, b - ℓ] × ℝ`
  (`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window`). The
  energy over the whole window may be arbitrarily large. Each subwindow lies near an orbit by the
  small-energy theorem
  (`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`),
  and overlapping subwindows share a loop, so their orbits are close at `t = 0`; since orbits are
  apart, the orbit cannot change along the neck.
* **Consecutive levels meet.** Let the translates of `u_k` at heights `σ_k` and `σ'_k`, with
  `σ'_k - σ_k → ∞`, converge to levels `g` and `g'`, and suppose that eventually no window of
  length `ℓ` in `(σ_k + R, σ'_k - R)` carries energy `δ`. If `g` converges to an orbit `x` as
  `s → ∞` and `g'` to an orbit `x'` as `s → -∞`, then `x = x'`.
* **The extreme levels reach the end orbits.** If every `u_k` converges to the orbit `x₀` as
  `s → -∞` and eventually no window of length `ℓ` below `σ_k - R` carries energy `δ`, then the
  level at the heights `σ_k`, if it converges to an orbit as `s → -∞`, converges to `x₀`;
  likewise at the positive end. A single `δ` and `ℓ` serve for the matching of consecutive levels
  and of both extreme levels at once (`exists_pos_forall_eq_of_floer_of_tendsto`).
* **Choosing the heights.** For Floer cylinders of bounded energy from `x₀` to `x₁`, along a
  subsequence there are finitely many heights drifting apart, at each of which a window of length
  `ℓ` carries energy at least `δ`, such that every window of length `ℓ` far from all of them
  carries energy less than `δ`
  (`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le` applied to the energy
  distributions `TauCeti.stripMeasure`). Along every further subsequence,
  the levels at consecutive heights meet, the lowest starts at `x₀` and the highest ends at `x₁`,
  and without heights `x₀ = x₁` (`exists_pos_forall_exists_strictMono_heights_of_floer`).
* **Choosing the heights along an end.** For Floer solutions of bounded energy on a half-cylinder
  `(a, ∞) × ℝ` converging to `x₁` as `s → ∞`, as on an end of a punctured surface read in an end
  chart, the heights are chosen along the end: they escape to `∞`, and no window of length `ℓ`
  far from them and from the base `a` carries energy `δ`. Along every further subsequence the
  levels at consecutive heights meet, the highest ends at `x₁`, and the lowest starts at the end
  orbit of the limit of the solutions themselves on the half-cylinder, which without heights is
  `x₁` (`exists_pos_forall_exists_strictMono_heights_of_floer_Ioi`). The mirror statement for
  half-cylinders `(-∞, a) × ℝ` converging to `x₀` as `s → -∞`, such as the negative end of a
  continuation cylinder, is `exists_pos_forall_exists_strictMono_heights_of_floer_Iio`.
* **Choosing the heights along a neck.** For Floer solutions of bounded energy on bands
  `(a, b_k) × ℝ` with `b_k → ∞`, as on the long necks of a family of punctured surfaces whose
  neck lengths tend to `∞`, the heights are chosen inside the bands: they escape from both ends,
  and no window of length `ℓ` far from them and from both ends carries energy `δ`. Along every
  further subsequence the levels at consecutive heights meet, the lowest starts at the end orbit
  of the limit of the solutions read from the bottom of the band, the highest ends at the end
  orbit of their limit read from the top, and without heights these two orbits agree
  (`exists_pos_forall_exists_strictMono_heights_of_floer_Ioo`).

In the statements on the choice of the heights, every energy `δ` below a threshold `δ₀` and every
length `ℓ` above a threshold `ℓ₀` will do, so that `δ` and `ℓ` can be adapted to further estimates
on necks whose windows of length `ℓ` carry energy less than `δ`. One of them is that for a closed
form `ω` such necks carry little energy away from their ends
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Energy`).

Convergence is only used at `t = 0`, which determines an orbit. Compare
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, where the same matching is
derived from the hypothesis that no energy at all is lost along the necks.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Set Filter Topology MeasureTheory Function Metric
open scoped ENNReal Manifold

namespace TauCeti

namespace SmoothTwoForm.IsNondegenerate

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Two orbits whose starting points are within `a` and `b` of a common point `p`, measured
through `e`, agree if orbits closer than `ρ ≥ a + b` at `t = 0` agree. -/
private theorem eq_of_dist_lt_of_dist_lt {ρ a b : ℝ}
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    {x y : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) {p : F}
    (hxp : dist (e (x 0)) p < a) (hpy : dist p (e (y 0)) < b) (hab : a + b ≤ ρ) : x = y :=
  hsep x hx y hy (((dist_triangle _ p _).trans_lt (add_lt_add hxp hpy)).trans_le hab)

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Two orbits whose starting points are linked, measured through `e`, by a chain
`e (x 0), q, p, e (y 0)` of steps shorter than `a`, `b` and `c` agree if orbits closer than
`ρ ≥ a + b + c` at `t = 0` agree. -/
private theorem eq_of_dist_lt_of_dist_lt_of_dist_lt {ρ a b c : ℝ}
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    {x y : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) {p q : F}
    (hxq : dist (e (x 0)) q < a) (hqp : dist q p < b) (hpy : dist p (e (y 0)) < c)
    (habc : a + b + c ≤ ρ) : x = y :=
  hsep x hx y hy (((dist_triangle4 _ q p _).trans_lt
    (add_lt_add (add_lt_add hxq hqp) hpy)).trans_le habc)

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Finitely many orbits, each isolated at `t = 0`, start at points that are uniformly apart,
measured through an injective `e`: orbits closer than some `ρ > 0` at `t = 0` agree. -/
private theorem exists_pos_forall_eq_of_dist_lt_of_injective (he_inj : Injective e)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ ρ > 0, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x' :=
  hfin.exists_pos_forall_eq_of_dist_lt (f := fun x ↦ e (x 0))
    fun x hx x' hx' h ↦ (hiso x' hx').self_of_nhds x hx (he_inj h)

/-! ### A neck without concentrated energy -/

/-- **A Floer cylinder without concentrated energy stays near a single orbit.** Under the
hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`, suppose
moreover that `H` has only finitely many `1`-periodic orbits. Then for every `ε > 0` there are
`δ > 0` and a length `ℓ > 0` with the following property. Let `u` be `C³` on a window
`(a, b) × ℝ` with `a + ℓ ≤ b - ℓ`, of period one in `t` there, solving the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there. If the energy of `u` over `(s, s + ℓ) × [0, 1]` is
less than `δ` for every `s` with `a ≤ s` and `s + ℓ ≤ b`, then there is a `1`-periodic orbit `x`
such that `e(u(s, t))` is within `ε` of `e(x(t))` for all `s ∈ [a + ℓ, b - ℓ]` and all `t`. No
bound on the energy of `u` over the whole window is assumed. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ε := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt_of_injective he_inj hiso hfin
  obtain ⟨δ, hδ, η, hη, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer hH hHper hJ hX he
      he_inj hde hc hJc hiso (ε := min ε (ρ / 2)) (lt_min hε (by positivity))
  refine ⟨δ, hδ, 2 * η + 1, by positivity, fun u a b hab hu hper hfl hW ↦ ?_⟩
  -- Every loop at a height `s ∈ [a + η, b - η - 1]`, and the next unit of loops, lies near an
  -- orbit, by the small-energy theorem on the subwindow `(s - η, s + η + 1)`.
  have hloc : ∀ s ∈ Icc (a + η) (b - η - 1),
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s' ∈ Icc s (s + 1), ∀ t, dist (e (u (s', t))) (e (x t)) < min ε (ρ / 2) := by
    intro s hs
    have hsub : Ioo (s - η) (s - η + (2 * η + 1)) ⊆ Ioo a b :=
      Ioo_subset_Ioo (by linarith [hs.1]) (by linarith [hs.2])
    obtain ⟨x, hx, hxd⟩ := hneck (a := s - η) (b := s - η + (2 * η + 1)) (by linarith)
      (hu.mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper s (hsub hs))
      (fun z hz ↦ hfl z ⟨hsub hz.1, hz.2⟩) (hW _ (by linarith [hs.1]) (by linarith [hs.2]))
    exact ⟨x, hx, fun s' hs' ↦ hxd s' ⟨by linarith [hs'.1], by linarith [hs'.2]⟩⟩
  have ha : a + η ∈ Icc (a + η) (b - η - 1) := ⟨le_rfl, by linarith⟩
  have : Nonempty (ℝ → M) := ⟨(hloc _ ha).choose⟩
  choose! y hyP hy using hloc
  -- Two subwindows one unit apart share a loop, so their orbits are within `ρ` at `t = 0`.
  have hstep : ∀ s ∈ Icc (a + η) (b - η - 1), ∀ s' ∈ Icc (a + η) (b - η - 1), s ≤ s' →
      s' ≤ s + 1 → y s = y s' := by
    intro s hs s' hs' hss' hs's
    exact eq_of_dist_lt_of_dist_lt hsep (hyP s hs) (hyP s' hs')
      ((dist_comm _ _).trans_lt (hy s hs s' ⟨hss', hs's⟩ 0)) (hy s' hs' s' ⟨le_rfl, by linarith⟩ 0)
      (by linarith [min_le_right ε (ρ / 2)])
  -- So the orbit is locally constant along the connected window `[a + η, b - η - 1]`.
  have hlc : IsLocallyConstant fun s : Icc (a + η) (b - η - 1) ↦ y s := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ ?_
    filter_upwards [(continuous_subtypeVal.tendsto s).eventually
      (Metric.ball_mem_nhds (s : ℝ) one_pos)] with s' hs'
    rw [Real.dist_eq, abs_sub_lt_iff] at hs'
    rcases le_total (s' : ℝ) s with h | h
    · exact hstep _ s'.property _ s.property h (by linarith)
    · exact (hstep _ s.property _ s'.property h (by linarith)).symm
  have : PreconnectedSpace (Icc (a + η) (b - η - 1)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨y (a + η), hyP _ ha, fun s hs t ↦ ?_⟩
  -- The loop at `s` lies in the unit after `min s (b - η - 1)`.
  have hs₀ : min s (b - η - 1) ∈ Icc (a + η) (b - η - 1) :=
    ⟨le_min (by linarith [hs.1]) (by linarith), min_le_right _ _⟩
  rw [← hlc.apply_eq_of_preconnectedSpace ⟨_, hs₀⟩ ⟨_, ha⟩]
  refine (hy _ hs₀ s ⟨min_le_left _ _, ?_⟩ t).trans_le (min_le_left _ _)
  rw [← min_add_add_right]
  exact le_min (by linarith) (by linarith [hs.2])

variable (ω H J e) in
omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Every Floer solution on a window `(a, b) × ℝ`, of period one in `t`, none of whose
subwindows `(s, s + ℓ) × [0, 1]` carries energy `δ`, stays within `ε` of a single `1`-periodic
orbit on `[a + ℓ, b - ℓ] × ℝ`, measured through `e`. This is the conclusion of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window`. -/
private abbrev IsNeckNearOrbit (δ ℓ ε : ℝ) : Prop :=
  ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
    (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
    (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
    (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
        ENNReal.ofReal δ) →
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ε

/-- The constants of the matching arguments: orbits closer than `ρ > 0` at `t = 0` agree, and for
some `δ₀ > 0` and `ℓ₀ > 0`, every neck none of whose windows of length `ℓ ≥ ℓ₀` carries energy
`δ ≤ δ₀` stays within `ρ / 4` of a single orbit. -/
private theorem exists_pos_forall_eq_and_isNeckNearOrbit
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ ρ > 0, (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x') ∧
      ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, δ ≤ δ₀ → ℓ₀ ≤ ℓ → IsNeckNearOrbit ω H J e δ ℓ (ρ / 4) := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt_of_injective he_inj hiso hfin
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, hwin⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hω hH hHper
      hJ hX he he_inj hde hc hJc hiso hfin (ε := ρ / 4) (by positivity)
  refine ⟨ρ, hρ, hsep, δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hℓ u a b hab hu hper hfl hlight ↦ ?_⟩
  -- Windows of length `ℓ₀` lie in windows of length `ℓ`, so they are light as well.
  obtain ⟨x, hx, hxu⟩ := hwin (by linarith) hu hper hfl fun s hs hsb ↦
    setLIntegral_Ioo_add_prod_lt_of_le (ENNReal.ofReal_le_ofReal hδ) hℓ (by linarith) hlight hs hsb
  exact ⟨x, hx, fun s hs ↦ hxu s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-! ### Consecutive and extreme levels -/

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The matching of consecutive levels across a neck, for a margin `ℓ` and an energy `δ` at which
every neck without concentrated energy stays within `ρ / 4` of a single orbit, and orbits closer
than `ρ` at `t = 0` agree. -/
private theorem eq_of_window_of_tendsto_sub_atTop
    {ρ δ ℓ : ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    (hwin : IsNeckNearOrbit ω H J e δ ℓ (ρ / 4))
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hR : ∃ R, ∀ᶠ k in atTop, ∀ s, σ k + R ≤ s → s + ℓ ≤ σ' k - R →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
          ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, Tendsto (fun k ↦ e (u k (s + σ k, 0))) atTop (𝓝 (e (g (s, 0)))))
    (hg' : ∀ᶠ s in atBot, Tendsto (fun k ↦ e (u k (s + σ' k, 0))) atTop (𝓝 (e (g' (s, 0)))))
    {x x' : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hx' : x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hgx : Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))))
    (hg'x : Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0)))) : x = x' := by
  obtain ⟨R₀, hR₀⟩ := hR
  set R := max R₀ 0
  -- A height far up in `g` and one far down in `g'`, where the levels are close to their orbits.
  obtain ⟨s, hs, hsx, hsR⟩ := (hg.and ((Metric.tendsto_nhds.1 hgx (ρ / 4) (by positivity)).and
    (eventually_ge_atTop (R + ℓ)))).exists
  obtain ⟨s', hs', hs'x, hs'R⟩ := (hg'.and ((Metric.tendsto_nhds.1 hg'x (ρ / 4)
    (by positivity)).and (eventually_le_atBot (-(R + ℓ))))).exists
  -- For one large `k`, the neck `(σ_k + R, σ'_k - R)` stays near a single orbit `y`.
  obtain ⟨k, hk, hks, hks', hkσ⟩ := (hR₀.and ((Metric.tendsto_nhds.1 hs (ρ / 4)
    (by positivity)).and ((Metric.tendsto_nhds.1 hs' (ρ / 4) (by positivity)).and
    (hσ.eventually_ge_atTop (s - s' + 2 * (R + ℓ)))))).exists
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : Ioo (σ k + R) (σ' k - R) ⊆ Ioo (σ k) (σ' k) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  obtain ⟨y, hy, hyd⟩ := hwin (a := σ k + R) (b := σ' k - R) (by linarith)
    ((hu k).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper k s (hsub hs))
    (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩) (fun s'' hs'' hs''ℓ ↦ hk s'' (by linarith) (by linarith))
  have h₁ := hyd (s + σ k) ⟨by linarith, by linarith⟩ 0
  have h₂ := hyd (s' + σ' k) ⟨by linarith, by linarith⟩ 0
  -- Both orbits are within `3 ρ / 4` of `y` at `t = 0`, hence equal to it.
  have hxy : x = y := eq_of_dist_lt_of_dist_lt_of_dist_lt hsep hx hy
    ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks) h₁ (by linarith)
  have hx'y : x' = y := eq_of_dist_lt_of_dist_lt_of_dist_lt hsep hx' hy
    ((dist_comm _ _).trans_lt hs'x) ((dist_comm _ _).trans_lt hks') h₂ (by linarith)
  rw [hxy, hx'y]

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The matching of the lowest level with the start orbit, under the hypotheses of
`eq_of_window_of_tendsto_sub_atTop`. -/
private theorem eq_of_window_of_tendsto_atBot
    {ρ δ ℓ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    (hwin : IsNeckNearOrbit ω H J e δ ℓ (ρ / 4))
    {u : ℕ → ℝ × ℝ → M} {σ : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio (σ k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Iio (σ k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Iio (σ k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hR : ∃ R, ∀ᶠ k in atTop, ∀ s, s + ℓ ≤ σ k - R →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
          ENNReal.ofReal δ)
    {x₀ : ℝ → M} (hx₀ : x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hux₀ : ∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0))))
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atBot, Tendsto (fun k ↦ e (u k (s + σ k, 0))) atTop (𝓝 (e (g (s, 0)))))
    {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hgx : Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0)))) : x = x₀ := by
  obtain ⟨R₀, hR₀⟩ := hR
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  -- A height far down in `g`, where the level is close to its orbit.
  obtain ⟨s, hs, hsx, hsR⟩ := (hg.and ((Metric.tendsto_nhds.1 hgx (ρ / 4) (by positivity)).and
    (eventually_le_atBot (-(R + ℓ))))).exists
  obtain ⟨k, hk, hks⟩ := (hR₀.and (Metric.tendsto_nhds.1 hs (ρ / 4) (by positivity))).exists
  -- A height `w` further down at which `u_k` is close to `x₀`.
  obtain ⟨w, hw, hws⟩ := ((Metric.tendsto_nhds.1 (hux₀ k) (ρ / 4) (by positivity)).and
    (eventually_le_atBot (s + σ k))).exists
  -- The window `(w - ℓ, σ_k - R)` stays near a single orbit `y`.
  have hsub : Ioo (w - ℓ) (σ k - R) ⊆ Iio (σ k) := Ioo_subset_Iio_self.trans
    (Iio_subset_Iio (by linarith))
  obtain ⟨y, hy, hyd⟩ := hwin (a := w - ℓ) (b := σ k - R) (by linarith)
    ((hu k).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper k s (hsub hs))
    (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩)
    (fun s'' _ hs''ℓ ↦ hk s'' (by linarith [le_max_left R₀ 0]))
  have h₁ := hyd w ⟨by linarith, by linarith⟩ 0
  have h₂ := hyd (s + σ k) ⟨by linarith, by linarith⟩ 0
  have hx₀y : x₀ = y :=
    eq_of_dist_lt_of_dist_lt hsep hx₀ hy ((dist_comm _ _).trans_lt hw) h₁ (by linarith)
  have hxy : x = y := eq_of_dist_lt_of_dist_lt_of_dist_lt hsep hx hy
    ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks) h₂ (by linarith)
  rw [hxy, hx₀y]

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The matching of the highest level with the end orbit, under the hypotheses of
`eq_of_window_of_tendsto_sub_atTop`. -/
private theorem eq_of_window_of_tendsto_atTop
    {ρ δ ℓ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    (hwin : IsNeckNearOrbit ω H J e δ ℓ (ρ / 4))
    {u : ℕ → ℝ × ℝ → M} {σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioi (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioi (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hR : ∃ R, ∀ᶠ k in atTop, ∀ s, σ' k + R ≤ s →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
          ENNReal.ofReal δ)
    {x₁ : ℝ → M} (hx₁ : x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hux₁ : ∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0))))
    {g' : ℝ × ℝ → M}
    (hg' : ∀ᶠ s in atTop, Tendsto (fun k ↦ e (u k (s + σ' k, 0))) atTop (𝓝 (e (g' (s, 0)))))
    {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hg'x : Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0)))) : x = x₁ := by
  obtain ⟨R₀, hR₀⟩ := hR
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  -- A height far up in `g'`, where the level is close to its orbit.
  obtain ⟨s, hs, hsx, hsR⟩ := (hg'.and ((Metric.tendsto_nhds.1 hg'x (ρ / 4)
    (by positivity)).and (eventually_ge_atTop (R + ℓ)))).exists
  obtain ⟨k, hk, hks⟩ := (hR₀.and (Metric.tendsto_nhds.1 hs (ρ / 4) (by positivity))).exists
  -- A height `w` further up at which `u_k` is close to `x₁`.
  obtain ⟨w, hw, hws⟩ := ((Metric.tendsto_nhds.1 (hux₁ k) (ρ / 4) (by positivity)).and
    (eventually_ge_atTop (s + σ' k))).exists
  -- The window `(σ'_k + R, w + ℓ)` stays near a single orbit `y`.
  have hsub : Ioo (σ' k + R) (w + ℓ) ⊆ Ioi (σ' k) := Ioo_subset_Ioi_self.trans
    (Ioi_subset_Ioi (by linarith))
  obtain ⟨y, hy, hyd⟩ := hwin (a := σ' k + R) (b := w + ℓ) (by linarith)
    ((hu k).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper k s (hsub hs))
    (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩)
    (fun s'' hs'' _ ↦ hk s'' (by linarith [le_max_left R₀ 0]))
  have h₁ := hyd w ⟨by linarith, by linarith⟩ 0
  have h₂ := hyd (s + σ' k) ⟨by linarith, by linarith⟩ 0
  have hx₁y : x₁ = y :=
    eq_of_dist_lt_of_dist_lt hsep hx₁ hy ((dist_comm _ _).trans_lt hw) h₁ (by linarith)
  have hxy : x = y := eq_of_dist_lt_of_dist_lt_of_dist_lt hsep hx hy
    ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks) h₂ (by linarith)
  rw [hxy, hx₁y]

/-- **Consecutive levels meet, and the extreme levels reach the end orbits.** Under the
hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ > 0` and `ℓ > 0` with the following three properties, for solutions on bands and on
half-cylinders as at the ends of punctured domains.

* **Consecutive levels meet across a neck.** Let `u_k` be `C³` Floer solutions on
  `(σ_k, σ'_k) × ℝ`, of period one in `t` there, with `σ'_k - σ_k → ∞`, and suppose that for some
  `R` and all large `k`, every window `(s, s + ℓ)` in `(σ_k + R, σ'_k - R)` carries energy less
  than `δ` over `(s, s + ℓ) × [0, 1]`. Let `e(u_k(s + σ_k, 0)) → e(g(s, 0))` for all large `s`
  and `e(u_k(s + σ'_k, 0)) → e(g'(s, 0))` for all `s` close enough to `-∞`. If `e(g(s, 0))`
  converges to `e(x(0))` as `s → ∞` and `e(g'(s, 0))` to `e(x'(0))` as `s → -∞`, for
  `1`-periodic orbits `x` and `x'`, then `x = x'`: the end orbit of the lower level is the start
  orbit of the upper level.
* **The lowest level starts at the common start orbit.** Let `u_k` be `C³` Floer solutions on
  the half-cylinders `(-∞, σ_k) × ℝ`, of period one in `t` there, with `e(u_k(s, 0)) → e(x₀(0))`
  as `s → -∞` for a `1`-periodic orbit `x₀`, and suppose that for some `R` and all large `k`,
  every window `(s, s + ℓ)` below `σ_k - R` carries energy less than `δ`. Let
  `e(u_k(s + σ_k, 0)) → e(g(s, 0))` for all `s` close enough to `-∞`. If `e(g(s, 0))` converges
  to `e(x(0))` as `s → -∞` for a `1`-periodic orbit `x`, then `x = x₀`.
* **The highest level ends at the common end orbit.** Symmetrically, for `C³` Floer solutions on
  `(σ'_k, ∞) × ℝ` converging to `x₁` as `s → ∞`, with every window above `σ'_k + R` carrying
  energy less than `δ` for all large `k`, a limit `g'` of the translates at `σ'_k` converging to
  an orbit `x` as `s → ∞` has `x = x₁`. -/
theorem exists_pos_forall_eq_of_floer_of_tendsto
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ > 0, ∃ ℓ > 0,
      (∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ σ' : ℕ → ℝ⦄,
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ)) →
        (∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1) →
        (∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
        Tendsto (fun k ↦ σ' k - σ k) atTop atTop →
        (∃ R, ∀ᶠ k in atTop, ∀ s, σ k + R ≤ s → s + ℓ ≤ σ' k - R →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
              ENNReal.ofReal δ) →
        ∀ ⦃g g' : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun k ↦ e (u k (s + σ k, 0))) atTop (𝓝 (e (g (s, 0))))) →
        (∀ᶠ s in atBot, Tendsto (fun k ↦ e (u k (s + σ' k, 0))) atTop (𝓝 (e (g' (s, 0))))) →
        ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
        Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
      (∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ : ℕ → ℝ⦄,
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio (σ k) ×ˢ univ)) →
        (∀ k, ∀ s ∈ Iio (σ k), Periodic (fun t ↦ u k (s, t)) 1) →
        (∀ k, ∀ z ∈ Iio (σ k) ×ˢ univ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
        (∃ R, ∀ᶠ k in atTop, ∀ s, s + ℓ ≤ σ k - R →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
              ENNReal.ofReal δ) →
        ∀ ⦃x₀ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
        ∀ ⦃g : ℝ × ℝ → M⦄,
        (∀ᶠ s in atBot, Tendsto (fun k ↦ e (u k (s + σ k, 0))) atTop (𝓝 (e (g (s, 0))))) →
        ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = x₀) ∧
      (∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ' : ℕ → ℝ⦄,
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi (σ' k) ×ˢ univ)) →
        (∀ k, ∀ s ∈ Ioi (σ' k), Periodic (fun t ↦ u k (s, t)) 1) →
        (∀ k, ∀ z ∈ Ioi (σ' k) ×ˢ univ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
        (∃ R, ∀ᶠ k in atTop, ∀ s, σ' k + R ≤ s →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
              ENNReal.ofReal δ) →
        ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
        ∀ ⦃g' : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun k ↦ e (u k (s + σ' k, 0))) atTop (𝓝 (e (g' (s, 0))))) →
        ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
        Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁) := by
  obtain ⟨ρ, hρ, hsep, δ, hδ, ℓ, hℓ, hwin⟩ := exists_pos_forall_eq_and_isNeckNearOrbit
    hω hH hHper hJ hX he he_inj hde hc hJc hiso hfin
  replace hwin := hwin le_rfl le_rfl
  exact ⟨δ, hδ, ℓ, hℓ, fun _ _ _ hu hper hfl hσ hR _ _ hg hg' _ _ hx hx' hgx hg'x ↦
    eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin hu hper hfl hσ hR hg hg' hx hx' hgx hg'x,
    fun _ _ hu hper hfl hR _ hx₀ hux₀ _ hg _ hx hgx ↦
      eq_of_window_of_tendsto_atBot hρ hsep hwin hu hper hfl hR hx₀ hux₀ hg hx hgx,
    fun _ _ hu hper hfl hR _ hx₁ hux₁ _ hg' _ hx hg'x ↦
      eq_of_window_of_tendsto_atTop hρ hsep hwin hu hper hfl hR hx₁ hux₁ hg' hx hg'x⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- A Floer cylinder from `x₀` to `x₁` none of whose windows of length `ℓ` carries energy `δ`
stays near a single orbit, so `x₀ = x₁`, under the hypotheses of
`eq_of_window_of_tendsto_sub_atTop`. -/
private theorem eq_of_window_of_tendsto_atBot_of_tendsto_atTop
    {ρ δ ℓ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    (hwin : IsNeckNearOrbit ω H J e δ ℓ (ρ / 4))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 v)
    (hper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap)
    (hlight : ∀ s, ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) < ENNReal.ofReal δ)
    {x₀ x₁ : ℝ → M} (hx₀ : x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hx₁ : x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hvx₀ : Tendsto (fun s ↦ e (v (s, 0))) atBot (𝓝 (e (x₀ 0))))
    (hvx₁ : Tendsto (fun s ↦ e (v (s, 0))) atTop (𝓝 (e (x₁ 0)))) : x₀ = x₁ := by
  obtain ⟨w₀, hw₀⟩ := (Metric.tendsto_nhds.1 hvx₀ (ρ / 4) (by positivity)).exists
  obtain ⟨w₁, hw₁, hw₁w₀⟩ := ((Metric.tendsto_nhds.1 hvx₁ (ρ / 4)
    (by positivity)).and (eventually_ge_atTop w₀)).exists
  -- The window `(w₀ - ℓ, w₁ + ℓ)` stays near a single orbit `y`.
  obtain ⟨y, hy, hyd⟩ := hwin (a := w₀ - ℓ) (b := w₁ + ℓ) (by linarith) hv.contMDiffOn
    (fun s _ ↦ hper s) (fun z _ ↦ hfl z) fun s _ _ ↦ hlight s
  have h₀ := hyd w₀ ⟨by linarith, by linarith⟩ 0
  have h₁ := hyd w₁ ⟨by linarith, by linarith⟩ 0
  have hx₀y : x₀ = y :=
    eq_of_dist_lt_of_dist_lt hsep hx₀ hy ((dist_comm _ _).trans_lt hw₀) h₀ (by linarith)
  have hx₁y : x₁ = y :=
    eq_of_dist_lt_of_dist_lt hsep hx₁ hy ((dist_comm _ _).trans_lt hw₁) h₁ (by linarith)
  rw [hx₀y, hx₁y]

/-! ### Choosing the heights -/

/-- **The heights of the levels of a breaking sequence of Floer cylinders.** Under the hypotheses
of `exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ₀ > 0` and `ℓ₀ > 0` such that all `0 < δ ≤ δ₀` and `ℓ ≥ ℓ₀` have the following property. Let `u_k`
be `C³` Floer cylinders of period one in `t`, of energies at most `B < ∞` over `ℝ × [0, 1]`, with
`e(u_k(s, 0))` converging to `e(x₀(0))` as `s → -∞` and to `e(x₁(0))` as `s → ∞`, for `1`-periodic
orbits `x₀` and `x₁`. Then along a subsequence `φ` there are finitely many heights `σ i n`, `i < m`,
such that:

* the heights drift apart: `σ j n - σ i n → ∞` for `i < j < m`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries
  energy at least `δ`;
* away from the heights no energy concentrates: for some `D`, every window `(s, s + ℓ)` of
  `u_(φ n)` with `s` more than `D` from every height `σ i n` carries energy less than `δ`;
* if there is no height, then `x₀ = x₁`;
* along every further subsequence `χ`, the levels read at the heights fit together: if the
  translates of `u_(φ (χ n))` at the heights `σ i (χ n)` and `σ (i + 1) (χ n)` converge at `t = 0`
  to `g` and `g'`, far up and far down respectively, and `g` converges to an orbit `x` as
  `s → ∞` and `g'` to an orbit `x'` as `s → -∞`, then `x = x'`; the level at the lowest height
  starts at `x₀` and the level at the highest height ends at `x₁`, in the same sense.

The heights are chosen where the energy concentrates
(`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le`, applied to the energy
distributions `TauCeti.stripMeasure`), and the necks between consecutive heights, where no window
of length `ℓ` carries energy `δ`, stay near single orbits. -/
theorem exists_pos_forall_exists_strictMono_heights_of_floer
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ℓ₀ ≤ ℓ →
      ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) → (∀ k s, Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) →
      ∀ ⦃x₀ x₁ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ,
        (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, (∀ i < m, D < |s - σ i n|) → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
            ENNReal.ofReal δ) ∧
        (m = 0 → x₀ = x₁) ∧
        ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
          (∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ i (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (i + 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
          (0 < m → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ 0 (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = x₀) ∧
          (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (m - 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁) := by
  obtain ⟨ρ, hρ, hsep, δ₀, hδ₀, ℓ₀, hℓ₀, hwin⟩ := exists_pos_forall_eq_and_isNeckNearOrbit hω hH
    hHper hJ hX he he_inj hde hc hJc hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hδ' hℓ' u B hB hu hper hfl hBk x₀ x₁ hx₀ hx₁
    hux₀ hux₁ ↦ ?_⟩
  obtain ⟨hℓ, hwin⟩ := And.intro (hℓ₀.trans_le hℓ') (hwin hδ' hℓ')
  -- The heights are where the energy distributions along the `s`-axis concentrate.
  have hν (k : ℕ) (s : ℝ) := stripMeasure_apply (ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun w ↦ H w.2) (u k)) (measurableSet_Ioo (a := s) (b := s + ℓ))
  obtain ⟨φ, hφ, m, σ, D, hσ, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le
      (fun k ↦ stripMeasure (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))) hB
      (fun k ↦ (stripMeasure_univ _).trans_le (hBk k)) (ENNReal.ofReal_pos.2 hδ).ne' hℓ
  -- Away from the heights, every window of length `ℓ` carries energy less than `δ`.
  have hlight : ∀ n s, (∀ j < m, D < |s - σ j n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
          ENNReal.ofReal δ := fun n s hs ↦ by
    rw [← hν]
    exact not_le.1 fun h ↦ (hcov n s h).elim fun j ⟨hj, hjD⟩ ↦ (hs j hj).not_ge hjD
  have hord := eventually_forall_le_of_tendsto_sub_atTop hσ
  have hD : D < |D| + 1 := by linarith [le_abs_self D]
  refine ⟨φ, hφ, m, σ, hσ, fun i hi n ↦ (hν _ _) ▸ hheavy i hi n, ⟨D, hlight⟩, fun hm ↦
    eq_of_window_of_tendsto_atBot_of_tendsto_atTop hρ hsep hwin (hu _) (hper _) (hfl _)
      (fun s ↦ hlight 0 s fun j hj ↦ absurd hj (by omega)) hx₀ hx₁ (hux₀ _) (hux₁ _),
    fun χ hχ ↦ ⟨fun i hi g g' hg hg' x x' hx hx' hgx hg'x ↦ ?_, fun _ g hg x hx hgx ↦ ?_,
      fun hm g' hg' x hx hg'x ↦ ?_⟩⟩
  · -- Between consecutive heights every window of length `ℓ` far from both is light.
    refine eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ i (χ n)) (σ' := fun n ↦ σ (i + 1) (χ n)) (fun _ ↦ (hu _).contMDiffOn)
      (fun _ s _ ↦ hper _ s) (fun _ z _ ↦ hfl _ z)
      ((hσ i (i + 1) (by omega) hi).comp hχ.tendsto_atTop) ⟨|D| + 1, ?_⟩ hg hg' hx hx' hgx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    refine hlight (χ n) s fun j hj ↦ lt_abs.2 ?_
    rcases le_or_gt j i with hji | hji
    · exact Or.inl (by linarith [hn j i hji (by omega)])
    · exact Or.inr (by linarith [hn (i + 1) j hji hj])
  · -- Below the lowest height every window of length `ℓ` far from it is light.
    refine eq_of_window_of_tendsto_atBot hρ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ 0 (χ n)) (fun _ ↦ (hu _).contMDiffOn) (fun _ s _ ↦ hper _ s)
      (fun _ z _ ↦ hfl _ z) ⟨|D| + 1, ?_⟩ hx₀ (fun _ ↦ hux₀ _) hg hx hgx
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs
    exact hlight (χ n) s fun j hj ↦ lt_abs.2 (Or.inr (by linarith [hn 0 j (Nat.zero_le _) hj]))
  · -- Above the highest height every window of length `ℓ` far from it is light.
    refine eq_of_window_of_tendsto_atTop hρ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ' := fun n ↦ σ (m - 1) (χ n)) (fun _ ↦ (hu _).contMDiffOn) (fun _ s _ ↦ hper _ s)
      (fun _ z _ ↦ hfl _ z) ⟨|D| + 1, ?_⟩ hx₁ (fun _ ↦ hux₁ _) hg' hx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs
    refine hlight (χ n) s fun j hj ↦ lt_abs.2 (Or.inl ?_)
    linarith [hn j (m - 1) (by omega) (by omega)]

/-! ### Choosing the heights along an end -/

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] in
/-- The heights along the end `(a, ∞)` of the energy distributions of maps `u_k` with energies at
most `B < ∞` over `(a, ∞) × [0, 1]`: they drift apart and escape to `∞` above `a`, the window of
length `ℓ` at each height carries energy at least `δ`, and every window of length `ℓ` starting at
`s ≥ a + D` more than `D` from every height carries energy less than `δ`. -/
private theorem exists_strictMono_heights_Ioi {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {a : ℝ}
    {u : ℕ → ℝ × ℝ → M} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBk : ∀ k, ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧ (∀ i < m, ∀ n, a < σ i n) ∧
      (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
      ∀ n s, a + D ≤ s → (∀ i < m, D < |s - σ i n|) →
        ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
            ENNReal.ofReal δ := by
  -- The energy distributions along the end, restricted to `(a, ∞)`.
  set ν : ℕ → Measure ℝ := fun k ↦ (stripMeasure (ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun w ↦ H w.2) (u k))).restrict (Ioi a) with hν_def
  have hν (k : ℕ) {s : ℝ} (hs : a ≤ s) : ν k (Ioo s (s + ℓ)) = ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) := by
    rw [hν_def, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      stripMeasure_apply _ measurableSet_Ioo]
  obtain ⟨φ, hφ, m, σ, D, hσ, htop, ha, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero ν hB
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply_univ, stripMeasure_apply _ measurableSet_Ioi]
        exact hBk k)
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply measurableSet_Iic, (Iic_disjoint_Ioi le_rfl).inter_eq,
          measure_empty])
      (ENNReal.ofReal_pos.2 hδ).ne' hℓ
  refine ⟨φ, hφ, m, σ, max D 0, hσ, htop, ha,
    fun i hi n ↦ (hν _ (ha i hi n).le) ▸ hheavy i hi n, fun n s has hs ↦ ?_⟩
  rw [← hν _ (by linarith [le_max_right D 0])]
  exact not_le.1 fun h ↦ (hcov n s (by linarith [le_max_left D 0]) h).elim
    fun j ⟨hj, hjD⟩ ↦ (hs j hj).not_ge (hjD.trans (le_max_left D 0))

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] in
/-- The heights along the end `(-∞, a)` of the energy distributions of maps `u_k` with energies at
most `B < ∞` over `(-∞, a) × [0, 1]`: the mirror image of `exists_strictMono_heights_Ioi`, with
heights escaping to `-∞` and windows `(s, s + ℓ)` with `s + D ≤ a`. -/
private theorem exists_strictMono_heights_Iio {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {a : ℝ}
    {u : ℕ → ℝ × ℝ → M} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBk : ∀ k, ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atBot) ∧ (∀ i < m, ∀ n, σ i n + ℓ < a) ∧
      (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
      ∀ n s, s + D ≤ a → (∀ i < m, D < |s - σ i n|) →
        ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
            ENNReal.ofReal δ := by
  -- The energy distributions along the end, restricted to `(-∞, a)`.
  set ν : ℕ → Measure ℝ := fun k ↦ (stripMeasure (ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun w ↦ H w.2) (u k))).restrict (Iio a) with hν_def
  have hν (k : ℕ) {s : ℝ} (hs : s + ℓ ≤ a) : ν k (Ioo s (s + ℓ)) =
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) := by
    rw [hν_def, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Iio_self.trans (Iio_subset_Iio hs)),
      stripMeasure_apply _ measurableSet_Ioo]
  obtain ⟨φ, hφ, m, σ, D, hσ, hbot, ha, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Ici_eq_zero ν hB
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply_univ, stripMeasure_apply _ measurableSet_Iio]
        exact hBk k)
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply measurableSet_Ici, (Ici_disjoint_Iio le_rfl).inter_eq,
          measure_empty])
      (ENNReal.ofReal_pos.2 hδ).ne' hℓ
  refine ⟨φ, hφ, m, σ, max D ℓ, hσ, hbot, ha,
    fun i hi n ↦ (hν (φ n) (s := σ i n) (ha i hi n).le) ▸ hheavy i hi n, fun n s has hs ↦ ?_⟩
  rw [← hν _ (by linarith [le_max_right D ℓ])]
  exact not_le.1 fun h ↦ (hcov n s (by linarith [le_max_left D ℓ]) h).elim
    fun j ⟨hj, hjD⟩ ↦ (hs j hj).not_ge (hjD.trans (le_max_left D ℓ))

/-- **The heights of the levels breaking off along the end of Floer half-cylinders.** Under the
hypotheses of `exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window`
there are `δ₀ > 0` and `ℓ₀ > 0` such that all `0 < δ ≤ δ₀` and `ℓ ≥ ℓ₀` have the following property.
Let `u_k` be `C³` Floer solutions on the half-cylinder `(a, ∞) × ℝ`, of period one in `t` there, of
energies at most `B < ∞` over `(a, ∞) × [0, 1]`, with `e(u_k(s, 0))` converging to `e(x₁(0))` as
`s → ∞` for a `1`-periodic orbit `x₁`, as on an end of a punctured surface read in an end chart.
Then along a subsequence `φ` there are finitely many heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j < m`, and escape along the end,
  `σ i n → ∞`, all of them above `a`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries
  energy at least `δ`;
* away from the heights and from the base no energy concentrates: for some `D`, every window
  `(s, s + ℓ)` of `u_(φ n)` with `s ≥ a + D` and `s` more than `D` from every height carries
  energy less than `δ`;
* along every further subsequence `χ`, the levels fit together: the levels at consecutive heights
  meet and the level at the highest height ends at `x₁`, as in
  `exists_pos_forall_exists_strictMono_heights_of_floer`. Moreover, if the solutions
  `u_(φ (χ n))` themselves converge at `t = 0`, far out along the end, to a map `g` which
  converges to an orbit `x` as `s → ∞`, as the limit on the punctured surface does, then the
  level at the lowest height starts at `x`, and without heights `x = x₁`.

The heights are chosen where the energy distributions restricted to `(a, ∞)` concentrate
(`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero`).
Energy concentrating at bounded heights belongs to the limit on the surface. The necks between
the base and the lowest height, between consecutive heights and beyond the highest height, where
no window of length `ℓ` carries energy `δ`, stay near single orbits. -/
theorem exists_pos_forall_exists_strictMono_heights_of_floer_Ioi
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ℓ₀ ≤ ℓ →
      ∀ ⦃a : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi a ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioi a, Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioi a ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, ∫⁻ z in Ioi a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ,
        (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i < m, Tendsto (σ i) atTop atTop) ∧ (∀ i < m, ∀ n, a < σ i n) ∧
        (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, a + D ≤ s → (∀ i < m, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
          (∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ i (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (i + 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
          (∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            (m = 0 → x = x₁) ∧
            (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
              (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ 0 (χ n), 0))) atTop
                (𝓝 (e (g' (s, 0))))) →
              ∀ ⦃x' : ℝ → M⦄,
              x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
              Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x' = x)) ∧
          (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (m - 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁) := by
  obtain ⟨ρ, hρ, hsep, δ₀, hδ₀, ℓ₀, hℓ₀, hwin⟩ := exists_pos_forall_eq_and_isNeckNearOrbit hω hH
    hHper hJ hX he he_inj hde hc hJc hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hδ' hℓ' a u B hB hu hper hfl hBk x₁ hx₁ hux₁ ↦ ?_⟩
  obtain ⟨hℓ, hwin⟩ := And.intro (hℓ₀.trans_le hℓ') (hwin hδ' hℓ')
  obtain ⟨φ, hφ, m, σ, D', hσ, htop, ha, hge, hlight⟩ := exists_strictMono_heights_Ioi hδ hℓ hB hBk
  obtain ⟨hord, hshift⟩ := And.intro (eventually_forall_le_of_tendsto_sub_atTop hσ)
    (tendsto_atTop_add_const_right atTop a tendsto_id)
  refine ⟨φ, hφ, m, σ, hσ, htop, ha, hge, ⟨D', hlight⟩,
    fun χ hχ ↦ ⟨fun i hi g g' hg hg' x x' hx hx' hgx hg'x ↦ ?_,
      fun g hg x hx hgx ↦ ⟨fun hm ↦ ?_, fun hm g' hg' x' hx' hg'x ↦ ?_⟩,
      fun hm g' hg' x hx hg'x ↦ ?_⟩⟩
  · -- Between consecutive heights every window of length `ℓ` far from both is light.
    refine eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ i (χ n)) (σ' := fun n ↦ σ (i + 1) (χ n))
      (fun _ ↦ (hu _).mono (prod_mono (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi (ha i (by omega) _).le)) subset_rfl))
      (fun _ s hs ↦ hper _ s ((ha i (by omega) _).trans hs.1))
      (fun _ z hz ↦ hfl _ z ⟨(ha i (by omega) _).trans hz.1.1, trivial⟩)
      ((hσ i (i + 1) (by omega) hi).comp hχ.tendsto_atTop) ⟨|D'| + 1, ?_⟩ hg hg' hx hx' hgx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    refine hlight (χ n) s (by linarith [ha i (by omega) (χ n), le_abs_self D']) fun j hj ↦
      lt_abs.2 ((le_or_gt j i).imp (fun h ↦ by linarith [hn j i h (by omega), le_abs_self D'])
        fun h ↦ by linarith [hn (i + 1) j h hj, le_abs_self D'])
  · -- Without heights, the limit `g` ends at the common end orbit `x₁`.
    subst hm
    exact eq_of_window_of_tendsto_atTop hρ hsep hwin (u := fun n ↦ u (φ (χ n))) (σ' := fun _ ↦ a)
      (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) ⟨D', .of_forall fun n s hs ↦ hlight (χ n) s hs
        fun j hj ↦ absurd hj (by omega)⟩ hx₁ (fun _ ↦ hux₁ _) (g' := fun z ↦ g (z.1 + a, z.2))
      (hshift.eventually hg) hx (hgx.comp hshift)
  · -- Between the base and the lowest height every window of length `ℓ` far from both is light.
    refine (eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun _ ↦ a) (σ' := fun n ↦ σ 0 (χ n))
      (fun _ ↦ (hu _).mono (prod_mono Ioo_subset_Ioi_self subset_rfl))
      (fun _ s hs ↦ hper _ s hs.1) (fun _ z hz ↦ hfl _ z ⟨hz.1.1, trivial⟩)
      (tendsto_atTop_add_const_right atTop (-a) ((htop 0 hm).comp hχ.tendsto_atTop))
      ⟨|D'| + 1, ?_⟩ (g := fun z ↦ g (z.1 + a, z.2)) (hshift.eventually hg) hg' hx hx'
      (hgx.comp hshift) hg'x).symm
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    exact hlight (χ n) s (by linarith [le_abs_self D']) fun j hj ↦
      lt_abs.2 (Or.inr (by linarith [hn 0 j (Nat.zero_le _) hj, le_abs_self D']))
  · -- Above the highest height every window of length `ℓ` far from it is light.
    refine eq_of_window_of_tendsto_atTop hρ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ' := fun n ↦ σ (m - 1) (χ n))
      (fun _ ↦ (hu _).mono (prod_mono (Ioi_subset_Ioi (ha _ (by omega) _).le) subset_rfl))
      (fun _ s hs ↦ hper _ s ((ha _ (by omega) _).trans hs))
      (fun _ z hz ↦ hfl _ z ⟨(ha _ (by omega) _).trans hz.1, trivial⟩) ⟨|D'| + 1, ?_⟩ hx₁
      (fun _ ↦ hux₁ _) hg' hx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs
    exact hlight (χ n) s (by linarith [ha (m - 1) (by omega) (χ n), le_abs_self D']) fun j hj ↦
      lt_abs.2 (Or.inl (by linarith [hn j (m - 1) (by omega) (by omega), le_abs_self D']))

/-- **The heights of the levels breaking off along the negative end of Floer half-cylinders.**
This is the mirror image of `exists_pos_forall_exists_strictMono_heights_of_floer_Ioi`, for Floer
solutions on the half-cylinder `(-∞, a) × ℝ` converging to an orbit `x₀` as `s → -∞`, such as
the negative end of a continuation cylinder. Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ₀ > 0` and `ℓ₀ > 0` such that all `0 < δ ≤ δ₀` and `ℓ ≥ ℓ₀` have the following property. For `C³`
Floer solutions `u_k` on `(-∞, a) × ℝ`, of period one in `t` there, of energies at most `B < ∞` over
`(-∞, a) × [0, 1]`, with `e(u_k(s, 0))` converging to `e(x₀(0))` as `s → -∞`, along a subsequence
`φ` there are finitely many heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j < m`, and escape along the end,
  `σ i n → -∞`, the windows `(σ i n, σ i n + ℓ)` all lying below `a`;
* at every height the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries energy at least `δ`;
* for some `D`, every window `(s, s + ℓ)` of `u_(φ n)` with `s + D ≤ a` and `s` more than `D`
  from every height carries energy less than `δ`;
* along every further subsequence `χ`, the levels at consecutive heights meet, and the level at
  the lowest height starts at `x₀`. Moreover, if the solutions `u_(φ (χ n))` converge at `t = 0`,
  far out along the end, to a map `g` which converges to an orbit `x` as `s → -∞`, then the
  level at the highest height ends at `x`, and without heights `x = x₀`. -/
theorem exists_pos_forall_exists_strictMono_heights_of_floer_Iio
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ℓ₀ ≤ ℓ →
      ∀ ⦃a : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio a ×ˢ univ)) →
      (∀ k, ∀ s ∈ Iio a, Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Iio a ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, ∫⁻ z in Iio a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) →
      ∀ ⦃x₀ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ,
        (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i < m, Tendsto (σ i) atTop atBot) ∧ (∀ i < m, ∀ n, σ i n + ℓ < a) ∧
        (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, s + D ≤ a → (∀ i < m, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
          (∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ i (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (i + 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
          (0 < m → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ 0 (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = x₀) ∧
          (∀ ⦃g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x' : ℝ → M⦄, x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) →
            (m = 0 → x' = x₀) ∧
            (0 < m → ∀ ⦃g : ℝ × ℝ → M⦄,
              (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (m - 1) (χ n), 0))) atTop
                (𝓝 (e (g (s, 0))))) →
              ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
              Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → x = x')) := by
  obtain ⟨ρ, hρ, hsep, δ₀, hδ₀, ℓ₀, hℓ₀, hwin⟩ := exists_pos_forall_eq_and_isNeckNearOrbit hω hH
    hHper hJ hX he he_inj hde hc hJc hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hδ' hℓ' a u B hB hu hper hfl hBk x₀ hx₀ hux₀ ↦ ?_⟩
  obtain ⟨hℓ, hwin⟩ := And.intro (hℓ₀.trans_le hℓ') (hwin hδ' hℓ')
  obtain ⟨φ, hφ, m, σ, D', hσ, hbot, ha, hge, hlight⟩ := exists_strictMono_heights_Iio hδ hℓ hB hBk
  obtain ⟨hord, hshift⟩ := And.intro (eventually_forall_le_of_tendsto_sub_atTop hσ)
    (tendsto_atBot_add_const_right atBot a tendsto_id)
  refine ⟨φ, hφ, m, σ, hσ, hbot, ha, hge, ⟨D', hlight⟩,
    fun χ hχ ↦ ⟨fun i hi g g' hg hg' x x' hx hx' hgx hg'x ↦ ?_, fun hm g hg x hx hgx ↦ ?_,
      fun g' hg' x' hx' hg'x ↦ ⟨fun hm ↦ ?_, fun hm g hg x hx hgx ↦ ?_⟩⟩⟩
  · -- Between consecutive heights every window of length `ℓ` far from both is light.
    refine eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ i (χ n)) (σ' := fun n ↦ σ (i + 1) (χ n))
      (fun n ↦ (hu _).mono (prod_mono (Ioo_subset_Iio_self.trans
        (Iio_subset_Iio (by linarith [ha (i + 1) hi (χ n)]))) subset_rfl))
      (fun n s hs ↦ hper _ s (mem_Iio.2 (by linarith [hs.2, ha (i + 1) hi (χ n)])))
      (fun n z hz ↦ hfl _ z ⟨mem_Iio.2 (by linarith [hz.1.2, ha (i + 1) hi (χ n)]), trivial⟩)
      ((hσ i (i + 1) (by omega) hi).comp hχ.tendsto_atTop) ⟨|D'| + 1, ?_⟩ hg hg' hx hx' hgx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    refine hlight (χ n) s (by linarith [ha (i + 1) hi (χ n), le_abs_self D']) fun j hj ↦
      lt_abs.2 ((le_or_gt j i).imp (fun h ↦ by linarith [hn j i h (by omega), le_abs_self D'])
        fun h ↦ by linarith [hn (i + 1) j h hj, le_abs_self D'])
  · -- Below the lowest height every window of length `ℓ` far from it is light.
    refine eq_of_window_of_tendsto_atBot hρ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ 0 (χ n))
      (fun n ↦ (hu _).mono (prod_mono (Iio_subset_Iio (by linarith [ha 0 hm (χ n)])) subset_rfl))
      (fun n s hs ↦ hper _ s (mem_Iio.2 (by linarith [mem_Iio.1 hs, ha 0 hm (χ n)])))
      (fun n z hz ↦ hfl _ z ⟨mem_Iio.2 (by linarith [mem_Iio.1 hz.1, ha 0 hm (χ n)]), trivial⟩)
      ⟨|D'| + 1, ?_⟩ hx₀ (fun _ ↦ hux₀ _) hg hx hgx
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs
    exact hlight (χ n) s (by linarith [ha 0 hm (χ n), le_abs_self D']) fun j hj ↦
      lt_abs.2 (Or.inr (by linarith [hn 0 j (Nat.zero_le _) hj, le_abs_self D']))
  · -- Without heights, the limit `g'` starts at the common start orbit `x₀`.
    subst hm
    exact eq_of_window_of_tendsto_atBot hρ hsep hwin (u := fun n ↦ u (φ (χ n))) (σ := fun _ ↦ a)
      (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) ⟨D', .of_forall fun n s hs ↦
        hlight (χ n) s (by linarith) fun j hj ↦ absurd hj (by omega)⟩ hx₀ (fun _ ↦ hux₀ _)
      (g := fun z ↦ g' (z.1 + a, z.2)) (hshift.eventually hg') hx' (hg'x.comp hshift)
  · -- Between the highest height and the base every window far from both is light.
    refine eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n)))
      (σ := fun n ↦ σ (m - 1) (χ n)) (σ' := fun _ ↦ a)
      (fun _ ↦ (hu _).mono (prod_mono Ioo_subset_Iio_self subset_rfl))
      (fun _ s hs ↦ hper _ s hs.2) (fun _ z hz ↦ hfl _ z ⟨hz.1.2, trivial⟩)
      ((tendsto_atTop_add_const_left atTop a (tendsto_neg_atBot_atTop.comp
        ((hbot (m - 1) (by omega)).comp hχ.tendsto_atTop))).congr fun _ ↦ (sub_eq_add_neg _ _).symm)
      ⟨|D'| + 1, ?_⟩ hg (g' := fun z ↦ g' (z.1 + a, z.2)) (hshift.eventually hg') hx hx'
      hgx (hg'x.comp hshift)
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    exact hlight (χ n) s (by linarith [le_abs_self D']) fun j hj ↦
      lt_abs.2 (Or.inl (by linarith [hn j (m - 1) (by omega) (by omega), le_abs_self D']))

/-! ### Choosing the heights along a neck -/

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] in
/-- The heights along the bands `(a, b k)` of the energy distributions of maps `u_k` with energies
at most `B < ∞` over `(a, b k) × [0, 1]`: they drift apart and escape from both ends of the bands,
the window of length `ℓ` at each height lies in the band and carries energy at least `δ`, and every
window of length `ℓ` starting at `s` with `a + D ≤ s` and `s + D ≤ b (φ n)`, more than `D` from
every height, carries energy less than `δ`. -/
private theorem exists_strictMono_heights_Ioo {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {a : ℝ}
    {b : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBk : ∀ k, ∫⁻ z in Ioo a (b k) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧
      (∀ i < m, Tendsto (fun n ↦ b (φ n) - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, a < σ i n ∧ σ i n + ℓ < b (φ n)) ∧
      (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
      ∀ n s, a + D ≤ s → s + D ≤ b (φ n) → (∀ i < m, D < |s - σ i n|) →
        ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
            ENNReal.ofReal δ := by
  -- The energy distributions along the bands, restricted to `(a, b k)`.
  set ν : ℕ → Measure ℝ := fun k ↦ (stripMeasure (ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun w ↦ H w.2) (u k))).restrict (Ioo a (b k)) with hν_def
  have hν (k : ℕ) {s : ℝ} (hs : a ≤ s) (hsb : s + ℓ ≤ b k) : ν k (Ioo s (s + ℓ)) =
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) := by
    rw [hν_def, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo hs hsb),
      stripMeasure_apply _ measurableSet_Ioo]
  obtain ⟨φ, hφ, m, σ, D, hσ, htop, hbot, hab, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_Ici_eq_zero ν hB
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply_univ, stripMeasure_apply _ measurableSet_Ioo]
        exact hBk k)
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply measurableSet_Iic,
          ((Iic_disjoint_Ioi le_rfl).mono_right Ioo_subset_Ioi_self).inter_eq, measure_empty])
      (fun k ↦ by
        rw [hν_def, Measure.restrict_apply measurableSet_Ici,
          ((Ici_disjoint_Iio le_rfl).mono_right Ioo_subset_Iio_self).inter_eq, measure_empty])
      (ENNReal.ofReal_pos.2 hδ).ne' hℓ
  refine ⟨φ, hφ, m, σ, max D ℓ, hσ, htop, hbot, hab,
    fun i hi n ↦ (hν _ (hab i hi n).1.le (hab i hi n).2.le) ▸ hheavy i hi n,
    fun n s has hsb hs ↦ ?_⟩
  rw [← hν _ (by linarith [le_max_right D ℓ]) (by linarith [le_max_right D ℓ])]
  exact not_le.1 fun h ↦ (hcov n s (by linarith [le_max_left D ℓ])
    (by linarith [le_max_left D ℓ]) h).elim
      fun j ⟨hj, hjD⟩ ↦ (hs j hj).not_ge (hjD.trans (le_max_left D ℓ))

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- The matching of consecutive levels across a neck of `eq_of_window_of_tendsto_sub_atTop`, for
necks `(σ k, σ' k)` inside bands `(a, b k)` on which the `u_k` are Floer solutions. -/
private theorem eq_of_window_of_tendsto_sub_atTop_of_le
    {ρ δ ℓ : ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        dist (e (x 0)) (e (x' 0)) < ρ → x = x')
    (hwin : IsNeckNearOrbit ω H J e δ ℓ (ρ / 4))
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} {b σ σ' : ℕ → ℝ} (h₁ : ∀ k, a ≤ σ k) (h₂ : ∀ k, σ' k ≤ b k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo a (b k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hR : ∃ R, ∀ᶠ k in atTop, ∀ s, σ k + R ≤ s → s + ℓ ≤ σ' k - R →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
          ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, Tendsto (fun k ↦ e (u k (s + σ k, 0))) atTop (𝓝 (e (g (s, 0)))))
    (hg' : ∀ᶠ s in atBot, Tendsto (fun k ↦ e (u k (s + σ' k, 0))) atTop (𝓝 (e (g' (s, 0)))))
    {x x' : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hx' : x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hgx : Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))))
    (hg'x : Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0)))) : x = x' :=
  eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin
    (fun k ↦ (hu k).mono (prod_mono (Ioo_subset_Ioo (h₁ k) (h₂ k)) subset_rfl))
    (fun k s hs ↦ hper k s (Ioo_subset_Ioo (h₁ k) (h₂ k) hs))
    (fun k z hz ↦ hfl k z ⟨Ioo_subset_Ioo (h₁ k) (h₂ k) hz.1, trivial⟩) hσ hR hg hg' hx hx' hgx hg'x

/-- **The heights of the levels breaking off along long necks.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ₀ > 0` and `ℓ₀ > 0` such that all `0 < δ ≤ δ₀` and `ℓ ≥ ℓ₀` have the following property. Let `u_k`
be `C³` Floer solutions on bands `(a, b k) × ℝ` with `b k → ∞`, of period one in `t` there, of
energies at most `B < ∞` over `(a, b k) × [0, 1]`, as on the necks of a family of punctured surfaces
whose neck lengths tend to `∞`, read in an end chart. Then along a subsequence `φ` there are
finitely many heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j < m`, and escape from both ends of the
  necks, `σ i n → ∞` and `b (φ n) - σ i n → ∞`, the windows `(σ i n, σ i n + ℓ)` all lying in
  the band `(a, b (φ n))`;
* at every height the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries energy at least `δ`;
* away from the heights and from both ends of the band no energy concentrates: for some `D`, every
  window `(s, s + ℓ)` of `u_(φ n)` with `a + D ≤ s`, `s + D ≤ b (φ n)` and `s` more than `D` from
  every height carries energy less than `δ`;
* along every further subsequence `χ`, the levels fit together: the levels at consecutive heights
  meet, as in `exists_pos_forall_exists_strictMono_heights_of_floer`. Moreover, if the solutions
  `u_(φ (χ n))` themselves converge at `t = 0`, far up from the bottom of the band, to a map `g`
  which converges to an orbit `x` as `s → ∞`, as the limit on the piece below the necks does, then
  the level at the lowest height starts at `x`. If they converge at `t = 0`, read from the top of
  the band at `s + b (φ (χ n))` with `s` far down, to a map `g'` which converges to an orbit `x'`
  as `s → -∞`, as the limit on the piece above the necks does, then the level at the highest
  height ends at `x'`. Without heights, `x = x'`: the two pieces share their orbit.

The heights are chosen where the energy distributions restricted to the bands `(a, b k)`
concentrate (in the namespace `TauCeti`,
`exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_Ici_eq_zero`).
Energy concentrating a bounded distance from either end of the band belongs to the limits on the
pieces at the two ends. The necks between the bottom of the band and the lowest height, between
consecutive heights, and between the highest height and the top of the band, where no window of
length `ℓ` carries energy `δ`, stay near single orbits. -/
theorem exists_pos_forall_exists_strictMono_heights_of_floer_Ioo
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ℓ₀ ≤ ℓ →
      ∀ ⦃a : ℝ⦄ ⦃b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      Tendsto b atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo a (b k) ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, ∫⁻ z in Ioo a (b k) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) ≤ B) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ,
        (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i < m, Tendsto (σ i) atTop atTop) ∧
        (∀ i < m, Tendsto (fun n ↦ b (φ n) - σ i n) atTop atTop) ∧
        (∀ i < m, ∀ n, a < σ i n ∧ σ i n + ℓ < b (φ n)) ∧
        (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, a + D ≤ s → s + D ≤ b (φ n) → (∀ i < m, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
          (∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ i (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (i + 1) (χ n), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
          (∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
              (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ 0 (χ n), 0))) atTop
                (𝓝 (e (g' (s, 0))))) →
              ∀ ⦃x' : ℝ → M⦄,
              x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
              Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x' = x) ∧
            (m = 0 → ∀ ⦃g' : ℝ × ℝ → M⦄,
              (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + b (φ (χ n)), 0))) atTop
                (𝓝 (e (g' (s, 0))))) →
              ∀ ⦃x' : ℝ → M⦄,
              x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
              Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x' = x)) ∧
          (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + b (φ (χ n)), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x' : ℝ → M⦄, x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) →
            ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s + σ (m - 1) (χ n), 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → x = x') := by
  obtain ⟨ρ, hρ, hsep, δ₀, hδ₀, ℓ₀, hℓ₀, hwin⟩ := exists_pos_forall_eq_and_isNeckNearOrbit hω hH
    hHper hJ hX he he_inj hde hc hJc hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hδ' hℓ' a b u B hB hb hu hper hfl hBk ↦ ?_⟩
  obtain ⟨hℓ, hwin⟩ := And.intro (hℓ₀.trans_le hℓ') (hwin hδ' hℓ')
  obtain ⟨φ, hφ, m, σ, D', hσ, htop, hbot, hab, hheavy, hlight⟩ :=
    exists_strictMono_heights_Ioo hδ hℓ hB hBk
  have hD := le_abs_self D'
  obtain ⟨hord, hshift⟩ := And.intro (eventually_forall_le_of_tendsto_sub_atTop hσ)
    (tendsto_atTop_add_const_right atTop a tendsto_id)
  -- The matching across necks inside the bands `(a, b (φ (χ n)))`.
  have hmatch (χ : ℕ → ℕ) {σ₁ σ₂ : ℕ → ℝ} (h₁ : ∀ n, a ≤ σ₁ n) (h₂ : ∀ n, σ₂ n ≤ b (φ (χ n))) :=
    eq_of_window_of_tendsto_sub_atTop_of_le hρ hℓ hsep hwin (u := fun n ↦ u (φ (χ n))) h₁ h₂
      (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
  refine ⟨φ, hφ, m, σ, hσ, htop, hbot, hab, hheavy, ⟨D', hlight⟩,
    fun χ hχ ↦ ⟨fun i hi g g' hg hg' x x' hx hx' hgx hg'x ↦ ?_,
      fun g hg x hx hgx ↦ ⟨fun hm g' hg' x' hx' hg'x ↦ ?_, fun hm g' hg' x' hx' hg'x ↦ ?_⟩,
      fun hm g' hg' x' hx' hg'x g hg x hx hgx ↦ ?_⟩⟩
  · -- Between consecutive heights every window of length `ℓ` far from both is light.
    refine hmatch χ (σ₁ := fun n ↦ σ i (χ n)) (σ₂ := fun n ↦ σ (i + 1) (χ n))
      (fun n ↦ (hab i (by omega) _).1.le) (fun n ↦ by linarith [(hab (i + 1) hi (χ n)).2])
      ((hσ i (i + 1) (by omega) hi).comp hχ.tendsto_atTop) ⟨|D'| + 1, ?_⟩ hg hg' hx hx' hgx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    refine hlight (χ n) s (by linarith [(hab i (by omega) (χ n)).1, hD])
      (by linarith [(hab (i + 1) hi (χ n)).2, hD]) fun j hj ↦
      lt_abs.2 ((le_or_gt j i).imp (fun h ↦ by linarith [hn j i h (by omega), hD])
        fun h ↦ by linarith [hn (i + 1) j h hj, hD])
  · -- Between the bottom of the band and the lowest height every window far from both is light.
    refine (hmatch χ (σ₁ := fun _ ↦ a) (σ₂ := fun n ↦ σ 0 (χ n)) (fun _ ↦ le_rfl)
      (fun n ↦ by linarith [(hab 0 hm (χ n)).2])
      (tendsto_atTop_add_const_right atTop (-a) ((htop 0 hm).comp hχ.tendsto_atTop))
      ⟨|D'| + 1, ?_⟩ (g := fun z ↦ g (z.1 + a, z.2)) (hshift.eventually hg) hg' hx hx'
      (hgx.comp hshift) hg'x).symm
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    exact hlight (χ n) s (by linarith [hD]) (by linarith [(hab 0 hm (χ n)).2, hD]) fun j hj ↦
      lt_abs.2 (Or.inr (by linarith [hn 0 j (Nat.zero_le _) hj, hD]))
  · -- Without heights, every window of length `ℓ` far from both ends of the band is light.
    subst hm
    refine (hmatch χ (σ₁ := fun _ ↦ a) (σ₂ := fun n ↦ b (φ (χ n))) (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (tendsto_atTop_add_const_right atTop (-a)
        (hb.comp (hφ.comp hχ).tendsto_atTop))
      ⟨|D'| + 1, .of_forall fun n s hs hsℓ ↦ ?_⟩ (g := fun z ↦ g (z.1 + a, z.2))
      (hshift.eventually hg) hg' hx hx' (hgx.comp hshift) hg'x).symm
    exact hlight (χ n) s (by linarith [hD]) (by linarith [hD]) fun j hj ↦ absurd hj (by omega)
  · -- Between the highest height and the top of the band every window far from both is light.
    refine hmatch χ (σ₁ := fun n ↦ σ (m - 1) (χ n)) (σ₂ := fun n ↦ b (φ (χ n)))
      (fun n ↦ (hab (m - 1) (by omega) (χ n)).1.le) (fun _ ↦ le_rfl)
      ((hbot (m - 1) (by omega)).comp hχ.tendsto_atTop) ⟨|D'| + 1, ?_⟩ hg hg' hx hx' hgx hg'x
    filter_upwards [hχ.tendsto_atTop.eventually hord] with n hn s hs hsℓ
    exact hlight (χ n) s (by linarith [(hab (m - 1) (by omega) (χ n)).1, hD]) (by linarith [hD])
      fun j hj ↦ lt_abs.2 (Or.inl (by linarith [hn j (m - 1) (by omega) (by omega), hD]))

end SmoothTwoForm.IsNondegenerate

end TauCeti
