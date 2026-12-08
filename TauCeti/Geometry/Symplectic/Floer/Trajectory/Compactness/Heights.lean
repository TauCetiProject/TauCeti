/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.MeasureTheory.Measure.HeavyWindow
import TauCeti.MeasureTheory.Measure.Strip
import Mathlib.Topology.MetricSpace.Infsep

/-!
# The heights of the levels of breaking Floer cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, `H` a `C²` Hamiltonian, `1`-periodic in time, with finitely many
`1`-periodic orbits, each isolated at `t = 0`, as for a nondegenerate Hamiltonian
(`TauCeti.SmoothTwoForm.finite_periodicSolutions_hamiltonianVectorField`), and `J_t` almost
complex structures. Sizes in `M` are measured through an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, with respect to which the
structures are uniformly tame.

When a sequence of Floer cylinders `u_k` breaks, the levels of the limit are read at heights
`σ_k`, and between two consecutive levels the cylinders run along a neck. This file chooses the
heights where the energy concentrates, so that along the necks no window of a fixed length
carries much energy, and shows that this is enough for the levels to fit together: no bound on
the total energy of a neck is needed. Apart from `TauCeti.exists_pos_forall_eq_of_dist_lt`, the
results are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Orbits are apart.** Distinct orbits start at distinct points of `M`, by isolation, and there
  are finitely many, so their starting points are uniformly apart
  (`TauCeti.exists_pos_forall_eq_of_dist_lt`).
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
  `s → ∞` and `g'` to an orbit `x'` as `s → -∞`, then `x = x'`
  (`exists_pos_forall_eq_of_floer_of_tendsto_sub_atTop`).
* **The extreme levels reach the end orbits.** If every `u_k` converges to the orbit `x₀` as
  `s → -∞` and eventually no window of length `ℓ` below `σ_k - R` carries energy `δ`, then the
  level at the heights `σ_k`, if it converges to an orbit as `s → -∞`, converges to `x₀`
  (`exists_pos_forall_eq_of_floer_of_tendsto_atBot`); likewise at the positive end
  (`exists_pos_forall_eq_of_floer_of_tendsto_atTop`).
* **Choosing the heights.** For Floer cylinders of bounded energy from `x₀` to `x₁`, along a
  subsequence there are finitely many heights drifting apart, at each of which a window of length
  `ℓ` carries energy at least `δ`, such that every window of length `ℓ` far from all of them
  carries energy less than `δ`
  (`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le` applied to the energy
  distributions `TauCeti.stripMeasure`). Along every further subsequence,
  the levels at consecutive heights meet, the lowest starts at `x₀` and the highest ends at `x₁`,
  and without heights `x₀ = x₁` (`exists_pos_forall_exists_strictMono_heights_of_floer`).

Convergence is only used at `t = 0`, which determines an orbit. Compare
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, where the same matching is
derived from the hypothesis that no energy at all is lost along the necks. Whether the levels
account for all the energy of the cylinders is not treated here.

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

section Separation

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] {F : Type*}
  [MetricSpace F] {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ} {e : M → F}

/-- **Finitely many isolated periodic solutions are uniformly apart at `t = 0`.** If the
`T`-periodic solutions of `X` are finitely many and each is isolated at `t = 0`, so that two of
them starting at the same point agree, and `e` is injective, then there is `ρ > 0` such that two
`T`-periodic solutions whose starting points are within `ρ` of each other, measured through `e`,
are equal. -/
theorem exists_pos_forall_eq_of_dist_lt (he_inj : Injective e)
    (hiso : ∀ x ∈ periodicSolutions X T, ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions X T,
      x' 0 = y → x' = x)
    (hfin : (periodicSolutions X T).Finite) :
    ∃ ρ > 0, ∀ x ∈ periodicSolutions X T, ∀ x' ∈ periodicSolutions X T,
      dist (e (x 0)) (e (x' 0)) < ρ → x = x' := by
  -- The starting points `e (x 0)` form a finite set, whose distinct points are uniformly apart.
  obtain ⟨C, hC, hCs⟩ := Set.einfsep_pos.1 (hfin.image fun x : ℝ → M ↦ e (x 0)).einfsep_pos
  have hC1 : min C 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min C 1).toReal, ENNReal.toReal_pos (lt_min hC one_pos).ne' hC1,
    fun x hx x' hx' hd ↦ ?_⟩
  by_contra hne
  -- Two solutions with the same starting point agree, by isolation at `t = 0`.
  have h0 : e (x 0) ≠ e (x' 0) := fun h ↦ hne
    ((hiso x' hx').self_of_nhds x hx (he_inj h))
  have hle := hCs _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h0
  simp only at hle
  rw [edist_dist] at hle
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 hd
  rw [ENNReal.ofReal_toReal hC1] at this
  exact (hle.trans_lt this).not_ge (min_le_left _ _)

end Separation

namespace SmoothTwoForm.IsNondegenerate

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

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
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt he_inj hiso hfin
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
    refine hsep _ (hyP s hs) _ (hyP s' hs') ((dist_triangle _ (e (u (s', 0))) _).trans_lt ?_)
    have h₁ := hy s hs s' ⟨hss', hs's⟩ 0
    have h₂ := hy s' hs' s' ⟨le_rfl, by linarith⟩ 0
    rw [dist_comm] at h₁
    linarith [min_le_right ε (ρ / 2)]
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

/-! ### Consecutive levels -/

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
    (hwin : ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ρ / 4)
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
  have hxy : x = y := hsep _ hx _ hy <| by
    calc dist (e (x 0)) (e (y 0))
        ≤ dist (e (x 0)) (e (g (s, 0))) + dist (e (g (s, 0))) (e (u k (s + σ k, 0))) +
            dist (e (u k (s + σ k, 0))) (e (y 0)) := dist_triangle4 _ _ _ _
      _ < ρ / 4 + ρ / 4 + ρ / 4 :=
          add_lt_add (add_lt_add ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks)) h₁
      _ < ρ := by linarith
  have hx'y : x' = y := hsep _ hx' _ hy <| by
    calc dist (e (x' 0)) (e (y 0))
        ≤ dist (e (x' 0)) (e (g' (s', 0))) + dist (e (g' (s', 0))) (e (u k (s' + σ' k, 0))) +
            dist (e (u k (s' + σ' k, 0))) (e (y 0)) := dist_triangle4 _ _ _ _
      _ < ρ / 4 + ρ / 4 + ρ / 4 :=
          add_lt_add (add_lt_add ((dist_comm _ _).trans_lt hs'x) ((dist_comm _ _).trans_lt hks'))
            h₂
      _ < ρ := by linarith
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
    (hwin : ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ρ / 4)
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
  have hx₀y : x₀ = y := hsep _ hx₀ _ hy <| by
    calc dist (e (x₀ 0)) (e (y 0))
        ≤ dist (e (x₀ 0)) (e (u k (w, 0))) + dist (e (u k (w, 0))) (e (y 0)) :=
          dist_triangle _ _ _
      _ < ρ / 4 + ρ / 4 := add_lt_add ((dist_comm _ _).trans_lt hw) h₁
      _ < ρ := by linarith
  have hxy : x = y := hsep _ hx _ hy <| by
    calc dist (e (x 0)) (e (y 0))
        ≤ dist (e (x 0)) (e (g (s, 0))) + dist (e (g (s, 0))) (e (u k (s + σ k, 0))) +
            dist (e (u k (s + σ k, 0))) (e (y 0)) := dist_triangle4 _ _ _ _
      _ < ρ / 4 + ρ / 4 + ρ / 4 :=
          add_lt_add (add_lt_add ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks)) h₂
      _ < ρ := by linarith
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
    (hwin : ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ρ / 4)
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
  have hx₁y : x₁ = y := hsep _ hx₁ _ hy <| by
    calc dist (e (x₁ 0)) (e (y 0))
        ≤ dist (e (x₁ 0)) (e (u k (w, 0))) + dist (e (u k (w, 0))) (e (y 0)) :=
          dist_triangle _ _ _
      _ < ρ / 4 + ρ / 4 := add_lt_add ((dist_comm _ _).trans_lt hw) h₁
      _ < ρ := by linarith
  have hxy : x = y := hsep _ hx _ hy <| by
    calc dist (e (x 0)) (e (y 0))
        ≤ dist (e (x 0)) (e (g' (s, 0))) + dist (e (g' (s, 0))) (e (u k (s + σ' k, 0))) +
            dist (e (u k (s + σ' k, 0))) (e (y 0)) := dist_triangle4 _ _ _ _
      _ < ρ / 4 + ρ / 4 + ρ / 4 :=
          add_lt_add (add_lt_add ((dist_comm _ _).trans_lt hsx) ((dist_comm _ _).trans_lt hks)) h₂
      _ < ρ := by linarith
  rw [hxy, hx₁y]

/-- **Consecutive levels meet across a neck without concentrated energy.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ > 0` and `ℓ > 0` with the following property. Let `u_k` be `C³` Floer solutions on
`(σ_k, σ'_k) × ℝ`, of period one in `t` there, with `σ'_k - σ_k → ∞`, and suppose that for some `R`
and all large `k`, every window `(s, s + ℓ)` in `(σ_k + R, σ'_k - R)` carries energy less than
`δ` over `(s, s + ℓ) × [0, 1]`. Let `e(u_k(s + σ_k, 0)) → e(g(s, 0))` for all large `s` and
`e(u_k(s + σ'_k, 0)) → e(g'(s, 0))` for all `s` close enough to `-∞`. If `e(g(s, 0))` converges to
`e(x(0))` as `s → ∞` and `e(g'(s, 0))` to `e(x'(0))` as `s → -∞`, for `1`-periodic orbits `x` and
`x'`, then `x = x'`: the end orbit of the lower level is the start orbit of the upper level. -/
theorem exists_pos_forall_eq_of_floer_of_tendsto_sub_atTop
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
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ σ' : ℕ → ℝ⦄,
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
      Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x' := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt he_inj hiso hfin
  obtain ⟨δ, hδ, ℓ, hℓ, hwin⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hω hH hHper
      hJ hX he he_inj hde hc hJc hiso hfin (ε := ρ / 4) (by positivity)
  exact ⟨δ, hδ, ℓ, hℓ, fun _ _ _ hu hper hfl hσ hR _ _ hg hg' _ _ hx hx' hgx hg'x ↦
    eq_of_window_of_tendsto_sub_atTop hρ hℓ hsep hwin hu hper hfl hσ hR hg hg' hx hx' hgx hg'x⟩

/-! ### The extreme levels -/

/-- **The lowest level starts at the common start orbit.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ > 0` and `ℓ > 0` with the following property. Let `u_k` be `C³` Floer solutions on the
half-cylinders `(-∞, σ_k) × ℝ`, of period one in `t` there, with `e(u_k(s, 0)) → e(x₀(0))` as
`s → -∞` for a `1`-periodic orbit `x₀`, and suppose that for some `R` and all large `k`, every
window `(s, s + ℓ)` below `σ_k - R` carries energy less than `δ` over `(s, s + ℓ) × [0, 1]`. Let
`e(u_k(s + σ_k, 0)) → e(g(s, 0))` for all `s` close enough to `-∞`. If `e(g(s, 0))` converges to
`e(x(0))` as `s → -∞` for a `1`-periodic orbit `x`, then `x = x₀`. -/
theorem exists_pos_forall_eq_of_floer_of_tendsto_atBot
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
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ : ℕ → ℝ⦄,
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
      Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = x₀ := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt he_inj hiso hfin
  obtain ⟨δ, hδ, ℓ, hℓ, hwin⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hω hH hHper
      hJ hX he he_inj hde hc hJc hiso hfin (ε := ρ / 4) (by positivity)
  exact ⟨δ, hδ, ℓ, hℓ, fun _ _ hu hper hfl hR _ hx₀ hux₀ _ hg _ hx hgx ↦
    eq_of_window_of_tendsto_atBot hρ hsep hwin hu hper hfl hR hx₀ hux₀ hg hx hgx⟩

/-- **The highest level ends at the common end orbit.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ > 0` and `ℓ > 0` with the following property. Let `u_k` be `C³` Floer solutions on the
half-cylinders `(σ'_k, ∞) × ℝ`, of period one in `t` there, with `e(u_k(s, 0)) → e(x₁(0))` as
`s → ∞` for a `1`-periodic orbit `x₁`, and suppose that for some `R` and all large `k`, every
window `(s, s + ℓ)` above `σ'_k + R` carries energy less than `δ` over `(s, s + ℓ) × [0, 1]`. Let
`e(u_k(s + σ'_k, 0)) → e(g'(s, 0))` for all large `s`. If `e(g'(s, 0))` converges to `e(x(0))` as
`s → ∞` for a `1`-periodic orbit `x`, then `x = x₁`. -/
theorem exists_pos_forall_eq_of_floer_of_tendsto_atTop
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
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃σ' : ℕ → ℝ⦄,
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
      Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁ := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt he_inj hiso hfin
  obtain ⟨δ, hδ, ℓ, hℓ, hwin⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hω hH hHper
      hJ hX he he_inj hde hc hJc hiso hfin (ε := ρ / 4) (by positivity)
  exact ⟨δ, hδ, ℓ, hℓ, fun _ _ hu hper hfl hR _ hx₁ hux₁ _ hg' _ hx hg'x ↦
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
    (hwin : ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + ℓ ≤ b - ℓ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + ℓ) (b - ℓ), ∀ t, dist (e (u (s, t))) (e (x t)) < ρ / 4)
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
  have hx₀y : x₀ = y := hsep _ hx₀ _ hy <| by
    calc dist (e (x₀ 0)) (e (y 0))
        ≤ dist (e (x₀ 0)) (e (v (w₀, 0))) + dist (e (v (w₀, 0))) (e (y 0)) := dist_triangle _ _ _
      _ < ρ / 4 + ρ / 4 := add_lt_add ((dist_comm _ _).trans_lt hw₀) h₀
      _ < ρ := by linarith
  have hx₁y : x₁ = y := hsep _ hx₁ _ hy <| by
    calc dist (e (x₁ 0)) (e (y 0))
        ≤ dist (e (x₁ 0)) (e (v (w₁, 0))) + dist (e (v (w₁, 0))) (e (y 0)) := dist_triangle _ _ _
      _ < ρ / 4 + ρ / 4 := add_lt_add ((dist_comm _ _).trans_lt hw₁) h₁
      _ < ρ := by linarith
  rw [hx₀y, hx₁y]

/-! ### Choosing the heights -/

/-- **The heights of the levels of a breaking sequence of Floer cylinders.** Under the hypotheses
of `exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window` there are
`δ > 0` and `ℓ > 0` with the following property. Let `u_k` be `C³` Floer cylinders of period one
in `t`, of energies at most `B < ∞` over `ℝ × [0, 1]`, with `e(u_k(s, 0))` converging to
`e(x₀(0))` as `s → -∞` and to `e(x₁(0))` as `s → ∞`, for `1`-periodic orbits `x₀` and `x₁`. Then
along a subsequence `φ` there are finitely many heights `σ i n`, `i < m`, such that:

* the heights drift apart: `σ j n - σ i n → ∞` for `i < j < m`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries
  energy at least `δ`;
* if there is no height, then `x₀ = x₁`;
* along every further subsequence `χ`, the levels read at the heights fit together: if the
  translates of `u_(φ (χ n))` at the heights `σ i (χ n)` and `σ (i + 1) (χ n)` converge at `t = 0`
  to `g` and `g'`, far up and far down respectively, and `g` converges to an orbit `x` as
  `s → ∞` and `g'` to an orbit `x'` as `s → -∞`, then `x = x'`; the level at the lowest height
  starts at `x₀` and the level at the highest height ends at `x₁`, in the same sense.

The heights are chosen where the energy concentrates
(`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le`, applied to the energy
distributions `TauCeti.stripMeasure`), so that away from them no window of length `ℓ` carries
energy `δ`, and the necks between consecutive heights stay near single orbits. -/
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
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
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
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_forall_eq_of_dist_lt he_inj hiso hfin
  obtain ⟨δ, hδ, ℓ, hℓ, hwin⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hω hH hHper
      hJ hX he he_inj hde hc hJc hiso hfin (ε := ρ / 4) (by positivity)
  refine ⟨δ, hδ, ℓ, hℓ, fun u B hB hu hper hfl hBk x₀ x₁ hx₀ hx₁ hux₀ hux₁ ↦ ?_⟩
  -- The heights are where the energy distributions along the `s`-axis concentrate.
  have hν (k : ℕ) (s : ℝ) := stripMeasure_apply
    (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k)) (measurableSet_Ioo (a := s)
      (b := s + ℓ))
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
  refine ⟨φ, hφ, m, σ, hσ, fun i hi n ↦ (hν _ _) ▸ hheavy i hi n, fun hm ↦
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

end SmoothTwoForm.IsNondegenerate

end TauCeti
