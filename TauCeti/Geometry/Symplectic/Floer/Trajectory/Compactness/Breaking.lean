/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The levels of a breaking sequence of Floer cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, `H` a `C²` Hamiltonian, `1`-periodic in time, all of whose `1`-periodic orbits
are isolated at `t = 0`, as nondegenerate orbits are, and `J_t` almost complex structures, with
`J_t` and `X_{H_t}` `C²` in the charts of `M`. Sizes in `M` are measured through a `C¹` map
`e : M → F` into a finite-dimensional normed space, injective and with injective differential,
such as a Whitney embedding of `M`, with respect to which the structures are uniformly tame:
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

When a sequence of Floer cylinders `u_k`, solutions of `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`,
breaks, its translates `(s, t) ↦ u_k(s + σ_k, t)` at suitable shifts `σ_k` converge to the *levels*
of the limit, away from their bubbling points. Between two consecutive levels, at shifts `σ_k` and
`σ'_k` with `σ'_k - σ_k → ∞`, the cylinders run along a *neck*. This file proves, for a manifold
target, the matching conditions of the broken limit, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`. Convergence of the translates is assumed only pointwise,
at all heights far enough out, as for the limits of Gromov–Floer compactness off their finitely
many bubbling points.

* **Two levels meet across a neck without energy.** Suppose that no energy is lost along the
  neck: for every `δ > 0` there is `R` such that the energy of `u_k` over
  `(σ_k + R, σ'_k - R) × [0, 1]` is less than `δ` for all large `k`. Then far out the upper end
  of the lower level `g` and the lower end of the upper level `g'` are uniformly close
  (`exists_forall_dist_le_of_floer_of_tendsto_sub_atTop`): for every `ε > 0` there is `S` with
  `e(g(s, t))` within `ε` of `e(g'(s', t))` for all `s ≥ S`, `s' ≤ -S` and `t ∈ [0, 1]`. Indeed,
  for large `k` the window of the neck has small energy, so `u_k` stays near a single orbit along
  it (`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`),
  and both loops are loops of `u_k` on that window. Consequently the loops of `g` and of `g'`
  converge uniformly on `[0, 1]`, as `s → ∞` and as `s → -∞` respectively, to the same limit
  (`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop`).
  In particular, if one of the two levels converges at the neck to a loop `x`, such as its
  asymptotic orbit, so does the other
  (`tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop`,
  `tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop`): the end of each level is the start
  of the next.
* **The extreme levels reach the end orbits.** Suppose that each `u_k` converges, as `s → -∞`, to
  the same loop `x₀`, and that no energy is lost below the shifts `σ_k`: for every `δ > 0` there is
  `R` such that the energy of `u_k` over `(-∞, σ_k - R) × [0, 1]` is less than `δ` for all large
  `k`. Then the level at the shifts `σ_k` converges to `x₀` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_floer_of_forall_tendstoUniformlyOn_atBot`). Indeed, below
  `σ_k - R` each `u_k` is a half-cylinder of small energy, so it stays near a single orbit
  (`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio`),
  which is close to `x₀` because `u_k` converges to `x₀`. Likewise at the positive end
  (`tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop`).

For a `C³` Hamiltonian whose one-periodic orbits are nondegenerate and structures `J_t` of period
one, tamed by `ω` and `C²` in the charts of `M`, the remaining hypotheses on the data hold
(`contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt`).

Only the part of the domain between the levels matters: in the neck statements the `u_k` need
only solve the Floer equation on `(σ_k, σ'_k) × ℝ`, and in the end statements on the half-cylinder
beyond `σ_k`, so the statements apply as well to the ends of punctured domains read in their end
charts. `TauCeti.Geometry.Symplectic.Floer.Trajectory.BrokenLimit` proves the corresponding
matching conditions for a symplectic vector space target, where the levels are located by the
action.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Set Filter Topology MeasureTheory Function Metric
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-! ### The data of nondegenerate Floer cylinders -/

omit [FiniteDimensional ℝ F] [I.Boundaryless] in
/-- **The data of a nondegenerate Floer cylinder.** For a `C³` Hamiltonian `H` whose one-periodic
orbits are all nondegenerate, and structures `J_t` of period one in `t`, tamed by `ω` and `C²` in
the charts of `M`, the data `J_t` and `H_t dt` read on the cylinder are `C²` in the charts of `M`,
the structures are uniformly tame through a `C¹` injection `e`, and the one-periodic orbits of `H`
are isolated at `t = 0`. These are the hypotheses on the data of the matching conditions below. -/
theorem contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) :
    (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v)) ∧
    ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH hJ α
  -- The structures `J_t` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨fun α ↦ (hcyl α).1, fun α ↦ (hcyl α).2, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩,
    fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hH.of_le (by norm_num)) hx (hnd x hx)⟩

/-! ### Two levels across a neck -/

/-- **Two levels across a neck without energy are close far out.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`,
let `u_k` be `C³` Floer solutions on `(σ_k, σ'_k) × ℝ`, of period one in `t` there, with
`σ'_k - σ_k → ∞`, such that no energy is lost along the neck: for every `δ > 0` there is `R` such
that the energy of `u_k` over `(σ_k + R, σ'_k - R) × [0, 1]` is less than `δ` for all large `k`.
Let `e(u_k(s + σ_k, t)) → e(g(s, t))` for all large `s` and `e(u_k(s + σ'_k, t)) → e(g'(s, t))`
for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. Then for every `ε > 0` there is `S` such that
`e(g(s, t))` is within `ε` of `e(g'(s', t))` for all `s ≥ S`, `s' ≤ -S` and `t ∈ [0, 1]`. -/
theorem exists_forall_dist_le_of_floer_of_tendsto_sub_atTop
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
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S, ∀ s, S ≤ s → ∀ s', s' ≤ -S → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (e (g (s, t))) (e (g' (s', t))) ≤ ε := by
  obtain ⟨δ, hδ, η, hη, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer hH hHper hJ hX he
      he_inj hde hc hJc hiso (ε := ε / 2) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hE δ hδ
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 hg
  obtain ⟨S₂, hS₂⟩ := eventually_atBot.1 hg'
  -- Enlarge the margin so that the window of the neck lies in the domain of the solutions.
  obtain ⟨R, hR₀R, hR⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  refine ⟨max (R + η) (max S₁ (-S₂)), fun s hs s' hs' t ht ↦ ?_⟩
  have hsR : R + η ≤ s := (le_max_left _ _).trans hs
  have hsS : S₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs'R : s' ≤ -(R + η) := hs'.trans (neg_le_neg (le_max_left _ _))
  have hs'S : s' ≤ S₂ := hs'.trans (neg_le.1 ((le_max_right _ _).trans (le_max_right _ _)))
  -- For large `k` both loops lie on a window of the neck of small energy, near one orbit.
  have hk : ∀ᶠ k in atTop, dist (e (u k (s + σ k, t))) (e (u k (s' + σ' k, t))) < ε := by
    filter_upwards [hR₀, hσ.eventually_ge_atTop (s - s' + 2 * (R + η))] with k hk hkσ
    have hsub : Ioo (σ k + R) (σ' k - R) ⊆ Ioo (σ k) (σ' k) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    have hsub₀ : Ioo (σ k + R) (σ' k - R) ⊆ Ioo (σ k + R₀) (σ' k - R₀) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    obtain ⟨y, -, hy⟩ := hneck (a := σ k + R) (b := σ' k - R) (by linarith)
      ((hu k).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper k s (hsub hs))
      (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩)
      ((lintegral_mono_set (prod_mono hsub₀ subset_rfl)).trans_lt hk)
    have h₁ := hy (s + σ k) ⟨by linarith, by linarith⟩ t
    have h₂ := hy (s' + σ' k) ⟨by linarith, by linarith⟩ t
    rw [dist_comm] at h₂
    calc dist (e (u k (s + σ k, t))) (e (u k (s' + σ' k, t)))
        ≤ dist (e (u k (s + σ k, t))) (e (y t)) + dist (e (y t)) (e (u k (s' + σ' k, t))) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
      _ = ε := add_halves ε
  exact le_of_tendsto ((hS₁ s hsS t ht).dist (hS₂ s' hs'S t ht)) (hk.mono fun _ h ↦ h.le)

/-- **Two levels across a neck without energy have the same limit loop.** Under the hypotheses of
`exists_forall_dist_le_of_floer_of_tendsto_sub_atTop`, the
loops `t ↦ e(g(s, t))` of the lower level converge uniformly on `[0, 1]` as `s → ∞`, and the loops
`t ↦ e(g'(s, t))` of the upper level converge uniformly on `[0, 1]` as `s → -∞`, to the same
limit `z`. -/
theorem exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop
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
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t))))) :
    ∃ z : ℝ → F, TendstoUniformlyOn (fun s t ↦ e (g (s, t))) z atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) z atBot (Icc 0 1) := by
  have hclose := fun {ε : ℝ} (hε : 0 < ε) ↦
    exists_forall_dist_le_of_floer_of_tendsto_sub_atTop hω hH hHper hJ hX he he_inj hde hc hJc
      hiso hu hper hfl hσ hE hg hg' hε
  -- The loops of `g` are uniformly Cauchy, through a single loop of `g'` far down.
  have hcauchy : UniformCauchySeqOn (fun s t ↦ e (g (s, t))) atTop (Icc 0 1) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨S, hS⟩ := hclose (ε := ε / 3) (by positivity)
    refine ⟨S, fun m hm n hn t ht ↦ ?_⟩
    have h₁ := hS m hm (-S) le_rfl t ht
    have h₂ := hS n hn (-S) le_rfl t ht
    rw [dist_comm (e (g (n, t)))] at h₂
    calc dist (e (g (m, t))) (e (g (n, t)))
        ≤ dist (e (g (m, t))) (e (g' (-S, t))) + dist (e (g' (-S, t))) (e (g (n, t))) :=
          dist_triangle _ _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add h₁ h₂
      _ < ε := by linarith
  -- Its pointwise limits exist in the complete space `F`.
  obtain ⟨z, hgz⟩ : ∃ z : ℝ → F, TendstoUniformlyOn (fun s t ↦ e (g (s, t))) z atTop (Icc 0 1) :=
    ⟨fun t ↦ limUnder atTop fun s ↦ e (g (s, t)), hcauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht))⟩
  refine ⟨z, hgz, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  -- The loops of `g'` far down are close to a loop of `g` far up, which is close to `z`.
  obtain ⟨S, hS⟩ := hclose (ε := ε / 2) (by positivity)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hgz (ε / 2)
    (by positivity))
  filter_upwards [eventually_le_atBot (-S)] with s' hs' t ht
  have h₁ := hS₃ (max S S₃) (le_max_right _ _) t ht
  have h₂ := hS (max S S₃) (le_max_left _ _) s' hs' t ht
  calc dist (z t) (e (g' (s', t)))
      ≤ dist (z t) (e (g (max S S₃, t))) + dist (e (g (max S S₃, t))) (e (g' (s', t))) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h₁ h₂
    _ = ε := add_halves ε

/-- **The upper level starts where the lower level ends.** Under the hypotheses of
`exists_forall_dist_le_of_floer_of_tendsto_sub_atTop`, if
the loops of the lower level `g` converge uniformly on `[0, 1]` to `e ∘ x` as `s → ∞`, as they do
to its asymptotic orbit `x`, then the loops of the upper level `g'` converge uniformly on `[0, 1]`
to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop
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
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨z, hgz, hg'z⟩ :=
    exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω
      hH hHper hJ hX he he_inj hde hc hJc hiso hu hper hfl hσ hE hg hg'
  exact hg'z.congr_right fun t ht ↦ tendsto_nhds_unique (hgz.tendsto_at ht) (hgx.tendsto_at ht)

/-- **The lower level ends where the upper level starts.** Under the hypotheses of
`exists_forall_dist_le_of_floer_of_tendsto_sub_atTop`, if
the loops of the upper level `g'` converge uniformly on `[0, 1]` to `e ∘ x` as `s → -∞`, as they do
to its asymptotic orbit `x`, then the loops of the lower level `g` converge uniformly on `[0, 1]`
to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop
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
    {u : ℕ → ℝ × ℝ → M} {σ σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioo (σ k) (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo (σ k) (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo (σ k) (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + R) (σ' k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M}
    (hg'x : TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨z, hgz, hg'z⟩ :=
    exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω
      hH hHper hJ hX he he_inj hde hc hJc hiso hu hper hfl hσ hE hg hg'
  exact hgz.congr_right fun t ht ↦ tendsto_nhds_unique (hg'z.tendsto_at ht) (hg'x.tendsto_at ht)

/-! ### The extreme levels -/

/-- **The lowest level starts at the common start loop.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio`,
let `u_k` be `C³` Floer solutions on the half-cylinders `(-∞, σ_k) × ℝ`, of period one in `t`
there, whose loops `t ↦ e(u_k(s, t))` all converge uniformly on `[0, 1]` to `e ∘ x₀` as
`s → -∞`, such that no energy is lost below the shifts `σ_k`: for every `δ > 0` there is `R` such
that the energy of `u_k` over `(-∞, σ_k - R) × [0, 1]` is less than `δ` for all large `k`. If
`e(u_k(s + σ_k, t)) → e(g(s, t))` for all `s` close enough to `-∞` and `t ∈ [0, 1]`, then the loops
of the level `g` converge uniformly on `[0, 1]` to `e ∘ x₀` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_floer_of_forall_tendstoUniformlyOn_atBot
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
    {u : ℕ → ℝ × ℝ → M} {σ : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio (σ k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Iio (σ k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Iio (σ k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio (σ k - R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {x₀ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, η, -, hhalf⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio hω hH hHper hJ hX
      he he_inj hde hc hJc hiso (ε := ε / 4) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hE δ hδ
  -- Enlarge the margin so that the half-cylinder lies in the domain of the solutions.
  obtain ⟨R, hR₀R, hR⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  filter_upwards [hg, eventually_le_atBot (-(R + η))] with s hs hsR t ht
  -- For large `k`, the solution stays near one orbit below `σ_k - R`, which is close to `x₀`.
  have hk : ∀ᶠ k in atTop, dist (e (x₀ t)) (e (u k (s + σ k, t))) < 3 * (ε / 4) := by
    filter_upwards [hR₀] with k hk
    have hsub : Iio (σ k - R) ⊆ Iio (σ k) := Iio_subset_Iio (by linarith)
    obtain ⟨y, -, hy⟩ := hhalf (a := σ k - R) ((hu k).mono (prod_mono hsub subset_rfl))
      (fun s hs ↦ hper k s (hsub hs)) (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩)
      ((lintegral_mono_set (prod_mono (Iio_subset_Iio (by linarith))
        subset_rfl)).trans_lt hk)
    -- A height far down at which the loop of `u_k` is close to `x₀`.
    obtain ⟨w, hw, hwR⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hx₀ k) (ε / 4) (by positivity)).and
      (eventually_le_atBot (σ k - R - η))).exists
    have h₁ := hw t ht
    have h₂ := hy w hwR t
    have h₃ := hy (s + σ k) (by linarith) t
    calc dist (e (x₀ t)) (e (u k (s + σ k, t)))
        ≤ dist (e (x₀ t)) (e (u k (w, t))) + dist (e (u k (w, t))) (e (y t)) +
            dist (e (y t)) (e (u k (s + σ k, t))) := dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 4 + ε / 4 := by
          rw [dist_comm (e (y t))]
          gcongr
      _ = 3 * (ε / 4) := by ring
  calc dist (e (x₀ t)) (e (g (s, t))) ≤ 3 * (ε / 4) :=
        le_of_tendsto (tendsto_const_nhds.dist (hs t ht)) (hk.mono fun _ h ↦ h.le)
    _ < ε := by linarith

/-- **The highest level ends at the common end loop.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi`,
let `u_k` be `C³` Floer solutions on the half-cylinders `(σ'_k, ∞) × ℝ`, of period one in `t`
there, whose loops `t ↦ e(u_k(s, t))` all converge uniformly on `[0, 1]` to `e ∘ x₁` as `s → ∞`,
such that no energy is lost above the shifts `σ'_k`: for every `δ > 0` there is `R` such that the
energy of `u_k` over `(σ'_k + R, ∞) × [0, 1]` is less than `δ` for all large `k`. If
`e(u_k(s + σ'_k, t)) → e(g'(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g'` converge uniformly on `[0, 1]` to `e ∘ x₁` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop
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
    {u : ℕ → ℝ × ℝ → M} {σ' : ℕ → ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi (σ' k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioi (σ' k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioi (σ' k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi (σ' k + R) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {x₁ : ℝ → M}
    (hx₁ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1))
    {g' : ℝ × ℝ → M}
    (hg' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, η, -, hhalf⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi hω hH hHper hJ hX
      he he_inj hde hc hJc hiso (ε := ε / 4) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hE δ hδ
  -- Enlarge the margin so that the half-cylinder lies in the domain of the solutions.
  obtain ⟨R, hR₀R, hR⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  filter_upwards [hg', eventually_ge_atTop (R + η)] with s hs hsR t ht
  -- For large `k`, the solution stays near one orbit above `σ'_k + R`, which is close to `x₁`.
  have hk : ∀ᶠ k in atTop, dist (e (x₁ t)) (e (u k (s + σ' k, t))) < 3 * (ε / 4) := by
    filter_upwards [hR₀] with k hk
    have hsub : Ioi (σ' k + R) ⊆ Ioi (σ' k) := Ioi_subset_Ioi (by linarith)
    obtain ⟨y, -, hy⟩ := hhalf (a := σ' k + R) ((hu k).mono (prod_mono hsub subset_rfl))
      (fun s hs ↦ hper k s (hsub hs)) (fun z hz ↦ hfl k z ⟨hsub hz.1, hz.2⟩)
      ((lintegral_mono_set (prod_mono (Ioi_subset_Ioi (by linarith))
        subset_rfl)).trans_lt hk)
    -- A height far up at which the loop of `u_k` is close to `x₁`.
    obtain ⟨w, hw, hwR⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hx₁ k) (ε / 4) (by positivity)).and
      (eventually_ge_atTop (σ' k + R + η))).exists
    have h₁ := hw t ht
    have h₂ := hy w hwR t
    have h₃ := hy (s + σ' k) (by linarith) t
    calc dist (e (x₁ t)) (e (u k (s + σ' k, t)))
        ≤ dist (e (x₁ t)) (e (u k (w, t))) + dist (e (u k (w, t))) (e (y t)) +
            dist (e (y t)) (e (u k (s + σ' k, t))) := dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 4 + ε / 4 := by
          rw [dist_comm (e (y t))]
          gcongr
      _ = 3 * (ε / 4) := by ring
  calc dist (e (x₁ t)) (e (g' (s, t))) ≤ 3 * (ε / 4) :=
        le_of_tendsto (tendsto_const_nhds.dist (hs t ht)) (hk.mono fun _ h ↦ h.le)
    _ < ε := by linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
