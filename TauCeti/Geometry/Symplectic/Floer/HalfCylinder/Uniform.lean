/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer half-cylinders of small energy, uniformly

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, `H : ℝ → M → ℝ` a Hamiltonian, `1`-periodic in time, all of whose `1`-periodic
orbits `x` are isolated at `t = 0`, as nondegenerate orbits are (no other `1`-periodic orbit starts
close to `x 0`), and `J_t` almost complex structures on the tangent spaces of `M`, with
`J_t` and the Hamiltonian vector fields `X_{H_t}` `C²` in the charts of `M`. Sizes in `M` are
measured through a `C¹` map `e : M → F` into a finite-dimensional normed space, injective and with
injective differential, such as a Whitney embedding of `M`, with respect to which the structures
are uniformly tame: `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

A sequence of Floer cylinders, or of Floer solutions on a cylindrical end of a punctured domain
such as an end of a pair of pants, converges in Gromov–Floer compactness to a limit `v` away from
its bubbling points, and `v` converges along the end to a `1`-periodic orbit `x`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit`,
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed`). The solutions themselves need not
converge to `x` uniformly along the end: energy may escape along it, and then Floer cylinders
break off between the solutions and their limit. This file treats the case where no energy
escapes along the end: then far out along the end the solutions stay uniformly close to `x`, and if
moreover they converge to `v` locally uniformly beyond a height `R₀`, they converge to `v`
uniformly on `[R, ∞) × [0, 1]` for every `R > R₀`. The results are in the namespace
`TauCeti.SmoothTwoForm`.

* **Half-cylinders of small energy stay near one orbit.** For every `ε > 0` there are `δ > 0` and
  `η > 0` such that every Floer solution on a half-cylinder `(a, ∞) × ℝ / ℤ` of energy less than
  `δ` stays within `ε` of a single `1`-periodic orbit on `[a + η, ∞) × ℝ`, measured through `e`
  (`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi`),
  and likewise on `(-∞, a - η] × ℝ` for a half-cylinder `(-∞, a) × ℝ / ℤ`
  (`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio`).
  The constants depend neither on the solution nor on `a`. The neck theorem for windows
  `(a, b) × ℝ / ℤ` of small energy
  (`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer`)
  gives, for every `b`, an orbit near the solution on `[a + η, b - η] × ℝ`; all these orbits are
  near the loop of the solution at `a + η`, so one of them stays near the solution on the whole
  half-cylinder, with three times the tolerance.
* **No energy escapes, the solutions stay near the orbit far out.** Let `u_k` be Floer solutions
  on a half-cylinder `(a, ∞) × ℝ / ℤ` such that no energy escapes along the end: for every `δ > 0`
  there is `R` such that the energy of `u_k` over `(R, ∞) × [0, 1]` is less than `δ` for all large
  `k`. Let the loops `t ↦ e(u_k(s, t))` converge uniformly on `[0, 1]` to those of a map `v` at
  arbitrarily large heights `s`, and let the loops of `v` converge uniformly on `[0, 1]` to a loop
  `x` as `s → ∞`. Then for every `ε > 0` there is `R` such that `e(u_k(s, t))` is within `ε` of
  `e(x(t))` for all `s ≥ R`, all `t ∈ [0, 1]` and all large `k`
  (`IsNondegenerate.exists_eventually_forall_dist_lt_of_floer_atTop`), and likewise at the
  negative end (`IsNondegenerate.exists_eventually_forall_dist_lt_of_floer_atBot`). Indeed, far out
  along the end each `u_k` stays near one orbit `y_k`, and at a height where the loops of `u_k`
  are close to those of `v` and the loop of `v` is close to `x`, the orbit `y_k` is close to `x`.
* **Uniform convergence beyond the region of local convergence.** If moreover the `e ∘ u_k`
  converge locally uniformly to `e ∘ v` on `(R₀, ∞) × ℝ`, as the solutions of Gromov–Floer
  compactness do beyond their bubbling points, then they converge uniformly on `[R, ∞) × [0, 1]`
  for every `R > R₀` (`IsNondegenerate.tendstoUniformlyOn_Ici_of_floer`; at the negative end
  `IsNondegenerate.tendstoUniformlyOn_Iic_of_floer`): on the compact part `[R, R'] × [0, 1]` by
  local uniform convergence, and beyond `R'` because both `e ∘ u_k` and `e ∘ v` are close to
  `e ∘ x` there.
* **The solutions keep the asymptotic orbit of the limit.** If moreover `x` is a `1`-periodic orbit
  and the loops of each `u_k` converge along the end to a `1`-periodic orbit `y_k`, then `y_k = x`
  for all large `k` (`IsNondegenerate.eventually_eq_of_floer_atTop`; at the negative end
  `IsNondegenerate.eventually_eq_of_floer_atBot`). Indeed `e(y_k(0))` is within any `ε` of
  `e(x(0))` for large `k`, `e` is an embedding of the compact manifold `M`, and `x` is isolated
  among the `1`-periodic orbits. So without escaping energy no Floer cylinder breaks off along the
  end: the solutions and their limit are asymptotic to the same orbit.

The case where energy escapes along the end, in which the translates of the `u_k` along the end
converge to Floer cylinders broken off between the `u_k` and `v`, is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the compactness of the moduli spaces of Floer trajectories.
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

/-! ### Half-cylinders of small energy -/

/-- **A Floer half-cylinder of small energy stays near a single orbit.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, `H` a `C²` Hamiltonian,
`1`-periodic in time, all of whose `1`-periodic orbits `x` are isolated at `t = 0`: no other
`1`-periodic orbit starts close to `x 0`, as for nondegenerate orbits
(`IsNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq`). Let `J_t` be
almost complex structures, with `J_t` and `X_{H_t}` `C²` in the charts of `M`. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, with the structures uniformly tame with respect to `e`: `c ‖d e v‖² ≤ ω(v, J_t v)`.

Then for every `ε > 0` there are `δ > 0` and `η > 0` with the following property. Let `u` be `C³`
on a half-cylinder `(a, ∞) × ℝ`, of period one in `t` there, solving the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there. If the energy of `u` over `(a, ∞) × [0, 1]` is
less than `δ`, then there is a `1`-periodic orbit `x` such that `e(u(s, t))` is within `ε` of
`e(x(t))` for all `s ≥ a + η` and all `t`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi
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
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ) →
      (∀ s ∈ Ioi a, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioi a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s, a + η ≤ s → ∀ t, dist (e (u (s, t))) (e (x t)) < ε := by
  obtain ⟨δ, hδ, η, hη, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer hH hHper hJ hX he
      he_inj hde hc hJc hiso (ε := ε / 3) (by positivity)
  refine ⟨δ, hδ, η, hη, fun u a hu hper hfl hE ↦ ?_⟩
  -- The neck theorem on every window `(a, b)` of the half-cylinder.
  have hwin (b : ℝ) (hb : a + η ≤ b - η) :
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (a + η) (b - η), ∀ t, dist (e (u (s, t))) (e (x t)) < ε / 3 :=
    hneck hb (hu.mono (prod_mono Ioo_subset_Ioi_self subset_rfl)) (fun s hs ↦ hper s hs.1)
      (fun z hz ↦ hfl z ⟨hz.1.1, hz.2⟩)
      ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans_lt hE)
  obtain ⟨x, hx, hxd⟩ := hwin (a + 2 * η) (by linarith)
  refine ⟨x, hx, fun s hs t ↦ ?_⟩
  -- Compare with the orbit of a window containing `s`, through the loop at `a + η`.
  obtain ⟨y, -, hyd⟩ :=
    hwin (max (a + 2 * η) (s + η)) (by linarith [le_max_left (a + 2 * η) (s + η)])
  have h₁ := hyd s ⟨hs, by linarith [le_max_right (a + 2 * η) (s + η)]⟩ t
  have h₂ := hyd (a + η) ⟨le_rfl, by linarith [le_max_left (a + 2 * η) (s + η)]⟩ t
  have h₃ := hxd (a + η) ⟨le_rfl, by linarith⟩ t
  calc dist (e (u (s, t))) (e (x t))
      ≤ dist (e (u (s, t))) (e (y t)) + dist (e (y t)) (e (u (a + η, t))) +
          dist (e (u (a + η, t))) (e (x t)) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (e (y t))]
        gcongr
    _ = ε := by ring

/-- **A Floer half-cylinder of small energy at a negative end stays near a single orbit.** Under
the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi`, for
every `ε > 0` there are `δ > 0` and `η > 0` such that every Floer solution `u` on a half-cylinder
`(-∞, a) × ℝ`, of period one in `t`, with energy less than `δ` over `(-∞, a) × [0, 1]`, stays
within `ε` of a single `1`-periodic orbit `x`, measured through `e`, for all `s ≤ a - η`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio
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
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ) →
      (∀ s ∈ Iio a, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Iio a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ →
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s, s ≤ a - η → ∀ t, dist (e (u (s, t))) (e (x t)) < ε := by
  obtain ⟨δ, hδ, η, hη, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer hH hHper hJ hX he
      he_inj hde hc hJc hiso (ε := ε / 3) (by positivity)
  refine ⟨δ, hδ, η, hη, fun u a hu hper hfl hE ↦ ?_⟩
  -- The neck theorem on every window `(b, a)` of the half-cylinder.
  have hwin (b : ℝ) (hb : b + η ≤ a - η) :
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ s ∈ Icc (b + η) (a - η), ∀ t, dist (e (u (s, t))) (e (x t)) < ε / 3 :=
    hneck hb (hu.mono (prod_mono Ioo_subset_Iio_self subset_rfl)) (fun s hs ↦ hper s hs.2)
      (fun z hz ↦ hfl z ⟨hz.1.2, hz.2⟩)
      ((lintegral_mono_set (prod_mono Ioo_subset_Iio_self subset_rfl)).trans_lt hE)
  obtain ⟨x, hx, hxd⟩ := hwin (a - 2 * η) (by linarith)
  refine ⟨x, hx, fun s hs t ↦ ?_⟩
  -- Compare with the orbit of a window containing `s`, through the loop at `a - η`.
  obtain ⟨y, -, hyd⟩ :=
    hwin (min (a - 2 * η) (s - η)) (by linarith [min_le_left (a - 2 * η) (s - η)])
  have h₁ := hyd s ⟨by linarith [min_le_right (a - 2 * η) (s - η)], hs⟩ t
  have h₂ := hyd (a - η) ⟨by linarith [min_le_left (a - 2 * η) (s - η)], le_rfl⟩ t
  have h₃ := hxd (a - η) ⟨by linarith, le_rfl⟩ t
  calc dist (e (u (s, t))) (e (x t))
      ≤ dist (e (u (s, t))) (e (y t)) + dist (e (y t)) (e (u (a - η, t))) +
          dist (e (u (a - η, t))) (e (x t)) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (e (y t))]
        gcongr
    _ = ε := by ring

/-! ### No energy escapes along an end -/

/-- **Without energy escaping along the positive end, Floer solutions stay uniformly close to the
asymptotic orbit far out along it.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi`, let
`u_k` be `C³` Floer solutions on a half-cylinder `(a, ∞) × ℝ`, of period one in `t`, such that no
energy escapes along the end: for every `δ > 0` there is `R` such that the energy of `u_k` over
`(R, ∞) × [0, 1]` is less than `δ` for all large `k`. Suppose that at arbitrarily large heights
`s` the loops `t ↦ e(u_k(s, t))` converge uniformly on `[0, 1]` to `t ↦ e(v(s, t))`, and that the
loops `t ↦ e(v(s, t))` converge uniformly on `[0, 1]` to `e ∘ x` as `s → ∞`, as for the limit `v`
of a sequence of Floer cylinders and its asymptotic orbit `x`. Then for every `ε > 0` there is `R`
such that `e(u_k(s, t))` is within `ε` of `e(x(t))` for all `s ≥ R`, all `t ∈ [0, 1]` and all
large `k`. -/
theorem exists_eventually_forall_dist_lt_of_floer_atTop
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioi a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} (hconv : ∃ᶠ s in atTop,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1))
    {x : ℝ → M}
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s, R ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (e (u k (s, t))) (e (x t)) < ε := by
  obtain ⟨δ, hδ, η, -, hhalf⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi hω hH hHper hJ hX
      he he_inj hde hc hJc hiso (ε := ε / 4) (by positivity)
  obtain ⟨R₁, hR₁⟩ := hE δ hδ
  set b := max R₁ a
  -- A height `s₀` beyond the end of the windows at which the loops are close.
  obtain ⟨s₀, hs₀, hvx, hb⟩ := (hconv.and_eventually ((Metric.tendstoUniformlyOn_iff.1 hv (ε / 4)
    (by positivity)).and (eventually_ge_atTop (b + η)))).exists
  refine ⟨b + η, ?_⟩
  filter_upwards [hR₁, Metric.tendstoUniformlyOn_iff.1 hs₀ (ε / 4) (by positivity)] with k hk hk₀
  -- Far out along the end `u_k` stays near one orbit `y_k`, which is close to `x`.
  obtain ⟨y, -, hy⟩ := hhalf ((hu k).mono (prod_mono (Ioi_subset_Ioi (le_max_right R₁ a))
    subset_rfl)) (fun s hs ↦ hper k s (lt_of_le_of_lt (le_max_right R₁ a) hs))
    (fun z hz ↦ hfl k z ⟨lt_of_le_of_lt (le_max_right R₁ a) hz.1, hz.2⟩)
    ((lintegral_mono_set (prod_mono (Ioi_subset_Ioi (le_max_left R₁ a)) subset_rfl)).trans_lt hk)
  intro s hs t ht
  have h₁ := hy s hs t
  have h₂ := hy s₀ hb t
  have h₃ := hk₀ t ht
  have h₄ := hvx t ht
  rw [dist_comm] at h₂ h₃ h₄
  calc dist (e (u k (s, t))) (e (x t))
      ≤ dist (e (u k (s, t))) (e (y t)) + dist (e (y t)) (e (u k (s₀, t))) +
          dist (e (u k (s₀, t))) (e (x t)) := dist_triangle4 _ _ _ _
    _ ≤ dist (e (u k (s, t))) (e (y t)) + dist (e (y t)) (e (u k (s₀, t))) +
          (dist (e (u k (s₀, t))) (e (v (s₀, t))) + dist (e (v (s₀, t))) (e (x t))) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε / 4 + ε / 4 + (ε / 4 + ε / 4) := by gcongr
    _ = ε := by ring

/-- **Without energy escaping along the negative end, Floer solutions stay uniformly close to the
asymptotic orbit far out along it.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio`, let
`u_k` be `C³` Floer solutions on a half-cylinder `(-∞, a) × ℝ`, of period one in `t`, such that for
every `δ > 0` there is `R` with the energy of `u_k` over `(-∞, R) × [0, 1]` less than `δ` for all
large `k`. If at heights `s` arbitrarily close to `-∞` the loops `t ↦ e(u_k(s, t))` converge
uniformly on `[0, 1]` to `t ↦ e(v(s, t))`, and the loops `t ↦ e(v(s, t))` converge uniformly on
`[0, 1]` to `e ∘ x` as `s → -∞`, then for every `ε > 0` there is `R` such that `e(u_k(s, t))` is
within `ε` of `e(x(t))` for all `s ≤ R`, all `t ∈ [0, 1]` and all large `k`. -/
theorem exists_eventually_forall_dist_lt_of_floer_atBot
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Iio a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} (hconv : ∃ᶠ s in atBot,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1))
    {x : ℝ → M}
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s, s ≤ R → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (e (u k (s, t))) (e (x t)) < ε := by
  obtain ⟨δ, hδ, η, -, hhalf⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio hω hH hHper hJ hX
      he he_inj hde hc hJc hiso (ε := ε / 4) (by positivity)
  obtain ⟨R₁, hR₁⟩ := hE δ hδ
  set b := min R₁ a
  -- A height `s₀` beyond the end of the windows at which the loops are close.
  obtain ⟨s₀, hs₀, hvx, hb⟩ := (hconv.and_eventually ((Metric.tendstoUniformlyOn_iff.1 hv (ε / 4)
    (by positivity)).and (eventually_le_atBot (b - η)))).exists
  refine ⟨b - η, ?_⟩
  filter_upwards [hR₁, Metric.tendstoUniformlyOn_iff.1 hs₀ (ε / 4) (by positivity)] with k hk hk₀
  -- Far out along the end `u_k` stays near one orbit `y_k`, which is close to `x`.
  obtain ⟨y, -, hy⟩ := hhalf ((hu k).mono (prod_mono (Iio_subset_Iio (min_le_right R₁ a))
    subset_rfl)) (fun s hs ↦ hper k s (lt_of_lt_of_le hs (min_le_right R₁ a)))
    (fun z hz ↦ hfl k z ⟨lt_of_lt_of_le hz.1 (min_le_right R₁ a), hz.2⟩)
    ((lintegral_mono_set (prod_mono (Iio_subset_Iio (min_le_left R₁ a)) subset_rfl)).trans_lt hk)
  intro s hs t ht
  have h₁ := hy s hs t
  have h₂ := hy s₀ hb t
  have h₃ := hk₀ t ht
  have h₄ := hvx t ht
  rw [dist_comm] at h₂ h₃ h₄
  calc dist (e (u k (s, t))) (e (x t))
      ≤ dist (e (u k (s, t))) (e (y t)) + dist (e (y t)) (e (u k (s₀, t))) +
          dist (e (u k (s₀, t))) (e (x t)) := dist_triangle4 _ _ _ _
    _ ≤ dist (e (u k (s, t))) (e (y t)) + dist (e (y t)) (e (u k (s₀, t))) +
          (dist (e (u k (s₀, t))) (e (v (s₀, t))) + dist (e (v (s₀, t))) (e (x t))) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε / 4 + ε / 4 + (ε / 4 + ε / 4) := by gcongr
    _ = ε := by ring

/-! ### Uniform convergence along an end -/

/-- **Without energy escaping along the positive end, Floer solutions converge uniformly on
`[R, ∞) × [0, 1]` beyond the region of local convergence.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Ioi`, let
`u_k` be `C³` Floer solutions on a half-cylinder `(a, ∞) × ℝ`, of period one in `t`, such that for
every `δ > 0` there is `R` with the energy of `u_k` over `(R, ∞) × [0, 1]` less than `δ` for all
large `k`. Suppose that the maps `e ∘ u_k` converge locally uniformly to `e ∘ v` on `(R₀, ∞) × ℝ`,
as the solutions of Gromov–Floer compactness do beyond their bubbling points, and that the loops
`t ↦ e(v(s, t))` converge uniformly on `[0, 1]` as `s → ∞`. Then for every `R > R₀` the maps
`e ∘ u_k` converge to `e ∘ v` uniformly on `[R, ∞) × [0, 1]`. -/
theorem tendstoUniformlyOn_Ici_of_floer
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioi a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {R₀ : ℝ}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      (Ioi R₀ ×ˢ univ))
    {x : ℝ → M}
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℝ} (hR : R₀ < R) :
    TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop (Ici R ×ˢ Icc 0 1) := by
  -- Beyond `R₀` the loops at each height converge uniformly, the loop being compact.
  have hloop : ∀ᶠ s in atTop,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1) :=
    (eventually_gt_atTop R₀).mono fun s hs ↦
      hloc.tendstoUniformlyOn_slice_right isCompact_Icc fun t _ ↦ ⟨hs, mem_univ t⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  -- Far out along the end the `u_k` are close to `x`, and so is `v`.
  obtain ⟨R₁, hR₁⟩ := exists_eventually_forall_dist_lt_of_floer_atTop hω hH hHper hJ hX he
    he_inj hde hc hJc hiso hu hper hfl hE
    hloop.frequently hv
    (ε := ε / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hv (ε / 2)
    (by positivity))
  set R₃ := max R₁ R₂
  -- On the compact part `[R, R₃] × [0, 1]` the convergence is uniform.
  have hK : TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      (Icc R R₃ ×ˢ Icc 0 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
      (hloc.mono (prod_mono (fun s hs ↦ hR.trans_le hs.1) (subset_univ _)))
  filter_upwards [hR₁, Metric.tendstoUniformlyOn_iff.1 hK ε hε] with k hk hkK
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases le_or_gt s R₃ with hs₃ | hs₃
  · exact hkK _ ⟨⟨hs, hs₃⟩, ht⟩
  · have h₁ := hk s ((le_max_left R₁ R₂).trans hs₃.le) t ht
    have h₂ := hR₂ s ((le_max_right R₁ R₂).trans hs₃.le) t ht
    calc dist (e (v (s, t))) (e (u k (s, t)))
        ≤ dist (e (v (s, t))) (e (x t)) + dist (e (x t)) (e (u k (s, t))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm] at h₁ h₂
          gcongr
      _ = ε := by ring

/-- **Without energy escaping along the negative end, Floer solutions converge uniformly on
`(-∞, R] × [0, 1]` beyond the region of local convergence.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_Iio`, let
`u_k` be `C³` Floer solutions on a half-cylinder `(-∞, a) × ℝ`, of period one in `t`, such that for
every `δ > 0` there is `R` with the energy of `u_k` over `(-∞, R) × [0, 1]` less than `δ` for all
large `k`. If the maps `e ∘ u_k` converge locally uniformly to `e ∘ v` on `(-∞, R₀) × ℝ` and the
loops `t ↦ e(v(s, t))` converge uniformly on `[0, 1]` as `s → -∞`, then for every `R < R₀` the maps
`e ∘ u_k` converge to `e ∘ v` uniformly on `(-∞, R] × [0, 1]`. -/
theorem tendstoUniformlyOn_Iic_of_floer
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Iio a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {R₀ : ℝ}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      (Iio R₀ ×ˢ univ))
    {x : ℝ → M}
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1))
    {R : ℝ} (hR : R < R₀) :
    TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop (Iic R ×ˢ Icc 0 1) := by
  -- Below `R₀` the loops at each height converge uniformly, the loop being compact.
  have hloop : ∀ᶠ s in atBot,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1) :=
    (eventually_lt_atBot R₀).mono fun s hs ↦
      hloc.tendstoUniformlyOn_slice_right isCompact_Icc fun t _ ↦ ⟨hs, mem_univ t⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  -- Far out along the end the `u_k` are close to `x`, and so is `v`.
  obtain ⟨R₁, hR₁⟩ := exists_eventually_forall_dist_lt_of_floer_atBot hω hH hHper hJ hX he
    he_inj hde hc hJc hiso hu hper hfl hE
    hloop.frequently hv
    (ε := ε / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hv (ε / 2)
    (by positivity))
  set R₃ := min R₁ R₂
  -- On the compact part `[R₃, R] × [0, 1]` the convergence is uniform.
  have hK : TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      (Icc R₃ R ×ˢ Icc 0 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
      (hloc.mono (prod_mono (fun s hs ↦ hs.2.trans_lt hR) (subset_univ _)))
  filter_upwards [hR₁, Metric.tendstoUniformlyOn_iff.1 hK ε hε] with k hk hkK
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases le_or_gt R₃ s with hs₃ | hs₃
  · exact hkK _ ⟨⟨hs₃, hs⟩, ht⟩
  · have h₁ := hk s (hs₃.le.trans (min_le_left R₁ R₂)) t ht
    have h₂ := hR₂ s (hs₃.le.trans (min_le_right R₁ R₂)) t ht
    calc dist (e (v (s, t))) (e (u k (s, t)))
        ≤ dist (e (v (s, t))) (e (x t)) + dist (e (x t)) (e (u k (s, t))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm] at h₁ h₂
          gcongr
      _ = ε := by ring


/-! ### The asymptotic orbits of the solutions -/

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If `e(u_k(s, t))` is eventually within `ε` of `e(x(t))` far out along the end, for every
`ε > 0`, and the loops of each `u_k` converge to an orbit `y_k`, then `y_k(0) → x(0)` in `M`. -/
private theorem tendsto_apply_zero_of_forall_exists_eventually_dist_lt
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {x : ℝ → M} {l : Filter ℝ}
    [l.NeBot] (hux : ∀ ε > 0, ∃ R : Set ℝ, R ∈ l ∧ ∀ᶠ k in atTop, ∀ s ∈ R, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (e (u k (s, t))) (e (x t)) < ε)
    {y : ℕ → ℝ → M}
    (huy : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (y k t)) l (Icc 0 1)) :
    Tendsto (fun k ↦ y k 0) atTop (𝓝 (x 0)) := by
  -- A continuous injective map from a compact space to a Hausdorff space is an embedding.
  refine (he.isClosedEmbedding he_inj).isEmbedding.tendsto_nhds_iff.2 ?_
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R, hR, hRk⟩ := hux (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hRk
  refine ⟨N, fun k hk ↦ ?_⟩
  -- At a height in `R` where the loop of `u_k` is close to `y_k`, compare through `u_k(s, 0)`.
  obtain ⟨s, hs, hsy⟩ := Filter.nonempty_of_mem (inter_mem hR
    (Metric.tendstoUniformlyOn_iff.1 (huy k) (ε / 2) (by positivity)))
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  calc dist (e (y k 0)) (e (x 0))
      ≤ dist (e (y k 0)) (e (u k (s, 0))) + dist (e (u k (s, 0))) (e (x 0)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsy 0 h₀) (hN k hk s hs 0 h₀)
    _ = ε := by ring

/-- **Without energy escaping along the positive end, the solutions eventually converge to the
asymptotic orbit of their limit.** Under the hypotheses of
`IsNondegenerate.exists_eventually_forall_dist_lt_of_floer_atTop`, let `x` be a `1`-periodic orbit,
the asymptotic orbit of the limit `v`, and suppose that the loops of each `u_k` converge, as
`s → ∞`, to a `1`-periodic orbit `y_k`. Then `y_k = x` for all large `k`: when no energy escapes
along the end, no Floer cylinder breaks off there, and the solutions and their limit have the same
asymptotic orbit. -/
theorem eventually_eq_of_floer_atTop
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioi a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} (hconv : ∃ᶠ s in atTop,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1))
    {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {y : ℕ → ℝ → M} (hy : ∀ k, y k ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (huy : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (y k t)) atTop
      (Icc 0 1)) :
    ∀ᶠ k in atTop, y k = x := by
  have hy0 := tendsto_apply_zero_of_forall_exists_eventually_dist_lt he.continuous he_inj
    (fun ε hε ↦ by
      obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_floer_atTop hω hH hHper hJ hX he
        he_inj hde hc hJc hiso hu hper hfl hE hconv hv hε
      exact ⟨Ici R, Ici_mem_atTop R, hR.mono fun k hk s hs ↦ hk s hs⟩) huy
  -- The orbit `x` is isolated, and `y_k` starts close to `x 0`.
  exact (hy0.eventually (hiso x hx)).mono fun k hk ↦ hk (y k) (hy k) rfl

/-- **Without energy escaping along the negative end, the solutions eventually converge to the
asymptotic orbit of their limit.** Under the hypotheses of
`IsNondegenerate.exists_eventually_forall_dist_lt_of_floer_atBot`, let `x` be a `1`-periodic orbit,
the asymptotic orbit of the limit `v` as `s → -∞`, and suppose that the loops of each `u_k`
converge, as `s → -∞`, to a `1`-periodic orbit `y_k`. Then `y_k = x` for all large `k`. -/
theorem eventually_eq_of_floer_atBot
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
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Iio a ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Iio a, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Iio R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} (hconv : ∃ᶠ s in atBot,
      TendstoUniformlyOn (fun k t ↦ e (u k (s, t))) (fun t ↦ e (v (s, t))) atTop (Icc 0 1))
    {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hv : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1))
    {y : ℕ → ℝ → M} (hy : ∀ k, y k ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (huy : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (y k t)) atBot
      (Icc 0 1)) :
    ∀ᶠ k in atTop, y k = x := by
  have hy0 := tendsto_apply_zero_of_forall_exists_eventually_dist_lt he.continuous he_inj
    (fun ε hε ↦ by
      obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_floer_atBot hω hH hHper hJ hX he
        he_inj hde hc hJc hiso hu hper hfl hE hconv hv hε
      exact ⟨Iic R, Iic_mem_atBot R, hR.mono fun k hk s hs ↦ hk s hs⟩) huy
  exact (hy0.eventually (hiso x hx)).mono fun k hk ↦ hk (y k) (hy k) rfl

end TauCeti.SmoothTwoForm.IsNondegenerate
