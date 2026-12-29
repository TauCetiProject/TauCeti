/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Codiscrete
import TauCeti.Topology.UniformSpace.UniformConvergence.Congr

/-!
# Removal of finite-energy punctures of a Floer cylinder in a closed manifold

Let `ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without boundary, and let
`v` be a map of period one in `t` on the plane `ℝ × ℝ`, the lift of a map of the cylinder
`ℝ × ℝ / ℤ`, which solves the Floer equation `(dv - X_K)^{0,1} = 0` off the translates
`Z + (0, n)` of a finite set `Z`, for structures tamed by `ω` and a perturbation
`K = K_s ds + K_t dt` of period one in `t`. If the energy of `v` over one period `ℝ × [0, 1)` is
finite, then `v` extends across the punctures to a solution on the whole plane, again of period one
in `t`, with the energy of `v` over one period and over every disc
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiff_of_finite_energy_of_periodic`).

This is the form in which the removal of singularities applies to the levels that break off along
the cylindrical ends of a sequence of Floer solutions: such a level is a limit of translates of the
solutions off the translates of finitely many bubbling points in the strip `ℝ × [0, 1)`, and it
extends to a Floer cylinder. The energy over the whole plane is infinite unless the density vanishes
almost everywhere, but the density is locally integrable, being periodic, and the translates of `Z`
have no accumulation point. So the punctures are removed by
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`, and the
extension has period one in `t` because it is continuous and the translates of `Z` have a dense
complement.

For the levels the data are cylindrical, a Hamiltonian perturbation `H_t dt` and structures `J_t` of
period one, and the statement for them is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical`. The
finite set `Z` lies in a band `|s| ≤ a`, so the extension agrees with `v` on whole circles far out
on both ends of the cylinder, and has the same limits there. When `v` is the limit of a sequence of
maps off the translates of `Z`, the extension is again their limit there
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_level_of_finite_energy_cylindrical`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ℓ : ℕ∞}

/-- **Removal of finitely many finite-energy punctures of a Floer cylinder.** Let `ω` be a
nondegenerate two-form on a compact Hausdorff manifold `M` without boundary. Let the structures
`J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of
`M`, be of class `C^ℓ`, `ℓ ≥ 3`, over the plane, with `J(z, x)` tamed by `ω` and `K_s`, `K_t` of
period one in `t`. Let `v` be a map of period one in `t` which, off the translates `Z + (0, n)` of
a finite set `Z`, is `C¹` and solves the Floer equation `(dv - X_K)^{0,1} = 0`, with energy density
integrable over the strip `ℝ × [0, 1)`. Then there is a map `w`, equal to `v` off the translates of
`Z`, which is `C^ℓ` and solves the Floer equation on the whole plane, and has period one in `t`.
Its energy density is integrable over the strip, with the same energy as `v` there, and its energy
over every disc is that of `v` over the punctured disc. -/
theorem IsNondegenerate.exists_eqOn_and_contMDiff_of_finite_energy_of_periodic
    (hω : ω.IsNondegenerate) (hℓ : 3 ≤ ℓ)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v (s, t + 1) = v (s, t))
    (hfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1)) :
    ∃ w : ℝ × ℝ → M, EqOn w v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
        (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt w) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt w y =
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ∧
      ∀ z r, ∫ y in ball z r \ {z}, ω.floerEnergyDensity Ks Kt v y =
        ∫ y in ball z r, ω.floerEnergyDensity Ks Kt w y := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set N : Set (ℝ × ℝ) := {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  have hN : N ∈ codiscreteWithin univ := setOf_fract_snd_notMem_mem_codiscrete Z
  have hNuniv : univ \ Nᶜ = N := by rw [sdiff_compl, univ_inter]
  -- The energy density of `v` is periodic, so it is locally integrable on the plane.
  have hloc : LocallyIntegrable (ω.floerEnergyDensity Ks Kt v) :=
    locallyIntegrable_of_periodic one_pos
      (ω.floerEnergyDensity_add_one_of_periodic hKs hKt hper) hint
  obtain ⟨w, hwv, hwC, hwfl⟩ := hω.exists_eqOn_and_contMDiffOn_of_finite_energy hℓ isOpen_univ hJ
    hXs hXt (fun z _ ↦ hJt z) (Z := Nᶜ) (by rwa [compl_compl]) (by rwa [hNuniv])
    (by rwa [hNuniv]) (hloc.locallyIntegrableOn _)
  rw [hNuniv] at hwv
  rw [contMDiffOn_univ] at hwC
  -- The energy densities agree on the open set `N`, whose complement is null.
  have hdens : ω.floerEnergyDensity Ks Kt w =ᵐ[volume] ω.floerEnergyDensity Ks Kt v := by
    have h := ae_restrict_le_codiscreteWithin (μ := (volume : Measure (ℝ × ℝ))) .univ hN
    rw [Measure.restrict_univ] at h
    filter_upwards [h] with y hy
    exact ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (hwv.eventuallyEq_of_mem ((isOpen_setOf_fract_snd_notMem Z).mem_nhds hy))
  refine ⟨w, hwv, hwC, fun s t ↦ ?_, fun y ↦ hwfl y (mem_univ y),
    hint.congr_fun_ae (ae_restrict_of_ae hdens.symm),
    integral_congr_ae (ae_restrict_of_ae hdens), fun z r ↦ ?_⟩
  · -- Both sides are continuous in `(s, t)`, and they agree on the dense set `N`.
    have hshift : Continuous fun y : ℝ × ℝ ↦ w (y.1, y.2 + 1) := hwC.continuous.comp (by fun_prop)
    refine isOpen_univ.eqOn_of_eventuallyEq_codiscreteWithin hshift.continuousOn
      hwC.continuous.continuousOn ?_ (mem_univ (s, t))
    filter_upwards [hN]
    rintro ⟨a, b⟩ hy
    rw [hwv hy, ← hper a b]
    exact hwv (by simpa [N] using hy)
  · rw [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))]
    exact integral_congr_ae (ae_restrict_of_ae hdens.symm)

/-- **Removal of finitely many finite-energy punctures of a Floer cylinder, for cylindrical data.**
Let `ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without boundary, let `H` be
a `C^(n+1)` Hamiltonian of period one, `n ≥ 3`, and let `J_t` be structures tamed by `ω`, of class
`C^n` in the charts of `M`. Let `v` be a map of period one in `t` which, off the translates
`Z + (0, k)` of a finite set `Z`, is `C¹` and solves the Floer equation
`∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0`, with energy density integrable over the strip `ℝ × [0, 1)`.
Then there is a map `w`, equal to `v` off the translates of `Z`, which is `C^n` and solves the Floer
equation on the whole plane, and has period one in `t`. Its energy density is integrable over the
strip, with the same energy as `v` there, its energy over every disc is that of `v` over the
punctured disc, and `w(s, t) = v(s, t)` for all `t` when `|s|` is large. -/
theorem IsNondegenerate.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {n : ℕ∞} (hn : 3 ≤ n)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H)) (hHp : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v (s, t + 1) = v (s, t))
    (hfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ w : ℝ × ℝ → M, EqOn w v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I n w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w y =
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ∧
      (∀ z r, ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y =
        ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w y) ∧
      (∀ᶠ s in atBot, ∀ t, w (s, t) = v (s, t)) ∧ ∀ᶠ s in atTop, ∀ t, w (s, t) = v (s, t) := by
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α
  obtain ⟨w, hwv, hwC, hwper, hwfl, hwint, hwE, hwball⟩ :=
    hω.exists_eqOn_and_contMDiff_of_finite_energy_of_periodic hn (fun α ↦ (hreg α).1)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun α ↦ (hreg α).2)
      (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHp t) hv hper hfl hint
  -- Outside a band `|s| ≤ a` there are no translates of points of `Z`.
  obtain ⟨a, ha⟩ := exists_forall_lt_abs_fst_notMem Z
  refine ⟨w, hwv, hwC, hwper, hwfl, hwint, hwE, hwball, ?_, ?_⟩
  · filter_upwards [tendsto_abs_atBot_atTop.eventually_gt_atTop a] with s hs t
    exact hwv (ha (s, t) hs)
  · filter_upwards [tendsto_abs_atTop_atTop.eventually_gt_atTop a] with s hs t
    exact hwv (ha (s, t) hs)

/-- **Levels extend over their bubbling points.** Let `ω`, `H` and `J` be as in
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical`. Let
`v` be a Floer cylinder off the translates `Z + (0, k)` of a finite set `Z`, of finite energy over
the strip, which is the locally uniform limit there of maps `u i`, measured through a map `e` into a
uniform space, and whose loops converge at both ends, pointwise in `M` and uniformly after `e`. Then
there is a `C^n` solution `w` on the whole plane, of period one in `t`, which is still the limit of
the `u i` off the translates of `Z` and has the same limits at both ends. Its energy over the strip
is that of `v`, and its energy over every disc is that of `v` over the punctured disc, so the masses
at the points of `Z` are unchanged. -/
theorem IsNondegenerate.exists_contMDiff_level_of_finite_energy_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {n : ℕ∞} (hn : 3 ≤ n)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H)) (hHp : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v (s, t + 1) = v (s, t))
    (hfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v)
      (univ ×ˢ Ico 0 1))
    {ι F : Type*} [UniformSpace F] {e : M → F} {l : Filter ι} {u : ι → ℝ × ℝ → M}
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ v) l
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}) {γs γe : ℝ → M}
    (hbot : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γs) atBot)
    (hbot' : ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (γs t)))
    (htop : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γe) atTop)
    (htop' : ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (γe t))) :
    ∃ w : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ w) l
        {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w y =
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ∧
      (∀ z r, ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y =
        ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) w y) ∧
      TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ γs) atBot ∧
      (∀ t, Tendsto (fun s ↦ w (s, t)) atBot (𝓝 (γs t))) ∧
      TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ γe) atTop ∧
      ∀ t, Tendsto (fun s ↦ w (s, t)) atTop (𝓝 (γe t)) := by
  obtain ⟨w, hwv, hwC, hwper, hwfl, hwint, hwE, hwball, hwbot, hwtop⟩ :=
    hω.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical hn hH hHp hJ hJt hv hper hfl hint
  obtain ⟨hbotw, hbotw'⟩ := hbot.comp_and_tendsto_congr hbot' hwbot
  obtain ⟨htopw, htopw'⟩ := htop.comp_and_tendsto_congr htop' hwtop
  exact ⟨w, hwC, hwper, hconv.congr_right fun y hy ↦ congrArg e (hwv hy).symm, hwfl, hwint, hwE,
    hwball, hbotw, hbotw', htopw, htopw'⟩

end TauCeti.SmoothTwoForm
