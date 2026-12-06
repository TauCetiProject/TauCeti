/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Soft
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Integral.SoftRescaling

/-!
# The next level of the bubble tree at a bubbling point

Let `uₙ` be Floer solutions on a disc `B_ρ(z₀)` in a closed manifold `M` whose energy
concentrates a mass `m` at `z₀`: for small `r > 0` the energies of `uₙ` over `B_r(z₀)` converge to
`m` plus the energy of a limit `f` over the punctured disc `B_r(z₀) \ {z₀}`, as at each bubbling
point of Gromov–Floer compactness (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`).
Gromov compactness builds the tree of spheres at `z₀` by rescaling the solutions there, level by
level. This file constructs one level: the rescaling, its limit on each window `B_R(0)` of the
rescaled plane, and the bubbling points of the rescaled maps, whose masses are strictly smaller
than `m`.

**One level of the tree** (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball`).
Suppose the structure `J(z₀, ·)` frozen at `z₀` is a smooth almost complex structure `J₀`. For each
window radius `R > 0` there is a threshold `δ > 0` such that, for every part `0 < a < m` of the
mass, there are scales `εₙ → 0⁺` and centres `sₙ → z₀` with the following properties.

* The disc `B_{εₙ}(sₙ)` eventually carries energy exactly `a`.
* Along a subsequence, the rescaled maps `w ↦ uₙ(sₙ + εₙ w)` converge in `C¹` on `B_R(0)` off a
  finite set `Z`, through an injective map `e : M → F` and with their derivatives in every chart.
* Their limit extends to a smooth map `v` on all of `B_R(0)` which is holomorphic for `J₀`, with no
  perturbation, and has finite area there.
* Every point `z ∈ Z` carries a mass `m' z` with `δ ≤ m' z ≤ a`: for small `r > 0` the energies of
  `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ z)` converge to `m' z` plus the area of `v` over `B_r(z)`.
* The area of `v` over `B_R(0)` and the masses at the points of `Z` add up to at most the energy
  bound of the solutions.

The scales and centres are those of the soft rescaling of McDuff and Salamon
(`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`): `εₙ` is the least
radius at which a disc near `z₀` captures the energy `a`. Every disc of that radius then carries at
most `a`, so no point of the rescaled plane can carry more
(`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le`). The convergence
of the rescaled maps off finitely many points is
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`, and
the limit extends across its bubbling points by the removal of singularities
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`).

Taking `a = m - δ / 2` when `δ < 2 m`, every bubbling point of the next level carries at least
`δ` and at most `m - δ / 2`: the masses drop by at least `δ / 2` from one level to the next, which
bounds the number of levels by `2 m / δ` once the construction is iterated at the new bubbling
points. A rescaling of the rescaled maps at such a point is again a rescaling of `uₙ`, with
centres `sₙ + εₙ s'ₙ → z₀` and scales `εₙ ε'ₙ → 0`. This file does not carry out that iteration,
join the windows `B_R(0)` into the whole rescaled plane or extend the limit across infinity, prove
the no-energy-loss estimate on the necks between levels, or assemble the levels into a tree.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point) and
  the proof of Theorem 5.3.1 (the induction on the levels of the bubble tree).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}

namespace IsNondegenerate

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The soft rescaling of Floer solutions at a point of energy concentration.** If the energy of
Floer solutions `uₙ` on `B_ρ(z₀)` concentrates a mass `m > a > 0` at `z₀`, there are a radius
`0 < ρ' ≤ ρ`, scales `εₙ → 0⁺` and centres `sₙ → z₀` such that eventually every disc of radius `εₙ`
centred in `closedBall z₀ ρ'` carries energy at most `a` in `B_{ρ'}(z₀)`, and the disc
`B_{εₙ}(sₙ)` carries energy exactly `a`. -/
private theorem exists_rescale_setIntegral_floerEnergyDensity_ball_eq (hω : ω.IsNondegenerate)
    {z₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hJt : ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℕ → ℝ × ℝ → M} {m a : ℝ} {f : ℝ × ℝ → ℝ}
    (hfl : ∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) (ball z₀ ρ))
    (hf : IntegrableOn f (ball z₀ ρ \ {z₀}))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r, ω.floerEnergyDensity Ks Kt (u n) y)
      atTop (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y)))
    (ha : 0 < a) (ham : a < m) :
    ∃ ρ' ∈ Ioc 0 ρ, ∃ (ε : ℕ → ℝ) (s : ℕ → ℝ × ℝ), Tendsto ε atTop (𝓝[>] 0) ∧
      Tendsto s atTop (𝓝 z₀) ∧
      (∀ᶠ n in atTop, ∀ x ∈ closedBall z₀ ρ',
        ∫ y in ball x (ε n) ∩ ball z₀ ρ', ω.floerEnergyDensity Ks Kt (u n) y ≤ a) ∧
      ∀ᶠ n in atTop, ∫ y in ball (s n) (ε n), ω.floerEnergyDensity Ks Kt (u n) y = a := by
  have hnn (n : ℕ) (y : ℝ × ℝ) (hy : y ∈ ball z₀ ρ) : 0 ≤ ω.floerEnergyDensity Ks Kt (u n) y :=
    floerEnergyDensity_nonneg hω (hJt y (ball_subset_closedBall hy) _) (hfl n y hy)
  -- A radius `ρ' ≤ ρ` at which the concentration holds and the limit carries less than `a` on the
  -- punctured disc.
  have hpunct := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero (μ := volume) hρ hf
  obtain ⟨ρ', ⟨hmρ', hfρ'⟩, hρ'⟩ :=
    ((hm.and (hpunct.eventually (gt_mem_nhds ha))).and (Ioc_mem_nhdsGT hρ)).exists
  have hsub : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball hρ'.2
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨ε, s, hε, hs, -, hev⟩ :=
    exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball (μ := volume)
      (fun x r ↦ Measure.addHaar_sphere volume x r) hρ'.1 (fun n ↦ (hint n).mono_set hsub)
      (fun n y hy ↦ hnn n y (hsub hy)) (hf.mono_set (sdiff_subset_sdiff_left hsub)) hmρ' hm ha
      ham hfρ'
  refine ⟨ρ', hρ', ε, s, hε, hs, hev.mono fun n hn ↦ hn.2.2, ?_⟩
  -- Eventually `B_{εₙ}(sₙ)` lies in `B_{ρ'}(z₀)`.
  filter_upwards [hev, eventually_ball_add_smul_subset_ball hρ'.1
    (tendsto_nhds_of_tendsto_nhdsWithin hε) hs 0 1] with n hn hball
  simp only [smul_zero, add_zero, mul_one] at hball
  rw [← inter_eq_left.2 hball]
  exact hn.2.1

/-- **The extension of the limit of the rescaled maps.** Let `v` be `C¹` and holomorphic for a
smooth structure `J₀`, tamed by `ω`, with integrable area density on `B_R(0) \ Z` for a finite set
`Z`. Then `v` has the germ, off `Z`, of a map `w` which is smooth and `J₀`-holomorphic on `B_R(0)`.
The area density of `w` is integrable on `B_R(0)`, its area there is that of `v` on `B_R(0) \ Z`,
and for small `r > 0` its area over `B_r(z)`, `z ∈ Z`, is nonnegative and is that of `v` over the
punctured disc `B_r(z) \ {z}`. -/
private theorem exists_eventuallyEq_and_contMDiffOn_ball_sdiff_finset (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {R : ℝ} {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ ball (0 : ℝ × ℝ) R) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball 0 R \ ↑Z))
    (hhol : ∀ y ∈ ball (0 : ℝ × ℝ) R \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z)) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) R \ ↑Z, w =ᶠ[𝓝 y] v) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w (ball 0 R) ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) (ball 0 R) ∧
      ∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y =
        ∫ y in ball 0 R \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ∧
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y =
          ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y ∧
        0 ≤ ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hZc : (↑Z : Set (ℝ × ℝ))ᶜ ∈ codiscreteWithin (ball (0 : ℝ × ℝ) R) :=
    codiscreteWithin_iff_locallyFiniteComplementWithin.2 fun _ _ ↦
      ⟨univ, univ_mem, Z.finite_toSet.subset fun _ hy ↦ not_not.1 hy.2.2⟩
  have hZnull : volume (↑Z : Set (ℝ × ℝ)) = 0 := Z.finite_toSet.measure_zero _
  obtain ⟨w, hwv, hwC, hwhol⟩ := hω.exists_eqOn_and_contMDiffOn_of_finite_energy J₀ hJ₀ he
    he_inj hc hJc isOpen_ball hZc hv hhol (hint.congr_set_ae (sdiff_null_ae_eq_self hZnull).symm)
  have hS : IsOpen (ball (0 : ℝ × ℝ) R \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have hwv' (y : ℝ × ℝ) (hy : y ∈ ball 0 R \ ↑Z) : w =ᶠ[𝓝 y] v :=
    (hS.eventually_mem hy).mono fun _ h ↦ hwv h
  -- Off `Z`, the area density only depends on the germ of the map.
  have hdens : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w)
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z) := fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hwv' y hy)
  -- Removing a null set `N` from `T ⊆ B_R(0)` with `T \ N` off `Z` changes no area.
  have harea {T N : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hNm : MeasurableSet N)
      (hN : volume N = 0) (hTN : T \ N ⊆ ball 0 R \ ↑Z) :
      ∫ y in T, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y =
        ∫ y in T \ N, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
    rw [← setIntegral_congr_set (sdiff_null_ae_eq_self hN)]
    exact setIntegral_congr_fun (hT.diff hNm) (hdens.mono hTN)
  refine ⟨w, hwv', hwC, hwhol, (hint.congr_fun hdens.symm hS.measurableSet).congr_set_ae
    (sdiff_null_ae_eq_self hZnull).symm,
    harea measurableSet_ball Z.finite_toSet.measurableSet hZnull subset_rfl, fun z hz ↦ ?_⟩
  -- A small disc about `z` lies in `B_R(0)` and meets `Z` only at `z`.
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.isOpen_iff.1
    (isOpen_ball.inter (Z.finite_toSet.sdiff (t := {z})).isClosed.isOpen_compl) z
    ⟨hZ hz, fun h ↦ h.2 rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  have hsub : ball z r ⊆ ball 0 R ∩ (↑Z \ {z})ᶜ := (ball_subset_ball hr.2).trans hr₀s
  refine ⟨(harea measurableSet_ball (measurableSet_singleton z) (measure_singleton z)
    fun y hy ↦ ⟨(hsub hy.1).1, fun hyZ ↦ (hsub hy.1).2 ⟨hyZ, hy.2⟩⟩).symm,
    setIntegral_nonneg measurableSet_ball fun y hy ↦ ?_⟩
  exact floerEnergyDensity_nonneg hω (hJ₀ _) (hwhol y (hsub hy).1)

/-- **One level of the bubble tree at a bubbling point.** Let `ω` be a nondegenerate two-form on a
compact boundaryless manifold `M`, and let the Floer data `J`, `K_s`, `K_t` satisfy the hypotheses
of `IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`
near `closedBall z₀ ρ`, with the structure `J(z₀, ·)` frozen at `z₀` equal to a smooth almost
complex structure `J₀`. For every window radius `R > 0` there is a threshold `δ > 0` with the
following property.

Let `uₙ` be smooth Floer solutions on `B_ρ(z₀)` with integrable energy densities of integral at most
`A`, whose energy concentrates a mass `m` at `z₀`: for small `r > 0`, the energies of `uₙ` over
`B_r(z₀)` converge to `m + ∫_{B_r(z₀) \ {z₀}} f`, for a function `f` integrable on
`B_ρ(z₀) \ {z₀}`. Let `0 < a < m`. Then there are scales `εₙ → 0⁺` and centres `sₙ → z₀`, a
subsequence `φ`, a finite set `Z ⊆ B_R(0)`, a map `v` and masses `m'` such that, for the rescaled
maps `u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* eventually the disc `B_{εₙ}(sₙ)` carries energy `a`;
* every point of `Z` carries a mass `m' z` with `δ ≤ m' z ≤ a < m`;
* `v` is smooth and `J(z₀, ·)`-holomorphic on `B_R(0)`, with integrable area density there;
* on `B_R(0) \ Z` the maps `u'ₙ` converge to `v` locally uniformly through `e`, and with their
  derivatives in every chart;
* for `z ∈ Z` and small `r > 0`, the energies of `u_{φ n}` over the discs
  `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` converge to `m' z` plus the area of `v` over `B_r(z)`;
* the area of `v` over `B_R(0)` and the masses together are at most `A`. -/
theorem exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) (hU : IsOpen U) {z₀ : ℝ × ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hρU : closedBall z₀ ρ ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A m a : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity Ks Kt (u n) y ≤ A) →
      IntegrableOn f (ball z₀ ρ \ {z₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r, ω.floerEnergyDensity Ks Kt (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y))) →
      0 < a → a < m →
      ∃ (ε : ℕ → ℝ) (s : ℕ → ℝ × ℝ) (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (m' : ℝ × ℝ → ℝ), Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto s atTop (𝓝 z₀) ∧
        (∀ᶠ n in atTop, ∫ y in ball (s n) (ε n), ω.floerEnergyDensity Ks Kt (u n) y = a) ∧
        StrictMono φ ∧ ↑Z ⊆ ball (0 : ℝ × ℝ) R ∧ (∀ z ∈ Z, δ ≤ m' z ∧ m' z ≤ a) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v (ball 0 R) ∧
        (∀ y ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z₀ (v y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
          atTop (ball 0 R \ ↑Z) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
          (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • z) (ε (φ n) * r),
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          ∑ z ∈ Z, m' z ≤ A := by
  obtain ⟨δ, hδ, hsoft⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset he he_inj hU hρ
      hR hρU hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun u A m a f hu hfl hint hA hf hm ha ham ↦ ?_⟩
  have hz₀ : z₀ ∈ closedBall z₀ ρ := mem_closedBall_self hρ.le
  -- The soft rescaling at `z₀`, capturing the energy `a`.
  obtain ⟨ρ', hρ', ε, s, hε, hs, hle, hunit⟩ :=
    exists_rescale_setIntegral_floerEnergyDensity_ball_eq hω hρ hJt hfl hint hf hm ha ham
  have hsub : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball hρ'.2
  -- The rescaled maps converge off finitely many points.
  obtain ⟨φ, Z, v, m', hφ, hZ, hδm, hvC1, hconv, -, hdconv, hveq, hintv, hmass, hsum⟩ :=
    hsoft hu hfl hint hA hε hs
  have hφt := hφ.tendsto_atTop
  -- The limit extends across its bubbling points.
  obtain ⟨w, hwv, hwC, hwhol, hintw, hwR, hwz⟩ :=
    exists_eventuallyEq_and_contMDiffOn_ball_sdiff_finset hω J₀ (fun x ↦ hJ₀ x ▸ hJt z₀ hz₀ x) he
      he_inj hc (fun x ↦ hJ₀ x ▸ hJc z₀ hz₀ x) hZ hvC1 (fun y hy ↦ hJ₀ (v y) ▸ hveq y hy) hintv
  -- Every bubbling point of the rescaled maps carries at most `a`.
  have hma (z : ℝ × ℝ) (hz : z ∈ Z) : m' z ≤ a :=
    le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le (μ := volume)
      (e := fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n))) hρ'.1
      (fun n ↦ (hint _).mono_set hsub) (fun n y hy ↦ floerEnergyDensity_nonneg hω
        (hJt y (ball_subset_closedBall (hsub hy)) _) (hfl _ y (hsub hy))) (hε.comp hφt)
      (hs.comp hφt) (hφt.eventually hle) ((hwz z hz).mono fun r hr ↦ hr.1 ▸ hr.2) (hmass z hz)
  refine ⟨ε, s, φ, Z, w, m', hε, hs, hunit, hφ, hZ, fun z hz ↦ ⟨hδm z hz, hma z hz⟩, hwC,
    fun y hy ↦ (hJ₀ (w y)).symm ▸ hwhol y hy, hintw,
    hconv.congr_right fun y hy ↦ by simp [(hwv y hy).eq_of_nhds], fun α ↦ ?_, fun z hz ↦ ?_,
    hwR ▸ hsum⟩
  · -- The derivatives in the charts of the extension are those of the limit off `Z`.
    have hset : (ball 0 R \ ↑Z) ∩ w ⁻¹' (extChartAt I α).source =
        (ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source := by
      ext y
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right fun hy ↦ by rw [(hwv y hy).eq_of_nhds]
    rw [hset]
    exact (hdconv α).congr_right fun y hy ↦ ((hwv y hy.1).fun_comp _).fderiv_eq.symm
  · filter_upwards [hmass z hz, hwz z hz] with r hr hr'
    rwa [← hr'.1]

end IsNondegenerate

end TauCeti.SmoothTwoForm
