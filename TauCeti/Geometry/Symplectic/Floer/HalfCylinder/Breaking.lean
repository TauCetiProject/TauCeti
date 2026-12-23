/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Floer half-cylinders in a closed manifold break off a Floer cylinder along their end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, `H` a Hamiltonian of period one in time and `J_t` almost complex structures of period one
in `t`, tamed by `ω`. Let `uₖ : ℝ × ℝ → M` be maps of period one in `t`, smooth on an open
half-cylinder `s > a`, which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on a
fixed half-cylinder `s ≥ b`, `b > a`, with Floer energy at most `E₀` over the half-strip
`[b, ∞) × [0, 1)`. These are the ends of the Floer domains counted in Hamiltonian Floer theory,
read in coordinates in which the data are cylindrical: the ends of continuation cylinders, of pairs
of pants and of PSS planes. Energy may escape along the
end as `k → ∞`, and a Floer cylinder then breaks off there. This file finds it: read at heights
`Rₖ → ∞`, the translates `vₖ(s, t) = uₖ(s + Rₖ, t)` converge, off finitely many bubbling points, to
a Floer cylinder of finite energy for `H_t dt` and `J_t`, which runs between two orbits when the
orbits of `H` are nondegenerate. The limit may be stationary, as when no energy escapes along the
end at these heights.

The translate `vₖ` solves the cylindrical Floer equation on the half-cylinder `s ≥ b - Rₖ`, by
translation invariance of the data
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`), and its energy
over the half-strip `[b - Rₖ, ∞) × [0, 1)` is that of `uₖ` over `[b, ∞) × [0, 1)`
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_cylindrical_comp_add_right`, as Lebesgue
measure is invariant under translations); together these are
`TauCeti.SmoothTwoForm.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right`.
The half-cylinders `s ≥ b - Rₖ` exhaust the cylinder, so
compactness, `C¹` convergence and energy accounting for Floer solutions on such half-cylinders
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici`)
give the limit and bound its energy, and the limit orbit theorems for Floer cylinders
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and its
counterpart at `+∞`) its orbits. All of these are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, as are the results here.

The compactness theorem asks for maps smooth on the whole cylinder, while the ends of punctured
domains, read in end coordinates, are only smooth on a half-cylinder `s > a`. Reparametrizing `s`
by a smooth `θ` with values in `(a, ∞)` which is the identity beyond some `m < b` gives maps
`uₖ(θ(s), t)`, smooth on the whole cylinder, which agree with the `uₖ` for `s > m`
(`TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`). Their
translates by `(Rₖ, 0)` have the same germs as those of the `uₖ` near every point eventually, so
they have the same limit, bubbling points and energies.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`: for
  solutions on the half-cylinder `s ≥ b`, smooth for `s > a`, of energy at most `E₀` there, and
  heights
  `Rₖ → ∞`, a subsequence of the translates converges in `C¹` off the translates `Z + (0, n)` of a
  finite set `Z` in the strip `ℝ × [0, 1)`, with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder for
  `H_t dt` and `J_t`, of period one in `t`, whose energy over the strip is at most `E₀`.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici`: the
  same limit, with a mass `m z ≥ δ` at every point `z ∈ Z`, the limit of the energies of the
  translates over small discs about `z` minus that of the limit cylinder, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici`: if moreover
  the one-periodic orbits of `H` are nondegenerate, the limit cylinder runs from a one-periodic
  orbit `x₋` at `s → -∞` to a one-periodic orbit `x₊` at `s → ∞`.

This is the first level of the broken limit along the end. That the levels meet is
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection of the heights
of all levels with no loss of energy is not treated here. The masses at the points of `Z` carry
bubble trees, in `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- The case of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici` for maps
smooth on the whole cylinder. -/
private theorem exists_pos_forall_tendsto_setIntegral_off_translates_add_Ici_of_contMDiff
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (w + (R (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ := by
  -- The cylindrical data `H_t dt` and `J_t`, as data on the cylinder independent of `s`.
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry fun (w : ℝ × ℝ) x ↦ H w.2 x) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici
      hω (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) (J := fun z ↦ J z.2) contMDiff_const hH'
      (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hH hJ α).1) (fun z x ↦ hJt z.2 x)
      (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj
  refine ⟨δ, hδ, fun b u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- The translates solve the equation on the half-cylinders `s ≥ b - Rₖ`, which exhaust the
  -- cylinder, with energy at most `E₀` over the half-strips.
  have hend (k : ℕ) :=
    ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
      (U := {z | b ≤ z.1}) (c := R k) (hfl k) (hint k) (hE k)
  have hpre (k : ℕ) :
      (· + ((R k, 0) : ℝ × ℝ)) ⁻¹' (Ici b ×ˢ Ico 0 1) = Ici (b - R k) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  have hσ : Tendsto (fun k ↦ b - R k) atTop atBot := tendsto_atBot_add_const_left _ b
    (tendsto_neg_atTop_atBot.comp hR) |>.congr fun k ↦ (sub_eq_add_neg _ _).symm
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, -, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδm,
      hm, hmE⟩ :=
    h1 hσ (u := fun k w ↦ u k (w + (R k, 0)))
      (fun k ↦ (hu k).comp (contDiff_id.add contDiff_const).contMDiff)
      (fun k s t ↦ by simpa using hper k (s + R k) t)
      (fun k z hz ↦ (hend k).1 z (by
        simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add]
        linarith))
      (fun k ↦ hpre k ▸ (hend k).2.1) fun k ↦ hpre k ▸ (hend k).2.2
  exact ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδm, hm,
    hmE⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If `u'` agrees with `u` for `s > m`, their translates by `(R, 0)` have the same germ at every
point `y` with `m < y.1 + R`. -/
private theorem eventuallyEq_comp_add_of_lt {X : Type*} {u u' : ℝ × ℝ → X} {m : ℝ}
    (h : ∀ z, m < z.1 → u' z = u z) {R : ℝ} {y : ℝ × ℝ} (hy : m < y.1 + R) :
    (fun w ↦ u' (w + (R, 0))) =ᶠ[𝓝 y] fun w ↦ u (w + (R, 0)) :=
  eventuallyEq_nhds_of_forall_lt_fst (m := m - R)
    (fun w hw ↦ h _ (by simp only [Prod.fst_add]; linarith)) (sub_lt_iff_lt_add.2 hy)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If `u'ₖ` agrees with `uₖ` for `s > m` and `Rₖ → ∞`, then near every point the translates of
`u'ₖ` and of `uₖ` by `(Rₖ, 0)` eventually have the same germ. -/
private theorem eventually_eventuallyEq_comp_add {X : Type*} {u u' : ℕ → ℝ × ℝ → X} {m : ℝ}
    (h : ∀ k z, m < z.1 → u' k z = u k z) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (x : ℝ × ℝ) :
    ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 x,
      (fun w ↦ u' p.1 (w + (R p.1, 0))) =ᶠ[𝓝 p.2] fun w ↦ u p.1 (w + (R p.1, 0)) := by
  filter_upwards [(hR.eventually (eventually_gt_atTop (m - x.1 + 1))).prod_mk
    ((continuous_fst.tendsto x).eventually (lt_mem_nhds (sub_one_lt x.1)))] with p hp
  exact eventuallyEq_comp_add_of_lt (h p.1) (by linarith [hp.1, hp.2])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If `u'ₖ` agrees with `uₖ` for `s > m` and `Rₖ → ∞`, then over every disc the energies of the
translates of `u'ₖ` and of `uₖ` by `(Rₖ, 0)` eventually agree. -/
private theorem eventually_setIntegral_ball_comp_add_eq {u u' : ℕ → ℝ × ℝ → M} {m : ℝ}
    (h : ∀ k z, m < z.1 → u' k z = u k z) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (z : ℝ × ℝ) (ε : ℝ) :
    ∀ᶠ n in atTop, ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ u' n (w + (R n, 0))) y =
      ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ u n (w + (R n, 0))) y := by
  -- Eventually the disc about `z` lies where the translates have the same germ.
  filter_upwards [hR.eventually (eventually_gt_atTop (m - z.1 + ε))] with n hRn
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (eventuallyEq_comp_add_of_lt (h n) ?_)
  have hy1 : |y.1 - z.1| < ε := by
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans_lt (by rw [← Prod.dist_eq]; exact mem_ball.1 hy)
  linarith [(abs_lt.1 hy1).1]

/-- **The translates of Floer half-cylinders in a closed manifold converge in `C¹` to a Floer
cylinder of finite energy, with masses at the bubbling points.** Let `ω` be a nondegenerate
two-form on a compact boundaryless manifold `M`, `H` a `C³` Hamiltonian of period one in time and
`J_t` almost complex structures on the tangent spaces of `M`, of period one in `t`, tamed by `ω` and
`C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map into a normed space, such as
the Whitney embedding. There is a threshold `δ > 0` with the following property. Let
`uₖ : ℝ × ℝ → M` be maps of period one in `t`, smooth on an open half-cylinder `s > a`, which solve
the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the half-cylinder `s ≥ b`, `b > a`,
with integrable energy density over the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there,
and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, a map `v` of period one in `t` and masses `m` such that, along
`φ`, for the translates `vₖ(z) = uₖ(z + (Rₖ, 0))` and writing `G` for the complement of the
translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `G`, and the translates converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` on `G`, and its energy
  density is integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of the translates
  over `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      a < b → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (w + (R (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendsto_setIntegral_off_translates_add_Ici_of_contMDiff
    hω hH hHper hJ hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hab hu hper hfl hint hE ↦ ?_⟩
  -- Smooth maps on the whole cylinder which agree with the `uₖ` beyond a level `m < b`.
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  choose u' hu'C hper' hu' using fun k ↦
    exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod ham (hu k) (hper k)
  have hgerm (k : ℕ) (z : ℝ × ℝ) (hz : b ≤ z.1) : u' k =ᶠ[𝓝 z] u k :=
    eventuallyEq_nhds_of_forall_lt_fst (hu' k) (hmb.trans_le hz)
  have hρ (k : ℕ) : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u' k)) (Ici b ×ˢ Ico 0 1) :=
    fun z hz ↦ (ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm k z hz.1)).symm
  have hmeas : MeasurableSet (Ici b ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  obtain ⟨φ, Z, v, μ, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδμ,
      hμ, hμE⟩ :=
    h1 hR (b := b) (u := u') hu'C hper'
      (fun k z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hgerm k z hz)
        (by simpa only [(hgerm k z hz).eq_of_nhds] using hfl k z hz))
      (fun k ↦ (hint k).congr_fun (hρ k) hmeas)
      (fun k ↦ (setIntegral_congr_fun hmeas (hρ k)).symm.trans_le (hE k))
  -- Near every point the translates of `u'` and of `u` eventually have the same germ, and over
  -- every disc they eventually have the same energy.
  have hRφ := hR.comp hφ.tendsto_atTop
  have hev (x : ℝ × ℝ) :=
    eventually_eventuallyEq_comp_add (u := fun n ↦ u (φ n)) (fun n ↦ hu' (φ n)) hRφ x
  have hball (z : ℝ × ℝ) (ε : ℝ) :=
    eventually_setIntegral_ball_comp_add_eq (ω := ω) (H := H) (u := fun n ↦ u (φ n))
      (fun n ↦ hu' (φ n)) hRφ z ε
  exact ⟨φ, Z, v, μ, hφ, hZ, hcard,
    fun z hz ε hε ↦ ((hconc z hz ε hε).and (hball z ε)).mono fun _ h ↦ h.1.trans_eq h.2,
    hvC1, hvper,
    hconv.congr_eventually fun x _ ↦ ((hev x).mono fun p hp ↦ congrArg e hp.eq_of_nhds).filter_mono
      (prod_mono le_rfl nhdsWithin_le_nhds),
    fun z hz ↦ (hpt z hz).congr' ((hRφ.eventually (eventually_gt_atTop (m - z.1))).mono
      fun n hn ↦ hu' _ _ (by simp only [Prod.fst_add, comp_apply] at hn ⊢; linarith)),
    fun α ↦ (hdconv α).congr_eventually fun x _ ↦ ((hev x).mono fun p hp ↦
      (hp.fun_comp (extChartAt I α)).fderiv_eq).filter_mono (prod_mono le_rfl nhdsWithin_le_nhds),
    hvfl, hvint, hδμ, fun z hz ↦ (hμ z hz).mono fun ε hε ↦ hε.congr' (hball z ε), hμE⟩

/-- **The translates of Floer half-cylinders in a closed manifold converge in `C¹` to a Floer
cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold
`M`, `H` a `C³` Hamiltonian of period one in time and `J_t` almost complex structures on the
tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be maps of period one in `t`,
smooth on an open half-cylinder `s > a`, which solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the half-cylinder `s ≥ b`, `b > a`, with integrable
energy density over the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there, and let
`Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)`
with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the translates
`vₖ(z) = uₖ(z + (Rₖ, 0))` and writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `G`, and the translates converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`.

This is `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici`
without the masses, which are nonnegative. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      a < b → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (w + (R (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici hω hH
      hHper hJ hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hab hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδm, -,
    hmE⟩ := h1 hR hab hu hper hfl hint hE
  -- The masses at the bubbling points are nonnegative, so the energy of `v` is at most `E₀`.
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun z hz ↦ hδ.le.trans (hδm z hz))).trans hmE⟩

/-- **The translates of Floer half-cylinders in a closed manifold converge to a Floer cylinder
between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`, let
moreover `H` be `C⁴`, the structures `J_t` be `C³` in the charts of `M`, `e` have injective
differential into a finite-dimensional space, and let every one-periodic orbit of `H` be
nondegenerate. There is a threshold `δ > 0` with the following property. Let `uₖ` be maps of period
one in `t`, smooth for `s > a`, solving the Floer equation for `H_t dt` and `J_t` on the
half-cylinder `s ≥ b`, `b > a`, with integrable energy density over the half-strip
`[b, ∞) × [0, 1)` and energy at most `E₀` there,
and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the translates
`Z + (0, n)` of `Z` and solving there the Floer equation for `H_t dt` and `J_t`, whose energy
density is integrable over the strip with integral at most `E₀`, such that the translates
`u_{φ n}(z + (R_{φ n}, 0))` converge to `v` off the translates of `Z`, locally uniformly after
applying `e`, and the loops of `v` converge uniformly after applying `e`, and pointwise in `M`, to a
one-periodic orbit `x₋` of `H` as `s → -∞` and to a one-periodic orbit `x₊` of `H` as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      a < b → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici hω
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hab hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hvE⟩ :=
    h1 hR hab hu hper hfl hint hE
  -- The limit is a Floer cylinder of finite energy, so it has orbits at its ends. The structures
  -- `J_t` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α).1
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd hvC1 hvper hvfl hvint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd hvC1 hvper hvfl hvint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
