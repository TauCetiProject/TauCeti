/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Bubble trees on the levels breaking off along a long neck

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
`H` a Hamiltonian of period one in time and `J_t` almost complex structures of period one in `t`,
tamed by `ω`, with every structure `J_t` a smooth almost complex structure. Let `uₖ` be maps smooth
on the bands `a < s < bₖ`, `bₖ → ∞`, of period one in `t` there, which solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` there with energy at most `E₀`: the necks of a family of
punctured Floer domains whose neck lengths tend to `∞`, read in neck coordinates, such as the neck
of the plumbed four-punctured spheres at the long-neck end of the associativity family, or the
necks of the capping and comparison families. Along a subsequence the necks break into a chain of
levels, Floer cylinders joined at orbits, each the limit of the necks read at a height moving away
from both ends of the bands, off the translates `Z + (0, n)` of a finite set `Z` of bubbling points
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioo`).
This file attaches to every bubbling point of every level a bubble tree
(`TauCeti.SmoothTwoForm.IsBubbleTree`): a finite tree of spheres, holomorphic for the structure
frozen at the point, found by rescaling the necks there.

All names below are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **One height.** Read at heights `Rₖ → ∞` with `bₖ - Rₖ → ∞`, the translates `uₖ(z + (Rₖ, 0))`
  converge along a subsequence to a Floer cylinder off the translates of a finite set `Z`, and
  every `z ∈ Z` carries a mass `m z`
  (`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ioo`) and a
  bubble tree of that mass (`exists_pos_forall_exists_isBubbleTree_off_translates_add_Ioo`). The
  `uₖ` agree on the bands `[a + 1, bₖ - 1]` with maps `u'ₖ` smooth on the whole cylinder whose
  translates solve the equation on bands exhausting it (`exists_contMDiff_floer_comp_add_of_band`),
  so the masses are those of
  `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`
  for the translates of the `u'ₖ`. On every compact set the translates of `uₖ` and of `u'ₖ`
  eventually have the same germs, so the convergence and the masses pass to the translates of the
  `uₖ`, which from some index on solve the equation on a bounded open set about `Z`; the bubble
  trees there are those of `exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`.
* **Levels with trees** (`exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_Ioo`).
  Given finitely many levels read at heights moving away from both ends of the bands, one
  subsequence carries, at the heights of every level, a limit with masses and bubble trees, which
  runs between the same orbits as the level: off the translates of the two finite sets of bubbling
  points both are limits of the same maps, so they agree far out along both ends. The extraction
  is that of `exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono`, shared with the
  levels along a half-cylinder, applied to the one-height tree theorem.
* **The chain of levels**
  (`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo`). Along one
  subsequence, the chain of levels along the neck carries at every bubbling point of every level a
  mass and a bubble tree of that mass, and runs between the limits of the necks read from the two
  ends of the bands.

This is the long-neck counterpart of the bubble trees on the levels along the end of Floer
half-cylinders
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`, in
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree`). As recorded in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record that no energy is
lost on the necks between its levels, so the energy identity, that the areas of the spheres of a
tree add up to its mass, is not proved here; nor is the energy carried by the necks between
consecutive levels of the chain.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-! ### The translates at one height -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Floer solutions `uₖ` on the bands `a < s < bₖ`, of period one in `t` there and of energy at
most `E₀`, agree on `[a + 1, bₖ - 1]` with maps `u'ₖ` smooth on the whole cylinder and of period
one in `t`, whose translates by heights `Rₖ` moving away from both ends of the bands solve the
equation on the bands `[a + 2 - Rₖ, bₖ - 2 - Rₖ]`, which exhaust the cylinder, with energy at most
`E₀` there. On every closed ball the translates of the `u'ₖ` and of the `uₖ` eventually have the
same germs. -/
private theorem exists_contMDiff_floer_comp_add_and_eventually_eventuallyEq_of_band
    (hω : ω.IsNondegenerate) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {a E₀ : ℝ}
    {b R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hR : Tendsto R atTop atTop)
    (hbR : Tendsto (fun k ↦ b k - R k) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ioo a (b k) ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) :
    ∃ u' : ℕ → ℝ × ℝ → M, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u' k)) ∧
      (∀ k s t, u' k (s, t + 1) = u' k (s, t)) ∧
      (∀ k, (∀ z : ℝ × ℝ, z.1 ∈ Icc (a + 2 - R k) (b k - 2 - R k) →
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u' k (z + (R k, 0))))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u' k (w + (R k, 0)))
              z).toLinearMap) ∧
        IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u' k (w + (R k, 0)))
          (Icc (a + 2 - R k) (b k - 2 - R k) ×ˢ Ico 0 1) ∧
        ∫ z in Icc (a + 2 - R k) (b k - 2 - R k) ×ˢ Ico 0 1, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u' k (w + (R k, 0))) z ≤ E₀) ∧
      Tendsto (fun k ↦ a + 2 - R k) atTop atBot ∧ Tendsto (fun k ↦ b k - 2 - R k) atTop atTop ∧
      ∀ S : ℝ, ∀ᶠ k in atTop, ∀ y ∈ closedBall (0 : ℝ × ℝ) S,
        (fun w ↦ u' k (w + (R k, 0))) =ᶠ[𝓝 y] fun w ↦ u k (w + (R k, 0)) := by
  choose u' hu'C hper' hu' htr using fun k ↦
    hω.exists_contMDiff_floer_comp_add_of_band hJt (hu k) (hper k) (hfl k) (hint k) (hE k)
  exact ⟨u', hu'C, hper', fun k ↦ htr k (R k),
    (tendsto_atBot_add_const_left _ (a + 2) (tendsto_neg_atTop_atBot.comp hR)).congr
      fun _ ↦ (sub_eq_add_neg _ _).symm,
    (tendsto_atTop_add_const_right _ (-2) hbR).congr fun _ ↦ by ring,
    fun S ↦ eventually_forall_mem_eventuallyEq_comp_add_of_forall_mem_Ioo (a := a + 1)
      (b := fun k ↦ b k - 1) (fun k z hz ↦ hu' k z (Ioo_subset_Icc_self hz)) hR
      ((tendsto_atTop_add_const_right _ (-1) hbR).congr fun _ ↦ by ring)
      (isCompact_closedBall (0 : ℝ × ℝ) S)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- From some index on, the translates `w ↦ uₖ(w + (Rₖ, 0))` of Floer solutions `uₖ` on the bands
`a < s < bₖ`, of period one in `t` there and of energy at most `E₀`, by heights `Rₖ` moving away
from both ends of the bands, are smooth and solve the Floer equation on the bounded set
`B_S(0) ∩ ℝ × (-1, 1)`, with energy density integrable there. -/
private theorem eventually_contMDiffOn_and_floer_and_integrableOn_comp_add_of_band
    (hω : ω.IsNondegenerate) (hHper : Periodic H 1)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {a E₀ : ℝ} {b R : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} (hR : Tendsto R atTop atTop)
    (hbR : Tendsto (fun k ↦ b k - R k) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ))
    (hper : ∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ioo a (b k) ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) (S : ℝ) :
    ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u k (w + (R k, 0)))
        (ball 0 S ∩ univ ×ˢ Ioo (-1) 1) ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (u k (y + (R k, 0))))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u k (w + (R k, 0)))
            y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        fun w ↦ u k (w + (R k, 0))) (ball 0 S ∩ univ ×ˢ Ioo (-1) 1) := by
  -- Maps `u'ₖ` smooth on the whole cylinder, of period one in `t`, which agree with the `uₖ` on
  -- `[a + 1, bₖ - 1]`, and whose translates by `(Rₖ, 0)` solve the equation on the bands
  -- `[a + 2 - Rₖ, bₖ - 2 - Rₖ]`.
  obtain ⟨u', hu'C, hper', htr, hσ, hτ, hgerm⟩ :=
    exists_contMDiff_floer_comp_add_and_eventually_eventuallyEq_of_band hω hJt hR hbR hu hper hfl
      hint hE
  -- From some index on, the ball lies in these bands, and on it the translates of the `u'ₖ` and
  -- of the `uₖ` have the same germs.
  filter_upwards [hgerm S, hσ.eventually_ball_subset_Icc_prod hτ (0 : ℝ × ℝ) S]
    with k hgerm hband
  have hU (y : ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) :=
    hgerm y (ball_subset_closedBall hy.1)
  refine ⟨((hu'C k).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn.congr
      fun y (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) ↦ (hU y hy).eq_of_nhds.symm,
    fun y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hU y hy).symm
      ((htr k).1 y (hband hy.1).1), ?_⟩
  -- The energy density of the translate of `u'ₖ`, of period one in `t`, is integrable over
  -- `[a + 2 - Rₖ, bₖ - 2 - Rₖ] × [-1, 1)`, and agrees with that of the translate of `uₖ` there.
  exact ((integrableOn_prod_Ico_sub_add_of_periodic (μ := volume)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t)
        fun s t ↦ by simpa using hper' k (s + R k) t)
      (by rw [zero_add]; exact (htr k).2.1)).mono_set
        fun y (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) ↦
          ⟨(hband hy.1).1, by simpa using Ioo_subset_Ico_self hy.2.2⟩).congr_fun
    (fun y (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) ↦
      ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hU y hy))
    (measurableSet_ball.inter (MeasurableSet.univ.prod measurableSet_Ioo))

/-- **The translates of Floer solutions on long necks in a closed manifold converge to a Floer
cylinder of finite energy, with masses at the bubbling points.** Let `ω` be a nondegenerate two-form
on a compact boundaryless manifold `M`, `H` a `C³` Hamiltonian of period one in time and `J_t`
almost complex structures on the tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²`
in the charts of `M`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There is a threshold `δ > 0` with the following property. Let
`uₖ : ℝ × ℝ → M` be maps smooth on the bands `a < s < bₖ`, of period one in `t` there, which solve
the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on these bands, with integrable energy
density over the rectangles `(a, bₖ) × [0, 1)` and energy at most `E₀` there, and let `Rₖ` be
heights moving away from both ends of the bands, `Rₖ → ∞` and `bₖ - Rₖ → ∞`. Then there are a
subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, a map `v` of period
one in `t` and masses `m` such that, along `φ`, for the translates `vₖ(z) = uₖ(z + (Rₖ, 0))` and
writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G`, the translates converge to it on `G` locally uniformly after applying `e`, and
  it solves the Floer equation there, with energy density integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of the translates
  over `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`.

This is the long-neck counterpart of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici`. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ioo
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄,
      Tendsto R atTop atTop → Tendsto (fun k ↦ b k - R k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ioo a (b k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (w + (R (φ n), 0))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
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
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
      (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hH hJ α).1)
      (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hbR hu hper hfl hint hE ↦ ?_⟩
  -- Maps `u'ₖ` smooth on the whole cylinder which agree with the `uₖ` on `[a + 1, bₖ - 1]`, whose
  -- translates by `(Rₖ, 0)` solve the equation on the bands `[a + 2 - Rₖ, bₖ - 2 - Rₖ]`, which
  -- exhaust the cylinder: their limit and its masses.
  obtain ⟨u', hu'C, hper', htr, hσ, hτ, hgerm'⟩ :=
    exists_contMDiff_floer_comp_add_and_eventually_eventuallyEq_of_band hω hJt hR hbR hu hper hfl
      hint hE
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, -, hv, hvper, hconv, -, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc (u := fun k w ↦ u' k (w + (R k, 0))) hσ hτ
      (fun k ↦ (hu'C k).comp (contDiff_id.add contDiff_const).contMDiff)
      (fun k s t ↦ by simpa using hper' k (s + R k) t)
      (fun k ↦ (htr k).1) (fun k ↦ (htr k).2.1) fun k ↦ (htr k).2.2
  -- On every closed ball the translates of the `u'ₖ` and of the `uₖ` eventually have the same
  -- germs, so the convergence and the masses pass to the translates of the `uₖ`.
  have hgerm (S : ℝ) := hφ.tendsto_atTop.eventually (hgerm' S)
  refine ⟨φ, Z, v, m, hφ, hZ, hcard, hv, hvper, TendstoLocallyUniformlyOn.congr_eventually hconv
    fun x _ ↦ (((hgerm (1 + dist x 0)).prod_mk (ball_mem_nhds x one_pos)).mono fun q hq ↦
      congrArg e (hq.1 q.2 (ball_subset_closedBall (ball_subset_ball' le_rfl hq.2))).eq_of_nhds
        ).filter_mono (prod_mono le_rfl nhdsWithin_le_nhds), hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun ε hε ↦ hε.congr' ?_, hmE⟩
  exact (hgerm (ε + dist z 0)).mono fun n hn ↦ setIntegral_congr_fun measurableSet_ball
    fun y hy ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (hn y (ball_subset_closedBall (ball_subset_ball' le_rfl hy)))

/-- **The translates of Floer solutions on long necks in a closed manifold converge to a Floer
cylinder, with a bubble tree at every bubbling point.** Let `ω`, `H`, `J` and `e` be as in
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ioo`, with
moreover every structure `J_t` a smooth almost complex structure. There is a threshold `δ > 0`
with the following property. Let `uₖ` be Floer solutions on the bands `a < s < bₖ` and `Rₖ` heights
as in that theorem. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)`,
a map `v` and masses `m` with all the conclusions of that theorem, and moreover every point
`z = (s, t) ∈ Z` carries a bubble tree of mass `m z` along the translates `vₖ(w) = uₖ(w + (Rₖ, 0))`,
for the smooth structure `J_t` frozen at `z`, with a mass gap `η > 0`
(`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ v_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_translates_add_Ioo
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄,
      Tendsto R atTop atTop → Tendsto (fun k ↦ b k - R k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ioo a (b k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (w + (R (φ n), 0))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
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
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
            (fun n w ↦ u (φ n) (w + (R (φ n), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ioo hω hH
      hHper hJ hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hbR hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hv, hvper, hconv, hvfl, hint_v, hδm, hm, hmE⟩ :=
    h1 hR hbR hu hper hfl hint hE
  -- The trees are built on a bounded open set about `Z`, of height two in `t`, on which the
  -- translates of the `uₖ` solve the equation from some index `N` on.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually
    (eventually_contMDiffOn_and_floer_and_integrableOn_comp_add_of_band hω hHper hJt hR hbR hu
      hper hfl hint hE S))
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z x ↦ hJt z.2 x) he he_inj
    (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
    (u := fun n w ↦ u (φ (n + N)) (w + (R (φ (n + N)), 0))) (fun n ↦ (hN' n).1)
    (fun n ↦ (hN' n).2.1) (fun n ↦ (hN' n).2.2)
    (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩)
    (fun z _ ↦ hJ₀ z.2)
    ((integrableOn_prod_Ico_sub_add_of_periodic (μ := volume)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) hvper)
      (by rwa [zero_add])).mono_set fun y hy ↦
        ⟨mem_univ _, by simpa using Ioo_subset_Ico_self hy.1.2.2⟩)
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N))
    fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The subsequence along which everything holds.
  have hχN : StrictMono fun n ↦ χ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hχ h) N
  exact ⟨φ ∘ fun n ↦ χ n + N, Z, v, m, hφ.comp hχN, hZ, hcard, hv, hvper,
    hconv.comp_tendsto hχN.tendsto_atTop, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχN.tendsto_atTop, hmE, htree⟩

/-! ### The chain of levels along the neck -/

/-- **Levels read at heights along a long neck, with a bubble tree at every bubbling point of every
level.** Let `ω`, `H`, `J` and `e` be as in
`exists_pos_forall_exists_isBubbleTree_off_translates_add_Ioo`. There is a threshold `δ > 0` with
the following property. Let `uₖ` be maps smooth on the bands `a < s < bₖ`, of period one in `t`
there, solving the Floer equation of `H_t dt` and `J_t` there with energy at most `E₀`, and let
levels `v i`, running from orbits `γ i` to `γ (i + 1)`, be the limits of the necks read at heights
`σ i k` moving away from both ends of the bands, `σ i k → ∞` and `bₖ - σ i k → ∞`, off the
translates of finite sets `Z i`, as the levels breaking off along the neck are
(`exists_pos_forall_exists_strictMono_levels_of_floer_Ioo`). Then along one subsequence `ψ`, the
necks read at the heights of every level, `z ↦ u_(ψ n)(z + (σ i (ψ n), 0))`, converge, off the
translates of a finite set `Z' i`, to a Floer cylinder `v' i` of finite energy running between the
same orbits `γ i` and `γ (i + 1)`. Every point of `Z' i` carries a mass at least `δ` and a bubble
tree of that mass along the necks read at the heights, and the energy of `v' i` and the masses at
`Z' i` together are at most `E₀`. -/
theorem exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_Ioo
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a E₀ : ℝ⦄ ⦃b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ioo a (b k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∀ ⦃m : ℕ⦄ ⦃σ : Fin m → ℕ → ℝ⦄ ⦃γ : Fin (m + 1) → ℝ → M⦄ ⦃Z : Fin m → Finset (ℝ × ℝ)⦄
        ⦃v : Fin m → ℝ × ℝ → M⦄, (∀ i, Tendsto (σ i) atTop atTop) →
      (∀ i, Tendsto (fun k ↦ b k - σ i k) atTop atTop) →
      (∀ i, TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (z + (σ i n, 0))) (e ∘ v i)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i}) →
      (∀ i, TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M)
        (μ : ℝ × ℝ → ℝ),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z'.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v')
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v' y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v')
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z', δ ≤ μ z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
              (fun w ↦ u (ψ n) (w + (σ i (ψ n), 0))) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y) +
          ∑ z ∈ Z', μ z ≤ E₀ ∧
        (∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
            (fun n w ↦ u (ψ n) (w + (σ i (ψ n), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v' (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v' (s, t)) atTop (𝓝 (γ i.succ t)) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_exists_isBubbleTree_off_translates_add_Ioo hω hH hHper hJ
    hJt hJper hJ₀ he he_inj
  exact ⟨δ, hδ, fun a E₀ b u hu hper hfl hint hE m σ γ Z v hσ hbσ hconv hends ↦
    exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ H w.2) (J := fun z ↦ J z.2) he_inj hconv hends fun i ψ hψ ↦
        h (b := b ∘ ψ) (u := fun k ↦ u (ψ k)) (R := σ i ∘ ψ) ((hσ i).comp hψ.tendsto_atTop)
          ((hbσ i).comp hψ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
          (fun _ ↦ hint _) fun _ ↦ hE _⟩

variable [FiniteDimensional ℝ F]

/-- **Floer solutions on long necks in a closed manifold converge to a chain of levels with a
bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_of_floer_Ioo`, with moreover every structure `J_t` a
smooth almost complex structure, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property. Let `b_k → ∞`, and let `u_k` be maps smooth on the bands `a < s < b_k`, of period one in
`t` there, which solve the Floer equation on these bands with energy density integrable over the
rectangles `(a, b_k) × [0, 1)` and energy at most `E₀` there. Then along a subsequence `φ` there
are heights `σ i n`, `i < m`, with the properties of that theorem: they drift apart and move away
from both ends of the bands, the energy concentrates at each of them and nowhere else away from the
ends of the bands. There are orbits `γ 0, …, γ m`, finite sets `Z i` of the strip `ℝ × [0, 1)`
with `#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that, when `m > 0`,
every `γ j` is a `1`-periodic orbit, and, writing `G i` for the complement of the translates
`Z i + (0, n)`:

* `v i` is `C¹` on `G i`, the translates `z ↦ u_(φ n)(z + (σ i n, 0))` converge to it on `G i`,
  locally uniformly after applying `e`, and it solves the Floer equation there, with energy density
  integrable over the strip;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the
  translates over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc,
  and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the translates, for
  the smooth structure `J_t` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain runs between the limits of the solutions read from the two ends of the bands: along
  every further subsequence `χ`, if the maps `u_(φ (χ n))` converge at `t = 0`, far out along the
  neck, to a map `g` whose loops at `t = 0` converge to a `1`-periodic orbit `x` as `s → ∞`, and
  their translates by `(b_(φ (χ n)), 0)` converge at `t = 0`, far out along the neck, to a map `g'`
  whose loops at `t = 0` converge to a `1`-periodic orbit `x'` as `s → -∞`, both measured through
  `e`, then, with levels, the chain starts at `x` and ends at `x'`; without levels, `x = x'`.

A level may be stationary, the energy concentrating at its height having gone into the bubble trees
at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃a : ℝ⦄ ⦃b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      Tendsto b atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioo a (b k) ×ˢ univ)) →
      (∀ k, ∀ s ∈ Ioo a (b k), Periodic (fun t ↦ u k (s, t)) 1) →
      (∀ k, ∀ z ∈ Ioo a (b k) ×ˢ univ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ioo a (b k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ioo a (b k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ b (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, a < σ i n ∧ σ i n + ℓ < b (φ n)) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, a + D ≤ s → s + D ≤ b (φ n) → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
                  (fun w ↦ u (φ n) (w + (σ i n, 0))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
                (fun n w ↦ u (φ n) (w + (σ i n, 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (φ (χ n)) (s + b (φ (χ n)), 0))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) →
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  obtain ⟨δ, hδ, ℓ, hℓ, _, _, hlev⟩ := exists_pos_forall_exists_strictMono_levels_of_floer_Ioo hω
    hH hHper hJ hJper he he_inj hde hJt hnd
  obtain ⟨κ, hκ, hre⟩ := exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_Ioo hω
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper hJ₀ he he_inj
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun a b u E₀ hb hu hper hfl hint hE ↦ ?_⟩
  -- The chain of levels along a subsequence `φ`.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hbot, hab, hheavy, ⟨D, hlight⟩, γ, Z, v, hγ, hlevi, hmatch⟩ :=
    hlev hb hu hper hfl hint hE
  -- Along a further subsequence `ψ`, the translates at every height have a limit with masses and
  -- bubble trees, running between the orbits of the level there.
  obtain ⟨ψ, hψ, htree⟩ := hre (b := b ∘ φ) (u := u ∘ φ) (fun _ ↦ hu _) (fun _ ↦ hper _)
    (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) htop hbot
    (fun i ↦ by obtain ⟨-, -, -, -, hconvi, -⟩ := hlevi i; exact hconvi)
    fun i ↦ by obtain ⟨-, -, -, -, -, -, -, -, hendsi⟩ := hlevi i; exact hendsi
  choose Z' v' μ hv' using htree
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i ↦ (hbot i).comp hψ.tendsto_atTop, fun i n ↦ hab i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s ↦ hlight (ψ n) s⟩, γ, Z', v', μ, hγ, hv', fun χ hχ ↦ hmatch (hψ.comp hχ)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
