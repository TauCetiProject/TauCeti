/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The Floer cylinder breaking off along a long neck in a closed manifold

When the necks of a family of Floer data on a punctured surface stretch, each neck is a long
finite cylinder `0 ≤ s ≤ Lₖ`, `Lₖ → ∞`, carrying the cylindrical data `H_t dt` and `J_t` of a
Hamiltonian `H` of period one in time. A solution of the family restricts to a Floer solution on the
neck, and read at a height `Rₖ` with `Rₖ → ∞` and `Lₖ - Rₖ → ∞` it is a Floer solution on the band
`σₖ ≤ s ≤ τₖ`, with `σₖ = -Rₖ → -∞` and `τₖ = Lₖ - Rₖ → ∞`. These are the levels of the broken limit
that lie between the pieces of the surface.

This file shows that such solutions break off a Floer cylinder. Let `ω` be a nondegenerate two-form
on a compact boundaryless manifold `M`, such as a closed symplectic manifold, and let `uₖ` be smooth
maps of period one in `t` solving the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the
bands `σₖ ≤ s ≤ τₖ`, with Floer energy at most `E` over the rectangles `[σₖ, τₖ] × [0, 1)`. Fix an
injective immersion `e : M → F` into a finite-dimensional normed space, such as a Whitney embedding.
Then a subsequence converges, locally uniformly after applying `e`, off the translates `Z + (0, n)`
of a finite set `Z` of bubbling points with `#Z * δ ≤ E`, for a threshold `δ > 0` depending only on
the data, to a `C¹` Floer cylinder `v` of the data `H_t dt` and `J_t` on the whole cylinder off
those translates, of energy at most `E`.
When the `1`-periodic orbits of `H` are nondegenerate, `v` runs from an orbit `x₋` at `s → -∞` to
an orbit `x₊` at `s → ∞`: the loops `t ↦ v(s, t)` converge to them, pointwise in `M` and uniformly
after applying `e`. This is, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`.

No member of the sequence need be a solution on the whole cylinder. The compactness and the energy
of the limit come from the theorem for solutions on bands with data independent of `s` near the
ends, and the orbits at the two ends from the limit-orbit theorems for Floer cylinders off the
translates of a finite set, all in the same namespace:
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`,
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates`.
The limit may be stationary, when no energy is caught at the chosen heights. Choosing the heights so
that no energy is lost between the levels, and the bubbles at the points of `Z`, are not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **Floer solutions on long necks in a closed manifold break off a Floer cylinder between two
orbits.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H` be a
`C⁴` Hamiltonian of period one in time all of whose `1`-periodic orbits are nondegenerate, and let
`J_t(x)` be almost complex structures on the tangent spaces of `M`, of period one in `t` and `C³`
in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, such as a Whitney embedding, with the structures `J_t` uniformly
tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`; in particular they are tamed by
`ω`. There is a threshold `δ > 0` with the following property. Let `σₖ → -∞` and `τₖ → ∞`, and let
`uₖ : ℝ × ℝ → M` be smooth maps of period one in `t` which solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the bands `σₖ ≤ s ≤ τₖ`, with integrable Floer energy
density over the rectangles `[σₖ, τₖ] × [0, 1)` and Floer energy over them at most `E₀`. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v`
of period one in `t` such that, writing `G` for the complement of the translates `Z + (0, n)` of
`Z`,

* `v` is `C¹` on `G` and solves the Floer equation of `H_t dt` and `J_t` there;
* along `φ` the solutions converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most `E₀`;
* there are `1`-periodic orbits `x₋` and `x₊` of `H` such that the loops `t ↦ v(s, t)` converge to
  `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The data `H_t dt` and `J_t`, read in the charts of `M` as functions of `(s, t)`.
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α).1
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
      ((hH.of_le (by norm_num)).comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun α ↦ (hJ' α).of_le (by norm_num))
      (fun z x ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc z.2 x)) (fun _ _ ↦ rfl)
      (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hδm, -, hmE⟩ :=
    h1 hσ hτ hu hper hfl hint hE
  -- The masses at the bubbling points are positive, so the energy of `v` is at most `E₀`.
  have hm : 0 ≤ ∑ z ∈ Z, m z := Finset.sum_nonneg fun z hz ↦ hδ.le.trans (hδm z hz)
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, by linarith,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc hJc hnd hvC1 hvper hvfl hvint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc hJc hnd hvC1 hvper hvfl hvint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
