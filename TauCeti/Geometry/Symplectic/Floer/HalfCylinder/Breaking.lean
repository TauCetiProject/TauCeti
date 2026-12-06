/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Floer half-cylinders in a closed manifold break off a Floer cylinder along their end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, `H` a Hamiltonian of period one in time and `J_t` almost complex structures of period one
in `t`, tamed by `ω`. Let `uₖ : ℝ × ℝ → M` be smooth maps of period one in `t` which solve the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on a fixed half-cylinder `s ≥ b`, with Floer
energy at most `E₀` over the half-strip `[b, ∞) × [0, 1)`. These are the ends of the Floer domains
counted in Hamiltonian Floer theory, read in coordinates in which the data are cylindrical: the
ends of continuation cylinders, of pairs of pants and of PSS planes. Energy may escape along the
end as `k → ∞`, and a Floer cylinder then breaks off there. This file finds it: read at heights
`Rₖ → ∞`, the translates `vₖ(s, t) = uₖ(s + Rₖ, t)` converge, off finitely many bubbling points, to
a Floer cylinder of finite energy for `H_t dt` and `J_t`, which runs between two orbits when the
orbits of `H` are nondegenerate. The limit may be stationary, as when no energy escapes along the
end at these heights.

The translate `vₖ` solves the cylindrical Floer equation on the half-cylinder `s ≥ b - Rₖ`, by
translation invariance of the data
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`), and its energy
over the half-strip `[b - Rₖ, ∞) × [0, 1)` is that of `uₖ` over `[b, ∞) × [0, 1)`
(`TauCeti.SmoothTwoForm.floerEnergyDensity_cylindrical_comp_add_right`, as Lebesgue measure is
invariant under translations). The half-cylinders `s ≥ b - Rₖ` exhaust the cylinder, so
compactness, `C¹` convergence and energy accounting for Floer solutions on such half-cylinders
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici`)
give the limit and bound its energy, and the limit orbit theorems for Floer cylinders
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and its
counterpart at `+∞`) its orbits. All of these are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, as are the results here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`: for
  smooth solutions on the half-cylinder `s ≥ b` of energy at most `E₀` there, and heights
  `Rₖ → ∞`, a subsequence of the translates converges in `C¹` off the translates `Z + (0, n)` of a
  finite set `Z` in the strip `ℝ × [0, 1)`, with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder for
  `H_t dt` and `J_t`, of period one in `t`, whose energy over the strip is at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici`: if moreover
  the one-periodic orbits of `H` are nondegenerate, the limit cylinder runs from a one-periodic
  orbit `x₋` at `s → -∞` to a one-periodic orbit `x₊` at `s → ∞`.

This is the first level of the broken limit along the end. That the levels meet is
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection of the heights
of all levels with no loss of energy, and the bubbles at the points of `Z`, are not treated here.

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **A translate of a Floer half-cylinder is a Floer half-cylinder.** Let `u` be a map of period
one in `t` solving the Floer equation for `H_t dt` and `J_t` on the half-cylinder `s ≥ b`, with
integrable energy density over the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there.
Then its translate `w ↦ u(w + (R, 0))` solves the same equation on the half-cylinder `s ≥ b - R`,
with integrable energy density over `[b - R, ∞) × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_integrableOn_and_setIntegral_le_comp_add {u : ℝ × ℝ → M} {b R E₀ : ℝ}
    (hfl : ∀ z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (Ici b ×ˢ Ico 0 1))
    (hE : ∫ z in Ici b ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ E₀) :
    (∀ z, b - R ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u (z + (R, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (R, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (R, 0)))
        (Ici (b - R) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (b - R) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (R, 0))) z ≤ E₀ := by
  -- The translation by `(R, 0)` preserves Lebesgue measure and carries the half-strip
  -- `[b - R, ∞) × [0, 1)` onto `[b, ∞) × [0, 1)`.
  have hmp : MeasurePreserving (· + ((R, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume R).prod (measurePreserving_add_right volume 0)
  have hpre : (· + ((R, 0) : ℝ × ℝ)) ⁻¹' (Ici b ×ˢ Ico 0 1) = Ici (b - R) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  have hρ : (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (R, 0))) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u ∘ (· + ((R, 0) : ℝ × ℝ)) :=
    funext (ω.floerEnergyDensity_cylindrical_comp_add_right H u R)
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · -- The data take the same value at `z` and at `z + (R, 0)`.
    have ht : (z + ((R, 0) : ℝ × ℝ)).2 = z.2 := by simp
    have h := hfl (z + (R, 0)) (by simp only [Prod.fst_add]; linarith)
    rw [ht] at h
    exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right ω rfl (by simp) h
  · rw [hρ, ← hpre]
    exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight _)).2 hint
  · rw [hρ, ← hpre]
    exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _).trans_le hE

/-- **The translates of Floer half-cylinders in a closed manifold converge in `C¹` to a Floer
cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold
`M`, `H` a `C³` Hamiltonian of period one in time and `J_t` almost complex structures on the
tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth maps of period one in
`t` which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the half-cylinder
`s ≥ b`, with integrable energy density over the half-strip `[b, ∞) × [0, 1)` and energy at most
`E₀` there, and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the
strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for
the translates `vₖ(z) = uₖ(z + (Rₖ, 0))` and writing `G` for the complement of the translates
`Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `G`, and the translates converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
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
  have hend (k : ℕ) := floer_and_integrableOn_and_setIntegral_le_comp_add (R := R k) (hfl k)
    (hint k) (hE k)
  have hσ : Tendsto (fun k ↦ b - R k) atTop atBot := tendsto_atBot_add_const_left _ b
    (tendsto_neg_atTop_atBot.comp hR) |>.congr fun k ↦ (sub_eq_add_neg _ _).symm
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, -, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδm,
      -, hmE⟩ :=
    h1 hσ (u := fun k w ↦ u k (w + (R k, 0)))
      (fun k ↦ (hu k).comp (contDiff_id.add contDiff_const).contMDiff)
      (fun k s t ↦ by simpa using hper k (s + R k) t)
      (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2
  -- The masses at the bubbling points are nonnegative, so the energy of `v` is at most `E₀`.
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun z hz ↦ hδ.le.trans (hδm z hz))).trans hmE⟩

/-- **The translates of Floer half-cylinders in a closed manifold converge to a Floer cylinder
between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`, let
moreover `H` be `C⁴`, the structures `J_t` be `C³` in the charts of `M`, `e` have injective
differential into a finite-dimensional space, and let every one-periodic orbit of `H` be
nondegenerate. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of
period one in `t` solving the Floer equation for `H_t dt` and `J_t` on the half-cylinder `s ≥ b`,
with integrable energy density over the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there,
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
    ∃ δ > 0, ∀ ⦃b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
  refine ⟨δ, hδ, fun b u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hvE⟩ :=
    h1 hR hu hper hfl hint hE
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
