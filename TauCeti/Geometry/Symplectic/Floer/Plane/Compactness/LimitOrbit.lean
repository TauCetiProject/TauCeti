/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed

/-!
# The limit of PSS planes in a closed manifold has an asymptotic orbit at its end

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`. A sequence of smooth PSS
planes `uₖ : ℂ → M`, solutions of `(du - X_K)^{0,1} = 0` whose capped end actions `aₖ` satisfy
`ε aₖ ≤ A`, has a subsequence which converges in `C¹` off a finite set `Z` of bubbling points to a
solution `v` of the same equation, of finite energy off `Z` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity`).

This file proves that the limit `v` breaks off a one-periodic orbit at its end: there are a
one-periodic orbit `x` of the Hamiltonian vector field of `H` and radii `R_n → ∞` such that the
loops `t ↦ v(φ(ε R_n + i t))` along the circles `‖w‖ = exp (2π R_n)`, where `φ` is the end lift
of `p`, converge to `x`, pointwise in `M` and uniformly after applying an injective `C¹` immersion
`e : M → F` into a finite-dimensional normed space, such as the Whitney embedding. When the
one-periodic orbits of `H` are nondegenerate and the data are smooth enough, the loops converge to
`x` along the whole end, as `R → ∞`.

* **Solutions off a bounded set.** The orbit exists for every map `v` that is `C¹` and solves the
  Floer equation off a bounded set `Z` of the plane, with finite energy off `Z`, for structures
  that are cylindrical on the end beyond a height `T₀`
  (`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold`, with its finite-set form
  `exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_finset`). For a finite set
  `Z`, nondegenerate orbits and data of class `C³` in the charts, the loops converge along the whole
  end (`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed`).
* **The limit of PSS planes.** The limit of the energy theorem is such a map, off its finite set
  of bubbling points
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`). The
  statement keeps the whole conclusion of the energy theorem along the same subsequence, so
  the orbit belongs to the limit configuration whose bubbling points and masses it describes.
* **Convergence along the whole end.** For a `C⁴` Hamiltonian all of whose one-periodic orbits
  are nondegenerate and structures that are `C³` in the charts of `M`, the loops of the limit
  converge as `R → ∞`, not only along a sequence, to a single orbit
  (`exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`,
  from `exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded` in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed`). So the limit has a well-defined
  asymptotic orbit at its end.

The theorems are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. The Floer cylinders
that break off between the solutions and the limit along the end, and the bubbles at the points of
`Z`, are not treated here.

## Main results

* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`: along
  a subsequence, PSS planes in a closed manifold converge in `C¹` off finitely many bubbling points
  to a PSS plane of finite energy, whose loops along a sequence of circles going to the end
  converge to a one-periodic orbit.
* `exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`:
  for nondegenerate orbits and more regular data, the loops of the limit converge along the whole
  end to one orbit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  asymptotics of the perturbed planes of the PSS maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **The limit of PSS planes in a closed manifold has an asymptotic orbit at its end.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold, let `K`
be the perturbation of a PSS plane `p` with end sign `ε` given by a period-one `C³` Hamiltonian `H`
with `|H| ≤ B`, and let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C²`
read in the chart at every point of `M`, which far out on the end are structures `J_∞(t, x)` in the
end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end lift of the
positive plane in real coordinates. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have capped
actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then there are a subsequence `φ`, a finite
set `Z` of the plane, a map `v` and masses `m` with the properties of
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`;
* the energy density of `v` is integrable off `Z`, every point `z ∈ Z` carries a mass `m z ≥ δ`,
  the limit of the energies over small discs about `z` minus the energy of `v` over the punctured
  disc, and the energy of `v` off `Z` and the masses together are at most `A + B`;

and moreover there are a one-periodic orbit `x` of the Hamiltonian vector field of `H` and radii
`R_n → ∞` such that the loops `t ↦ v(φ_p(ε R_n + i t))` of the limit, where `φ_p` is the end lift
`p.cylindricalEndLift`, converge to `x`, pointwise in `M` and uniformly after applying `e`. -/
theorem
exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- The name of the energy theorem fills a whole line, so it starts at the first column.
  obtain ⟨δ, hδ, h0⟩ :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
    hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hu hfl ha hA
  exact ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_finset hω p hH
      (hHs.of_le (by norm_num)) he he_inj hde (fun α ↦ (hJ α).continuousOn) hJt hJe hv hvfl hint⟩

/-- **The limit of PSS planes in a closed manifold converges to one orbit along its end.** Under
the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`, suppose
moreover that `H` is `C⁴` with all its one-periodic orbits nondegenerate, and that the structures
`J` are `C³` read in the chart at every point of `M`. Then the subsequence `φ`, the bubbling set
`Z`, the limit `v` and the masses `m` of the energy theorem
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation` can be
chosen so that, besides its conclusions, the loops `t ↦ v(φ_p(ε R + i t))` of the limit, where
`φ_p` is the end lift `p.cylindricalEndLift` and `ε = p.endSign`, converge as `R → ∞` to a single
one-periodic orbit `x` of the Hamiltonian vector field of `H`, pointwise in `M` and uniformly after
applying `e`. -/
theorem
exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun R t ↦ e (v (equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
          ∀ t, Tendsto (fun R ↦ v (equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- The name of the energy theorem fills a whole line, so it starts at the first column.
  obtain ⟨δ, hδ, h0⟩ :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
    hω p hH (hHs.of_le (by norm_num)) hB (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hu hfl ha hA
  exact ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset hω p hH hHs
      hnd hJ hJt hJe he he_inj hde hv hvfl hint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
