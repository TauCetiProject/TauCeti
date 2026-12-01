/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Global
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of PSS planes in a closed manifold is a Floer solution of finite energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`. A sequence of PSS planes
`uₖ : ℂ → M`, solutions of `(du - X_K)^{0,1} = 0` whose capped end actions `aₖ` satisfy
`ε aₖ ≤ A`, has a subsequence which converges on the plane off a finite set `Z` of bubbling
points, with energy densities eventually bounded near every point off `Z`: in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pssPlanePerturbation_univ`,
in `TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Global`. This file proves that for smooth
solutions the limit `v` is itself a PSS plane off `Z`: `v` is `C¹` off `Z`, it solves
`(dv - X_K)^{0,1} = 0` there, and the solutions converge to it in `C¹`, in the sense that the
derivatives of the coordinate expressions in every chart of `M` converge locally uniformly. In the
same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ`.

Each `uₖ` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of the plane off `Z`. Bounded energy densities bound the
derivatives of the solutions in the charts of `M`, so the elliptic `C¹` convergence theorem for
the coordinate Floer equation applies near every point off `Z`. Both steps are the case of a
constant family of data of a theorem over converging parameters, in the namespace
`SmoothTwoForm.IsNondegenerate`,
`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`. Since the
convergence off `Z` was obtained on the whole plane at once, with one quantum `δ` of energy for
the windows of the disc and of the end, no new bubbling point appears in this step. This is the
counterpart for PSS planes of the theorem for pairs of pants,
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_thricePuncturedSphereReal`
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity`.

**The energy of the limit.** No energy is created in the limit: along a further subsequence every
bubbling point `z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
minus the energy of `v` on the punctured disc, and the energy of `v` off `Z` together with the
masses is at most `A + B`, the bound `ε aₖ + B` that the energy identity of a PSS plane
(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_pssPlanePerturbation_le`) gives for
each `uₖ`. In the same namespace, this is
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlane`. So the
limit `v` is a PSS plane of finite energy on the plane punctured at `Z`, as the decay estimate at
its punctures (`SmoothTwoForm.IsNondegenerate.tendsto_sq_dist_mul_floerEnergyDensity_nhdsNE`) and
the convergence of its end to a periodic orbit (in the same namespace,
`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isCompact`) require. This
applies the energy accounting over converging parameters in a closed manifold
(`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`) to the constant family of data, as the
counterpart for PSS planes of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`
for pairs of pants. The energy of `v` may be smaller than `A + B` minus the masses: energy can also
escape along the end, where Floer cylinders break off.

The bubbles at the points of `Z` and the breaking of Floer cylinders off the end are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points), Chapter 12 (the PSS isomorphism) and Appendix B (elliptic
  regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Hamiltonian vector field of the component of the perturbation of a PSS plane along `w`,
read in the chart at `α` as a constant family over `ℝ`, is `C²`: the chart-level regularity of the
data that the compactness theorems below pass to the parametric results. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const_perturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (w : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun (_ : ℝ) z x ↦ p.perturbation H (equivRealProdCLM.symm z) x w))
      ((univ : Set (ℝ × (ℝ × ℝ))) ×ˢ (extChartAt I α).target) :=
  contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
      (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs w).contMDiffAt) α)
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩

/-- **PSS planes in a closed manifold converge in `C¹` off finitely many bubbling points, to a PSS
plane.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, let `K` be the perturbation of a PSS plane `p` with end sign `ε` given by a period-one
`C³` Hamiltonian `H` with `|H| ≤ B`, and let `J(z, x)` be structures on the tangent spaces of `M`,
tamed by `ω` and `C²` read in the chart at every point of `M`, which far out on the end are
structures `J_∞(t, x)` in the end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ`
is the end lift of the positive plane in real coordinates. Let `e : M → F` be an injective `C¹` map
into a normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth solutions of `(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose
end loops along the circles `‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the
plane that it bounds, have capped actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then
there are a subsequence `φ`, a finite set `Z` of the plane with `#Z * δ ≤ A + B` and a map `v`
such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of the plane off `Z`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points off `Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        Z.card * δ ≤ A + B ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ (↑Z : Set (ℝ × ℝ))ᶜ → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤
              A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap := by
  -- Each component `z ↦ K_z(w)` of the perturbation is `C³` jointly in `z` and the target point,
  -- so its Hamiltonian vector field is `C²` in every chart.
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const_perturbation hω p hH hHs
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pssPlanePerturbation_univ
      hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 (fun k ↦ (hu k).of_le (by norm_cast)) hfl ha hA
  -- Off the bubbling points, the limit is a `C¹` Floer solution, and the energy densities are
  -- bounded on compact sets along the whole subsequence: the case of the constant family over `ℝ`.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := fun _ : ℝ ↦ J)
      (Ks := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I)
      Z.finite_toSet.isClosed.isOpen_compl isCompact_univ isOpen_univ (C := univ)
      (subset_univ _)
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α)
        fun _ hq ↦ ⟨mem_univ _, hq.2⟩)
      (hX 1) (hX Complex.I)
      he.continuous.continuousOn he_inj.injOn (fun _ _ z _ ↦ hJt z) (p := fun _ ↦ 0)
      (fun _ ↦ mem_univ _) (mem_univ 0) tendsto_const_nhds
      (fun n ↦ (hu (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n z _ ↦ hfl (φ n) z) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, Z, v, hφ, hcard, hconc, hbd', hvC1, hconv, hpt, fun α ↦ hdconv α (mem_univ α),
    hvfl⟩

/-- **The energy of the limit of PSS planes in a closed manifold, and of its bubbling points.**
Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ`,
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have
capped actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then there are a subsequence `φ`,
a finite set `Z` of the plane, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`;
* the energy density of `v` is integrable off `Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` off `Z` and the masses together are at most `A + B`.

In particular the limit `v` is a PSS plane of finite energy, at most `A + B - #Z * δ`, on the plane
punctured at the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlane
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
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
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)
          atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z : Set (ℝ × ℝ))ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B := by
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const_perturbation hω p hH hHs
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ
      hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ := h1 hu hfl ha hA
  -- Each plane has integrable energy density and energy at most `A + B`, by the energy identity.
  have hE (k : ℕ) := hω.integrable_floerEnergyDensity_pssPlanePerturbation_and_integral_le hH
    (hHs.of_le (by norm_num)) hB ((hu k).of_le (by norm_cast)) (fun z ↦ hJt z _) (hfl k) (ha k)
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses:
  -- the case of the constant family over `ℝ` on the whole plane.
  have hZc : (↑Z : Set (ℝ × ℝ))ᶜ = univ \ ↑Z := compl_eq_univ_sdiff _
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (J := fun _ : ℝ ↦ J)
      (Ks := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (W := univ)
      (A := A + B) isCompact_univ
      (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
      he.continuous.continuousOn he_inj.injOn isOpen_univ (subset_univ _) (p := fun _ ↦ 0)
      tendsto_const_nhds (fun _ _ ↦ univ_mem) (fun _ z _ ↦ hJt z)
      (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) (fun n ↦ (hE (φ n)).1.integrableOn)
      (fun n ↦ by rw [Measure.restrict_univ]; linarith [(hE (φ n)).2, hA (φ n)])
      (by simpa only [inter_univ] using hconc) (hZc ▸ hv)
      (mapsTo_univ _ _) (hZc ▸ hconv) fun α _ ↦ hZc ▸ hdconv α
  simp only [inter_univ] at hconcψ
  rw [← hZc] at hint_v hmE
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hconcψ, hv, hconv.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
