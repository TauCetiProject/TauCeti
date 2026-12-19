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
# The limit of PSS planes in a closed manifold is a Floer solution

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

No energy is lost off the bubbling points. By the energy identity of a PSS plane, each `uₖ` has
Floer energy at most `ε aₖ + B ≤ A + B` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`lintegral_floerEnergyDensity_pssPlanePerturbation_le`), and its energy density is continuous, so
it is integrable over the plane. Since the energy densities converge locally uniformly off `Z` and
energy at least `δ` concentrates at each point of `Z`, a further subsequence assigns to every point
`z ∈ Z` a mass `m z ≥ δ`, the limit of the energies over small discs about `z` minus the energy of
`v` over the punctured disc, and the energy of `v` off `Z` plus the masses is at most `A + B` (in
the same namespace,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`). So
the limit is a PSS plane of finite energy on the plane punctured at `Z`, the finite-energy
hypothesis under which its punctures and its end are analysed. In the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`.

The bubbles at the points of `Z` are constructed in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble`; the breaking of Floer cylinders off
the end is not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): PSS planes in a closed manifold converge in `C¹` off
  finitely many bubbling points, to a PSS plane.
* `…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): along a further subsequence the limit has finite
  energy, and its energy together with the masses at the bubbling points is at most the energy
  bound `A + B` of the solutions.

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
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- Each component `z ↦ K_z(w)` of the perturbation of a PSS plane given by a period-one `C³`
Hamiltonian is `C³` jointly in the point of the plane and the target point, so its Hamiltonian
vector field read in the chart at any point of `M` is `C²`. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_perturbation (hω : ω.IsNondegenerate)
    (p : PSSPlane) (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (w : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x w) (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
    (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs w).contMDiffAt) α

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy density of a PSS plane with bounded end action is integrable.** Let `ω` be a
nondegenerate two-form on `M`, let `K` be the perturbation of a PSS plane `p` with end sign `ε`
given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and let `J(z, x)` be structures on the
tangent spaces of `M` tamed by `ω`. Let `u` be a `C¹` solution of `(du - X_K)^{0,1} = 0` on the
plane for `J(z, u)` whose end loops along the circles `‖w‖ = exp (2πR)`, each capped by the disc
`u ∘ endDisc R` of the plane that it bounds, have capped actions converging to `a` as `R → ∞`, with
`ε a ≤ A`. Then the energy density of `u` is integrable over the plane, with integral at most
`A + B`. -/
theorem integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {a A : ℝ} (ha : Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R)) atTop
        (𝓝 a))
    (hA : p.endSign * a ≤ A) :
    Integrable (ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u) ∧
    ∫ z, ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤ A + B := by
  -- The energy density is continuous and nonnegative, with energy at most `A + B ≥ 0` by the
  -- energy identity of a PSS plane.
  have hXc (w : ℂ) := hω.continuous_hamiltonianVectorField_pssPlanePerturbation (p := p) hH hHs w
  have hEb := hω.nonneg_and_lintegral_floerEnergyDensity_pssPlanePerturbation_le hH hHs hB hJt hu
    hfl ha hA
  have h := ω.integrableOn_and_setIntegral_floerEnergyDensity_le isOpen_univ subset_rfl
    hu.contMDiffOn (hXc 1).continuousOn (hXc Complex.I).continuousOn
    (fun z _ ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfl z)) hEb.1
    ((setLIntegral_univ _).trans_le hEb.2)
  rwa [integrableOn_univ, setIntegral_univ] at h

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
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_perturbation hω p hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pssPlanePerturbation_univ
      hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 (fun k ↦ (hu k).of_le (by norm_cast)) hfl ha hA
  -- Off the bubbling points, the limit is a `C¹` Floer solution, and the energy densities are
  -- bounded on compact sets along the whole subsequence: the case of the constant family over `ℝ`.
  have hT (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ : Set (ℝ × (ℝ × ℝ))) ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := fun _ : ℝ ↦ J)
      (Ks := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I)
      Z.finite_toSet.isClosed.isOpen_compl isCompact_univ isOpen_univ (C := univ)
      (subset_univ _)
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX 1 α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX Complex.I α) (hT α))
      he.continuous.continuousOn he_inj.injOn (fun _ _ z _ ↦ hJt z) (p := fun _ ↦ 0)
      (fun _ ↦ mem_univ _) (mem_univ 0) tendsto_const_nhds
      (fun n ↦ (hu (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n z _ ↦ hfl (φ n) z) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, Z, v, hφ, hcard, hconc, hbd', hvC1, hconv, hpt, fun α ↦ hdconv α (mem_univ α),
    hvfl⟩

/-- **No energy is lost off the bubbling points of PSS planes in a closed manifold.** Under the
hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ`
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have capped
actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then there are a subsequence `φ`, a finite
set `Z` of the plane, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`;
* the energy density of `v` is integrable off `Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` off `Z` and the masses together are at most `A + B`, the bound on the energies
  of the `uₖ` given by the energy identity of a PSS plane.

In particular the limit `v` is a PSS plane of finite energy, at most `A + B - #Z * δ`, on the plane
punctured at the bubbling points. -/
theorem
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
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
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B := by
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_perturbation hω p hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_pssPlanePerturbation_univ
      hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ := h0 hu hfl ha hA
  -- By the energy identity of a PSS plane, the energy density of each solution is integrable over
  -- the plane, with integral at most `A + B`.
  have hE (k : ℕ) := hω.integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le p hH
    (hHs.of_le (by norm_num)) hB hJt ((hu k).of_le (by norm_cast)) (hfl k) (ha k) (hA k)
  have hT (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ : Set (ℝ × (ℝ × ℝ))) ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses:
  -- the case of the constant family over `ℝ`.
  have hS : (↑Z : Set (ℝ × ℝ))ᶜ = univ \ ↑Z := compl_eq_univ_sdiff _
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (J := fun _ : ℝ ↦ J)
      (Ks := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I)
      isCompact_univ
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX 1 α)
        (hT α)).continuousOn)
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX Complex.I α)
        (hT α)).continuousOn)
      he.continuous.continuousOn he_inj.injOn isOpen_univ (subset_univ _)
      (tendsto_const_nhds (x := (0 : ℝ))) (fun _ _ ↦ univ_mem) (fun _ z _ ↦ hJt z)
      (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) (fun n ↦ (hE (φ n)).1.integrableOn)
      (fun n ↦ setIntegral_univ.trans_le (hE (φ n)).2)
      (by simpa only [inter_univ] using hconc) (hS ▸ hv) (mapsTo_univ _ _) (hS ▸ hconv)
      fun α _ ↦ hS ▸ hdconv α
  rw [← hS] at hint_v hmE
  simp only [inter_univ] at hconcψ
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hconcψ, hv, hconv.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
