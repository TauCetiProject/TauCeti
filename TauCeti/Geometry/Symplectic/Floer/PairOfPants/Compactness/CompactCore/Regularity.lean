/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of pairs of pants with core perturbations in a closed manifold is a Floer solution

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ_p = δ_{s,p} ds + δ_{t,p} dt`, depending on a parameter `p` of a finite-dimensional space `P`,
supported in a compact set of the interior of the core, with structures `J_p`. In a closed
manifold `M`, a sequence of solutions `uₖ` of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` for parameters
`pₖ` in a compact window `A`, of bounded topological energy, has a subsequence whose parameters
converge to some `p₀ ∈ A` and which converges on `S` off a finite set `Z` of bubbling points, with
energy densities eventually bounded near every point of `S \ Z` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed`). This file proves
that for smooth solutions the limit `v` is itself a solution on `S \ Z` for the limit parameter:
`v` is `C¹` on `S \ Z`, it solves `(dv - X_{K + δ_{p₀}})^{0,1} = 0` there for `J_{p₀}`, and the
solutions converge to it in `C¹`, in the sense that the derivatives of the coordinate expressions
in every chart of `M` converge locally uniformly. In the same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add`.

Each `uₖ` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of `S \ Z`
(`IsCompact.exists_forall_le_of_eventually_nhds`). The data of the family are `C²` in the charts
of `M` jointly in the parameter, the domain point and the chart coordinate: the structures by
hypothesis, and the Hamiltonian vector fields of the components of `K + δ_p`
(`contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add`) because these are `C³`
jointly in `(p, z, x)`. So the elliptic `C¹` convergence theorem over converging parameters
applies near every point of `S \ Z`, in its form for smooth solutions with eventually bounded
energy densities, which also supplies the uniform bounds (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`). Since the
convergence off `Z` was obtained on all of `S` at once, no new bubbling point appears in this
step.

No energy is created in the limit. Along a further subsequence, the energy
density of `v` for the limit datum `K + δ_{p₀}` is integrable on `S \ Z`, every point `z ∈ Z`
carries a mass `m z ≥ δ`, the limit of the energies of the discs `B_ε(z)` minus the energy of `v`
on the punctured disc, and the energy of `v` on `S \ Z` plus the masses is at most the bound
`E + B₀ + B₁ + B_∞ + c` on the energy of every solution, for the constant `c ≥ 0` controlling the
curvature of the core perturbations. In the same namespace, this is
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`.
The bound on the energies over `S`, and their integrability, is the energy identity with core
perturbations (in the same namespace,
`exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add`), applied with the whole of
the compact manifold `M` as target window for the core, and the masses come from the energy
accounting over converging parameters, in the same namespace,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`. So the
limit is a pair of pants with core perturbation `δ_{p₀}`, of finite energy on `S` punctured at the
bubbling points, as the breaking of the limit along the three ends and the removal of the
singularities at the points of `Z` require.

The bubbles at the points of `Z` are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Bubble`; the Floer cylinders
breaking off along the three ends are not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): pairs of pants with core perturbations in a closed
  manifold converge in `C¹` off finitely many bubbling points to a solution for the limit
  parameter.
* `exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): the energy of the limit and the masses of the bubbling
  points are together at most the energy bound of the solutions.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 8.1 (Hamiltonian perturbations of the
  inhomogeneous equation) and Appendix B (elliptic regularity).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {e : M → F}

/-- **Floer pairs of pants with core perturbations in a closed manifold converge in `C¹` off
finitely many bubbling points, to a solution for the limit parameter.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `K` be the pair-of-pants perturbation of period-one `C³`
Hamiltonians `H_q` with `|H_q| ≤ B_q`, and let `δ_p = δ_{s,p} ds + δ_{t,p} dt` be a jointly `C³`
family of perturbations, for parameters `p` of a finite-dimensional space `P`, supported for `p` in
a compact window `A` in a common compact set `D` of the core: `D` lies in an open set `U` on which
the signed longitudinal coordinate of every end is at most `1`. Let `J_p(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` for `p ∈ A` and `z ∈ S = ℂ ∖ {0, 1}` (in real coordinates),
which read in the chart at every point of `M` are `C²` jointly in `(p, z, y)` on
`W × (chart target)` for an open `W ⊇ A × S`, and which beyond `T₀` are structures `J_q(t, x)`
independent of `p` in the end coordinates of each end `q`. Let `e : M → F` be an injective `C¹` map
into a normed space, such as the Whitney embedding, and over every compact `D' ⊆ S` let the
structures `J_p`, `p ∈ A`, be uniformly tame with respect to `e`. There are a constant `c ≥ 0` and
a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from `S` to `M` solving
`(du - X_{K + δ_{pₖ}})^{0,1} = 0` for the structures `J_{pₖ}(z, u)`, with `pₖ ∈ A`, whose end loops
`uₖ(φ_q(±R + i t))` converge pointwise to loops `xₖ q` as `R → ∞`, whose symplectic area densities
are integrable over `S`, and whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt`
is at most `E`. Then there are a subsequence `φ`, a limit `p₀ ∈ A` of the parameters `p_{φ n}`, a
finite set `Z ⊆ S` with `#Z * δ ≤ E + B₀ + B₁ + B_∞ + c` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K + δ_{p₀}})^{0,1} = 0` on `S \ Z` for
  `J_{p₀}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The Hamiltonian vector fields of the components of `K + δ_p` are `C²` in every chart, jointly
  -- in the parameter and the domain point of `S`.
  have hXs (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
      hH hHs hδs W 1 α
  have hXt (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
      hH hHs hδt W Complex.I α
  obtain ⟨c, hc, δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global
      hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJe he he_inj
  refine ⟨c, hc, δ, hδ, fun p u x E₀ hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hpA (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx harea htop
  -- Off the bubbling points, the limit is a `C¹` solution for the limit parameter, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (hS.sdiff Z.finite_toSet.isClosed) isCompact_univ (hW.inter (isOpen_univ.prod hS))
      (subset_inter ((prod_mono subset_rfl sdiff_subset).trans hAW)
        (prod_mono (subset_univ _) sdiff_subset))
      (fun α _ ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl)) hXs hXt
      he.continuous.continuousOn he_inj.injOn (fun p hp z hz ↦ hJt p hp z hz.1)
      (p := fun n ↦ p (φ n)) (fun n ↦ hpA (φ n)) hp₀ hpφ
      (fun n ↦ (hu (φ n)).mono sdiff_subset) (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (φ n) z hz.1) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The energy of the limit of pairs of pants with core perturbations, and of its bubbling
points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add`, there
are a constant `c ≥ 0` and a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps
from `S = ℂ ∖ {0, 1}` to `M` solving `(du - X_{K + δ_{pₖ}})^{0,1} = 0` for the structures
`J_{pₖ}(z, u)`, with `pₖ ∈ A`, whose end loops `uₖ(φ_q(±R + i t))` converge pointwise to loops
`xₖ q` as `R → ∞`, whose symplectic area densities are integrable over `S`, and whose topological
energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `E`. Then there are a subsequence `φ`, a
limit `p₀ ∈ A` of the parameters `p_{φ n}`, a finite set `Z ⊆ S`, a map `v` and masses `m` such
that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K + δ_{p₀}})^{0,1} = 0` on `S \ Z` for `J_{p₀}(z, v)`;
* the energy density of `v` is integrable over `S \ Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over `S \ Z` and the masses together are at most `E + B₀ + B₁ + B_∞ + c`, the
  bound on the energy of each `uₖ` given by the energy identity with core perturbations.

In particular the limit `v` is a pair of pants with core perturbation `δ_{p₀}` of finite energy,
at most `E + B₀ + B₁ + B_∞ + c - #Z * δ`, on `S` punctured at the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y) + ∑ z ∈ Z, m z ≤ E + ((∑ q, B q) + c) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  have hXs (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
      hH hHs hδs univ 1 α
  have hXt (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
      hH hHs hδt univ Complex.I α
  -- Since `M` is compact, the whole of `M` is a compact target window for the core: the energy
  -- densities are integrable over `S`, with integrals at most `E + B₀ + B₁ + B_∞ + c`.
  obtain ⟨c, hc, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  obtain ⟨_, -, δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pairOfPantsPerturbation_add hω hH
      hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJe he he_inj
  refine ⟨c, hc, δ, hδ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hpA hu hfl hx harea htop
  have hE (k : ℕ) := hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_cast))
    (fun _ _ ↦ mem_univ _) (x k) (hx k) (harea k) (fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpA k) z hz _) (hfl k)
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x)
      (Kt := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
        δt p z x)
      (J := J) (A := E + ((∑ q, B q) + c)) isCompact_univ (fun α _ ↦ (hXs α).continuousOn)
      (fun α _ ↦ (hXt α).continuousOn)
      he.continuous.continuousOn he_inj.injOn hS hZ hpφ
      (fun z hz ↦ (isOpen_univ.inter (isOpen_univ.prod hS)).mem_nhds
        ⟨mem_univ _, mem_univ _, hz.1⟩)
      (fun n z hz ↦ hJt _ (hpA (φ n)) z hz) (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp))
      (fun _ ↦ mapsTo_univ _ _) (fun n ↦ hfl (φ n)) (fun n ↦ (hE (φ n)).1)
      (fun n ↦ ((hE (φ n)).2 S subset_rfl).trans (by linarith [htop (φ n)])) hconc hv
      (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  exact ⟨φ ∘ ψ, hφ.comp hψ, p₀, hp₀, hpφ.comp hψ.tendsto_atTop, Z, v, m, hZ, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
