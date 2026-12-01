/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of the input-exchange family in a closed manifold is a Floer solution

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family of Floer data on `S = ℂ ∖ {0, 1}`: the
perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`, `c ∈ [0, 1]`, whose output end is
the end at `∞` recentred at `c`, with structures `J_c`. In a closed manifold `M`, a sequence of
solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded topological
energy, has a subsequence whose parameters converge to some `c₀ ∈ C` and which converges on `S`
off a finite set `Z` of bubbling points, with energy densities eventually bounded near every point
of `S \ Z` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_exchange_thricePuncturedSphereReal`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Global`). This file proves
that for smooth solutions the limit `v` is itself a member of the family on `S \ Z`, for the limit
parameter: `v` is `C¹` on `S \ Z`, it solves `(dv - X_{K_{c₀}})^{0,1} = 0` there for `J_{c₀}`,
and the solutions converge to it in `C¹`, in the sense that the derivatives of the coordinate
expressions in every chart of `M` converge locally uniformly. In the same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal`.

Each `uₖ` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of `S \ Z`
(`IsCompact.exists_forall_le_of_eventually_nhds`). The data of the family are `C²` in the charts
of `M` jointly in the parameter, the domain point and the chart coordinate: the structures by
hypothesis, and the Hamiltonian vector fields of the components of `K_c` because these are `C³`
jointly in `(c, z, x)` (`TauCeti.Floer.contMDiffAt_uncurry_exchangePerturbation_apply`). So the
elliptic `C¹` convergence theorem over converging parameters applies near every point of
`S \ Z`, in its form for smooth solutions with eventually bounded energy densities, which also
supplies the uniform bounds (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`), and the
limit solves the equation of the limit data `K_{c₀}`, `J_{c₀}`. Since the convergence off `Z` was
obtained on all of `S` at once, no new bubbling point appears in this step.

No energy is lost in the limit off the bubbling points. Along a further subsequence, the energy
density of `v` for the limit datum `K_{c₀}` is integrable on `S \ Z`, every point `z ∈ Z` carries
a mass `m z ≥ δ`, the limit of the energies of the discs `B_ε(z)` minus the energy of `v` on the
punctured disc, and the energy of `v` on `S \ Z` plus the masses is at most the bound
`A + B₀ + B₁ + B_∞` on the energy of every solution. In the same namespace, this is
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`. The bound on
the energies over `S` is the energy identity of the family
(`IsNondegenerate.setIntegral_floerEnergyDensity_exchangePerturbation_le` in the namespace
`TauCeti.SmoothTwoForm`), and the masses come from the energy accounting over converging
parameters, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`. So the
limit is a member of the family of finite energy on `S` punctured at the bubbling points, as the
breaking of the limit along the three ends and the removal of the singularities at the points of
`Z` require.

The bubbles at the points of `Z` and the Floer cylinders breaking off along the three ends are not
treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): solutions of the input-exchange family
  in a closed manifold converge in `C¹` off finitely many bubbling points to a solution for the
  limit parameter.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`
  (`TauCeti.SmoothTwoForm.IsNondegenerate`): the energy of the limit and the masses of the
  bubbling points are together at most the energy bound of the solutions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Solutions of the input-exchange family in a closed manifold converge in `C¹` off finitely
many bubbling points, to a solution for the limit parameter.** Let `ω` be a nondegenerate two-form
on a closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, and let
`K_c` be the perturbations of the input-exchange family. Let `J_c(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` for `c` in a compact window `C ⊆ [0, 1]` of parameters and
`z ∈ S = ℂ ∖ {0, 1}` (in real coordinates), which read in the chart at every point of `M` are `C²`
jointly in `(c, z, y)` on `W × (chart target)` for an open `W ⊇ C × S`, and which beyond `T₀` are
structures `J_q(t, x)` independent of `c` in the end coordinates of each input end `q` and of the
output end recentred at `c`. Let `e : M → F` be an injective `C¹` map into a normed space, such as
the Whitney embedding, and over every compact `D ⊆ S` let the structures `J_c`, `c ∈ C`, be
uniformly tame with respect to `e`. There is a threshold `δ > 0` with the following property. Let
`uₖ` be smooth maps from `S` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` for the
structures `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose input loops `uₖ(φ_q(R + i t))` and recentred
output loops `uₖ(cₖ + φ_∞(-R + i t))` converge pointwise to loops `xₖ q` as `R → ∞`, whose Floer
energy and symplectic area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + B₀ + B₁ + B_∞` and a
map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S \ Z` for `J_{c₀}(z, v)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ c ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
          (𝓝 (x k Puncture.inf t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- Each component `(c, z) ↦ K_c(z)(w)` of the perturbations is `C³` jointly in the parameter,
  -- the domain point of `S` and the target point, so its Hamiltonian vector field is `C²` in
  -- every chart.
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_exchange_thricePuncturedSphereReal
      hH hHs hB hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x A hcC hu hfl hx hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hcC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hxinf hint harea htop
  -- Off the bubbling points, the limit is a `C¹` solution for the limit parameter, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
      (hS.sdiff Z.finite_toSet.isClosed) isCompact_univ (hW.inter (isOpen_univ.prod hS))
      (subset_inter ((prod_mono subset_rfl sdiff_subset).trans hCW)
        (prod_mono (subset_univ _) sdiff_subset))
      (fun α _ ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      he.continuous.continuousOn he_inj.injOn (fun c hc z hz ↦ hJt c hc z hz.1)
      (p := fun n ↦ c (φ n)) (fun n ↦ hcC (φ n)) hc₀ hcφ
      (fun n ↦ (hu (φ n)).mono sdiff_subset) (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (φ n) z hz.1) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The energy of the limit of the input-exchange family, and of its bubbling points.** Under the
hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal`,
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from
`S = ℂ ∖ {0, 1}` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` for
`J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose input loops `uₖ(φ_q(R + i t))` and recentred output loops
`uₖ(cₖ + φ_∞(-R + i t))` converge pointwise to loops `xₖ q` as `R → ∞`, with integrable energy and
area densities over `S` and topological energy at most `A`. Then there are a subsequence `φ`, a
limit `c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S`, a map `v` and masses `m` such
that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S \ Z` for `J_{c₀}(z, v)`;
* the energy density of `v` is integrable over `S \ Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over `S \ Z` and the masses together are at most `A + B₀ + B₁ + B_∞`, the
  bound on the energy of each `uₖ` given by the energy identity of the family.

In particular the limit `v` is a member of the family of finite energy, at most
`A + B₀ + B₁ + B_∞ - #Z * δ`, on the pair of pants punctured at the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ c ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
          (𝓝 (x k Puncture.inf t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ thricePuncturedSphereReal ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, B q := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_exchange_thricePuncturedSphereReal
      hω hH hHs hB hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x A hcC hu hfl hx hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hcC hu hfl hx hxinf hint harea htop
  -- The energy identity of the family bounds the energy of every solution over `S`.
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_exchangePerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    ((hu k).of_le (by norm_cast)) (hx k) (hxinf k) (hint k) (harea k)
    (J := fun z ↦ J (c k) z (u k z)) (fun z hz ↦ hJt _ (hcC k) z hz _) (hfl k) (htop k)
    subset_rfl
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I)
      (J := J) isCompact_univ (fun α _ ↦ (hX 1 α).continuousOn)
      (fun α _ ↦ (hX Complex.I α).continuousOn) he.continuous.continuousOn he_inj.injOn hS hZ
      hcφ (fun z hz ↦ (isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hz.1⟩)
      (fun n z hz ↦ hJt _ (hcC (φ n)) z hz) (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp))
      (fun _ ↦ mapsTo_univ _ _) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n)) (fun n ↦ hE (φ n))
      hconc hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcφ.comp hψ.tendsto_atTop, Z, v, m, hZ, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
