/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Global
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of solutions of the input-exchange family capped at `0` is a Floer solution

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, with structures `J_c`. In a closed manifold `M`, a
sequence of solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded
topological energy, has a subsequence along which the parameters converge to some `c₀ ∈ C` and the
solutions converge on `S₁` off a finite set `Z` of bubbling points, with energy densities
eventually bounded near every point of `S₁ \ Z`: in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Global`. This file proves
that for smooth solutions the limit `v` is a solution for the limiting member of the family: `v`
is `C¹` on `S₁ \ Z`, it solves `(dv - X_{K_{c₀}})^{0,1} = 0` for the structures `J_{c₀}(z, v)`
there, and the solutions converge to it in `C¹`, in the sense that the derivatives of the
coordinate expressions in every chart of `M` converge locally uniformly. In the same namespace,
this is `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one`.

The proof is that of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Regularity`). The
components of the perturbations are `C³` jointly in the parameter, the point of `S₁` and the
target point (`TauCeti.Floer.contMDiffAt_uncurry_cappedExchangePerturbation_apply`), so their
Hamiltonian vector fields are `C²` in every chart jointly in the parameter. The energy densities
of the smooth solutions are therefore continuous, so their eventual local bounds are bounds on
compact subsets of `S₁ \ Z` along the whole subsequence, and the elliptic `C¹` convergence theorem
over converging parameters applies near every point of `S₁ \ Z`: both steps are, in the same
namespace, `contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`.
The point `0`, where the plane is inserted, is treated like any other point of `S₁`.

No energy is lost in the limit off the bubbling points. Along a further subsequence, the energy
density of `v` for the limit datum `K_{c₀}` is integrable on `S₁ \ Z`, every point `z ∈ Z`
carries a mass `m z ≥ δ`, the limit of the energies of the discs `B_ε(z)` minus the energy of `v`
on the punctured disc, and the energy of `v` on `S₁ \ Z` plus the masses is at most the bound
`A + (B_0 + (B_0 + B_1 + B_∞))` on the energy of every solution. In the same namespace, this is
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`.
The bound on the energies over `S₁` is the energy identity of the family
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le` in the namespace
`TauCeti.SmoothTwoForm`), since `S₁` is the pair of pants `S = ℂ ∖ {0, 1}` up to the null set
`{0}`, and the masses come from the energy accounting over converging parameters, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`. So the
limit is a member of the family of finite energy on `S₁` punctured at the bubbling points, as the
breaking of the limit along the two ends and the removal of the singularities at the points of
`Z` require.

The bubbles at the points of `Z` and the Floer cylinders breaking off along the two ends are not
treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one`
  (namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): solutions of the input-exchange family
  capped at `0` in a closed manifold converge in `C¹` off finitely many bubbling points to a
  solution for the limit parameter.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`
  (namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): the energy of the limit and the masses of
  the bubbling points are together at most the energy bound of the solutions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- Each component `(c, z) ↦ K_c(z)(w)` of the input-exchange family capped at `0` is `C³` jointly
in the parameter, the point of the capped domain `S₁ = ℂ ∖ {1}` and the target point, so its
Hamiltonian vector field is `C²` in every chart, jointly in the parameter. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (hL : 4 < L) (w : ℂ)
    (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x w))
      ((univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1}) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun (p : ℝ × (ℝ × ℝ)) (hp : p ∈ univ ×ˢ {z | equivRealProdCLM.symm z ≠ 1}) x ↦
      contMDiffAt_uncurry_cappedExchangePerturbation_apply (n := (2 : ℕ∞) + 1) hH hHs hL w hp.2 x) α

/-- **Solutions of the input-exchange family capped at `0` in a closed manifold converge in `C¹`
off finitely many bubbling points, to a solution for the limit parameter.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with
`|H_q| ≤ B_q`, fix a neck length `L > 4`, and let `K_c` be the perturbations of the input-exchange
family capped at `0`. Let `J_c(z, x)` be structures on the tangent spaces of `M` as in
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one`: tamed by `ω` for
`c` in a compact window `C ⊆ [0, 1]` and `z` in the capped domain `S₁ = ℂ ∖ {1}` (in real
coordinates), `C²` in every chart jointly in `(c, z, y)` on `W × (chart target)` for an open
`W ⊇ C × S₁`, uniformly tame with respect to an injective `C¹` map `e : M → F` over every compact
`D ⊆ S₁`, and cylindrical beyond `T₀` on the input ends and on the output end recentred at `c`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from `S₁` to `M`
solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for `J_{cₖ}(z, u)`, with
`cₖ ∈ C`, whose loops along the input end at `1` and along the output end recentred at `cₖ`
converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, with integrable energy and area densities over
`S = ℂ ∖ {0, 1}` and topological energy at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S₁` with
`#Z * δ ≤ A + (B_0 + (B_0 + B_1 + B_∞))` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S₁ \ Z`;
* `v` is `C¹` on `S₁ \ Z`, and the solutions converge to `v` on `S₁ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₁ \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S₁ \ Z` for `J_{c₀}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z → ∃ A', ∀ n, ∀ y ∈ K,
          ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  set S₁ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX (w : ℂ) (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation hω hH hHs hL w α
  obtain ⟨δ, hδ, h0⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedExchange_ne_one
    hω hH hHs hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hcC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx₁ hxinf hint harea htop
  -- Off the bubbling points, the limit is a `C¹` solution for the limit parameter, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
      (hS₁.sdiff Z.finite_toSet.isClosed) isCompact_univ (hW.inter (isOpen_univ.prod hS₁))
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

/-- **The energy of the limit of the input-exchange family capped at `0`, and of its bubbling
points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one`, there is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from the capped domain
`S₁ = ℂ ∖ {1}` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for
`J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input end at `1` and along the output end
recentred at `cₖ` converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, with integrable energy and area
densities over `S = ℂ ∖ {0, 1}` and topological energy at most `A`. Then there are a subsequence
`φ`, a limit `c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S₁`, a map `v` and masses `m`
such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₁ \ Z`, and the solutions converge to `v` on `S₁ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` on `S₁ \ Z` for `J_{c₀}(z, v)`;
* the energy density of `v` is integrable over `S₁ \ Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over `S₁ \ Z` and the masses together are at most
  `A + (B_0 + (B_0 + B_1 + B_∞))`, the bound on the energy of each `uₖ` given by the energy
  identity of the family.

In particular the limit `v` is a member of the family of finite energy, at most
`A + (B_0 + (B_0 + B_1 + B_∞)) - #Z * δ`, on the capped domain punctured at the bubbling points,
which may include the point `0` where the plane is inserted. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) := by
  set S₁ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1}
  have hS₁ : IsOpen S₁ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX (w : ℂ) (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_cappedExchangePerturbation hω hH hHs hL w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedExchange_ne_one hω hH hHs
      hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hint harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, hZ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hcC hu hfl hx₁ hxinf hint harea htop
  -- The capped domain `S₁` is the pair of pants `S` up to the null set `{0}`, so the energy
  -- densities are integrable over `S₁`, with integrals at most the bound of the energy identity.
  have hSS₁ : thricePuncturedSphereReal ⊆ S₁ := fun z hz ↦
    (mem_thricePuncturedSphereReal_iff.1 hz).2
  have hS₁S : S₁ ≤ᵐ[volume] thricePuncturedSphereReal := by
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    (((hu k).mono hSS₁).of_le (by norm_cast)) (hx₁ k) (hxinf k) (hint k) (harea k)
    (J := fun z ↦ J (c k) z (u k z)) (fun z hz ↦ hJt _ (hcC k) z (hSS₁ hz) _)
    (fun z hz ↦ hfl k z (hSS₁ hz)) (htop k) S₁
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (Kt := fun c z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
      (J := J) isCompact_univ (fun α _ ↦ (hX 1 α).continuousOn)
      (fun α _ ↦ (hX Complex.I α).continuousOn) he.continuous.continuousOn he_inj.injOn hS₁ hZ
      hcφ (fun z hz ↦ (isOpen_univ.prod hS₁).mem_nhds ⟨mem_univ _, hz.1⟩)
      (fun n z hz ↦ hJt _ (hcC (φ n)) z hz) (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp))
      (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ hfl (φ n) z hz)
      (fun n ↦ (hint (φ n)).mono_set_ae hS₁S) (fun n ↦ hE (φ n)) hconc hv (mapsTo_univ _ _)
      hconv fun α _ ↦ hdconv α
  exact ⟨φ ∘ ψ, hφ.comp hψ, c₀, hc₀, hcφ.comp hψ.tendsto_atTop, Z, v, m, hZ, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
