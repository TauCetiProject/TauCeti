/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Global
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.Separation.Hausdorff
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of the associativity family is a Floer solution

The associativity of the pair-of-pants product on homology compares the two compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, for the plumbing factor
`f = e^{-2πL} / 4`, and output end at `∞`. In a closed manifold `M`, a sequence of solutions for
parameters `τₖ` in a compact window `C`, of bounded topological energy, has a subsequence whose
parameters converge to some `τ₀ ∈ C` and which converges on the plane minus the punctures of `τ₀`
off a finite set `Z` of bubbling points
(`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_associativityPerturbation`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves that for smooth solutions
the limit `v` is a solution of the limit datum: `v` is `C¹` off `Z` and the punctures of `τ₀`, it
solves the Floer equation for `K_{τ₀}` and `J_{τ₀}` there, and the solutions converge to it in
`C¹`, in the sense that the derivatives of the coordinate expressions in every chart of `M`
converge locally uniformly. In the same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_associativityPerturbation`. The
limit is thus a solution of the Floer problem at `τ₀` off finitely many points, the configuration
from which the bubbles at the points of `Z` and the cylinders breaking off along the ends are
analysed.

The domain of the solution `uₖ` is the plane minus the punctures of `τₖ`, which moves with `k`,
and no domain of the sequence need contain the domain of the limit. The punctures converge, so
every point off the punctures of `τ₀` has a neighbourhood which eventually lies in the domains of
the sequence (`TauCeti.exists_mem_nhds_eventually_subset_setOf_forall_ne`). The elliptic `C¹`
convergence theorem for Floer solutions on varying domains over converging parameters
(`contMDiffOn_and_isComplexLinearMap_of_eventually_subset`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) then applies, with the energy densities eventually
bounded near every point off `Z` and the punctures of `τ₀` given by the compactness theorem. The
smoothness of the family off the punctures, jointly in the parameter, the domain point and the
target point (`TauCeti.Floer.contMDiffAt_uncurry_associativityPerturbation_apply`), makes the
Hamiltonian vector fields `C²` in every chart.

**The energy of the limit.** No energy is created in the limit: along a further subsequence every
bubbling point `z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
minus the energy of `v` on the punctured disc, and the energy of `v` off `Z` and the punctures of
`τ₀`, together with the masses, is at most the bound `A + ∑ i, B i + Bout + 2 (BG + BG')` that the
energy identity of the family gives every solution. In the same namespace, this is
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`. The
domains of the sequence differ from that of the limit by finitely many points, a null set, so the
energy accounting on varying domains
(`exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_eventually_subset`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain`) applies. So the limit is a solution
of the limit datum of finite energy, as the convergence of its ends to periodic orbits and the
removal of its punctures require.

**The asymptotic orbits of the limit.** The limit breaks off a `1`-periodic orbit at each of its
four ends: at the input end `i` there are an orbit `y` of `H i` and `σ_n → ∞` such that the loops
`t ↦ v(c τ₀ i + a τ₀ i φ₀(σ_n + i t))` converge to `y`, and at the output end an orbit of `Hout`
along the loops `t ↦ v(φ_∞(-σ_n + i t))`, pointwise in `M` and uniformly after an injective
immersion `e : M → F`. In the same namespace these are
`exists_mem_periodicSolutions_tendstoUniformly_realChart_associativityPerturbation` and
`exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_associativityPerturbation`. Their
hypotheses on `v` are the conclusions of the energy theorem above: `v` is `C¹` and solves the limit
Floer equation off `Z` and the punctures of `τ₀`, with integrable energy density there. Far out on
each end the family is `H_i(t) dt`, respectively `Hout(t) dt`, the end avoids `Z` and the
punctures, and the structures are those of one compact circle of the end, so the end theorems for
spheres with moving input ends
(`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer`,
`exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.Global`) apply.

The bubbles at the points of `Z`, the Floer cylinders that break off along the ends between the
solutions and the limit, the convergence of the end loops of the limit along the whole end, and
the long-neck ends `L → ∞` are not treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_associativityPerturbation`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: solutions along the associativity family in a
  closed manifold converge in `C¹` off finitely many bubbling points to a Floer solution of the
  limit datum.
* `exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`, in
  the same namespace: the energy of the limit is finite, and with the masses of the bubbling points
  it is at most the energy bound of the solutions.
* `exists_mem_periodicSolutions_tendstoUniformly_realChart_associativityPerturbation` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_associativityPerturbation`, in the
  same namespace: the limit breaks off a `1`-periodic orbit at each input end and at the output
  end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

/-- **Solutions along the associativity family in a closed manifold converge in `C¹` off finitely
many bubbling points, to a solution of the limit datum.** Let `ω` be a nondegenerate two-form on a
closed manifold `M`, let `H i`, `Hout`, `G` and `G'` be period-one `C³` Hamiltonians with
`|H i| ≤ B i`, `|Hout| ≤ Bout`, `|G| ≤ BG` and `|G'| ≤ BG'`, and let `L > 4`. Let `J_τ(z, x)` be
structures on the tangent spaces of `M` for `τ` in a compact window `C` of parameters and `z` off
the input punctures `c τ i` of the configuration at `τ`, under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_associativityPerturbation`: tamed by `ω`
there, `C²` jointly in `(τ, z, y)` read in the chart at every point of `M`, uniformly tame with
respect to an injective `C¹` map `e : M → F` into a normed space, such as the Whitney embedding,
over compact sets of such pairs `(τ, z)`, and cylindrical beyond `T₀` on the ends with end
structures independent of `τ`. There is a threshold `δ > 0` with the following property. Let `uₖ`
be smooth maps from the plane minus the punctures of the configuration at `τₖ ∈ C` into `M`
solving the Floer equation for `K_{τₖ}` and `J_{τₖ}` there, with integrable energy and area
densities, whose loops along the input ends converge pointwise to loops `xₖ i` and along the
output end to a loop `xoutₖ`, and whose topological energy
`∫ uₖ^*ω + ∑ i, ∫₀¹ H_i(t, xₖ i t) dt - ∫₀¹ Hout(t, xoutₖ t) dt` is at most `A`. Then there are a
subsequence `φ`, a limit `τ₀ ∈ C` of the parameters `τ_{φ n}`, a finite set `Z` off the punctures
of `τ₀` with `#Z * δ ≤ A + (∑ i, B i + Bout + 2 (BG + BG'))` and a map `v` such that, along `φ`,
writing `S₀` for the plane minus the punctures of `τ₀`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are eventually bounded near every point of `S₀ \ Z`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₀ \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{τ₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{τ₀}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        Z.card * δ ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A',
          ∀ᶠ n in atTop, ∀ w ∈ N, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap := by
  set f := Real.exp (-(2 * π * L)) / 4
  -- The parameters and the domain points off the input punctures form an open set, on which the
  -- family is `C³` jointly in the parameter, the domain point and the target point.
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠ associativityCenter f q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  have hK (v : ℂ) (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :=
    contMDiffAt_uncurry_associativityPerturbation_apply hH hHs hHout hHouts hG hGs hG' hG's hL v
      hq x
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_associativityPerturbation hH hHs
      hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hE hA hAtop ↦ ?_⟩
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hτC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hxout hE hA hAtop
  -- Every point off `Z` and the punctures of `τ₀` has a neighbourhood which eventually lies off the
  -- punctures of `τ_{φ n}`, so the regularity theorem on varying domains applies.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_subset
      (Ks := fun τ z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (Kt := fun τ z x ↦
        associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x Complex.I)
      (S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f τ₀ i} \ ↑Z)
      ((isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed)
      isCompact_univ (hW.inter hSo) (fun α _ ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK 1) α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK Complex.I) α).mono
        (prod_mono inter_subset_right subset_rfl))
      he.continuous.continuousOn he_inj.injOn hτφ
      (Ω := fun n ↦ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f (τ (φ n)) i})
      (fun y hy ↦ exists_mem_nhds_eventually_subset_setOf_forall_ne
        equivRealProdCLM.symm.continuous
        (((contDiff_associativityCenter (n := 0) f).continuous.tendsto τ₀).comp hτφ) hy.1)
      (fun n z hz ↦ ⟨hCW _ (hτC _) z hz, hz⟩) (fun z hz ↦ ⟨hCW τ₀ hτ₀ z hz.1, hz.1⟩)
      (fun n z hz ↦ hJt _ (hτC _) z hz) (fun z hz ↦ hJt τ₀ hτ₀ z hz.1) (fun n ↦ hu (φ n))
      (fun _ ↦ mapsTo_univ _ _) (fun n ↦ hfl (φ n)) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, hZ, hcard, hconc, hbd, hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The energy of the limit of the associativity family, and of its bubbling points.** Under the
hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_associativityPerturbation`, there
is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from the plane minus
the punctures of the configuration at `τₖ ∈ C` into `M`, solving the Floer equation for `K_{τₖ}`
and `J_{τₖ}` there, with integrable energy and area densities, whose loops along the ends converge
pointwise and whose topological energy is at most `A`, as in that theorem. Writing `Sₖ` for the
plane minus the punctures of `τₖ`, there are a subsequence `φ`, a limit `τ₀ ∈ C` of the parameters
`τ_{φ n}`, a finite set `Z ⊆ S₀` off the punctures of `τ₀`, a map `v` and masses `m` such that,
along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{τ₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{τ₀}(z, v)`;
* the energy density of `v` for `K_{τ₀}` is integrable over `S₀ \ Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` minus the punctures of `τ_{φ n}` converges to `m z` plus the energy of
  `v` over the punctured disc;
* the energy of `v` over `S₀ \ Z` and the masses together are at most
  `A + ∑ i, B i + Bout + 2 (BG + BG')`, the bound on the energy of the solutions given by the
  energy identity of the family
  (`abs_integral_floerEnergyDensity_associativityPerturbation_sub_le`).

So no energy is created in the limit: the limit is a solution of the limit datum of finite energy
on `S₀ \ Z`. -/
theorem exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
            ω.floerEnergyDensity
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y))) ∧
        (∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) := by
  set f := Real.exp (-(2 * π * L)) / 4
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠ associativityCenter f q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  have hK (v : ℂ) (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :=
    contMDiffAt_uncurry_associativityPerturbation_apply hH hHs hHout hHouts hG hGs hG' hG's hL v
      hq x
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_associativityPerturbation hH
      hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hE hA hAtop ↦ ?_⟩
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, hZ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hτC hu hfl hx hxout hE hA hAtop
  -- The energy of each solution is at most its topological energy plus the curvature bound.
  have hEb (k : ℕ) := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le
    hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL (τ k) hB hBout hBG hBG'
    ((hu k).of_le (by norm_num)) (hx k) (hxout k) (hE k) (hA k))).2
  -- The domain of `u_{φ n}` differs from that of the limit by at most the punctures of `τ₀`.
  have hnull (n : ℕ) : volume ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter f (τ (φ n)) i} \ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter f τ₀ i}) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_)
      ((finite_range fun i ↦ equivRealProdCLM (associativityCenter f τ₀ i)).measure_zero _)
    obtain ⟨i, hi⟩ := not_forall_not.1 hz.2
    exact ⟨i, (congrArg equivRealProdCLM hi).symm.trans (equivRealProdCLM.apply_symm_apply z)⟩
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_eventually_subset
      (Ks := fun τ z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (Kt := fun τ z x ↦
        associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x Complex.I)
      (J := J) isCompact_univ
      (fun α _ ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK 1) α).continuousOn.mono
        (prod_mono inter_subset_right subset_rfl))
      (fun α _ ↦
        (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK Complex.I) α).continuousOn.mono
          (prod_mono inter_subset_right subset_rfl))
      he.continuous.continuousOn he_inj.injOn (isOpen_forall_ne equivRealProdCLM.symm.continuous)
      hZ hτφ (W := W ∩ S) (fun z hz ↦ (hW.inter hSo).mem_nhds ⟨hCW τ₀ hτ₀ z hz.1, hz.1⟩)
      (Ω := fun n ↦ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f (τ (φ n)) i})
      (fun n ↦ (isOpen_forall_ne equivRealProdCLM.symm.continuous).measurableSet)
      (fun y hy ↦ exists_mem_nhds_eventually_subset_setOf_forall_ne
        equivRealProdCLM.symm.continuous
        (((contDiff_associativityCenter (n := 0) f).continuous.tendsto τ₀).comp hτφ) hy.1)
      hnull (A := A + (∑ i, B i + Bout + 2 * (BG + BG'))) (fun n z hz ↦ hJt _ (hτC _) z hz)
      (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ hfl (φ n)) (fun n ↦ hE (φ n)) (fun n ↦ by linarith [hEb (φ n), hAtop (φ n)])
      hconc hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  exact ⟨φ ∘ ψ, hφ.comp hψ, τ₀, hτ₀, hτφ.comp hψ.tendsto_atTop, Z, v, m, hZ, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

omit [I.Boundaryless] in
/-- **The limit of the associativity family breaks off an orbit at each input end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let the `H i` be period-one `C¹` Hamiltonians and
let `L > 2`. Let the structures `J_τ(z, x)`, for `τ` in a window `C`, be uniformly tame with respect
to an injective `C¹` immersion `e : M → F` into a finite-dimensional normed space over every
compact set of pairs `(τ, z)` with `τ ∈ C` and `z` off the input punctures of the configuration at
`τ`, and structures `J_i(t, x)` independent of `τ` beyond `T₀` on the input end `i`, read through
its end lift `z ↦ c τ i + a τ i φ₀(z)`. Let `v` be `C¹` off a finite set `Z` and the punctures of
the configuration at `τ₀ ∈ C`, and solve the Floer equation for `K_{τ₀}` and `J_{τ₀}(z, v)` there,
with integrable energy density there: this is the limit of a sequence of solutions along the
family given by
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`. Then
at every input end `i` there are a `1`-periodic orbit `y` of `H i` and `σ_n → ∞` such that the
loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after
applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_associativityPerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ C) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z))
    (hfl : ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
        Complex.I) v)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z)) (i : Fin 3) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart
          (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
          (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart
          (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
          (σ n, t))) atTop (𝓝 (y t)) := by
  set f := Real.exp (-(2 * π * L)) / 4
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
      (show 0 ≤ L by linarith) τ₀
  -- Far out on the end, the input end `i` is closer to its centre than every point of `Z` off it.
  have hlim : Tendsto (fun T : ℝ ↦ ‖associativityScale f τ₀ i‖ * Real.exp (-(2 * π * T)) / 2)
      atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ ↦ -(2 * π * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using ((Real.tendsto_exp_atBot.comp h).const_mul _).div_const 2
  have hev : ∀ᶠ T in atTop, 0 ≤ T ∧ ∀ z ∈ Z,
      equivRealProdCLM.symm z ≠ associativityCenter f τ₀ i →
        ‖associativityScale f τ₀ i‖ * Real.exp (-(2 * π * T)) / 2 <
          ‖equivRealProdCLM.symm z - associativityCenter f τ₀ i‖ := by
    refine (eventually_ge_atTop 0).and ((eventually_all_finset Z).2 fun z _ ↦ ?_)
    by_cases hz : equivRealProdCLM.symm z = associativityCenter f τ₀ i
    · exact .of_forall fun _ h ↦ absurd hz h
    · exact (hlim.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hz)))).mono
        fun _ h _ ↦ h
  obtain ⟨T, hT0, hTZ⟩ := hev.exists
  refine
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer
    (ha i) (T₀ := max T₀ 2) (fun z x v hz ↦ ?_) (hH i) (hHs i) he he_inj hde
    ((isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed) (T := T)
    (fun ζ hζ ↦ ?_) hv (fun s t x hs ↦ hJe τ₀ hτ₀ i s t x ((le_max_left _ _).trans hs))
    (fun Q hQU hQ ↦ ?_) hfl hint.lintegral_lt_top.ne
  · rw [associativityPerturbation_cylindricalEndLift_of_pos (by linarith) τ₀ (hH i)
      (by linarith [le_max_right T₀ 2]), Real.smoothTransition.one_of_one_le
        (by linarith [le_max_right T₀ 2]), one_mul]
  · -- The end beyond `T` avoids the punctures, and it avoids `Z` by the choice of `T`.
    have hS := ThricePuncturedSphere.equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne
      hsep (ha i) (hT0.trans_lt hζ)
    refine ⟨hS, fun hZ ↦ ?_⟩
    have hlt := norm_mul_cylindricalEndLift_zero_lt (ha i) (z := equivRealProdCLM.symm ζ)
      (by simpa using hζ)
    have hz := hTZ _ hZ (hS i)
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, add_sub_cancel_left] at hz
    linarith
  · -- Compact subsets of the domain of `v` give compact sets of pairs `(τ₀, z)`.
    obtain ⟨κ, hκ, h⟩ := hJc ((fun z ↦ (τ₀, z)) '' Q) (hQ.image (by fun_prop))
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hτ₀, (hQU hz).1⟩)
    exact ⟨κ, hκ, fun z hz ↦ h _ ⟨z, hz, rfl⟩⟩

omit [I.Boundaryless] in
/-- **The limit of the associativity family breaks off an orbit at its output end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `Hout` be a period-one `C¹` Hamiltonian and let
`L > 2`. Let the structures `J_τ(z, x)`, for `τ` in a window `C`, be uniformly tame with respect to
an injective `C¹` immersion `e : M → F` into a finite-dimensional normed space over every compact
set of pairs `(τ, z)` with `τ ∈ C` and `z` off the input punctures of the configuration at `τ`, and
a structure `J_∞(t, x)` independent of `τ` beyond `T₀` on the output end, read through `φ_∞`. Let
`v` be `C¹` off a finite set `Z` and the punctures of the configuration at `τ₀ ∈ C`, and solve the
Floer equation for `K_{τ₀}` and `J_{τ₀}(z, v)` there, with integrable energy density there: this
is the limit of a sequence of solutions along the family given by
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`. Then
there are a `1`-periodic orbit `y` of `Hout` and `σ_n → ∞` such that the loops
`t ↦ v(φ_∞(-σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_associativityPerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ C) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z))
    (hfl : ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
        Complex.I) v)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  set f := Real.exp (-(2 * π * L)) / 4
  obtain ⟨-, -, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
      (show 0 ≤ L by linarith) τ₀
  -- Beyond `T`, the output end lies outside the disc `‖w‖ ≤ 2 exp (2π)` containing the punctures
  -- and outside the disc `‖w‖ ≤ T` containing the points of `Z`.
  set T := 1 + ∑ z ∈ Z, ‖equivRealProdCLM.symm z‖
  have hT1 : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hfar (s t : ℝ) (hs : T < s) : s < ‖equivRealProdCLM.symm (endChart .inf (-s, t))‖ ∧
      2 * Real.exp (2 * π) < ‖equivRealProdCLM.symm (endChart .inf (-s, t))‖ := by
    have h := two_mul_exp_le_norm_cylindricalEndLift_inf (R := s)
      (z := equivRealProdCLM.symm (-s, t)) (by simp)
    rw [← equivRealProdCLM_symm_endChart] at h
    have h1 : 2 * Real.exp (2 * π) < 2 * Real.exp (2 * π * s) := by
      have : 2 * π < 2 * π * s := by nlinarith [Real.pi_pos]
      linarith [Real.exp_lt_exp.2 this]
    have h2 : s < 2 * Real.exp (2 * π * s) := by
      nlinarith [Real.add_one_le_exp (2 * π * s), Real.two_le_pi]
    constructor <;> linarith
  refine hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer (T₀ := max T₀ 2)
    (fun z x v hz ↦ ?_) hHout hHouts he he_inj hde
    ((isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed) (T := T)
    (fun s t hs ↦ ?_) hv (fun s t x hs ↦ hJe' τ₀ hτ₀ s t x ((le_max_left _ _).trans hs))
    (fun Q hQU hQ ↦ ?_) hfl hint.lintegral_lt_top.ne
  · rw [associativityPerturbation_cylindricalEndLift_inf_of_le (by linarith) τ₀ hHout
      (by linarith [le_max_right T₀ 2]), Real.smoothTransition.one_of_one_le
        (by linarith [le_max_right T₀ 2]), one_mul]
  · obtain ⟨h1, h2⟩ := hfar s t hs
    refine ⟨fun j hj ↦ ?_, fun hZ ↦ ?_⟩
    · rw [hj] at h2
      linarith [hout j, norm_nonneg (associativityScale f τ₀ j)]
    · have := Finset.single_le_sum (f := fun z ↦ ‖equivRealProdCLM.symm z‖)
        (fun _ _ ↦ norm_nonneg _) hZ
      linarith
  · -- Compact subsets of the domain of `v` give compact sets of pairs `(τ₀, z)`.
    obtain ⟨κ, hκ, h⟩ := hJc ((fun z ↦ (τ₀, z)) '' Q) (hQ.image (by fun_prop))
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hτ₀, (hQU hz).1⟩)
    exact ⟨κ, hκ, fun z hz ↦ h _ ⟨z, hz, rfl⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
