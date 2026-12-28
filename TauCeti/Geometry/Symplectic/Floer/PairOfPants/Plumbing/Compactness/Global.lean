/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness on the whole pieces of plumbed four-punctured spheres as the neck stretches

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product.
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness` proves Gromov–Floer
compactness at this end, in a closed manifold `M`, on one fixed truncation `S_R` of each piece at
a time, with finitely many bubbling points there. This file proves it on the whole of both pieces.

Let `uₖ` be solutions of the Floer equation of the plumbed perturbation on `Σ_{Lₖ}`, with neck
lengths `Lₖ → ∞` and Floer energy at most `E`, for structures which agree with fixed structures `J`
on the receiving pair of pants and `J'` on the inserted one over the truncations
`S_{(Lₖ - 2)/2}`, as the plumbed structure does. The interiors of these truncations exhaust `S`
(`TauCeti.Floer.exhaustion_interior_truncation`). On them `uₖ` solves the Floer equation of the
receiving pair of pants, and `uₖ ∘ ψ_{Lₖ}` that of the inserted one, with energy at most `E`
(`contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation`,
`contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap`). The theorems for
solutions on exhausting domains in a closed manifold, in the namespace `TauCeti.SmoothTwoForm`,
then apply on each piece, first to the sequence and then to the resulting subsequence.

* **Convergence.** Along a subsequence, `uₖ` converges on `S` off a set `Z` of bubbling points,
  and `uₖ ∘ ψ_{Lₖ}` converges on `S` off a set `Z'`, both meeting every compact subset of `S` in
  finitely many points, locally uniformly after applying an injective map `e : M → F` and
  pointwise in `M` (`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation`,
  from `IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`).
* **Regularity of the limits.** For smooth solutions, the limit `v` on the receiving pair of pants
  is `C¹` on `S \ Z` and solves there the Floer equation of the pair-of-pants perturbation of `Hb`
  for `J`, the limit `v'` on the inserted one is `C¹` on `S \ Z'` and solves the Floer equation of
  the pair-of-pants perturbation of `Ha` for `J'`, and both convergences hold in `C¹` in every chart
  of `M` (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_plumbedPerturbation`, from
  `IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete`).
* **Energy of the limits.** No energy is created by the two pieces together: the energy densities
  of `v` for the receiving pair of pants and of `v'` for the inserted one are integrable off the
  bubbling sets, and the energies of the two limits there are together at most `E`
  (`integrableOn_floerEnergyDensity_and_setIntegral_add_setIntegral_le_plumbedPerturbation`). For
  each `k`, the truncation `S_{(Lₖ - 2)/2}` of the receiving pair of pants and its image under
  `ψ_{Lₖ}` are disjoint in `Σ_{Lₖ}`, so the energies of `uₖ` and of `uₖ ∘ ψ_{Lₖ}` over these two
  domains are together at most `E`
  (`setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_le` in the namespace
  `TauCeti.SmoothTwoForm`). Fatou's lemma along the exhausting domains, for the two sequences
  together, carries this joint bound to the limits (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto`).

So the limits are `C¹` Floer pairs of pants of finite energy of the two pieces off their bubbling
points, as the theorems on the convergence of the ends of a Floer solution to periodic orbits and
on the removal of its punctures require; those theorems need a solution on the whole piece, so they
apply to the limits only once the bubbling points are removed. The bubbling sets here are not shown
to be finite. A separate theorem, for structures cylindrical on the ends of both pieces, gives a
threshold `δ > 0` depending only on the data and its own subsequence converging on each whole piece
off a finite bubbling set of at most `E / δ` points (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Finite`). The bubbles and the
Floer cylinders breaking off along the neck are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped NNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **Floer solutions on plumbed four-punctured spheres in a closed manifold converge on both whole
pieces.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Ha`, `Hb` be
period-one `C³` Hamiltonians on `M` with `Hb q = Ha ∞`, `q ≠ ∞`, and let `J`, `J'` be structures
on the tangent spaces of `M` over the receiving and the inserted pair of pants `S`, `C²` read in
the chart at every point of `M` and tamed by `ω` over `S`. Let `e : M → F` be injective and
differentiable, such as the Whitney embedding, and over each compact subset of `S` let `J` and `J'`
be uniformly tame with respect to `e` and the pushforwards through `e` of the Hamiltonian vector
fields of the components of both pair-of-pants perturbations be bounded. Let `uₖ` be `C³`
solutions of the Floer equation of the plumbed perturbation on the four-punctured spheres
`Σ_{Lₖ}`, with `Lₖ > 4` and `Lₖ → ∞`, for structures `Jₖ` which agree with `J` on the truncation
`S_{(Lₖ - 2)/2}` and with `J' ∘ ψ_{Lₖ}⁻¹` on its image under the plumbing map `ψ_{Lₖ}`, as the
plumbed structure does, and with Floer energy at most `E`. Then there are a subsequence `σ`, sets
`Z, Z' ⊆ S` meeting every compact subset of `S` in finitely many points, and maps `v`, `v'`,
continuous on `S \ Z` and `S \ Z'`, such that along `σ` the maps `uₖ` converge to `v` on `S \ Z`,
and the maps `uₖ ∘ ψ_{Lₖ}` on the inserted pair of pants converge to `v'` on `S \ Z'`, locally
uniformly after applying `e` and pointwise in `M`. No condition is put on the images of the
solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        B)
    (hBa : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z) ≤ E) :
    ∃ (σ : ℕ → ℕ) (Z Z' : Set (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      Z' ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z' ∩ C).Finite) ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      ContinuousOn v' (thricePuncturedSphereReal \ Z') ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop (thricePuncturedSphereReal \ Z') ∧
      ∀ y ∈ thricePuncturedSphereReal \ Z',
        Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y)) := by
  -- The pieces are exhausted by the interiors of the truncations `S_{(Lₖ - 2)/2}`.
  obtain ⟨hU, hUT, hUS, hUC, hLR⟩ := exhaustion_interior_truncation hL
  -- Restricted to each piece, the solutions solve the Floer equation of that pair of pants.
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  -- Compactness on the receiving pair of pants, then on the inserted one along the subsequence.
  obtain ⟨σ, Z, v, hσ, hZS, hZC, -, -, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hBb hU hUS hUC (fun k ↦ (hb k).1)
      (fun k z hz ↦ hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz) (fun k ↦ (hb k).2.2.1)
      fun k ↦ (hb k).2.2.2
  obtain ⟨σ', Z', v', hσ', hZS', hZC', -, -, hvc', hlim', hpt'⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas Complex.I)
      hJ't hJ'c hBa (fun n ↦ hU (σ n)) (fun n ↦ hUS (σ n))
      (fun C hC hCS ↦ hσ.tendsto_atTop.eventually (hUC C hC hCS)) (fun n ↦ (ha (σ n)).1)
      (fun n w hw ↦ hJΩ' (σ n) w (hUT (σ n) hw) ▸ (ha (σ n)).2.1 w hw)
      (fun n ↦ (ha (σ n)).2.2.1) fun n ↦ (ha (σ n)).2.2.2
  refine ⟨σ ∘ σ', Z, Z', v, v', hσ.comp hσ', hZS, hZC, hZS', hZC', hvc,
    hlim.comp_tendsto hσ'.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hσ'.tendsto_atTop, hvc',
    hlim', hpt'⟩

/-- **No energy is created on the whole pieces of plumbed four-punctured spheres.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `Ha`, `Hb` be period-one `C³` Hamiltonians on
`M` with `Hb q = Ha ∞`, `q ≠ ∞`, and let `J`, `J'` be structures on the tangent spaces of `M` over
the receiving and the inserted pair of pants `S`, tamed by `ω` over `S`. Let `uₖ` be `C¹` solutions
of the Floer equation of the plumbed perturbation on the four-punctured spheres `Σ_{Lₖ}`, with
`Lₖ > 4` and `Lₖ → ∞`, for structures `Jₖ` which agree with `J` on the truncation
`S_{(Lₖ - 2)/2}` and with `J' ∘ ψ_{Lₖ}⁻¹` on its image under the plumbing map `ψ_{Lₖ}`, and with
Floer energy at most `E`. Suppose that on open sets `W, W' ⊆ S` the maps `uₖ` and `uₖ ∘ ψ_{Lₖ}`
converge in `C¹` to `C¹` maps `v` and `v'`: through an injective differentiable `e : M → F`, and in
the chart at every point of `M` with their derivatives. Then the energy densities `ρ(v)` of `v` for
the receiving pair of pants and `ρ'(v')` of `v'` for the inserted one are integrable over `W` and
`W'`, and `∫_W ρ(v) + ∫_{W'} ρ'(v') ≤ E`: the limits on the two pieces together have no more
energy than the solutions. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_add_setIntegral_le_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z) ≤ E)
    {W W' : Set (ℝ × ℝ)} (hW : IsOpen W) (hWS : W ⊆ thricePuncturedSphereReal) (hW' : IsOpen W')
    (hW'S : W' ⊆ thricePuncturedSphereReal) {v v' : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v W)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) atTop W)
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (W ∩ v ⁻¹' (extChartAt I α).source))
    (hv' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' W')
    (hconv' : TendstoLocallyUniformlyOn (fun k ↦ e ∘ (u k ∘ realChart (q.plumbingMap (L k))))
      (e ∘ v') atTop W')
    (hdconv' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ (u k ∘ realChart (q.plumbingMap (L k)))))
      (fderiv ℝ (extChartAt I α ∘ v')) atTop (W' ∩ v' ⁻¹' (extChartAt I α).source)) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) v) W ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) v')
        W' ∧
      (∫ y in W, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        v y) +
        ∫ y in W', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          v' y ≤ E := by
  -- On the interiors of the truncations `S_{(Lₖ - 2)/2}`, which exhaust `S`, the solutions restrict
  -- to Floer solutions of the two pairs of pants, with integrable energy densities.
  obtain ⟨hU, hUT, -, hUC, hLR⟩ := exhaustion_interior_truncation hL
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) le_rfl (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) le_rfl (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have hXa (c : ℂ) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas c
  have hXb (c : ℂ) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs c
  -- Index the receiving pair of pants by `true` and the inserted one, read through the plumbing
  -- chart `ψ_{Lₖ}`, by `false`. The two copies of `S_{(Lₖ - 2)/2}` are disjoint in `Σ_{Lₖ}`, so the
  -- energies of the solutions on them are together at most `E`.
  obtain ⟨hint, hsum⟩ :=
    hω.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto (ι := Bool)
      (Ks := fun b z x ↦ pairOfPantsPerturbation (bif b then Hb else Ha)
        (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun b z x ↦ pairOfPantsPerturbation (bif b then Hb else Ha)
        (Complex.equivRealProdCLM.symm z) x Complex.I)
      (J := fun b ↦ bif b then J else J') (Ω := fun _ ↦ thricePuncturedSphereReal)
      (S := fun b ↦ bif b then W else W')
      (U := fun _ k ↦ Complex.equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)))
      (u := fun b k ↦ bif b then u k else u k ∘ realChart (q.plumbingMap (L k)))
      (v := fun b ↦ bif b then v else v') (E₀ := E) he he_inj
      (fun _ ↦ isOpen_thricePuncturedSphereReal)
      (by rintro (_ | _) α; exacts [hXa 1 α, hXb 1 α])
      (by rintro (_ | _) α; exacts [hXa Complex.I α, hXb Complex.I α])
      (by rintro (_ | _); exacts [hJ't, hJt]) (by rintro (_ | _); exacts [hW', hW])
      (fun _ k ↦ (hU k).measurableSet)
      (fun _ k ↦ (hUT k).trans (preimage_truncation_subset_thricePuncturedSphereReal _))
      (by rintro (_ | _) C hC hCS; exacts [hUC C hC (hCS.trans hW'S), hUC C hC (hCS.trans hWS)])
      (by
        rintro (_ | _) k
        exacts [(ha k).1.mdifferentiableOn one_ne_zero, (hb k).1.mdifferentiableOn one_ne_zero])
      (by
        rintro (_ | _) k z hz <;> simp only [Bool.cond_true, Bool.cond_false]
        exacts [hJΩ' k z (hUT k hz) ▸ (ha k).2.1 z hz, hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz])
      (by rintro (_ | _) k; exacts [(ha k).2.2.1, (hb k).2.2.1])
      (fun k ↦ by
        rw [Fintype.sum_bool]
        exact ω.setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_le hq
          hHa hHb (fun r ↦ (hHas r).of_le (by norm_num)) (fun r ↦ (hHbs r).of_le (by norm_num))
          hab (hL4 k) (by linarith [hLR k]) (hu k) (hE k) (hU k).measurableSet (hUT k)
          (hU k).measurableSet (hUT k))
      (by rintro (_ | _); exacts [hv', hv]) (by rintro (_ | _); exacts [hconv', hconv])
      (by rintro (_ | _) α; exacts [hdconv' α, hdconv α])
  rw [Fintype.sum_bool] at hsum
  exact ⟨hint true, hint false, hsum⟩

/-- **The limits on the whole pieces of plumbed four-punctured spheres in a closed manifold are
`C¹` Floer solutions of the two pairs of pants.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation`, for smooth
solutions `uₖ`, the subsequence `σ`, the sets `Z, Z' ⊆ S` of bubbling points and the limits `v`,
`v'` can be chosen with all the conclusions of that theorem and moreover:

* energy concentrates at the bubbling points: every disc about a point of `Z` eventually carries,
  inside the interior `Uₖ` of the truncation `S_{(Lₖ - 2)/2}`, energy at least some `δ > 0`
  depending on the point for `uₖ` on the receiving pair of pants, and every disc about a point of
  `Z'` for `uₖ ∘ ψ_{Lₖ}` on the inserted one;
* `v` is `C¹` on `S \ Z` and solves there the Floer equation of the pair-of-pants perturbation of
  `Hb` for `J`, the datum of the receiving pair of pants;
* `v'` is `C¹` on `S \ Z'` and solves there the Floer equation of the pair-of-pants perturbation
  of `Ha` for `J'`, the datum of the inserted pair of pants;
* both convergences hold in `C¹`: in the chart at every `α ∈ M`, the derivatives of the coordinate
  expressions of `uₖ` and of `uₖ ∘ ψ_{Lₖ}` converge to those of `v` and of `v'`, locally uniformly
  where the limit lies in the source of the chart;
* no energy is created in the limit: the energy densities of `v` for the receiving pair of pants and
  of `v'` for the inserted one are integrable over `S \ Z` and `S \ Z'`, and the two energies
  there are together at most the bound `E` on the energies of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        B)
    (hBa : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u k) z) ≤ E) :
    ∃ (σ : ℕ → ℕ) (Z Z' : Set (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      Z' ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z' ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε ∩
          Complex.equivRealProdCLM.symm ⁻¹' interior (truncation ((L (σ n) - 2) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) ∧
      (∀ z ∈ Z', ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε ∩
          Complex.equivRealProdCLM.symm ⁻¹' interior (truncation ((L (σ n) - 2) / 2)),
        ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (thricePuncturedSphereReal \ Z') ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop (thricePuncturedSphereReal \ Z') ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z',
        Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop
        ((thricePuncturedSphereReal \ Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (v' y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) v)
        (thricePuncturedSphereReal \ Z) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) v')
        (thricePuncturedSphereReal \ Z') ∧
      (∫ y in thricePuncturedSphereReal \ Z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        v y) +
        ∫ y in thricePuncturedSphereReal \ Z', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          v' y ≤ E := by
  -- The pieces are exhausted by the interiors of the truncations `S_{(Lₖ - 2)/2}`, on which the
  -- solutions restrict to smooth Floer solutions of the two pairs of pants.
  obtain ⟨hU, hUT, hUS, hUC, hLR⟩ := exhaustion_interior_truncation hL
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by norm_cast) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by norm_cast) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  -- `C¹` compactness on the receiving pair of pants, then on the inserted one along the
  -- subsequence.
  obtain ⟨σ, Z, v, hσ, hZS, hZC, hconc, -, hvC1, hlim, hpt, hdconv, hvfl, -, -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hBb hU hUS hUC (fun k ↦ (hb k).1)
      (fun k z hz ↦ hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz) (fun k ↦ (hb k).2.2.1)
      fun k ↦ (hb k).2.2.2
  obtain ⟨σ', Z', v', hσ', hZS', hZC', hconc', -, hvC1', hlim', hpt', hdconv', hvfl', -,
    -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas Complex.I)
      hJ't hJ'c hBa (fun n ↦ hU (σ n)) (fun n ↦ hUS (σ n))
      (fun C hC hCS ↦ hσ.tendsto_atTop.eventually (hUC C hC hCS)) (fun n ↦ (ha (σ n)).1)
      (fun n w hw ↦ hJΩ' (σ n) w (hUT (σ n) hw) ▸ (ha (σ n)).2.1 w hw)
      (fun n ↦ (ha (σ n)).2.2.1) fun n ↦ (ha (σ n)).2.2.2
  have hσt := hσ'.tendsto_atTop
  -- No energy is created by the two pieces together.
  obtain ⟨hint, hint', hsum⟩ :=
    hω.integrableOn_floerEnergyDensity_and_setIntegral_add_setIntegral_le_plumbedPerturbation hq
      hHa hHb hHas hHbs hab hJt hJ't he he_inj (L := fun n ↦ L (σ (σ' n)))
      (u := fun n ↦ u (σ (σ' n))) (Jk := fun n ↦ Jk (σ (σ' n))) (fun _ ↦ hL4 _)
      (hL.comp (hσ.comp hσ').tendsto_atTop) (fun _ ↦ (hu _).of_le (by norm_cast)) (fun _ ↦ hfl _)
      (fun _ ↦ hJΩ _) (fun _ ↦ hJΩ' _) (fun _ ↦ hE _)
      (isOpen_thricePuncturedSphereReal.sdiff_of_forall_finite_inter hZC) sdiff_subset
      (isOpen_thricePuncturedSphereReal.sdiff_of_forall_finite_inter hZC') sdiff_subset hvC1
      (hlim.comp_tendsto hσt) (fun α ↦ (hdconv α).comp_tendsto hσt) hvC1' hlim' hdconv'
  exact ⟨σ ∘ σ', Z, Z', v, v', hσ.comp hσ', hZS, hZC, hZS', hZC',
    fun z hz ↦ (hconc z hz).imp fun _ hδ ↦ ⟨hδ.1, fun ε hε ↦ hσt.eventually (hδ.2 ε hε)⟩,
    hconc', hvC1, hlim.comp_tendsto hσt,
    fun y hy ↦ (hpt y hy).comp hσt, fun α ↦ (hdconv α).comp_tendsto hσt, hvfl, hvC1', hlim', hpt',
    hdconv', hvfl', hint, hint', hsum⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
