/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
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

So the limits are `C¹` Floer pairs of pants of the two pieces off their bubbling points. This is
one hypothesis of the theorems on the convergence of the ends of a Floer solution to periodic
orbits and on the removal of its punctures; those theorems also need the limits to have finite
energy, which is not shown here. Nor are the finiteness of the bubbling sets, the bubbles and the
Floer cylinders breaking off along the neck treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped NNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture}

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

/-- **The limits on the whole pieces of plumbed four-punctured spheres in a closed manifold are
`C¹` Floer solutions of the two pairs of pants.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation`, for smooth
solutions `uₖ`, the subsequence `σ`, the sets `Z, Z' ⊆ S` of bubbling points and the limits `v`,
`v'` can be chosen with all the conclusions of that theorem and moreover:

* `v` is `C¹` on `S \ Z` and solves there the Floer equation of the pair-of-pants perturbation of
  `Hb` for `J`, the datum of the receiving pair of pants;
* `v'` is `C¹` on `S \ Z'` and solves there the Floer equation of the pair-of-pants perturbation
  of `Ha` for `J'`, the datum of the inserted pair of pants;
* both convergences hold in `C¹`: in the chart at every `α ∈ M`, the derivatives of the coordinate
  expressions of `uₖ` and of `uₖ ∘ ψ_{Lₖ}` converge to those of `v` and of `v'`, locally uniformly
  where the limit lies in the source of the chart. -/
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
      ∀ y ∈ thricePuncturedSphereReal \ Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (v' y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap := by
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
  obtain ⟨σ, Z, v, hσ, hZS, hZC, -, -, hvC1, hlim, hpt, hdconv, hvfl, -, -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hBb hU hUS hUC (fun k ↦ (hb k).1)
      (fun k z hz ↦ hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz) (fun k ↦ (hb k).2.2.1)
      fun k ↦ (hb k).2.2.2
  obtain ⟨σ', Z', v', hσ', hZS', hZC', -, -, hvC1', hlim', hpt', hdconv', hvfl', -, -⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHa hHas Complex.I)
      hJ't hJ'c hBa (fun n ↦ hU (σ n)) (fun n ↦ hUS (σ n))
      (fun C hC hCS ↦ hσ.tendsto_atTop.eventually (hUC C hC hCS)) (fun n ↦ (ha (σ n)).1)
      (fun n w hw ↦ hJΩ' (σ n) w (hUT (σ n) hw) ▸ (ha (σ n)).2.1 w hw)
      (fun n ↦ (ha (σ n)).2.2.1) fun n ↦ (ha (σ n)).2.2.2
  have hσt := hσ'.tendsto_atTop
  exact ⟨σ ∘ σ', Z, Z', v, v', hσ.comp hσ', hZS, hZC, hZS', hZC', hvC1, hlim.comp_tendsto hσt,
    fun y hy ↦ (hpt y hy).comp hσt, fun α ↦ (hdconv α).comp_tendsto hσt, hvfl, hvC1', hlim', hpt',
    hdconv', hvfl'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
