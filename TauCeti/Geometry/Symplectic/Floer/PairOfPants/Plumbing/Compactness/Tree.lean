/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees on plumbed four-punctured spheres at the long-neck end

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants,
the broken-product end of the family of four-punctured spheres behind the associativity of the
pair-of-pants product.

Let `uₖ` be smooth solutions on `Σ_{Lₖ}` of Floer energy at most `E`, and fix open subsets `Ω` and
`Ω'` of a truncation `S_R` of the two pieces, with `Lₖ ≥ 2R + 2`. Along a subsequence the
solutions converge on `Ω` off a finite set `Z` of bubbling points to a Floer pair of pants `v` of
`S`, and, read through the plumbing maps, on `Ω'` off a finite set `Z'` to a Floer pair of pants
`v'` of `S'`; every bubbling point carries a mass, the energy lost there, and the energies of the
limits and all the masses together are at most `E`
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves that, when every frozen structure `J(z, ·)` and `J'(z, ·)` of the two pieces is a
smooth almost complex structure, a further subsequence carries at every bubbling point of either
piece a bubble tree of the mass lost there (`TauCeti.SmoothTwoForm.IsBubbleTree`), for the
structure frozen at that point
(`exists_pos_forall_exists_isBubbleTree_and_setIntegral_add_sum_le_plumbedPerturbation`, in the
same namespace). On `Ω`, the solutions solve the Floer equation of `S` and, on `Ω'`, read through
`ψ_{Lₖ}`, that of `S'`, for every neck length at least `2R + 2`; so the trees at the bubbling points
of each piece are those of a sequence of Floer pairs of pants with fixed data on an open set
(`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree`). This is
the plumbed counterpart of the bubble trees of Floer pairs of pants
(`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical`).

Solutions on `Σ_{Lₖ}` also lose energy along the four free ends of `Σ_{Lₖ}`, the ends `r ≠ q` of
`S` and the inputs `p ≠ ∞` of `S'` read through `ψ_{Lₖ}`, where chains of Floer cylinders break
off; their levels have bubbling points of their own. When the end structures of the free ends are
smooth almost complex structures, one subsequence carries the chains along all four free ends, and
every bubbling point of every level carries a mass, the energy lost there, and a bubble tree of that
mass for the end structure frozen at that point
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_plumbedPerturbation`). Read
through the identity or through `ψ_{Lₖ}`, the free ends are Floer half-cylinders of fixed end data
for every neck length, so their chains and trees are those of ends read through affine maps
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels`), and one extraction serves
the four ends (`TauCeti.extraction_forall_of_finite`).

The bubble trees at the bubbling points of the chain of Floer cylinders along the neck, and the
energy carried by the necks between the pieces and the levels, are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal ENNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}

/-- **Plumbed four-punctured spheres in a closed manifold converge on both pieces, with a bubble
tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`Ha`, `Hb` be period-one `C³` Hamiltonians on `M` with `Hb q = Ha ∞`, `q ≠ ∞`, and fix a
truncation `S_R`. Let `J`, `J'` be structures on the tangent spaces of `M` over the receiving and
the inserted pair of pants, `C²` read in the chart at every point of `M`, tamed by `ω` over `S_R`,
and with every frozen structure `J(z, ·)`, `J'(z, ·)`, `z ∈ S_R`, a smooth almost complex
structure. Let `e : M → F` be injective and differentiable, such as the Whitney embedding, with
`J` and `J'` uniformly tame with respect to `e` over `S_R`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`,
and the pushforwards through `e` of the Hamiltonian vector fields of both pairs of pants bounded by
`B` over `S_R`. There is a threshold `δ > 0` with the following property.

Let `uₖ` be smooth solutions of the Floer equation of the plumbed perturbation on the
four-punctured spheres `Σ_{Lₖ}`, with neck lengths `Lₖ > 4` and `Lₖ ≥ 2R + 2`, for structures
`Jₖ(z, u)`, and with Floer energy at most `E`, and let `Ω` and `Ω'` be open subsets of `S_R`, on
which `Jₖ = J` and `Jₖ ∘ ψ_{Lₖ} = J'` respectively. Then there are a subsequence `σ`, finite sets
`Z ⊆ Ω` and `Z' ⊆ Ω'`, maps `v` and `v'`, and masses `m` and `m'` such that

* `v` is `C¹` on `Ω \ Z`, the solutions `u_{σ n}` converge to it on `Ω \ Z` locally uniformly
  after applying `e`, and it solves the Floer equation of the receiving pair of pants there, with
  integrable energy density;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{σ n}` over `B_ε(z)`
  converge to `m z` plus the energy of `v` over the punctured disc;
* the same holds on the inserted pair of pants, for `v'`, the maps `u_{σ n} ∘ ψ_{L_{σ n}}` and the
  masses `m'` at the points of `Z'`;
* `∫_{Ω \ Z} ρ(v) + ∑_{z ∈ Z} m z + ∫_{Ω' \ Z'} ρ'(v') + ∑_{z ∈ Z'} m' z ≤ E`, for the energy
  densities `ρ` and `ρ'` of the receiving and the inserted pair of pants;
* every `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ σ` for the smooth structure
  `J(z, ·)` frozen at `z`, and every `z ∈ Z'` a bubble tree of mass `m' z` along
  `n ↦ u_{σ n} ∘ ψ_{L_{σ n}}` for the smooth structure `J'(z, ·)`, each with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ (0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_and_setIntegral_add_sum_le_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (R : ℝ) {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J' z x))
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ'₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' z x v = J₀ x v)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hBa : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R →
      IsOpen Ω' → Ω' ⊆ equivRealProdCLM.symm ⁻¹' truncation R →
      (∀ k, 4 < L k) → (∀ k, 2 * R + 2 ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ),
        StrictMono σ ∧ ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The receiving pair of pants.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        -- The inserted pair of pants.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
          (e ∘ v') atTop (Ω' \ ↑Z') ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        -- The two pieces together.
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ((∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y) + ∑ z ∈ Z', m' z) ≤ E ∧
        -- The bubble trees.
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J₀ e η
            (u ∘ σ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J' z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) J₀ e η
            (fun n ↦ u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) (fun _ ↦ 0) (fun _ ↦ 1) z
            (m' z) := by
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation hq
      hHa hHb hHas hHbs hab R hJ hJ' hJt hJ't he he_inj hc hJc hJ'c hBb hBa
  refine ⟨δ, hδ, fun Ω Ω' L u Jk E hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  -- First the limits on the two pieces and the masses at their bubbling points, along `σ`.
  obtain ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', -, hv, hloc, -, -, hvfl, hvint, hδm, hm, -, hv',
    hloc', -, -, hv'fl, hv'int, hδm', hm', hsum⟩ :=
    hlim hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE
  -- On each piece the solutions solve the Floer equation of that pair of pants.
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by exact_mod_cast le_top) (hu k) (hfl k) (hE k) hΩ hΩT
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by exact_mod_cast le_top) (hu k) (hfl k) (hE k) hΩ' hΩ'T
  -- Both pieces lie in the pair of pants, where the data are fixed.
  have hΩS := hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal R)
  have hΩ'S := hΩ'T.trans (preimage_truncation_subset_thricePuncturedSphereReal R)
  -- The trees on the receiving pair of pants, along a further subsequence `χ`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    hω hHb hHbs hΩ hΩS (fun α ↦ (hJ α).mono (prod_mono hΩS subset_rfl))
    (fun z hz ↦ hJt z (hΩT hz)) he he_inj
    (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩT (hD hz))⟩)
    (fun _ _ hD ↦ ⟨B, fun z hz ↦ hBb z (hΩT (hD hz))⟩) (w := u ∘ σ) (fun n ↦ (hb (σ n)).1)
    (fun n y hy ↦ hJΩ (σ n) y hy ▸ (hb (σ n)).2.1 y hy) (fun n ↦ (hb (σ n)).2.2.1) hZΩ
    (fun z hz ↦ hJ₀ z (hΩT (hZΩ hz))) hvint hm fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The trees on the inserted pair of pants, along a further subsequence `χ'`.
  obtain ⟨χ', hχ', htree'⟩ :=
    exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation hω hHa hHas hΩ' hΩ'S
      (fun α ↦ (hJ' α).mono (prod_mono hΩ'S subset_rfl)) (fun z hz ↦ hJ't z (hΩ'T hz)) he he_inj
      (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJ'c z (hΩ'T (hD hz))⟩)
      (fun _ _ hD ↦ ⟨B, fun z hz ↦ hBa z (hΩ'T (hD hz))⟩)
      (w := fun n ↦ u (σ (χ n)) ∘ realChart (q.plumbingMap (L (σ (χ n)))))
      (fun n ↦ (ha (σ (χ n))).1)
      (fun n y hy ↦ hJΩ' (σ (χ n)) y hy ▸ (ha (σ (χ n))).2.1 y hy)
      (fun n ↦ (ha (σ (χ n))).2.2.1) hZΩ' (fun z hz ↦ hJ'₀ z (hΩ'T (hZΩ' hz))) hv'int
      (fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop)
      fun z hz ↦ hδ.trans_le (hδm' z hz)
  -- Everything persists along the subsequence `σ ∘ χ ∘ χ'`.
  have hχχ := (hχ.comp hχ').tendsto_atTop
  refine ⟨σ ∘ χ ∘ χ', Z, Z', v, v', m, m', hσ.comp (hχ.comp hχ'), hZΩ, hZΩ', hv,
    hloc.comp_tendsto hχχ, hvfl, hvint, hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχχ, hv',
    hloc'.comp_tendsto hχχ, hv'fl, hv'int, hδm', fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hχχ,
    hsum, fun z hz ↦ ?_, htree'⟩
  obtain ⟨J₀, hJ₀z, η, hη, hT⟩ := htree z hz
  exact ⟨J₀, hJ₀z, η, hη, hT.comp_strictMono hχ'⟩

/-! ### Bubble trees on the levels along the free ends -/

section FreeEnds

open TauCeti.Complex (realChart_zero_add_one_mul realChart_zero_add_one_mul_eq_id)

variable [FiniteDimensional ℝ F] {e : M → F}
  {Jb : {r : Puncture // r ≠ q} → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja : {p : Puncture // p ≠ inf} → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions on plumbed four-punctured spheres converge to chains of levels along all four free
ends at once, with a bubble tree at every bubbling point of every level.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`. Plumb the output end of a pair of pants with
Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with Hamiltonians `Hb`. Let the
Hamiltonians `Hb r` of the free ends `r ≠ q` of the receiving pair of pants and `Ha p` of the inputs
`p ≠ ∞` of the inserted one be `C⁴` and of period one, with every one-periodic orbit of every
`H'_r`, the Hamiltonian of `Hb r` in the positive end chart `φ'_r`, and of every `Ha p`
nondegenerate. Let the end structures `J'_r(t)` and `J_p(t)` be of period one, tamed by `ω`, `C³` in
the charts of `M`, and smooth almost complex structures, and let `e : M → F` be an injective `C¹`
map with injective differential into a finite-dimensional normed space. Then there are constants
`δ_r, ℓ_r, κ_r > 0` for the free end `r` and `δ'_p, ℓ'_p, κ'_p > 0` for the input `p`, depending
only on the end data, with the following property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ}`, `Lₖ > 0`, of the Floer equation of
the plumbed perturbation for structures `Jₖ`, with energy at most `E₀ ≥ 0`, which beyond the
height `T₀` are `J'_r(t)` in `φ'_r` for every free end `r` and `J_p(t)` in `ψ_{Lₖ} ∘ φ'_p` for
every input `p`. Let their free ends converge at `t = 0`, after applying `e`, to one-periodic
orbits: to an orbit `x_r` of `H'_r` along `φ'_r`, and to an orbit `x'_p` of `Ha p` along
`ψ_{Lₖ} ∘ φ'_p`. Then there is one subsequence `φ` such that along `φ ∘ ψ`, for every further
subsequence `ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation` hold with the constants of
each end: along each free end the solutions break into a chain of levels, Floer cylinders of the
end data between one-periodic orbits ending at the end orbit of the solutions, at heights above
`max T₀ 2 + 1` drifting apart and escaping along the end, at which windows carry energy at least
the `δ` of that end while windows far from all heights carry less, each chain starting at the end
orbit of any limit along that end. Moreover, writing `Z i` for the bubbling points of the level
`v i` along an end and `wₙ` for the readings of the solutions along that end, through `φ'_r` or
`ψ_{Lₖ} ∘ φ'_p`, translated by the height `σ i n`:

* every point `z ∈ Z i` carries a mass `μ i z` at least the `κ` of that end: for small `ε > 0` the
  energies of `wₙ` over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured
  disc, and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wₙ`, for the smooth
  end structure at time `t` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`). -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r : {r // r ≠ q}, Periodic (Hb r) 1)
    (hHbs : ∀ r : {r // r ≠ q}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hJb : ∀ r α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jb r))
      (univ ×ˢ (extChartAt I α).target))
    (hJbt : ∀ r t x, (hω.symplecticFormAt x).Tames (Jb r t x)) (hJbp : ∀ r, Periodic (Jb r) 1)
    (hJb₀ : ∀ r t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jb r t x v = J₀ x v)
    (hHa : ∀ p : {p // p ≠ inf}, Periodic (Ha p) 1)
    (hHas : ∀ p : {p // p ≠ inf}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha p)))
    (hJa : ∀ p α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Ja p))
      (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ p t x, (hω.symplecticFormAt x).Tames (Ja p t x)) (hJap : ∀ p, Periodic (Ja p) 1)
    (hJa₀ : ∀ p t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Ja p t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hndb : ∀ r : {r // r ≠ q}, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    (hnda : ∀ p : {p // p ≠ inf},
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : {r : Puncture // r ≠ q} → ℝ, (∀ r, 0 < δ r ∧ 0 < ℓ r ∧ 0 < κ r) ∧
    ∃ δ' ℓ' κ' : {p : Puncture // p ≠ inf} → ℝ, (∀ p, 0 < δ' p ∧ 0 < ℓ' p ∧ 0 < κ' p) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 < L k) →
      (∀ (r : {r // r ≠ q}) k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jb r t x) →
      (∀ (p : {p // p ≠ inf}) k s t x, T₀ ≤ s →
        J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Ja p t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : {r : Puncture // r ≠ q} → ℝ → M⦄ ⦃x' : {p : Puncture // p ≠ inf} → ℝ → M⦄,
      (∀ r : {r // r ≠ q}, x r ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) →
      (∀ p : {p // p ≠ inf},
        x' p ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) →
      (∀ (r : {r // r ≠ q}) k,
        Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x r 0)))) →
      (∀ (p : {p // p ≠ inf}) k, Tendsto (fun s ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s, 0))))) atTop (𝓝 (e (x' p 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (r : {r // r ≠ q}) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ r) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ r) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ r) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z) <
            ENNReal.ofReal (δ r)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x r ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ r ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart r (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jb r y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ r ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                  (fun w ↦ u (φ (ψ n)) (positiveEndChart r (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jb r z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian Hb r w.2)
                J₀ e η (fun n w ↦ u (φ (ψ n)) (positiveEndChart r (w + (σ i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart r (s, 0))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t))
              1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ (p : {p // p ≠ inf}) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ' p) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ' p) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
            ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ' p) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
              ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p)
                z) <
            ENNReal.ofReal (δ' p)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x' p ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' p ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n))))
                (positiveEndChart p (z + (σ i n, 0))))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Ja p y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ' p ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
                  (fun w ↦ u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n))))
                    (positiveEndChart p (w + (σ i n, 0))))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Ja p z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ Ha p w.2) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n))))
                  (positiveEndChart p (w + (σ i n, 0)))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n)))
              (realChart (q.plumbingMap (L (φ (ψ (χ n))))) (positiveEndChart p (s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  -- At an input `p ≠ ∞`, `p.endSign = 1`, so the Hamiltonian of its positive end chart is `Ha p`.
  have hHe (p : {p // p ≠ inf}) : positiveEndHamiltonian Ha p = Ha p :=
    positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one p.property)
  -- The chains of levels with their trees along every free end, read through affine maps.
  choose δ hδ ℓ hℓ κ hκ hrec using fun r : {r // r ≠ q} ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
      (H := Hb) (q := r) (hHb r) (hHbs r) (hJb r) (hJbt r) (hJbp r) (hJb₀ r) he he_inj hde (hndb r)
  choose δ' hδ' ℓ' hℓ' κ' hκ' hin using fun p : {p // p ≠ inf} ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
      (H := Ha) (q := p) (hHa p) (hHas p) (hJa p) (hJat p) (hJap p) (hJa₀ p) he he_inj hde
      (by rw [hHe p]; exact hnda p)
  refine ⟨δ, ℓ, κ, fun r ↦ ⟨hδ r, hℓ r, hκ r⟩, δ', ℓ', κ', fun p ↦ ⟨hδ' p, hℓ' p, hκ' p⟩,
    fun T₀ L u J E₀ hL hJe hJe' hu hfl hE0 hE x x' hx hx' hux hux' ↦ ?_⟩
  -- One extraction serves the four free ends, whose properties `P` are read off the goal: along
  -- every subsequence `θ`, the chain along each free end is found along a further subsequence and
  -- persists along all of its subsequences.
  refine (TauCeti.extraction_forall_of_finite (ι := {r // r ≠ q} ⊕ {p // p ≠ inf})
    (P := Sum.elim (fun r φ ↦ _) (fun p φ ↦ _)) ?_ ?_).imp
    fun _ h ↦ ⟨h.1, fun r ↦ h.2 (.inl r), fun p ↦ h.2 (.inr p)⟩
  · rintro (r | p) θ -
    · -- A free end `r ≠ q` of `S`, read through `w ↦ 0 + 1 w`: beyond `max T₀ 2` the data and
      -- structures are those of the end, which lies in the plumbed spheres.
      have hk (k : ℕ) :=
        plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
          (Ha := Ha) (Hb := Hb) hq r.property (hL (θ k)).le (hJe r (θ k))
      obtain ⟨φ, hφ, h⟩ := hrec r (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
        (K := fun k ↦ plumbedPerturbation Ha Hb q (L (θ k))) (u := fun k ↦ u (θ k))
        (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
        (fun k ↦ isOpen_plumbedSphere q (L (θ k))) (fun k ↦ (hk k).2.2) (fun k ↦ hu (θ k))
        (fun k ↦ hfl (θ k)) hE0 (fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE (θ k))) (hx r)
        (by simpa only [realChart_zero_add_one_mul] using fun k ↦ hux r (θ k))
      refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
      simpa only [realChart_zero_add_one_mul_eq_id, Function.comp_id, realChart_zero_add_one_mul,
        Function.comp_apply] using h hψ
    · -- An input `p ≠ ∞` of `S'`, read through `ψ_{Lₖ}(w) = c_q + f_{Lₖ} w`: beyond `max T₀ 2`
      -- the data and structures are those of the end, which `ψ_{Lₖ}` carries into `Σ_{Lₖ}`.
      have hk (k : ℕ) :=
        plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
          (Ha := Ha) (Hb := Hb) hq p.property (hL (θ k)) (hJe' p (θ k))
      obtain ⟨φ, hφ, h⟩ := hin p (T := max T₀ 2) (c := fun _ ↦ q.endCenter)
        (a := fun k ↦ q.plumbingFactor (L (θ k)))
        (K := fun k ↦ plumbedPerturbation Ha Hb q (L (θ k))) (u := fun k ↦ u (θ k))
        (fun k ↦ q.plumbingFactor_ne_zero (L (θ k))) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
        (fun k ↦ isOpen_plumbedSphere q (L (θ k))) (fun k ↦ (hk k).2.2) (fun k ↦ hu (θ k))
        (fun k ↦ hfl (θ k)) hE0 (fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE (θ k)))
        (by rw [hHe p]; exact hx' p)
        (by simpa only [← plumbingMap_eq_endCenter_add_mul] using fun k ↦ hux' p (θ k))
      refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
      simpa only [← plumbingMap_eq_endCenter_add_mul, hHe p, Function.comp_apply] using h hψ
  · rintro (r | p) θ θ' hθ' h ψ hψ <;> exact h (hθ'.comp hψ)

end FreeEnds

end TauCeti.SmoothTwoForm.IsNondegenerate
