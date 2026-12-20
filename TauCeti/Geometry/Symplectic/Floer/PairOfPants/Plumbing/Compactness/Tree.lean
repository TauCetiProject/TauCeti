/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees on the two pieces of plumbed four-punctured spheres at the long-neck end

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
of each piece are those of a sequence of Floer pairs of pants with fixed data, built one point at a
time on discs about the bubbling points
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`). This is
the plumbed counterpart of the bubble trees of Floer pairs of pants
(`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical`).

The bubble trees at the bubbling points of the chains of Floer cylinders along the neck and the free
ends, and the energy carried by the necks between the pieces and these levels, are not treated
here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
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

/-- **Bubble trees of Floer pairs of pants on part of a truncation.** Let `wₙ` be smooth Floer
pairs of pants of period-one `C³` Hamiltonians `H` on an open subset `Ω` of a truncation `S_R`, for
structures `J` tamed by `ω` and uniformly tame with respect to `e` over `S_R`, with every frozen
structure `J(z, ·)` smooth, and with integrable energy densities on `Ω`. If the energies of `wₙ`
over small discs about the points of a finite set `Z ⊆ Ω` converge to positive masses `m z` plus
the integrals of an integrable function `f`, then a subsequence carries a bubble tree of mass `m z`
at every `z ∈ Z`. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r))) {R : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {w : ℕ → ℝ × ℝ → M} (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n)) Ω)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η
        (w ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hΩS := hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal R)
  exact exists_strictMono_forall_mem_exists_isBubbleTree hω he he_inj hΩ
    (fun α ↦ (hJ α).mono (prod_mono hΩS subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1
      α).mono (prod_mono hΩS subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs
      Complex.I α).mono (prod_mono hΩS subset_rfl))
    (fun z hz ↦ hJt z (hΩT hz)) (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩT (hD hz))⟩)
    (fun _ _ hD ↦ ⟨B, fun z hz ↦ hB z (hΩT (hD hz))⟩) hw hfl hint hZ
    (fun z hz ↦ hJ₀ z (hΩT (hZ hz))) hf hm hm₀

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
  -- The trees on the receiving pair of pants, along a further subsequence `χ`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    hω hHb hHbs hJ hJt he he_inj hc hJc hBb hJ₀ hΩ hΩT (w := u ∘ σ) (fun n ↦ (hb (σ n)).1)
    (fun n y hy ↦ hJΩ (σ n) y hy ▸ (hb (σ n)).2.1 y hy) (fun n ↦ (hb (σ n)).2.2.1) hZΩ hvint hm
    fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The trees on the inserted pair of pants, along a further subsequence `χ'`.
  obtain ⟨χ', hχ', htree'⟩ :=
    exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation hω hHa hHas hJ' hJ't
      he he_inj hc hJ'c hBa hJ'₀ hΩ' hΩ'T
      (w := fun n ↦ u (σ (χ n)) ∘ realChart (q.plumbingMap (L (σ (χ n)))))
      (fun n ↦ (ha (σ (χ n))).1)
      (fun n y hy ↦ hJΩ' (σ (χ n)) y hy ▸ (ha (σ (χ n))).2.1 y hy)
      (fun n ↦ (ha (σ (χ n))).2.2.1) hZΩ' hv'int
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

end TauCeti.SmoothTwoForm.IsNondegenerate
