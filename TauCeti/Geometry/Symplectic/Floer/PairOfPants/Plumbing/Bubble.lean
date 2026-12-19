/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere

/-!
# A bubble at every bubbling point of plumbed four-punctured spheres as the neck stretches

Plumb the output end at `∞` of a pair of pants, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, `Hb q = Ha ∞`, along a neck of length `L`, as
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness`. As `L → ∞` these
four-punctured spheres break into the two pairs of pants: this is the broken-product end of the
families of four-punctured spheres behind the associativity of the pair-of-pants product. Let `ω`
be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold, and
fix a truncation `S_R` of the pair of pants. Smooth solutions `uₖ` of the Floer equation of the
plumbed perturbation on `Σ_{Lₖ}`, of bounded energy, have a subsequence such that `uₖ` converges
in `C¹` on an open `Ω ⊆ S_R` of the receiving pair of pants off a finite set `Z`, and
`uₖ ∘ ψ_{Lₖ}` on an open `Ω' ⊆ S_R` of the inserted one off a finite set `Z'`, to Floer solutions
`v` and `v'` of the two pairs of pants; every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost
there, and likewise every `z ∈ Z'` a mass `m' z`, with
`∫_{Ω \ Z} ρ(v) + ∑ m z + ∫_{Ω' \ Z'} ρ'(v') + ∑ m' z ≤ E` (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`).

This file proves that, when the frozen structures `J(z, ·)` and `J'(z, ·)` of the two pieces are
smooth almost complex structures over `S_R`, each bubbling point of either piece carries a bubble,
whose area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation`, in
the same namespace): along a further subsequence, the solutions on the receiving piece, rescaled at
points `cₙ → z` by factors `εₙ → 0`, converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for
`J(z, ·)`, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ z > 0`, fixed with the data before
the sequence, and the mass `m z`; on the inserted piece the same holds for the maps
`uₖ ∘ ψ_{Lₖ}`, the structure `J'(z, ·)`, a quantum `κ' z` and the mass `m' z`.

On each piece the data do not depend on the neck length: on `S_R` the plumbed perturbation is the
perturbation of the receiving pair of pants, and the plumbing map `ψ_L`, which is holomorphic,
pulls it back to the perturbation of the inserted one (`TauCeti.SmoothTwoForm`,
`contMDiffOn_and_isComplexLinearMap_of_plumbedPerturbation` and
`contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap`). So the bubbles of Floer pairs of
pants on a truncation
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation`, in the same
namespace) apply on each piece, on the compact truncation `S_R`, where the structures are
uniformly tame and the Hamiltonian vector fields bounded; they come with the upper bound by the
mass.

When `ω` is closed and `M` Hausdorff, each bubble extends, by the removal of its singularity at
infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure, whose
class in `π₂(M)` has symplectic area between the quantum and the mass lost at its bubbling point
(`exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_plumbedPerturbation`, in the
same namespace, from
`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le` in
`TauCeti.SmoothTwoForm`).
Iterating the spheres to sphere trees and the Floer cylinders breaking off along the neck are not
treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **Gromov–Floer compactness at the long-neck end of plumbed four-punctured spheres in a closed
manifold, with a bubble at every bubbling point.** Under the hypotheses of the energy theorem for
the limits (`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`),
let moreover every frozen structure `J(z, ·)` and `J'(z, ·)`, `z ∈ S_R`, be a smooth almost complex
structure. There are a threshold `δ > 0` and quanta `κ z > 0` and `κ' z > 0` with the following
property. Let `uₖ` be smooth solutions of the Floer equation of the plumbed perturbation on the
four-punctured spheres `Σ_{Lₖ}`, with neck lengths `Lₖ > 4` and `Lₖ ≥ 2R + 2`, for structures
`Jₖ(z, u)`, and with Floer energy at most `E`, and let `Ω` and `Ω'` be open subsets of the
truncation `S_R`, on which `Jₖ = J` and `Jₖ ∘ ψ_{Lₖ} = J'` respectively. Then the subsequence `σ`,
the bubbling points `Z ⊆ Ω` and `Z' ⊆ Ω'`, the `C¹` limits `v` and `v'` and the masses `m` and `m'`
of that theorem can be chosen so that, besides its conclusions:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen structure `J(z, ·)`,
  such that the rescaled maps `y ↦ u_{σ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly
  through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z`;
* every `z ∈ Z'` carries a bubble in the same way for the maps `uₖ ∘ ψ_{Lₖ}` on the inserted pair
  of pants, holomorphic for `J'(z, ·)`, with area between `κ' z` and the mass `m' z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation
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
    ∃ δ > (0 : ℝ), ∃ κ κ' : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ (∀ z, 0 < κ' z) ∧
      ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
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
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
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
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (σ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        -- The inserted pair of pants.
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
          (e ∘ v') atTop (Ω' \ ↑Z') ∧
        (∀ y ∈ Ω' \ ↑Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
          (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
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
        (∀ z ∈ Z', ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly
            (fun n y ↦ e (u (σ (ψ n)) (realChart (q.plumbingMap (L (σ (ψ n)))) (c' n + ε n • y))))
            (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J' z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ' z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' z)) ∧
        -- The two pieces together.
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z +
          ((∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y) + ∑ z ∈ Z', m' z) ≤ E := by
  -- The energy theorem for the limits on the two pieces.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation hq
      hHa hHb hHas hHbs hab R hJ hJ' hJt hJ't he he_inj hc hJc hJ'c hBb hBa
  -- The quanta of the two pieces, whose data do not depend on the neck length.
  have hT (α : M) : (equivRealProdCLM.symm ⁻¹' truncation R) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target :=
    prod_mono (preimage_truncation_subset_thricePuncturedSphereReal R) subset_rfl
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation hHb hHbs R
      (fun α ↦ ((hJ α).of_le one_le_two).mono (hT α)) hJt hJ₀ he he_inj hc hJc hBb
  obtain ⟨κ', hκ', hbub'⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation hHa hHas R
      (fun α ↦ ((hJ' α).of_le one_le_two).mono (hT α)) hJ't hJ'₀ he he_inj hc hJ'c hBa
  refine ⟨δ, hδ, κ, κ', hκ, hκ', fun Ω Ω' L u Jk E hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  obtain ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', hmE⟩ :=
    hacc hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE
  -- On each piece the solutions are smooth solutions of the Floer equation of that pair of pants,
  -- so each bubbling point carries a bubble whose area is at most the mass lost there.
  choose hub hflb using fun k ↦ ω.contMDiffOn_and_isComplexLinearMap_of_plumbedPerturbation hq
    hab (hL4 k) (hLR k) hΩT (hu k) (hfl k)
  choose hua hfla using fun k ↦ ω.contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap
    hq hHa hHb (fun r ↦ (hHas r).of_le (by norm_num)) (fun r ↦ (hHbs r).of_le (by norm_num)) hab
    (hL4 k) (hLR k) hΩ'T (by simp) (hu k) (hfl k)
  exact ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    fun z hz ↦ hbub hΩ hΩT (hZΩ hz) hδ (fun n ↦ hub (σ n))
      (fun n y hy ↦ hJΩ (σ n) y hy ▸ hflb (σ n) y hy) (hconc z hz) hint (hm z hz), hconc', hv',
    hlim', hpt', hdconv', hvfl', hint', hδm', hm', fun z hz ↦ hbub' hΩ' hΩ'T (hZΩ' hz) hδ
      (fun n ↦ hua (σ n)) (fun n w hw ↦ hJΩ' (σ n) w hw ▸ hfla (σ n) w hw) (hconc' z hz) hint'
      (hm' z hz), hmE⟩

/-- **Gromov–Floer compactness at the long-neck end of plumbed four-punctured spheres in a closed
manifold, with a pseudoholomorphic sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation`, and if
moreover `ω` is closed and `M` Hausdorff, the conclusions of that theorem hold with each bubble
replaced by a sphere:

* every `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for a smooth
  almost complex structure `J₀` equal to the frozen structure `J(z, ·)` of the receiving pair of
  pants, to which the solutions rescaled at points `cₙ → z` by factors `εₙ → 0` converge locally
  uniformly through `e` on the plane, read in the real coordinates `y = (Re ζ, Im ζ)`; the
  symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum `κ z`
  and the mass `m z` lost at `z`;
* every `z ∈ Z'` carries such a sphere for the maps `uₖ ∘ ψ_{Lₖ}` on the inserted pair of pants,
  pseudoholomorphic for a smooth structure equal to `J'(z, ·)`, whose class has area between
  `κ' z` and `m' z`.

In particular every sphere bubbling off at this end has a class of positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_plumbedPerturbation
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1)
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
    ∃ δ > (0 : ℝ), ∃ κ κ' : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ (∀ z, 0 < κ' z) ∧
      ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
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
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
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
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (σ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ z) (m z)) ∧
        -- The inserted pair of pants.
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
          (e ∘ v') atTop (Ω' \ ↑Z') ∧
        (∀ y ∈ Ω' \ ↑Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
          (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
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
        (∀ z ∈ Z', ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly
            (fun n y ↦ e (u (σ (ψ n)) (realChart (q.plumbingMap (L (σ (ψ n)))) (c' n + ε n • y))))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J' z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ' z) (m' z)) ∧
        -- The two pieces together.
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z +
          ((∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y) + ∑ z ∈ Z', m' z) ≤ E := by
  obtain ⟨δ, hδ, κ, κ', hκ, hκ', h⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation hω hq
      hHa hHb hHas hHbs hab R hJ hJ' hJt hJ't hJ₀ hJ'₀ he he_inj hc hJc hJ'c hBb hBa
  refine ⟨δ, hδ, κ, κ', hκ, hκ', fun Ω Ω' L u Jk E hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  obtain ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    hbub, hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', hbub', hmE⟩ :=
    h hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE
  refine ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    fun z hz ↦ ?_, hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', fun z hz ↦ ?_, hmE⟩
  -- Each bubble is holomorphic for a frozen structure, a smooth structure uniformly tamed by `ω`.
  · obtain ⟨J₀, hJJ₀⟩ := hJ₀ z (hΩT (hZΩ hz))
    obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hconv, hb⟩ :=
      hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
        (hJt z (hΩT (hZΩ hz))) hJJ₀ he he_inj hc (hJc z (hΩT (hZΩ hz))) (hκ z)
        (u := fun n ↦ u (σ n)) (k := (⊤ : ℕ∞)) (by simp) (hbub z hz)
    exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hconv, hJJ₀, hb⟩
  · obtain ⟨J₀, hJJ₀⟩ := hJ'₀ z (hΩ'T (hZΩ' hz))
    obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hconv, hb⟩ :=
      hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
        (hJ't z (hΩ'T (hZΩ' hz))) hJJ₀ he he_inj hc (hJ'c z (hΩ'T (hZΩ' hz))) (hκ' z)
        (u := fun n y ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) (k := (⊤ : ℕ∞))
        (by simp) (hbub' z hz)
    exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hconv, hJJ₀, hb⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
