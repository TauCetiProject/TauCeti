/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of the associativity family in a closed manifold

The associativity of the pair-of-pants product on homology compares the two compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` on spheres with three input ends at
the moving punctures `c τ i = associativityCenter f τ i`, `f = e^{-2πL} / 4`, and an output end at
`∞`. In a closed manifold `M`, a sequence of solutions for parameters `τₖ` in a compact window `C`,
of bounded topological energy, has a subsequence whose parameters converge to some `τ₀ ∈ C` and
which converges in `C¹`, off a finite set `Z` of bubbling points and the punctures of `τ₀`, to a
solution `v` of the limit datum; every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there,
and the energy of `v` and the masses together are bounded by the energy bound of the family (in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`).

This file proves that, when the structures `J_τ(z, ·)` are tamed by `ω` and uniformly tame near
the parameter window, and every frozen structure `J_τ(z, ·)` with `τ ∈ C` and `z` off the
punctures of `τ` is a smooth almost complex structure, each bubbling point carries a bubble whose
area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation`, in the same
namespace): along a further subsequence, the solutions rescaled at points `cₙ → z` by factors
`εₙ → 0` converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure `J_{τ₀}(z, ·)`
frozen at the limit parameter and the bubbling point, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a
quantum `κ(τ₀, z) > 0`, fixed with the data before the sequence, and the mass `m z`.

The domain of the solution `uₖ` is the plane minus the punctures of `τₖ`, which moves with `k`.
A bubbling point `z` lies off the punctures of `τ₀`, so a disc about `z` lies in the domains of
all solutions whose parameters are close enough to `τ₀`, and on that disc the bubble at an energy
concentration point of a family with converging parameters applies
(`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`, in the same
namespace). The Hamiltonian vector fields of the family are bounded over compact sets of
parameters and domain points off the punctures, since the family is smooth there. The upper bound
of the area by the mass is `TauCeti.le_ofReal_of_tendsto_setIntegral_ball`, applied on that disc.

The bubbles are planes. When `ω` is closed, each of them extends, by the removal of its singularity
at infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure,
whose class in `π₂(M)` has symplectic area between the quantum `κ(τ₀, z)` and the mass `m z` lost at
its bubbling point (`exists_pos_forall_exists_sphereIntegral_mem_Icc_associativityPerturbation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The iteration to sphere trees, the Floer
cylinders breaking off along the ends and the long-neck ends `L → ∞` are not treated here.

## Main results

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: Gromov–Floer compactness along the associativity family
  in a closed manifold, with a bubble at every bubbling point.
* `exists_pos_forall_exists_sphereIntegral_mem_Icc_associativityPerturbation`, in the same
  namespace: when `ω` is closed, every bubbling point of the associativity family carries a
  pseudoholomorphic sphere whose class has area between the quantum and the mass lost there.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real TauCeti.ComplexManifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

section

variable (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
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
  (hJt : ∀ q ∈ W, (∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
  (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q → Q ⊆ W →
    (∀ q ∈ Q, ∀ i, equivRealProdCLM.symm q.2 ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
    ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
  (hJ₀ : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ z x v = J₀ x v)
  {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
        x = Jin i t x)
  (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)

include hω hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc
  hJ₀ hJe hJe' he he_inj

/-- **Gromov–Floer compactness along the associativity family in a closed manifold, with a bubble
at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`H i`, `Hout`, `G` and `G'` be period-one `C³` Hamiltonians with `|H i| ≤ B i`, `|Hout| ≤ Bout`,
`|G| ≤ BG` and `|G'| ≤ BG'`, and let `L > 4`. Let `J_τ(z, x)` be structures on the tangent spaces
of `M` for pairs `(τ, z)` in an open set `W` containing every pair with `τ` in a compact window `C`
and `z` off the input punctures `c τ i` of the configuration at `τ`, under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`, except
that the structures are tamed by `ω`, and uniformly tame with respect to `e` over compact sets, at
every pair of `W` off the punctures rather than only for `τ ∈ C`. Suppose moreover that every
frozen structure `J_τ(z, ·)`, `τ ∈ C`, `z` off the punctures of `τ`, is a smooth almost complex
structure. There are a threshold `δ > 0` and quanta `κ(τ, z) > 0` for such `τ` and `z` with the
following property. Let `uₖ` be smooth maps from the plane minus the punctures of the configuration
at `τₖ ∈ C` into `M`, solving the Floer equation for `K_{τₖ}` and `J_{τₖ}` there, with integrable
area density, whose loops along the ends converge pointwise and whose topological energy is at
most `A`. Writing `Sₖ` for the plane minus the punctures of `τₖ`, there are a
subsequence `φ`, a limit `τ₀ ∈ C` of the parameters `τ_{φ n}`, a finite set `Z ⊆ S₀` off the
punctures of `τ₀`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` on `S₀ \ Z`, and the solutions converge to `v` on `S₀ \ Z`, locally uniformly after
  applying `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{τ₀}})^{0,1} = 0` on `S₀ \ Z` for `J_{τ₀}(z, v)`, with
  integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` over `S₀ \ Z` and the
  masses together are at most `A + ∑ i, B i + Bout + 2 (BG + BG')`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J_{τ₀}(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ(τ₀, z)` and the
mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ,
      (∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, 0 < κ (τ, z)) ∧
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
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
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J τ₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (τ₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  classical
  set f := Real.exp (-(2 * π * L)) / 4
  -- The pairs `(τ, z)` with `z` off the punctures of `τ`, an open set on which the family is
  -- smooth.
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠ associativityCenter f q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  have hK (v : ℂ) (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :=
    contMDiffAt_uncurry_associativityPerturbation_apply hH hHs hHout hHouts hG hGs hG' hG's hL v
      hq x
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The energy theorem, whose taming hypotheses are needed only for parameters in `C`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation
      hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ
      (fun τ hτ z hz ↦ hJt (τ, z) (hCW τ hτ z hz) hz)
      (fun Q hQ hQS ↦ hJc Q hQ (fun q hq ↦ hCW _ (hQS q hq).1 _ (hQS q hq).2)
        fun q hq ↦ (hQS q hq).2)
      hJe hJe' he he_inj
  -- The radii and quanta at the pairs `(τ, z)` with `τ ∈ C` and `z` off the punctures, on
  -- neighbourhoods inside `W ∩ S`, where the structures are tame and the family is smooth.
  have hloc (q : ℝ × (ℝ × ℝ)) (hq : q.1 ∈ C ∧ q ∈ S) :=
    hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
      (J := J)
      (Ks := fun τ z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (Kt := fun τ z x ↦
        associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x Complex.I)
      (hW.inter hSo)
      (fun α ↦ ((hJ α).of_le one_le_two).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ ((hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK 1) α).of_le
        one_le_two).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ ((hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (hK Complex.I) α).of_le
        one_le_two).mono (prod_mono inter_subset_right subset_rfl))
      (fun q hq ↦ hJt q hq.1 hq.2)
      (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left) fun q hq ↦ (hDW hq).2)
      (fun D hD hDW ↦
        exists_forall_norm_mvfderiv_hamiltonianVectorField_associativityPerturbation_le_of_isCompact
          hω hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
          (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hD (fun q hq ↦ (hDW hq).2)
          he)
      he he_inj (p₀ := q.1) (z₀ := q.2) ⟨hCW q.1 hq.1 q.2 hq.2, hq.2⟩
      (hJ₀ q.1 hq.1 q.2 hq.2).choose_spec
  choose r hr hrW κ hκ hbub using hloc
  refine ⟨δ, hδ, fun q ↦ if h : q.1 ∈ C ∧ q ∈ S then κ q h else 1,
    fun τ hτ z hz ↦ by
      have h : (τ, z).1 ∈ C ∧ (τ, z) ∈ S := ⟨hτ, hz⟩
      dsimp only
      rw [dite_eq_left h]
      exact hκ _ h,
    fun τ u x xout A hτC hu hfl hx hxout hA hAtop ↦ ?_⟩
  -- The energy density of each solution is nonnegative, so it is integrable.
  have hE (k : ℕ) :=
    hω.integrableOn_floerEnergyDensity_associativityPerturbation_of_isComplexLinearMap hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL (τ k) hB hBout hBG hBG'
      ((hu k).of_le (by norm_num)) (hA k) (fun y hy ↦ hJt (τ k, y) (hCW _ (hτC k) y hy) hy _)
      (hfl k)
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hτC hu hfl hx hxout hA hAtop
  refine ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦ ?_⟩
  have hq : (τ₀, z).1 ∈ C ∧ (τ₀, z) ∈ S := ⟨hτ₀, hZ hz⟩
  set R := r (τ₀, z) hq
  have hR0 : 0 < R := hr _ hq
  -- From the index `N` on, the parameters lie within `R` of `τ₀`, so the domains of the
  -- solutions contain the disc `B_R(z)`.
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hτφ R hR0
  have hball (n : ℕ) : ball z R ⊆ {y : ℝ × ℝ | ∀ i, equivRealProdCLM.symm y ≠
      associativityCenter f (τ (φ (n + N))) i} := fun y hy ↦
    (hrW _ hq (mk_mem_prod (mem_closedBall.2 (hN _ (Nat.le_add_left N n)).le)
      (ball_subset_closedBall hy))).2
  have hρ0 (k : ℕ) : ∀ y ∈ {y : ℝ × ℝ | ∀ i, equivRealProdCLM.symm y ≠
      associativityCenter f (τ k) i}, 0 ≤ ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) y := fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt (τ k, y) (hCW _ (hτC k) y hy) hy _) (hfl k y hy)
  -- Energy at least `δ` concentrates at `z` within `B_R(z)` along the tail of the sequence.
  have hconcR (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ρ ∩ ball z R,
      ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ (n + N)))
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ (n + N)))
          (equivRealProdCLM.symm z) x Complex.I) (u (φ (n + N))) y := by
    have hmin : ball z (min ρ R) = ball z ρ ∩ ball z R := by
      ext y
      simp only [mem_ball, lt_min_iff, mem_inter_iff]
    filter_upwards [(tendsto_add_atTop_nat N).eventually (hconc z hz _ (lt_min hρ hR0))]
      with n hn
    rwa [inter_eq_left.2 ((ball_subset_ball (min_le_right ρ R)).trans (hball n)), hmin] at hn
  -- So `z` carries a bubble for the structure frozen at `(τ₀, z)`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (τ₀, z) hq (p := fun n ↦ τ (φ (n + N))) (u := fun n ↦ u (φ (n + N)))
      (hτφ.comp (tendsto_add_atTop_nat N)) hδ (fun n ↦ (hu _).mono (hball n))
      (fun n y hy ↦ hfl _ y (hball n hy)) hconcR
  refine ⟨fun n ↦ ψ n + N, c', ε, w, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N, hε, hc', hε0,
    hwconv, hw, hhol, by dsimp only; rwa [dite_eq_left hq], ?_⟩
  -- The area of the bubble is at most the mass lost at `z`, by the energy accounting on `B_R(z)`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ := exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff
    (isOpen_forall_ne equivRealProdCLM.symm.continuous) Z.finite_toSet (hZ hz)
  refine le_ofReal_of_tendsto_setIntegral_ball isOpen_ball (mem_ball_self hR0) hr₀
    (hint_v.mono_set hr₀S) (fun n ↦ (hE _).mono_set (hball (ψ n)))
    (fun n y hy ↦ hρ0 _ y (hball (ψ n) hy)) ?_ hwle
  filter_upwards [hm z hz, Ioo_mem_nhdsGT hR0] with ρ hρ hρR
  refine (hρ.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).congr fun n ↦ ?_
  simp only [comp_apply]
  rw [inter_eq_left.2 ((ball_subset_ball hρR.2.le).trans (hball (ψ n)))]

/-- **Gromov–Floer compactness along the associativity family in a closed manifold, with a
pseudoholomorphic sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation`, and if moreover
`ω` is closed, the conclusions of that theorem hold, and every bubbling point `z ∈ Z` carries a
smooth map `b` of the Riemann sphere, pseudoholomorphic for a smooth almost complex structure `J₀`
equal to the frozen structure `J_{τ₀}(z, ·)`, to which the solutions rescaled at points `c'ₙ → z`
by factors `εₙ → 0` converge locally uniformly through `e` on the plane, read in the real
coordinates `y = (Re ζ, Im ζ)`; the symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)`
lies between the quantum `κ(τ₀, z)` and the mass `m z` lost at `z`. In particular `B` has positive
area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_associativityPerturbation [T2Space M]
    (hωc : ω.IsClosed) :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ,
      (∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, 0 < κ (τ, z)) ∧
      ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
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
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J τ₀ z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
            Icc (κ (τ₀, z)) (m z) := by
  obtain ⟨δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation hω hH hHs hHout
      hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj
  refine ⟨δ, hδ, κ, hκ, fun τ u x xout A hτC hu hfl hx hxout hA hAtop ↦ ?_⟩
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hbub⟩ := hacc hτC hu hfl hx hxout hA hAtop
  -- Each bubble is holomorphic for a frozen structure, a smooth structure tamed by `ω`.
  exact ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦
      hω.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le hωc
        (hJt (τ₀, z) (hCW τ₀ hτ₀ z (hZ hz)) (hZ hz)) (hJ₀ τ₀ hτ₀ z (hZ hz)) he he_inj
        (hκ τ₀ hτ₀ z (hZ hz)) (u := fun n ↦ u (φ n)) (by simp) (hbub z hz)⟩

end

end TauCeti.SmoothTwoForm.IsNondegenerate
