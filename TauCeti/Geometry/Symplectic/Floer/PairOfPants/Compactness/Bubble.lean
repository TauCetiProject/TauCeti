/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of families of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K_p` and `J_p(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` (read in real
coordinates) depending on a parameter `p` in a compact window `C` of a finite-dimensional space,
`C²` in the charts of `M` jointly in `(p, z)` on an open set `W ⊇ C × S`, and cylindrical on the
three ends with data independent of `p`, the output end being recentred at a point `a(p)`
depending continuously on `p`. These are the families behind the identities of the pair-of-pants
product: the input-exchange family behind graded commutativity is recentred, while the
continuation family with bounded neck positions and the core perturbations of the transversality
argument are cylindrical in the fixed end charts (`a = 0`); data that do not depend on `p` are
the constant family. Smooth solutions `uₖ` of `(du - X_{K_{pₖ}})^{0,1} = 0` for parameters
`pₖ ∈ C`, with Floer energy at most `E`, have a subsequence whose parameters converge to some
`p₀ ∈ C`, converging in `C¹` off a finite set `Z` of bubbling points to a Floer pair of pants `v`
of the limit datum `K_{p₀}`, `J_{p₀}`, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost
there, with `∫_{S \ Z} ρ(v) + ∑ m z ≤ E` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`).

This file proves that, when the structures are tamed by `ω` on `W`, uniformly tame and with
bounded Hamiltonian vector fields over every compact subset of `W`, and every frozen structure
`J_p(z, ·)` with `p ∈ C` and `z ∈ S` is a smooth almost complex structure, each bubbling point
carries a bubble, whose area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`, in the
same namespace, and its case `a = 0`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical`): along a
further subsequence, the solutions rescaled at points `cₙ → z` by factors `εₙ → 0` converge to a
smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure `J_{p₀}(z, ·)` frozen at the limit
parameter and the bubbling point, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum
`κ(p₀, z) > 0`, fixed with the data before the sequence, and the mass `m z`.

The quanta, the bubbles and the upper bound by the mass come from the bubbles at the bubbling
points of a family on an open domain
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric`, in the
same namespace), which applies the bubble at an energy concentration point on a compact
neighbourhood of `(p₀, z)` in `W` on which the structures are uniformly tame and the Hamiltonian
vector fields bounded; the quantum at `(p, z)` depends only on the frozen structure `J_p(z, ·)`.

On a truncation `S_R` of the pair of pants, which is compact, the bubble at an energy concentration
point applies directly, with the quanta fixed on `S_R`: every point of an open `Ω ⊆ S_R` at which
energy concentrates along Floer pairs of pants on `Ω` carries a bubble whose area is at most the
mass lost there (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation`, in
the same namespace). It serves the pieces of the long-neck ends, on which only a truncation is
fixed.

The bubbles are planes. They extend to spheres of `M` by the removal of their singularity at
infinity (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`) under three conditions: `M` is closed,
the frozen structure is tamed by `ω` at every point of `M`, and it is uniformly tame with respect
to an injective differentiable map `e` on all of `M`. When moreover `ω` is closed and `M`
Hausdorff, the symplectic area of the class in `π₂(M)` of the sphere extending a bubble is the
area of the bubble (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere`). So every bubbling point carries a
pseudoholomorphic sphere for the frozen structure whose class has area between the quantum
`κ(p₀, z)` and the mass `m z`
(`exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_of_recentered`, in the
same namespace); the frozen structures are uniformly tame on `M` because `M` is compact. The
iteration of bubbling to sphere trees and the breaking of Floer cylinders off the ends are not
proved here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for families of Floer pairs of pants in a closed manifold, with a
bubble at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let `K_p`, `J_p(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real
coordinates, depending on a parameter `p` of a finite-dimensional space, under the hypotheses of
the energy theorem for the limit
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`):
read in the chart at every point of `M`, the structures and the Hamiltonian vector fields are `C²`
on `W × (chart target)` for an open set `W ⊇ C × S`, where `C` is a compact window of parameters;
the data are cylindrical on the input ends and, recentred at `a(p)`, on the output end, with end
data independent of `p`; and `e : M → F` is an injective `C¹` map into a normed space, such as the
Whitney embedding. Let moreover the structures `J_p(z, ·)` be tamed by `ω` for `(p, z) ∈ W`,
uniformly tame with respect to `e` and with bounded Hamiltonian vector fields over every compact
subset of `W`, and let every frozen structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a smooth almost
complex structure. There are a threshold `δ > 0` and quanta `κ(p, z) > 0` for `p ∈ C`, `z ∈ S`
with the following property. Let `uₖ` be smooth solutions of `(du - X_{K_{pₖ}})^{0,1} = 0` on `S`
for `J_{pₖ}(z, u)` and parameters `pₖ ∈ C`, with integrable energy density and Floer energy at
most `E` over `S`. Then there are a subsequence `φ`, a limit parameter `p₀ ∈ C` of the `p_{φ n}`,
a finite set `Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and masses `m` such that, along `φ`, the
conclusions of the energy theorem hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation for `K_{p₀}`, `J_{p₀}` on `S \ Z`, with integrable energy
  density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J_{p₀}(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ(p₀, z)` and
the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {a : P → ℝ} (ha : ContinuousOn a C)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ p ∈ C, ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K p (w + a p) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t) + (a p, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : P × (ℝ × ℝ) → ℝ,
      (∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The energy theorem, whose taming and bounds are needed only on `C × S`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered
      hW hC hCW hJ hXs hXt (fun p hp z hz ↦ hJt (p, z) (hCW ⟨hp, hz⟩))
      (fun D hD hDS ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl hDS).trans hCW)).imp
        fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      (fun D hD hDS ↦ (hB _ (hC.prod hD) ((prod_mono subset_rfl hDS).trans hCW)).imp
        fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
      ha hKH hKH' hH hHs hJe hJe' he he_inj
  -- The quanta at the points of `C × S`, and a bubble at every bubbling point.
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric
      (Ks := fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) hW hS hCW
      (fun α ↦ (hJ α).of_le one_le_two) (fun α ↦ (hXs α).of_le one_le_two)
      (fun α ↦ (hXt α).of_le one_le_two) hJt hJc hB he he_inj hJ₀
  refine ⟨δ, hδ, κ, hκ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := hacc hpC hu hfl hint hE
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun z hz ↦ hbub (fun n ↦ hpC (φ n)) hp₀ hpφ (hZ hz) Z.finite_toSet hδ
      (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n)) (hconc z hz) hint_v (hm z hz)⟩

/-- **Gromov–Floer compactness for families of Floer pairs of pants in a closed manifold, with a
pseudoholomorphic sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`, with `ω`
moreover closed and `M` Hausdorff, its conclusions hold with spheres in place of planes: every
bubbling point `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for the
frozen structure `J_{p₀}(z, ·)`, to which the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge
locally uniformly through `e` on the plane, read in the real coordinates `y = (Re ζ, Im ζ)`, and
the symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum
`κ(p₀, z)` and the mass `m z` lost at `z`. In particular `B` has positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_of_recentered
    [T2Space M]
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {a : P → ℝ} (ha : ContinuousOn a C)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ p ∈ C, ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K p (w + a p) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t) + (a p, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : P × (ℝ × ℝ) → ℝ,
      (∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
            Icc (κ (p₀, z)) (m z) := by
  obtain ⟨δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered hω hW hC
      hCW hJ hXs hXt hJt hJ₀ hJc hB ha hKH hKH' hH hHs hJe hJe' he he_inj
  refine ⟨δ, hδ, κ, hκ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, hbub⟩ := hacc hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun z hz ↦ ?_⟩
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwm⟩ := hbub z hz
  -- The bubble is holomorphic for the frozen structure `J_{p₀}(z, ·)`, a smooth structure tamed
  -- by `ω`.
  obtain ⟨J₀, hJJ₀⟩ := hJ₀ p₀ hp₀ z (hZ hz)
  have hJeq (x : M) : J₀.almostComplexStructureAt x = J p₀ z x := by
    ext v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, hJJ₀]
  obtain ⟨b, hbw, hb, hbhol, hbS⟩ := hω.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc
    hωc J₀ (fun x ↦ (hJeq x).symm ▸ hJt (p₀, z) (hCW ⟨hp₀, hZ hz⟩) x) he he_inj
    (hw.of_le (by simp)) (fun y ↦ (hhol y).trans (hJJ₀ _ _)) (hκ p₀ hp₀ z (hZ hz)) hκw hwm
  have hwb : e ∘ w = fun y ↦ e (b (equivRealProdCLM.symm y : ℂ)) := funext fun y ↦ by
    rw [comp_apply, hbw, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hwb ▸ hwconv, hJJ₀, hb, hbhol, hbS⟩

/-- **Gromov–Floer compactness for families of Floer pairs of pants cylindrical in the fixed end
charts, with a bubble at every bubbling point.** The case of an output end that is not recentred
(`a = 0`) of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`: for
families cylindrical on all three ends in the fixed end charts, with end data independent of the
parameter, such as the continuation family with bounded neck positions or data that do not depend
on the parameter at all, smooth solutions for parameters in the compact window `C` with Floer
energy at most `E` converge, along a subsequence with converging parameters `p_{φ n} → p₀ ∈ C`, in
`C¹` off a finite set `Z` of bubbling points to a Floer pair of pants of the limit datum, and every
`z ∈ Z` carries a smooth plane holomorphic for `J_{p₀}(z, ·)`, whose area lies between the quantum
`κ(p₀, z) > 0`, fixed with the data before the sequence, and the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : P × (ℝ × ℝ) → ℝ,
      (∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) :=
  hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered hW hC hCW
    hJ hXs hXt hJt hJ₀ hJc hB (a := fun _ ↦ 0) continuousOn_const (fun p hp q _ ↦ hKH p hp q)
    (fun p hp ↦ Puncture.eq_smul_endAngularForm_inf_add_zero (hKH p hp .inf)) hH hHs
    (fun p hp q _ ↦ hJe p hp q) (fun p hp ↦ Puncture.eq_of_endChart_inf_add_zero (hJe p hp .inf)) he
    he_inj

/-- **Bubbles of Floer pairs of pants on a truncation.** Let `J` be structures over the pair of
pants which over the truncation `S_R` are `C¹` read in the chart at every point of the closed
manifold `M`, tamed by `ω`, uniformly tame with respect to an injective differentiable map
`e : M → F`, with frozen structures `J(z, ·)` that are smooth almost complex structures, and for
which the pushforwards through `e` of the Hamiltonian vector fields of the pair-of-pants
perturbation of `H` are bounded. There are quanta `κ z > 0` with the following property. Let `uₙ`
be smooth solutions of the Floer equation of that pair of pants on an open `Ω ⊆ S_R`, at a point
`z ∈ Ω` of which energy at least `δ > 0` concentrates, and suppose that the energies of `uₙ` over
small discs about `z` converge to `m` plus the energy over the punctured disc of a map `v` whose
energy density is integrable on `Ω \ Z` for a finite set `Z`. Then `z` carries a bubble: there are
a subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`,
holomorphic for `J(z, ·)`, such that the rescaled maps `y ↦ u_{ψ n}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area of `w` lies between `κ z` and `m`. This is
`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto` on a small disc
about `z` which lies in `Ω` and which, punctured at `z`, avoids `Z`: there the Hamiltonian vector
fields of the pair-of-pants perturbation are `C¹` in the charts and the energy densities are
continuous. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r))) (R : ℝ)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J)
      ((equivRealProdCLM.symm ⁻¹' truncation R) ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄
        ⦃δ m : ℝ⦄, IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R → z ∈ Ω → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u n) y).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- On the truncation the Hamiltonian vector fields are `C¹` in the charts.
  have hT (α : M) : (equivRealProdCLM.symm ⁻¹' truncation R) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target :=
    prod_mono (preimage_truncation_subset_thricePuncturedSphereReal R) subset_rfl
  have hX (w : ℂ) (α : M) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs w α).of_le
      one_le_two).mono (hT α)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto
      (K := univ) isCompact_univ (fun x _ ↦ he x) he_inj.injOn (fun α _ ↦ hJ α)
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α) hJt hc (fun z hz x _ v ↦ hJc z hz x v)
      (fun z hz x _ ↦ (hB z hz x).1) (fun z hz x _ ↦ (hB z hz x).2) hJ₀
  refine ⟨κ, hκ, fun Ω u Z v z δ m hΩ hΩT hz hδ hu hfl hconc hint hm ↦ ?_⟩
  -- A disc `B_r(z)` which lies in `Ω` and which, punctured at `z`, avoids `Z`.
  obtain ⟨r, hr, hb, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  -- The energy densities of the solutions are continuous on `Ω`.
  have hcont (n : ℕ) := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
    ((hu n).of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩT subset_rfl))
    (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩT subset_rfl))
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub isOpen_ball (hb.trans hΩT) (mem_ball_self hr) hδ hr (fun n ↦ (hu n).mono hb)
      (fun _ ↦ mapsTo_univ _ _) (fun n ↦ (hcont n).mono hb) (fun n y hy ↦ hfl n y (hb hy))
      (fun ρ hρ ↦ (hconc _ (lt_min hρ hr)).mono fun n hn ↦ by
        have hmin : ball z ρ ∩ ball z r = ball z (min ρ r) := by ext; simp [lt_min_iff]
        rwa [hmin, ← inter_eq_left.2 ((ball_subset_ball (min_le_right ρ r)).trans hb)])
      (hint.mono_set hrZ) hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
