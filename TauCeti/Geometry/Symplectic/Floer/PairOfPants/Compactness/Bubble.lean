/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` and `J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` (read in real
coordinates), cylindrical on the three ends in the fixed end charts, as for the pair-of-pants
perturbation `TauCeti.Floer.pairOfPantsPerturbation` or the continuation family at fixed neck
positions. Smooth solutions `uₖ` of `(du - X_K)^{0,1} = 0` with Floer energy at most `E` have a
subsequence converging in `C¹` off a finite set `Z` of bubbling points to a Floer pair of pants
`v`, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there, with
`∫_{S \ Z} ρ(v) + ∑ m z ≤ E` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`).

This file proves that, when every frozen structure `J(z, ·)` is a smooth almost complex structure,
each bubbling point carries a bubble, whose area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical`, in the
same namespace): along a further subsequence, the solutions rescaled at points `cₙ → z` by factors
`εₙ → 0` converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for `J(z, ·)`, whose area
`∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ z > 0`, fixed with the data before the sequence, and the
mass `m z`.

**Families.** The same holds for the families of Floer data on `S` behind the identities of the
pair-of-pants product: data `K_p`, `J_p` depending on a parameter `p` in a compact window `C` of a
finite-dimensional space, cylindrical on the ends with end data independent of `p`, the output end
being recentred at a point `a(p)`, as for the input-exchange family behind graded commutativity
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`, in the same
namespace). Solutions for parameters `pₖ ∈ C` converge along a subsequence whose parameters tend
to some `p₀ ∈ C`, and the bubble at a bubbling point `z` is holomorphic for the structure
`J_{p₀}(z, ·)` frozen at the limit parameter and the bubbling point, with area between a quantum
`κ p₀ z > 0` and the mass `m z`. For this the structures are asked to be tame, and uniformly tame
with the Hamiltonian vector fields bounded over compact sets, on the whole open set `W` of
parameters and domain points on which the data are given, rather than only on `C × S`: the
rescaling at a bubbling point reads the data on a neighbourhood of `(p₀, z)`, which meets
parameters outside `C`. Since `W` is any open set containing `C × S` on which the data are `C²`,
this asks only that the conditions hold near `C × S`. The theorem for data that do not depend on
the parameter is the case of the window `C = {0}`.

The quanta and the bubbles come from the bubble at an energy concentration point of a family
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`,
in the same namespace), applied at the limit parameter and each bubbling point; the quantum of
`(p₀, z)` depends only on the frozen structure `J_{p₀}(z, ·)`. The upper bound by the mass is
`TauCeti.le_ofReal_of_tendsto_setIntegral_ball`.

The bubbles are planes. Extending them to spheres of `M` needs the removal of their singularity
at infinity for manifold targets, which is not proved here, and neither is the breaking of Floer
cylinders off the ends.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`: for a
  family of Floer pairs of pants with a recentred output end, every bubbling point of the limit
  carries a bubble for the structure frozen at the limit parameter, of area at most its mass.
* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical`: the same
  for Floer data that do not depend on a parameter, cylindrical in the fixed end charts.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for families of Floer pairs of pants in a closed manifold, with a
bubble at every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
and let `K_p` and `J_p(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real
coordinates, depending on a parameter `p` of a finite-dimensional normed space `P`, under the
hypotheses of the energy theorem for families with a recentred output end
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered`)
for a compact window `C` of parameters: read in the chart at every point of `M`, the structures and
the Hamiltonian vector fields of `K_p` are `C²` on `W × (chart target)` for an open
`W ⊇ C × S`; the data are cylindrical on the two input ends and on the output end recentred at
`a(p)`, with end data independent of `p`; and `e : M → F` is an injective `C¹` map into a normed
space, such as the Whitney embedding. Let moreover `J_p(z, x)` be tamed by `ω` for `(p, z) ∈ W`,
with the structures uniformly tame and the Hamiltonian vector fields bounded with respect to `e`
over every compact subset of `W`, and let every frozen structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be
a smooth almost complex structure. There are a threshold `δ > 0` and quanta `κ p z > 0` with the
following property. Let `uₖ` be smooth solutions of `(du - X_{K_{pₖ}})^{0,1} = 0` on `S` for
`J_{pₖ}(z, u)`, with `pₖ ∈ C`, integrable energy density and Floer energy at most `E` over `S`.
Then there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set
`Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and masses `m` such that, along `φ`, the conclusions of the
energy theorem hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation for the limit datum `K_{p₀}`, `J_{p₀}` on `S \ Z`, with integrable
  energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the structure
`J_{p₀}(z, ·)` frozen at the limit parameter and the bubbling point, such that the rescaled maps
`y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ p₀ z` and the mass `m z` lost at `z`. -/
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
    (hJc : ∀ L, IsCompact L → L ⊆ W → ∃ c > 0, ∀ q ∈ L, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ L, IsCompact L → L ⊆ W → ∃ B, ∀ q ∈ L, ∀ x,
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
    ∃ δ > 0, ∃ κ : P → ℝ × ℝ → ℝ, (∀ p z, 0 < κ p z) ∧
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
          ENNReal.ofReal (κ p₀ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  have hCD {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDS : D ⊆ S) : IsCompact (C ×ˢ D) ∧ C ×ˢ D ⊆ W :=
    ⟨hC.prod hD, (prod_mono subset_rfl hDS).trans hCW⟩
  -- The energy theorem for the family, whose hypotheses on `C × S` follow from those on `W`.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_recentered
      hW hC hCW hJ hXs hXt (fun p hp z hz ↦ hJt (p, z) (hCW ⟨hp, hz⟩))
      (fun D hD hDS ↦ (hJc _ (hCD hD hDS).1 (hCD hD hDS).2).imp fun _ h ↦
        ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      (fun D hD hDS ↦ (hB _ (hCD hD hDS).1 (hCD hD hDS).2).imp fun _ h p hp z hz ↦
        h (p, z) ⟨hp, hz⟩)
      ha hKH hKH' hH hHs hJe hJe' he he_inj
  -- The quanta and the bubbles at energy concentration points of the family.
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
      hW (fun α ↦ (hJ α).of_le one_le_two) (fun α ↦ (hXs α).of_le one_le_two)
      (fun α ↦ (hXt α).of_le one_le_two) hJt hJc hB he he_inj
  refine ⟨δ, hδ, κ, hκ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := hacc hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun z hz ↦ ?_⟩
  have hzS : z ∈ S := hZ hz
  -- Energy at least `δ` concentrates at `z`, so `z` carries a bubble.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (hCW ⟨hp₀, hzS⟩) (hJ₀ p₀ hp₀ z hzS) hS hzS hδ hpφ (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (hconc z hz)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hS Z.finite_toSet hzS
  exact le_ofReal_of_tendsto_setIntegral_ball hS hzS hr₀ (hint_v.mono_set hr₀S)
    (fun n ↦ hint _) (fun n y hy ↦ floerEnergyDensity_nonneg hω
      (hJt (p (φ (ψ n)), y) (hCW ⟨hpC _, hy⟩) _) (hfl (φ (ψ n)) y hy))
    ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

/-- **Gromov–Floer compactness for Floer pairs of pants in a closed manifold, with a bubble at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K`
and `J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real coordinates, under
the hypotheses of the energy theorem for the limit
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`,
for a family that does not depend on its parameter): `J` is tamed by `ω` over `S`; read in the
chart at every point of `M`, the structures and the Hamiltonian vector fields of `K` are `C²` on
`S × (chart target)`; the data are cylindrical on the three ends; and `e : M → F` is an injective
`C¹` map into a normed space, such as the Whitney embedding, for which the structures are uniformly
tame and the Hamiltonian vector fields bounded over compact subsets of `S`. Let moreover every
frozen structure `J(z, ·)`, `z ∈ S`, be a smooth almost complex structure. There are a threshold
`δ > 0` and quanta `κ z > 0` for `z ∈ S` with the following property. Let `uₖ` be smooth solutions
of `(du - X_K)^{0,1} = 0` on `S` for `J(z, u)`, with integrable energy density and Floer energy at
most `E` over `S`. Then there are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ E`, a map
`v` and masses `m` such that, along `φ`, the conclusions of the energy theorem hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` on `S \ Z`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation on `S \ Z`, with integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass
`m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {T₀ : ℝ} (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z ∈ thricePuncturedSphereReal, 0 < κ z) ∧
      ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The family over `ℝ` that does not depend on its parameter, on the window `{0}`, with an output
  -- end that is not recentred.
  have hT (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ S) ×ˢ (extChartAt I α).target) (S ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hsnd {L : Set (ℝ × (ℝ × ℝ))} (hL : IsCompact L) (hLS : L ⊆ univ ×ˢ S) :
      IsCompact (Prod.snd '' L) ∧ Prod.snd '' L ⊆ S :=
    ⟨hL.image continuous_snd, image_subset_iff.2 fun q hq ↦ (hLS hq).2⟩
  obtain ⟨δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered hω
      (K := fun _ : ℝ ↦ K) (J := fun _ : ℝ ↦ J) (W := univ ×ˢ S) (C := {0}) (a := fun _ ↦ 0)
      (isOpen_univ.prod hS) isCompact_singleton (prod_mono (subset_univ _) subset_rfl)
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hT α))
      (fun q hq ↦ hJt q.2 hq.2) (fun _ _ ↦ hJ₀)
      (fun L hL hLS ↦ (hJc _ (hsnd hL hLS).1 (hsnd hL hLS).2).imp fun _ h ↦
        ⟨h.1, fun q hq ↦ h.2 q.2 (mem_image_of_mem _ hq)⟩)
      (fun L hL hLS ↦ (hB _ (hsnd hL hLS).1 (hsnd hL hLS).2).imp fun _ h q hq ↦
        h q.2 (mem_image_of_mem _ hq))
      continuousOn_const (fun _ _ q _ ↦ hKH q)
      (fun _ _ ↦ Puncture.eq_smul_endAngularForm_inf_add_zero (hKH .inf)) hH hHs
      (fun _ _ q _ ↦ hJe q) (fun _ _ ↦ Puncture.eq_of_endChart_inf_add_zero (hJe .inf)) he he_inj
  refine ⟨δ, hδ, κ 0, fun z _ ↦ hκ 0 z, fun u E hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, -, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE, hbub⟩ := hacc (p := fun _ ↦ 0) (fun _ ↦ rfl) hu hfl hint hE
  obtain rfl : p₀ = 0 := hp₀
  exact ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hbub⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
