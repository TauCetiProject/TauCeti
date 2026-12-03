/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.MeasureTheory.Integral.EnergyConcentration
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

The quanta and the bubbles come from the bubble at an energy concentration point of a family,
applied on a compact neighbourhood of `(p₀, z)` in `W` on which the structures are uniformly tame
and the Hamiltonian vector fields bounded
(`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`, in the
same namespace); the quantum at `(p, z)` depends only on the frozen structure `J_p(z, ·)`. The
upper bound by the mass is `TauCeti.le_ofReal_of_tendsto_setIntegral_ball`.

The bubbles are planes. They extend to spheres of `M` by the removal of their singularity at
infinity (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`) under three conditions: `M` is closed,
the frozen structure is tamed by `ω` at every point of `M`, and it is uniformly tame with respect
to an injective differentiable map `e` on all of `M`. The breaking of Floer cylinders off the ends
is not proved here.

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
  classical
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
  -- The radii and quanta at the points of `C × S`, on neighbourhoods inside `W ∩ (P × S)`, where
  -- the Floer equation holds.
  have hsub (α : M) := prod_mono (inter_subset_left (s := W) (t := univ ×ˢ S)) (subset_refl
    (extChartAt I α).target)
  have hloc (q : P × (ℝ × ℝ)) (hq : q.1 ∈ C ∧ q.2 ∈ S) :=
    hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
      (J := J) (Ks := fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I)
      (hW.inter (isOpen_univ.prod hS)) (fun α ↦ ((hJ α).of_le one_le_two).mono (hsub α))
      (fun α ↦ ((hXs α).of_le one_le_two).mono (hsub α))
      (fun α ↦ ((hXt α).of_le one_le_two).mono (hsub α)) (fun q hq ↦ hJt q hq.1)
      (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left))
      (fun D hD hDW ↦ hB D hD (hDW.trans inter_subset_left)) he he_inj
      (p₀ := q.1) (z₀ := q.2) ⟨hCW hq, mem_univ _, hq.2⟩ (hJ₀ q.1 hq.1 q.2 hq.2).choose_spec
  choose r hr hrW κ hκ hbub using hloc
  refine ⟨δ, hδ, fun q ↦ if h : q.1 ∈ C ∧ q.2 ∈ S then κ q h else 1,
    fun p hp z hz ↦ by simpa [hp, hz] using hκ (p, z) ⟨hp, hz⟩,
    fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := hacc hpC hu hfl hint hE
  refine ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun z hz ↦ ?_⟩
  have hq : (p₀, z).1 ∈ C ∧ (p₀, z).2 ∈ S := ⟨hp₀, hZ hz⟩
  have hballS : ball z (r (p₀, z) hq) ⊆ S := fun y hy ↦
    (hrW _ hq (mk_mem_prod (mem_closedBall_self (hr _ hq).le) (ball_subset_closedBall hy))).2.2
  have hρ0 (n : ℕ) : ∀ y ∈ S, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) y := fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt (p n, y) (hCW ⟨hpC n, hy⟩) _) (hfl n y hy)
  -- Energy at least `δ` concentrates at `z` within the disc of radius `r (p₀, z)`, so `z` carries
  -- a bubble for the structure frozen at `(p₀, z)`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (p₀, z) hq (p := fun n ↦ p (φ n)) (u := fun n ↦ u (φ n)) hpφ hδ
      (fun n ↦ (hu (φ n)).mono hballS) (fun n y hy ↦ hfl (φ n) y (hballS hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball
        (mem_ball_self (hr _ hq)) hballS (fun n ↦ hint (φ n)) (fun n ↦ hρ0 (φ n)) (hconc z hz))
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol,
    by simpa [hq.1, hq.2] using hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hS Z.finite_toSet (hZ hz)
  exact le_ofReal_of_tendsto_setIntegral_ball hS (hZ hz) hr₀ (hint_v.mono_set hr₀S)
    (fun n ↦ hint _) (fun n ↦ hρ0 _) ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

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

end TauCeti.SmoothTwoForm.IsNondegenerate
