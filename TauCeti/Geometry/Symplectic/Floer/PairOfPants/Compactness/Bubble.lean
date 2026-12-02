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
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold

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

The quanta and the bubbles come from the bubble at an energy concentration point, applied on a
closed disc about each point of the open domain `S`
(`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`, in the same namespace).
The pair of pants is not compact, but each such disc is, so the structures are uniformly tame and
the Hamiltonian vector fields bounded there; the quantum of the disc about `z` depends only on the
frozen structure `J(z, ·)`. The upper bound by the mass is
`le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball`, in the same namespace.

On a truncation `S_R` of the pair of pants, which is compact, the bubble at an energy concentration
point applies directly, with the quanta fixed on `S_R`: every point of an open `Ω ⊆ S_R` at which
energy concentrates along Floer pairs of pants on `Ω` carries a bubble whose area is at most the
mass lost there (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation`, in
the same namespace). It serves the pieces of the long-neck ends, on which only a truncation is
fixed.

The bubbles are planes. Extending them to spheres of `M` needs the removal of their singularity
at infinity for manifold targets, which is not proved here, and neither is the breaking of Floer
cylinders off the ends.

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

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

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
  -- The energy theorem, for the family over `ℝ` that does not depend on its parameter.
  have hT (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ S) ×ˢ (extChartAt I α).target) (S ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω (K := fun _ : ℝ ↦ K) (J := fun _ : ℝ ↦ J) (W := univ ×ˢ S) (C := {0})
      (isOpen_univ.prod hS) isCompact_singleton (prod_mono (subset_univ _) subset_rfl)
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hT α))
      (fun _ _ ↦ hJt) (fun D hD hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
      (fun D hD hDS ↦ (hB D hD hDS).imp fun _ h _ _ ↦ h) (fun _ _ ↦ hKH) hH hHs
      (fun _ _ ↦ hJe) he he_inj
  -- The quanta and the bubbles on closed discs about the points of `S`.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨r, κ, hrκ⟩ := hω.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration hS
    (fun α ↦ (hJ α).of_le one_le_two) (fun α ↦ (hXs α).of_le one_le_two)
    (fun α ↦ (hXt α).of_le one_le_two) hJt hJ₀ hJc hB he he_inj
  refine ⟨δ, hδ, κ, fun z hz ↦ (hrκ z hz).2.2.1, fun u E hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, -, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v,
    hδm, hm, hmE⟩ := hacc (p := fun _ ↦ 0) (fun _ ↦ rfl) hu hfl hint hE
  refine ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun z hz ↦ ?_⟩
  have hzS : z ∈ S := hZ hz
  obtain ⟨hr0, hrS, -, hbub⟩ := hrκ z hzS
  have hballS : ball z (r z) ⊆ S := ball_subset_closedBall.trans hrS
  have hρ0 (n : ℕ) : ∀ y ∈ S, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) y := fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt y hy _) (hfl n y hy)
  -- Energy at least `δ` concentrates at `z` within the disc of radius `r z`, so `z` carries a
  -- bubble.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub hδ (fun n ↦ (hu (φ n)).mono hballS) (fun n y hy ↦ hfl (φ n) y (hballS hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball (mem_ball_self hr0)
        hballS (fun n ↦ hint (φ n)) (fun n ↦ hρ0 (φ n)) (hconc z hz))
  -- The area of the bubble is at most the mass lost at `z`.
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw,
    le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball hω hS hzS hint_v hJt
      (fun n ↦ hint _) (fun n ↦ hfl _) ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle⟩

/-- **Bubbles of Floer pairs of pants on a truncation.** Let `J` be structures over the pair of
pants, `C¹` read in the chart at every point of the closed manifold `M`, which over the truncation
`S_R` are tamed by `ω`, uniformly tame with respect to an injective differentiable map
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
`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_le_of_concentration` on `S_R`,
where the Hamiltonian vector fields of the pair-of-pants perturbation are `C¹` in the charts. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r))) (R : ℝ)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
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
  -- On the truncation the structures and the Hamiltonian vector fields are `C¹` in the charts.
  have hT (α : M) : (equivRealProdCLM.symm ⁻¹' truncation R) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target :=
    prod_mono (preimage_truncation_subset_thricePuncturedSphereReal R) subset_rfl
  have hX (w : ℂ) (α : M) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs w α).of_le
      one_le_two).mono (hT α)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_le_of_concentration
      (K := univ) isCompact_univ (fun x _ ↦ he x) he_inj.injOn (fun α _ ↦ (hJ α).mono (hT α))
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α) hJt hc (fun z hz x _ v ↦ hJc z hz x v)
      (fun z hz x _ ↦ (hB z hz x).1) (fun z hz x _ ↦ (hB z hz x).2) hJ₀
  refine ⟨κ, hκ, fun Ω u Z v z δ m hΩ hΩT hz hδ hu hfl hconc hint hm ↦ ?_⟩
  -- The energy densities of the solutions are continuous on `Ω`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩT hz hδ hu (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hu n).of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩT subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩT subset_rfl)))
      hfl hconc hint hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
