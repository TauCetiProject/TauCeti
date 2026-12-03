/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Infinity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`. In a
closed manifold `M`, smooth solutions `uₖ` for parameters `Rₖ` in a compact window `C ⊆ [0, ∞)`, of
bounded symplectic area, have a subsequence whose parameters converge to some `R₀ ∈ C`, converging
in `C¹` on the plane chart `ℝ × ℝ ≅ ℂ` off a finite set `Z` of bubbling points to a solution `v`
for the limit parameter, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the
namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`).

This file proves that each bubbling point carries a bubble (in the same namespace,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_univ`): along a
further subsequence, the solutions rescaled at points `cₙ → z` by factors `εₙ → 0` converge to a
smooth plane `w : ℝ × ℝ → M`, holomorphic for the structure `J_{R₀}(z, ·)` frozen at the limit
parameter and the bubbling point, whose area `∫ σ(∂ₛw, ∂ₜw)` lies between a quantum
`κ(R₀, z) > 0`, fixed with the data before the sequence, and the mass `m z`. The poles `0` and `1`
are treated like any other point of the plane chart.

The quanta and the bubbles come from the bubble at an energy concentration point of a family (in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`), applied
on a compact neighbourhood of `(R₀, z)` in the space `ℝ × (ℝ × ℝ)` of parameters and points of the
plane chart. That theorem reads the data over the whole neighbourhood, so it needs
the constants of the family over every compact set of pairs `(R, z)`, including parameters outside
`C`. The structures `J_R(z, ·)` are uniformly tame on every compact set of pairs (in the namespace
`TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact`), and the Hamiltonian
vector fields are bounded there (in the same namespace,
`exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le`).
The upper bound of the area by the mass is `TauCeti.le_ofReal_of_tendsto_setIntegral_ball`.

**The pole `∞`.** The pole `∞` is not a point of the plane chart. It is the pole `0` of the chart
`y ↦ y⁻¹` at `∞`, near which the data of the family are standard: outside a disc whose radius
depends only on the window `C`, the perturbation `K_R` vanishes and `J_R` is the base structure
`J₀`, so every solution is `J₀`-holomorphic there, with area there at most `A + 2 (B₀ + B₁ + B_∞)`
(in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison`). Gromov compactness at
infinity with bubbles (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_update_inv`)
then applies to the expressions `wₖ(y) = uₖ(y⁻¹)` of the solutions in that chart, filled at the pole
with the limits of the `uₖ` at `∞` (in the namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv`):
along a subsequence they converge in `C¹` off a finite set `Z` of the disc to a `J₀`-holomorphic
map of finite area, every point of `Z` carries a mass at least `δ`, the area of the limit and the
masses together are at most `A + 2 (B₀ + B₁ + B_∞)`, and every point of `Z` carries a bubble, a
`J₀`-holomorphic plane of area between a quantum and the mass. The pole itself may be a bubbling
point. The uniform tameness of `J₀` with respect to `e` comes from the compactness of `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`).

The bubbles are planes. They extend to spheres of `M` by the removal of their singularity at
infinity (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`) under three conditions: `M` is closed,
the frozen structure is tamed by `ω` at every point of `M`, and it is uniformly tame with respect
to an injective differentiable map `e` on all of `M`. The long-neck end `R → ∞` is not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for the capped comparison family, with a bubble at every bubbling
point.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀`, let the end structures `J q t` be tamed by `σ`, of period one in `t` and jointly
`C²` on `ℝ × M`, and let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`. Take the data
`K_R` and the structures `J_R` of the capped comparison family. Let `e : M → F` be an injective `C¹`
map into a normed space, such as the Whitney embedding, and fix a compact window `C ⊆ [0, ∞)` of
parameters. There are a threshold `δ > 0` and quanta `κ(R, z) > 0` with the following property.
Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the
Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`,
integrable energy density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then there are a
subsequence `φ`, a limit `R₀ ∈ C` of the parameters `R_{φ n}`, a finite set `Z`, a map `v` and
masses `m` such that, along `φ`, the conclusions of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`
hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{R₀}})^{0,1} = 0` off `Z` for `J_{R₀}(z, v)`, with
  integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` off `Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;

and moreover every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen
structure `J_{R₀}(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area `∫ σ(∂ₛw, ∂ₜw)` of `w` lies between `κ(R₀, z)` and the
mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ δ > 0, ∃ κ : ℝ × (ℝ × ℝ) → ℝ, (∀ q, 0 < κ q) ∧
      ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in (↑Z)ᶜ, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.cappedComparisonAlmostComplex J hJ R₀
              (equivRealProdCLM.symm z)).almostComplexStructureAt (w y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ (R₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  have hω := h₀.isNondegenerate
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ
      h₀ J hJ hJp hJs hH hHs hB he he_inj hC hC₀
  -- The radii and quanta at every pair `(R, z)`: the data are `C²` in the charts of `M` on the
  -- whole space of pairs, tamed everywhere, and uniformly tame with bounded Hamiltonian vector
  -- fields over its compact subsets.
  have hX (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α).of_le
      one_le_two
  have hloc (q : ℝ × (ℝ × ℝ)) :=
    hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      isOpen_univ (fun α ↦ (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J
        hJ hJp hJs α).of_le one_le_two) (hX 1) (hX Complex.I)
      (fun q _ x ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ x)
      (fun D hD _ ↦ exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact h₀ J
        hJ hJp hJs hD he)
      (fun D hD _ ↦ exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le hω hH
        hHs hD he) he he_inj (p₀ := q.1) (z₀ := q.2) (mem_univ _)
      (J₀ := h₀.cappedComparisonAlmostComplex J hJ q.1 (equivRealProdCLM.symm q.2))
      fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v
  choose r hr _ κ hκ hbub using hloc
  refine ⟨δ, hδ, κ, hκ, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, m, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hRC hu hfl hint hcurv harea
  refine ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, m, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmE,
    fun z hz ↦ ?_⟩
  have hρ0 (n : ℕ) (y : ℝ × ℝ) (_ : y ∈ univ) := floerEnergyDensity_nonneg hω
    (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl n y)
  -- Energy at least `δ` concentrates at `z` within the disc of radius `r (R₀, z)`, so `z` carries
  -- a bubble for the structure frozen at `(R₀, z)`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (R₀, z) (p := fun n ↦ R (φ n)) (u := fun n ↦ u (φ n)) hRφ hδ
      (fun n ↦ (hu (φ n)).contMDiffOn) (fun n y _ ↦ hfl (φ n) y)
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball
        (mem_ball_self (hr _)) (subset_univ _) (fun n ↦ (hint (φ n)).integrableOn)
        (fun n ↦ hρ0 (φ n)) (by simpa only [inter_univ] using hconc z hz))
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff isOpen_univ Z.finite_toSet
      (mem_univ z)
  exact le_ofReal_of_tendsto_setIntegral_ball isOpen_univ (mem_univ z) hr₀
    (hint_v.mono_set (hr₀S.trans (compl_eq_univ_sdiff _).ge))
    (fun n ↦ (hint _).integrableOn) (fun n ↦ hρ0 _)
    ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

open TauCeti.Complex (realChart) in
/-- **Gromov compactness for the capped comparison family at the pole `∞`, with a bubble at every
bubbling point.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost
complex structure `J₀`, let the end structures `J q t` be tamed by `σ`, and let `H_q` be period-one
`C¹` Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped
comparison family. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding, and fix a compact window `C ⊆ [0, ∞)` of parameters. There are a radius
`ρ > 0`, a threshold `δ > 0` and quanta `κ y > 0` with the following property. Let `uₖ` be `C¹`
maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable energy
density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then each `uₖ` has a limit
`qₖ ∈ M` at the pole `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`, filled with
`qₖ` at `0`, is smooth on the disc `‖y‖ < ρ`. For every open set `Ω` of that disc there are a
subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` on `Ω \ Z`, and the `wₖ` converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` is `J₀`-holomorphic on `Ω \ Z`, with integrable area density there;
* every point `y ∈ Z` carries a mass `m y ≥ δ`, the limit of the areas of small discs about `y`
  minus the area of `v` on the punctured disc, and the area of `v` over `Ω \ Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;
* every point `y ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → y`,
  scales `εₙ > 0` with `εₙ → 0` and a smooth `J₀`-holomorphic plane `b`, such that the rescaled
  maps `y' ↦ w_{φ (ψ n)}(cₙ + εₙ y')` converge to `b` locally uniformly through `e`, and the area
  `∫ σ(∂ₛb, ∂ₜb)` of `b` lies between `κ y` and the mass `m y` lost at `y`.

The pole `0` of the chart, which is the pole `∞` of the three-pole sphere, is treated like any
other point of `Ω`. -/
theorem
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ y, 0 < κ y) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k)
          (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
          ↑Z ⊆ Ω ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
            (SmoothBundleForm.eval₂ σ (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
          (∀ z ∈ Z, δ ≤ m z) ∧
          (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              (SmoothBundleForm.eval₂ σ (w (φ n) y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ σ (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
          (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ σ (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤
            A + 2 * ∑ q, B q ∧
          ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : ℝ × ℝ → M), StrictMono ψ ∧
            (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
            TendstoLocallyUniformly (fun n y ↦ e (w (φ (ψ n)) (c' n + ε n • y))) (e ∘ b) atTop ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) b ∧
            (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag =
              J₀.almostComplexStructureAt (b y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)) ∧
            ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ∧
            ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  have hω := h₀.isNondegenerate
  -- On the closed manifold `M`, the base structure `J₀` is uniformly tame with respect to `e`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (D := ({0} : Set (ℝ × ℝ)))
    (J := fun _ ↦ J₀.almostComplexStructureAt) isCompact_singleton isCompact_univ
    (fun α _ ↦ (contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ x _ ↦ (h₀.compatibleAt x).tames) he
  -- Outside the disc of radius `T` every solution is `J₀`-holomorphic, with area there at most
  -- `A + 2 (B₀ + B₁ + B_∞)`.
  obtain ⟨T, hT, hstd⟩ :=
    hω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, κ, hκ, hinf⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_update_inv J₀
      (fun x ↦ (h₀.compatibleAt x).tames) (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hc
      (fun x v ↦ hJc 0 rfl x (mem_univ x) v) T
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ, κ, hκ, fun Ω R u A hΩ hΩρ hRC hu hfl hint hcurv harea ↦ ?_⟩
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hint k) (hcurv k) (harea k)
  exact hinf hΩ hΩρ (fun k ↦ (hu k).contMDiffOn) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1)
    (fun k ↦ (h k).2.2)

end TauCeti.SmoothTwoForm.Compatible
