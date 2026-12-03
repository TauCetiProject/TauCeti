/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped

/-!
# The pole `∞` of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`. In a
closed manifold `M`, solutions for parameters in a compact window `C ⊆ [0, ∞)`, of bounded
symplectic area, converge in `C¹` on the plane chart `ℝ × ℝ ≅ ℂ` off finitely many bubbling
points, each of which carries a mass and a bubble (in the namespace
`TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_univ`). The pole
`∞` is not a point of the plane chart. This file treats it, in the chart `y ↦ y⁻¹` at `∞`.

Over the window `C` the data are standard beyond some radius `T`: the perturbation vanishes and
the structure is the base structure `J₀`, so every solution is `J₀`-holomorphic there, with area
there at most `A + 2 (B₀ + B₁ + B_∞)` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison`). Each solution `uₖ` then
has a limit `qₖ` at `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`, filled with
`qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc `‖y‖ < T⁻¹`. Along a subsequence the `wₖ`
converge in `C¹` on an open set `Ω` of that disc off a finite set `Z` of bubbling points, every
point of `Z` carries a mass, the area lost there, and a bubble: a smooth `J₀`-holomorphic plane
whose area lies between a quantum fixed before the sequence and the mass
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv`, in
the namespace `TauCeti.SmoothTwoForm.Compatible`). This is the analysis at `∞` for maps that are
`J₀`-holomorphic near `∞`
(`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv`, in the
namespace `TauCeti.SmoothTwoForm`), applied to the family. The pole `∞` itself is the point `0` of
the chart, so it is either a point of convergence or a bubbling point carrying a bubble. Applied to
the subsequence given by the theorem on the plane chart, this covers the whole three-pole sphere;
the points `y ≠ 0` of the chart at `∞` are points `y⁻¹` of the plane chart.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off at the points where energy
  concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Bubbles at the pole `∞` of the capped comparison family in a closed manifold.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let the
end structures `J q t` be tamed by `σ`, and let `H_q` be period-one `C¹` Hamiltonians with
`|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped comparison family. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding, and fix a
compact window `C ⊆ [0, ∞)` of parameters. There are a radius `ρ > 0`, a threshold `δ > 0` and
quanta `κ z > 0` with the following property. Let `uₖ` be `C¹` maps of the plane chart
`ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable energy
density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then each `uₖ` has a limit `qₖ`
at the pole `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`, filled with `qₖ` at
`0`, is smooth and `J₀`-holomorphic on the disc `‖y‖ < ρ`. For every open set `Ω` of that disc
there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` and `J₀`-holomorphic on `Ω \ Z`, with integrable area density there, and the `wₖ`
  converge to `v` on `Ω \ Z`, locally uniformly after applying `e`, pointwise in `M`, and in `C¹`
  in every chart of `M`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, and the area of `v` over `Ω \ Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;
* every point `z ∈ Z` carries a bubble: along a further subsequence the maps `wₖ` rescaled at
  points `cₙ → z` by factors `εₙ → 0` converge to a smooth `J₀`-holomorphic plane, whose area lies
  between `κ z` and the mass `m z`.

The pole `∞` is the point `0` of the chart: if it lies in `Ω`, it is a point of `C¹` convergence
or a bubbling point carrying a bubble. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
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
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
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
  obtain ⟨T, hT, hstd⟩ :=
    hω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, κ, hκ, hinf⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv J₀
      (fun x ↦ (h₀.compatibleAt x).tames) he he_inj T
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ, κ, hκ, fun Ω R u A hΩ hΩρ hRC hu hfl hint hcurv harea ↦ ?_⟩
  -- Outside the disc of radius `T` every solution is `J₀`-holomorphic, with area at most
  -- `A + 2 (B₀ + B₁ + B_∞)`.
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hint k) (hcurv k) (harea k)
  exact hinf hΩ hΩρ (fun k ↦ (hu k).contMDiffOn) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1)
    fun k ↦ (h k).2.2

end TauCeti.SmoothTwoForm.Compatible
