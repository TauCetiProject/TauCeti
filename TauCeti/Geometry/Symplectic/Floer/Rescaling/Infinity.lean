/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration

/-!
# Gromov compactness with bubbles at the point at infinity

A domain of Floer theory such as the three-pole sphere of the comparison between the pair-of-pants
product and the quantum product is a Riemann sphere `ℂ ∪ {∞}`, and its maps are written in the
plane chart `ℂ ≅ ℝ × ℝ`. Near `∞` the data of such problems are usually standard: there is no
Hamiltonian perturbation and the almost complex structure is a fixed `J₀`, so the solutions are
`J₀`-holomorphic there. In a closed manifold `M`, a sequence of such maps `uₖ` with bounded area
near `∞` has a subsequence whose expressions `wₖ` in the chart `y ↦ y⁻¹` at `∞`, filled at the pole
with the limits of the `uₖ` at `∞`, converge off finitely many bubbling points
(`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_update_inv`,
in the namespace `TauCeti.SmoothTwoForm`). This file completes that statement with the regularity
of the limit, the energy lost at the bubbling points, and a bubble at each of them, the point `∞`
itself included.

* **The filled maps.** Each `uₖ` has a limit `qₖ` at `∞`, and its expression `y ↦ uₖ(y⁻¹)` in the
  chart at `∞`, filled with `qₖ` at the pole, is smooth and `J₀`-holomorphic on the disc
  `‖y‖ < T⁻¹` (`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`). Its area
  over an open set `Ω` of that disc is at most the area of `uₖ` outside the disc of radius `T`
  (`IsNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv`).
* **Compactness with bubbles.** For zero perturbation the Floer energy density is the area density
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_zero`), and the equation of the filled maps is the
  unperturbed equation of the fixed structure `J₀` on the compact disc `‖y‖ ≤ T⁻¹`. Gromov–Floer
  compactness in a manifold with a bubble at every bubbling point (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo`) therefore
  applies to the filled maps on `Ω`, with no condition on where they take their values.

The conclusion (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_update_inv`)
is that, along a subsequence, the filled maps converge in `C¹` off a finite set `Z ⊆ Ω` to a
`J₀`-holomorphic map `v` of finite area; that every point of `Z` carries a mass, the area lost
there, of at least a threshold `δ`; that the area of `v` and the masses together are at most the
bound on the areas of the `uₖ` near `∞`; and that every point of `Z` carries a bubble, a
nonconstant `J₀`-holomorphic plane of area between a quantum and the mass. The pole `0` of the
chart, which is the point `∞`, is treated like any other point of `Ω`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 4.2 (removal of
  singularities).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

/-- **Gromov compactness at infinity in a closed manifold, with a bubble at every bubbling
point.** Let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth almost complex
structure `J₀`, let `e : M → F` be injective and differentiable, such as the Whitney embedding of
`M`, with `J₀` uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J₀ v)` with `c > 0`, and let
`T` be real. There are a threshold `δ > 0` and quanta `κ z > 0` with the following property. Let
`uₖ` be `C¹` and `J₀`-holomorphic at every point `z` with `‖z‖ > T`, in complex coordinates, with
integrable area density `ω(∂ₛuₖ, ∂ₜuₖ)` on that exterior and area there at most `E`. Then each `uₖ`
has a limit `qₖ ∈ M` at infinity, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at infinity,
filled with `qₖ` at `0`, is smooth on the disc `‖y‖ < T⁻¹`. For every open set `Ω` of that disc
there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` on `Ω \ Z`, and the `wₖ` converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` is `J₀`-holomorphic on `Ω \ Z`, with integrable area density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the area of `w_{φ n}` over
  the disc `B_ε(z)` converges to `m z` plus the area of `v` over the punctured disc;
* the area of `v` over `Ω \ Z` and the masses together are at most `E`;
* every point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`,
  scales `εₙ > 0` with `εₙ → 0` and a smooth `J₀`-holomorphic plane `b`, such that the rescaled maps
  `y ↦ w_{φ (ψ n)}(cₙ + εₙ y)` converge to `b` locally uniformly through `e`, and the area of `b`
  lies between `κ z` and the mass `m z` lost at `z`.

The point `0` of `Ω`, the point at infinity, is treated like any other. -/
theorem
    IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_update_inv
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) (T : ℝ) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, IsOpen Ω →
      Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹ →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ)) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (u k z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ)) →
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
        (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ E) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k)
          (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹)) ∧
        ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
          ↑Z ⊆ Ω ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
            (SmoothBundleForm.eval₂ ω (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ ω (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
          (∀ z ∈ Z, δ ≤ m z) ∧
          (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              (SmoothBundleForm.eval₂ ω (w (φ n) y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ ω (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
          (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ ω (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ E ∧
          ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : ℝ × ℝ → M), StrictMono ψ ∧
            (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
            TendstoLocallyUniformly (fun n y ↦ e (w (φ (ψ n)) (c' n + ε n • y))) (e ∘ b) atTop ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) b ∧
            (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag =
              J₀.almostComplexStructureAt (b y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)) ∧
            ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ∧
            ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- Compactness with bubbles for the unperturbed equation of `J₀` on the closed disc of radius
  -- `T⁻¹` of the chart at infinity.
  have hD : IsCompact (equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) T⁻¹) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, κ, hκ, hbub⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
      (K := univ) (B := 0) isOpen_univ (subset_univ _) hD isCompact_univ
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_const J₀ α)
      (fun α _ ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
      (fun α _ ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun _ _ x ↦ hJ₀ x)
      (fun x _ ↦ he x) he_inj.injOn hc (fun _ _ x _ v ↦ hJc x v)
      (fun _ _ x _ ↦ norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x)
      (fun _ _ x _ ↦ norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x)
      fun _ _ ↦ ⟨J₀, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩
  refine ⟨δ, hδ, κ, hκ, fun Ω u E hΩ hΩT hu hhol hint hE ↦ ?_⟩
  -- Each `uₖ` extends across infinity: its filled expression `wₖ` in the chart at infinity is
  -- smooth and `J₀`-holomorphic on the disc, with area over `Ω` at most `E`.
  choose q hlim hw hhw using fun k ↦
    hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀ hJ₀ he he_inj hc hJc
      (hu k) (hhol k) (hint k)
  set w : ℕ → ℝ × ℝ → M := fun k ↦ update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)
  have hSo : IsOpen (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous
  have hwE (k : ℕ) := hω.integrableOn_and_setIntegral_le_of_eq_comp_inv hJ₀ hΩ hΩT
    (fun z hz ↦ ((hu k).contMDiffAt (hSo.mem_nhds hz)).mdifferentiableAt one_ne_zero) (hhol k)
    (hint k) (w := w k) fun y _ hy ↦ update_of_ne hy _ _
  -- For zero perturbation the Floer energy density is the area density.
  have hρ (f : ℝ × ℝ → M) : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) f =
      fun y ↦ SmoothBundleForm.eval₂ ω (f y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f y stdComplexLineImag) :=
    funext (floerEnergyDensity_zero ω f)
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, -, hconv, hpt, hdconv, hvfl, -, hint_v, hδm, hm, hmE,
    hb⟩ := hbub hΩ (hΩT.trans (preimage_mono ball_subset_closedBall))
      (fun k ↦ (hw k).mono hΩT) (fun _ ↦ mapsTo_univ _ _) (fun k y hy ↦ hhw k y (hΩT hy))
      (fun k ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        (((hw k).mono hΩT).of_le (by simp))
        (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)
        (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn))
      (fun k ↦ by simpa only [hρ] using (hwE k).1)
      (fun k ↦ by simpa only [hρ] using (hwE k).2.trans (hE k))
  simp only [hρ] at hconc hint_v hm hmE
  refine ⟨q, w, hlim, fun k ↦ rfl, hw, φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl, hint_v, hδm, hm, hmE, fun z hz ↦ ?_⟩
  obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hbs, -, hbhol, hκb, hbm⟩ := hb z hz
  exact ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hbs, hbhol, hκb, hbm⟩

end TauCeti.SmoothTwoForm
