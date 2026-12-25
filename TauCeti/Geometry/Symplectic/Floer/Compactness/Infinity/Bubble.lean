/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Bubbles at the point at infinity

A domain of Floer theory such as the three-pole sphere of the comparison between the
pair-of-pants product and the quantum product is a Riemann sphere `ℂ ∪ {∞}`, with its maps
written in the plane chart `ℂ ≅ ℝ × ℝ`. Near `∞` the data of such problems are standard: there
is no Hamiltonian perturbation and the almost complex structure is a fixed `J₀`, so the solutions
are `J₀`-holomorphic outside a disc of some radius `T`. In a closed manifold `M`, each such map
`uₖ` of finite area has a limit `qₖ` at `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart
`y ↦ y⁻¹` at `∞`, filled with `qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc
`‖y‖ < T⁻¹`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`).
For a sequence of such maps of area at most `E` outside the disc, compactness gives a subsequence
converging on the disc of the chart at `∞` off finitely many bubbling points
(`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_update_inv`,
in `TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`). This file adds the regularity of the
limit, the masses and the bubbles at the bubbling points of the chart at `∞`, with the point `∞`
itself, the centre `0` of the chart, treated like any other point. Assembling the bubbles into
sphere trees is not treated here.

* **`C¹` convergence and the masses at the bubbling points**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv`,
  in the namespace `TauCeti.SmoothTwoForm`). Along a subsequence the filled maps `wₖ` converge in
  `C¹` on an open set `Ω` of the disc off a finite set `Z` of bubbling points, to a
  `J₀`-holomorphic map `v` of finite area; every point `z ∈ Z` carries a mass `m z ≥ δ`, the area
  lost there, and the area of `v` off `Z` together with the masses is at most `E`.
* **A bubble at every bubbling point**
  (`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv`,
  in the same namespace). Along a further subsequence, the maps rescaled at points `cₙ → z` by
  factors `εₙ → 0` converge to a smooth `J₀`-holomorphic plane, whose area lies between a quantum
  `κ z > 0`, fixed before the sequence, and the mass `m z`.

The `J₀`-holomorphic maps on `Ω` are the solutions of the Floer equation with zero perturbation,
and their Floer energy density is their area density
(`TauCeti.SmoothTwoForm.floerEnergyDensity_zero`), so the convergence and mass theorem for Floer
solutions in a closed manifold (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`) and
the bubble at a mass point
(`IsNondegenerate.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`)
apply in the chart at `∞`. The structure `J₀` is uniformly tame with respect to `e` because `M`
is compact (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off at the points where energy
  concentrates).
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
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

/-- **Convergence in `C¹` and masses at the point at infinity, in a closed manifold.** Let `ω` be
a nondegenerate two-form on a closed manifold `M` taming a smooth almost complex structure `J₀`,
let `e : M → F` be an injective `C¹` map, such as the Whitney embedding of `M`, and let `T` be
real. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C¹` and
`J₀`-holomorphic at every point `z` with `‖z‖ > T`, in complex coordinates, with integrable area
density `ω(∂ₛuₖ, ∂ₜuₖ)` on that exterior and area there at most `E`. Then each `uₖ` has a limit
`qₖ ∈ M` at infinity, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at infinity, filled with
`qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc `‖y‖ < T⁻¹`. For every open set `Ω` of
that disc there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that,
along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` on `Ω \ Z`, and the `wₖ` converge to `v` on `Ω \ Z`, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` is `J₀`-holomorphic on `Ω \ Z`, with integrable area density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the area of `w_{φ n}` over
  the disc `B_ε(z)` converges to `m z` plus the area of `v` over the punctured disc;
* the area of `v` over `Ω \ Z` and the masses together are at most `E`.

The point `0` of `Ω`, the point at infinity, is treated like any other. -/
theorem
    IsNondegenerate.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (T : ℝ) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, IsOpen Ω →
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
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ E := by
  -- `J₀` is uniformly tame with respect to `e` on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  have hJc' (x : M) (v : TangentSpace I x) := hJc x (mem_univ x) v
  have hD : IsCompact (equivRealProdCLM.symm ⁻¹' closedBall (0 : ℂ) T⁻¹) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hX (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_zero (Q := ℝ × ℝ) (n := 2) ω α
    (s := univ ×ˢ (extChartAt I α).target)
  have hB (x : M) := norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x
  -- The convergence and mass theorem for the unperturbed equation of `J₀` on the closed disc of
  -- radius `T⁻¹` of the chart at infinity.
  obtain ⟨δ, hδ, hmass⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
      isOpen_univ (subset_univ _) hD isCompact_univ
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun α _ ↦ hX α)
      (fun α _ ↦ hX α) (fun _ _ x ↦ hJ₀ x) (fun x _ ↦ he.mdifferentiableAt one_ne_zero)
      he_inj.injOn hc (fun _ _ x _ v ↦ hJc' x v) (fun _ _ x _ ↦ hB x) fun _ _ x _ ↦ hB x
  refine ⟨δ, hδ, fun Ω u E hΩ hΩT hu hhol hint hE ↦ ?_⟩
  have hSo : IsOpen (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous
  have hmd (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ) :=
    ((hu k).contMDiffAt (hSo.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Each `uₖ` extends across infinity, smooth and `J₀`-holomorphic in the chart there.
  choose q hlim hw hwhol using fun k ↦
    hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀ hJ₀ (hu k)
      (hhol k) (hint k)
  set w : ℕ → ℝ × ℝ → M := fun k ↦ update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)
  -- The area of `wₖ` over `Ω` is at most the area of `uₖ` outside the disc of radius `T`.
  have hwE (k : ℕ) := hω.integrableOn_and_setIntegral_le_of_eq_comp_inv hJ₀ hΩ hΩT (hmd k)
    (hhol k) (hint k) (w := w k) fun _ _ hy ↦ update_of_ne hy _ _
  have hwΩ (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) Ω := (hw k).mono hΩT
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, -, hconv, hpt, hdconv, hvfl, -, hint_v, hδm, hm,
    hmE⟩ := hmass hΩ (hΩT.trans (preimage_mono ball_subset_closedBall)) hwΩ
      (fun _ ↦ mapsTo_univ _ _) (fun k y hy ↦ hwhol k y (hΩT hy))
      (fun k ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hwΩ k).of_le (by simp)) (fun α ↦ (hX α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl)) fun α ↦ (hX α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl))
      (fun k ↦ by simpa only [← floerEnergyDensity_zero] using (hwE k).1)
      (fun k ↦ by simpa only [← floerEnergyDensity_zero] using (hwE k).2.trans (hE k))
  rw [funext (floerEnergyDensity_zero ω v)] at hint_v
  simp only [floerEnergyDensity_zero] at hconc hm hmE
  exact ⟨q, w, hlim, fun k ↦ rfl, hw, hwhol, φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl, hint_v, hδm, hm, hmE⟩

/-- **A bubble at every bubbling point near the point at infinity, in a closed manifold.** In the
setting of
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv`,
there are a threshold `δ > 0` and quanta `κ z > 0` such that the conclusions of that theorem hold,
and moreover every bubbling point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`,
centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth `J₀`-holomorphic plane `b`, such that
the rescaled maps `y ↦ w_{φ (ψ n)}(cₙ + εₙ y)` converge to `b` locally uniformly through `e`, and
the area `∫ ω(∂ₛb, ∂ₜb)` of `b` lies between `κ z` and the mass `m z` lost at `z`. In particular a
bubble forms at the point at infinity itself when `0 ∈ Z`. -/
theorem IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (T : ℝ) :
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
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 T⁻¹,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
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
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  have hX (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_zero (Q := ℝ × ℝ) (n := 1) ω α
    (s := univ ×ˢ (extChartAt I α).target)
  have hB (x : M) := norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv J₀ hJ₀ he
      he_inj T
  -- The quanta and the bubbles at mass points of the unperturbed equation of `J₀`.
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto (U := univ)
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
      isCompact_univ (fun x _ ↦ he.mdifferentiableAt one_ne_zero) he_inj.injOn
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun α _ ↦ hX α)
      (fun α _ ↦ hX α) (fun _ _ x ↦ hJ₀ x) hc (fun _ _ x hx v ↦ hJc x hx v)
      (fun _ _ x _ ↦ hB x) (fun _ _ x _ ↦ hB x) fun _ _ ↦
        ⟨J₀, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩
  refine ⟨δ, hδ, κ, hκ, fun Ω u E hΩ hΩT hu hhol hint hE ↦ ?_⟩
  obtain ⟨q, w, hlim, hwdef, hw, hwhol, φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := h1 hΩ hΩT hu hhol hint hE
  refine ⟨q, w, hlim, hwdef, hw, hwhol, φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun z hz ↦ ?_⟩
  -- Energy at least `δ` concentrates at `z`, which carries the mass `m z`, and `v` has finite area
  -- on a punctured disc about `z`, so `z` carries a bubble of area at most `m z`.
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZΩ hz)
  have hwΩ (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w (φ n)) Ω := (hw _).mono hΩT
  obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, -, hbhol, hκb, hbm⟩ :=
    hbub hΩ (subset_univ _) (hZΩ hz) hδ hr hwΩ (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hwΩ n).of_le (by simp)) (fun α ↦ (hX α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl)) fun α ↦ (hX α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl))
      (fun n y hy ↦ hwhol _ y (hΩT hy))
      (by simpa only [floerEnergyDensity_zero] using hconc z hz)
      (by rw [funext (floerEnergyDensity_zero ω v)]; exact hint_v.mono_set hrZ)
      (by simpa only [floerEnergyDensity_zero] using hm z hz)
  exact ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, hbhol, hκb, hbm⟩

end TauCeti.SmoothTwoForm
