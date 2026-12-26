/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Bubble
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees at the point at infinity

A domain of Floer theory such as the three-pole sphere of the comparison between the
pair-of-pants product and the quantum product is a Riemann sphere `ℂ ∪ {∞}`, with its maps
written in the plane chart `ℂ ≅ ℝ × ℝ`. Near `∞` the data of such problems are standard: there is
no Hamiltonian perturbation and the almost complex structure is a fixed `J₀`, so the solutions are
`J₀`-holomorphic outside a disc of some radius `T`. In a closed manifold `M`, each such map `uₖ`
of finite area has a limit `qₖ` at `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart
`y ↦ y⁻¹` at `∞`, filled with `qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc
`‖y‖ < T⁻¹`. For a sequence of such maps of area at most `E` outside the disc, a subsequence of
the `wₖ` converges in `C¹` on an open set `Ω` of the disc off a finite set `Z` of bubbling points,
and every point of `Z` carries a mass, the area lost there (in the namespace
`TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv`,
in `TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Bubble`).

This file proves that a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree
of mass `m z` (`TauCeti.SmoothTwoForm.IsBubbleTree`) for `J₀`: a finite tree of `J₀`-holomorphic
spheres of finite area, found by rescaling the maps `wₖ` at `z` level by level, with a mass gap
(`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_off_finset_update_inv`, in the same
namespace). The point `∞` itself, the centre `0` of the chart, is treated like any other, so a
tree is attached there when the area concentrates at `∞`.

The `J₀`-holomorphic maps are the solutions of the Floer equation with zero perturbation, and
their Floer energy density is their area density (`TauCeti.SmoothTwoForm.floerEnergyDensity_zero`).
So the trees come from the bubble trees at the mass points of Floer solutions for fixed data
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`), applied in the chart at `∞` on `Ω`. The area
of `wₖ` over `Ω` is finite because it is the area of `uₖ` over the image of `Ω` under the
inversion (`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.5 (removal of singularities), Section 4.6
  (bubbling off at the points where energy concentrates) and the proof of Theorem 5.3.1 (the bubble
  tree).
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

/-- **A bubble tree at every bubbling point near the point at infinity, in a closed manifold.** In
the setting of
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv`,
let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth almost complex
structure `J₀`, let `e : M → F` be an injective `C¹` map, such as the Whitney embedding of `M`, and
let `T` be real. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C¹` and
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
* the area of `v` over `Ω \ Z` and the masses together are at most `E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `w ∘ φ`, for `J₀`, with a mass gap
  `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the zero perturbation and the trivial
  rescaling `y ↦ w_{φ n}(0 + 1 • y)`).

The point `0` of `Ω`, the point at infinity, is treated like any other. -/
theorem IsNondegenerate.exists_pos_forall_exists_isBubbleTree_off_finset_update_inv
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ E ∧
          ∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η (w ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  -- `J₀` is uniformly tame with respect to `e` on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  have hX (α : M) {s : Set ((ℝ × ℝ) × E)} :=
    contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 2) ω α (s := s)
  have hB (x : M) := norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_update_inv J₀ hJ₀ he
      he_inj T
  refine ⟨δ, hδ, fun Ω u E hΩ hΩT hu hhol hint hE ↦ ?_⟩
  obtain ⟨q, w, hlim, hwdef, hw, hwhol, φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := h1 hΩ hΩT hu hhol hint hE
  have hSo : IsOpen (equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T)ᶜ) :=
    isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous
  -- The area of `wₖ` over `Ω` is the area of `uₖ` over the image of `Ω`, so it is finite.
  have hwint (k : ℕ) := (hω.integrableOn_and_setIntegral_le_of_eq_comp_inv hJ₀ hΩ hΩT
    (fun z hz ↦ ((hu k).contMDiffAt (hSo.mem_nhds hz)).mdifferentiableAt one_ne_zero) (hhol k)
    (hint k) (w := w k) fun y _ hy ↦ by rw [hwdef k, update_of_ne hy]).1
  -- One further subsequence carries a bubble tree at every bubbling point, for the unperturbed
  -- equation of `J₀` on `Ω`.
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hΩ
    (fun α ↦ (contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ _) subset_rfl)) (fun α ↦ hX α) (fun α ↦ hX α)
    (fun _ _ x ↦ hJ₀ x) (fun _ _ _ ↦ ⟨c, hc, fun _ _ x v ↦ hJc x (mem_univ x) v⟩)
    (fun _ _ _ ↦ ⟨0, fun _ _ x ↦ ⟨hB x, hB x⟩⟩) (u := w ∘ φ)
    (fun n ↦ (hw (φ n)).mono hΩT) (fun n y hy ↦ hwhol (φ n) y (hΩT hy))
    (fun n ↦ by rw [funext (floerEnergyDensity_zero ω _)]; exact hwint (φ n)) hZΩ
    (fun _ _ ↦ ⟨J₀, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩)
    hint_v (by simpa only [floerEnergyDensity_zero, comp_apply] using hm)
    (fun z hz ↦ hδ.trans_le (hδm z hz)) (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  have hχt := hχ.tendsto_atTop
  refine ⟨q, w, hlim, hwdef, hw, hwhol, φ ∘ χ, Z, v, m, hφ.comp hχ, hZΩ,
    fun z hz r hr ↦ hχt.eventually (hconc z hz r hr), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, fun z hz ↦ ?_⟩
  obtain ⟨J₀', hJ₀', η, hη, -, hT⟩ := htree z hz
  -- The structure frozen at `z` is `J₀` itself.
  obtain rfl : J₀ = J₀' := SmoothAlmostComplexStructure.ext fun x v ↦
    (SmoothAlmostComplexStructure.almostComplexStructureAt_apply J₀ x v).symm.trans (hJ₀' x v)
  exact ⟨η, hη, hT⟩

end TauCeti.SmoothTwoForm
