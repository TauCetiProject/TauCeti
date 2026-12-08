/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Neck

/-!
# A bubble is attached at its bubbling point

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `uₙ` be
`J₀`-holomorphic maps on open sets of `ℝ × ℝ`, read in the complex coordinate `w`
(`Complex.equivRealProdCLM`). In Gromov compactness, energy concentrates at a point `z₀`; away
from `z₀` the maps converge to a limit `f`, and the maps rescaled at centres `sₙ → z₀` by scales
`εₙ → 0⁺`, `w ↦ uₙ(sₙ + εₙ w)`, converge to a bubble `g`. Between the two lies the *neck*, the
annulus `R εₙ ≤ |w - sₙ| ≤ r` of the domain, which for large `R` and small `r` is a very long
cylinder. This file shows that the neck carries no energy in the limit and maps close to the
limit `p` of `f` at `z₀`, and that the bubble is attached there: its limit `q` at infinity is `p`.

The hypotheses are those of a soft rescaling at `z₀`, as in McDuff and Salamon, Section 4.7:

* **Small energy around the bubble.** The energy of `uₙ` on the annulus
  `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ` is eventually below a threshold `δ` depending only on `ω`, `J₀` and the
  size function `e : M → F` (an injective differentiable map, such as a Whitney embedding, with
  respect to which `J₀` is uniformly tame). The threshold is that of the collar control of
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le`.
* **The bubble captures the energy near infinity.** For every `η > 0`, for all large `R`, the
  energy of `uₙ` on the inner collar `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` is eventually below `η`.
  This is the energy of the rescaled maps on `R / 2 ≤ |w| ≤ 3R / 2`, which converges to that of
  the bubble when the rescaled maps converge in `C¹` there, and is small for large `R` because the
  bubble has finite area.
* **The limit captures the energy away from `z₀`.** For every `η > 0`, for all small `r > 0`, the
  energy of `uₙ` on the outer collar `r / 2 ≤ |w - sₙ| ≤ 3r / 2` is eventually below `η`. This
  holds when `uₙ` converges in `C¹` off `z₀` to a map of finite area.

Under these hypotheses:

* **No energy is lost in the neck**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt`).
  For every `η > 0`, for all large `R` and then all small `r > 0`, the energy of `uₙ` on the neck
  `R εₙ ≤ |w - sₙ| ≤ r` is eventually below `η`. The collar control bounds the energy of the neck
  by a fixed multiple of the energies of its two collars, whatever its length.
* **The neck maps close to the bubbling point of the limit**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eventually_dist_annulus_lt`). If
  moreover `uₙ(z) → f(z)` for `z ≠ z₀` near `z₀` and `f(z) → p` as `z → z₀`, then for every
  `ε > 0`, for all large `R` and then all small `r > 0`, the middle `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` of
  the neck is eventually mapped into the `ε`-neighbourhood of `p`, measured through `e`. A neck of
  small energy has a middle of small image
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus`), and its outer end
  contains the point `z₀ + r / 2`, whose images converge to `f(z₀ + r / 2)`, close to `p`.
* **The bubble is attached**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale`). If moreover
  the rescaled maps converge pointwise near infinity to `g` and `g(w) → q` as `w → ∞`, then
  `q = p`: the inner end of the neck contains the points `sₙ + εₙ · 2R`, whose images converge to
  `g(2R)`, close to `q`.

Removing the singularity of `g` at infinity
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`)
makes `g` a sphere with `g(∞) = q`, so these are the statements that join a bubble and the limit
off its bubbling point into a nodal map whose node is `z₀` on one side and `∞` on the other, with
no energy lost between them. They apply where the
maps are `J₀`-holomorphic for a fixed `J₀`: at the bubbling points of a sequence of
pseudoholomorphic spheres, and near infinity on domains such as the three-pole sphere, whose data
there carry no Hamiltonian perturbation.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbles connect: the energy and the image of
  the necks in the soft rescaling).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98 (no energy is lost in the necks of a bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open SmoothAlmostComplexStructure

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} [I.Boundaryless]

/-- The energy of a pseudoholomorphic map over a closed annulus is at most its energy over a
larger concentric closed annulus in its domain. -/
private theorem IsNondegenerate.setIntegral_annulus_le_setIntegral_annulus
    (hω : ω.IsNondegenerate) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) {w₀ : ℂ}
    {r₁ r₂ r₁' r₂' : ℝ} (h₁ : r₁ ≤ r₁') (h₂ : r₂' ≤ r₂)
    (hAU : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ U) :
    ∫ w in {w : ℂ | r₁' ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂'},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) :=
  setIntegral_mono_set (integrableOn_floerEnergyDensity_annulus hU hu hAU)
    (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ hhol hAU)
    (Filter.EventuallySubset.of_subset fun _ hw ↦ ⟨h₁.trans hw.1, hw.2.trans h₂⟩)

/-- The points `z₀ + r / 2` tend to `z₀` from outside as `r → 0⁺`. -/
private theorem tendsto_add_ofReal_div_two_nhdsNE (z₀ : ℂ) :
    Tendsto (fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Continuous fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'

/-- If the centre `s` is within `r / 4` of `z₀` and `2a ≤ r / 4`, the point `z₀ + r / 2` lies in
the annulus `2a ≤ |w - s| ≤ 3r / 4`. -/
private theorem le_norm_add_ofReal_div_two_sub_and_le {z₀ s : ℂ} {r a : ℝ} (hr : 0 ≤ r)
    (hs : ‖s - z₀‖ < r / 4) (ha : 2 * a ≤ r / 4) :
    2 * a ≤ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ∧ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ≤ 3 * r / 4 := by
  have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : z₀ + ((r / 2 : ℝ) : ℂ) - s = ((r / 2 : ℝ) : ℂ) - (s - z₀) := by ring
  have h1 := norm_sub_norm_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  have h2 := norm_sub_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  rw [heq]
  constructor <;> linarith

variable [FiniteDimensional ℝ E] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **No energy is lost in the neck between a bubble and its bubbling point.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, taming a smooth almost complex
structure `J₀`, and let `e : M → F` be an injective differentiable map with `J₀` uniformly tame
with respect to `e`. There is `δ > 0` with the following property. Let `uₙ` be `C¹` and
`J₀`-holomorphic on open sets `Uₙ ⊆ ℝ × ℝ`, read in the complex coordinate `w`, let `sₙ` be
centres and `εₙ → 0⁺` scales, and let `ρ > 0`. Suppose that the annulus
`εₙ / 4 ≤ |w - sₙ| ≤ 2ρ` eventually lies in `Uₙ` and carries energy less than `δ`, that for every
`η > 0` and all large `R` the inner collars `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` eventually carry
energy less than `η`, and that for every `η > 0` and all small `r > 0` the outer collars
`r / 2 ≤ |w - sₙ| ≤ 3r / 2` eventually carry energy less than `η`. Then for every `η > 0`, for all
large `R` and then all small `r > 0`, the necks `R εₙ ≤ |w - sₙ| ≤ r` eventually carry energy
less than `η`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℂ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto ε atTop (𝓝[>] 0) → 0 < ρ → (∀ n, IsOpen (U n)) →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ n, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ r},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η := by
  obtain ⟨δ, hδ, C, hC⟩ :=
    hω.exists_pos_exists_forall_setIntegral_annulus_le J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun u U s ε ρ hε hρ hU hu hhol hAU hE hin hout η hη ↦ ?_⟩
  -- Collars of energy less than `η'` give a neck of energy at most `2 |C| η' < η`.
  set η' := η / (2 * (|C| + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hCη : |C| * (2 * η') < η := by
    have h1 : |C| + 1 ≠ 0 := by positivity
    have h2 : 2 * η' * (|C| + 1) = η := by
      rw [hη']
      field_simp
    nlinarith
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε
  filter_upwards [hin η' hη'0, eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hout η' hη'0, Ioo_mem_nhdsGT hρ] with r hr hrρ
  have hRr : ∀ᶠ n in atTop, R * ε n ≤ r := by
    have h := hε0.const_mul R
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hrρ.1)).mono fun n hn ↦ hn.le
  filter_upwards [hR, hr, hAU, hE, hε self_mem_nhdsWithin, hRr]
    with n hRn hrn hAUn hEn (hεn : 0 < ε n) hRrn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  -- The annulus `R εₙ / 4 ≤ |w - sₙ| ≤ 2r` around the neck lies in the soft rescaling annulus.
  have hAU' : ∀ w ∈ {w : ℂ | R * ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * r},
      equivRealProdCLM w ∈ U n :=
    fun w hw ↦ hAUn w ⟨by linarith [hw.1], by linarith [hw.2, hrρ.2]⟩
  have hneck := hC (by positivity) hRrn (hU n) (hu n) (hhol n) hAU'
    ((hω.setIntegral_annulus_le_setIntegral_annulus hJ₀ (hU n) (hu n) (hhol n)
      (by linarith) (by linarith [hrρ.2]) hAUn).trans_lt hEn)
  have hin0 := integral_nonneg_of_ae (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ (hhol n)
    (w₀ := s n) (r₁ := R * ε n / 2) (r₂ := 3 * (R * ε n) / 2)
    fun w hw ↦ hAU' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hout0 := integral_nonneg_of_ae (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ (hhol n)
    (w₀ := s n) (r₁ := r / 2) (r₂ := 3 * r / 2)
    fun w hw ↦ hAU' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  refine hneck.trans_lt (lt_of_le_of_lt ?_ hCη)
  nlinarith [le_abs_self C, abs_nonneg C]

/-- **The neck maps close to the bubbling point of the limit.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt`, with the same threshold
`δ`, suppose moreover that the centres `sₙ` tend to `z₀`, that `uₙ(z) → f(z)` for every `z ≠ z₀`
near `z₀`, and that `f(z) → p` as `z → z₀`. Then for every `ε > 0`, for all large `R` and then
all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3r / 4` of the necks are eventually mapped
into the `ε`-neighbourhood of `p`, measured through `e`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_annulus_lt
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℂ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ρ : ℝ⦄
      ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄,
      Tendsto ε atTop (𝓝[>] 0) → 0 < ρ → (∀ n, IsOpen (U n)) →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ n, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s atTop (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) atTop (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 4},
          dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun u U s ε ρ z₀ f p hε hρ hU hu hhol hAU hE hin hout hs hf hp ε' hε' ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsmall⟩ :=
    hω.exists_pos_forall_dist_lt_annulus J₀ hJ₀ he he_inj hc hJc (ε := ε' / 3) (by positivity)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε
  -- For small `r`, the point `z = z₀ + r / 2` has `f z` close to `p`, and `uₙ z → f z`.
  have hfp := (tendsto_add_ofReal_div_two_nhdsNE z₀).eventually
    ((((he p).continuousAt.tendsto.comp hp).eventually
      (ball_mem_nhds (e p) (by positivity : 0 < ε' / 3))).and hf)
  filter_upwards [hneck hε hρ hU hu hhol hAU hE hin hout δ₁ hδ₁, eventually_ge_atTop 1]
    with R hR hR1
  filter_upwards [hR, hfp, Ioo_mem_nhdsGT hρ] with r hr ⟨hfr, hlim⟩ hrρ
  have hr0 := hrρ.1
  set z := z₀ + ((r / 2 : ℝ) : ℂ)
  have hzn := ((he (f z)).continuousAt.tendsto.comp hlim).eventually
    (ball_mem_nhds (e (f z)) (by positivity : 0 < ε' / 3))
  have hsz : ∀ᶠ n in atTop, ‖s n - z₀‖ < r / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs).eventually (gt_mem_nhds (by positivity))
  have hRε : ∀ᶠ n in atTop, 2 * (R * ε n) ≤ r / 4 := by
    have h := hε0.const_mul (2 * R)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < r / 4))] with n hn
    linarith
  filter_upwards [hr, hzn, hsz, hRε, hAU, hε self_mem_nhdsWithin]
    with n hn hzn hszn hRεn hAUn (hεn : 0 < ε n) w hw
  have hRε1 : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  -- The point `z` lies in the middle of the neck.
  have hzs := le_norm_add_ofReal_div_two_sub_and_le hr0.le hszn hRεn
  -- The neck `R εₙ ≤ |w - sₙ| ≤ r` is the annulus `a / 4 ≤ |w - sₙ| ≤ 2b` for `a = 4 R εₙ` and
  -- `b = r / 2`, whose middle `a / 2 ≤ |w - sₙ| ≤ 3b / 2` has image of diameter less than `ε' / 3`.
  have h4 : 4 * (R * ε n) / 4 = R * ε n := by ring
  have h2 : 2 * (r / 2) = r := by ring
  have hwz := hsmall (w₀ := s n) (a := 4 * (R * ε n)) (b := r / 2) (by positivity) (hU n) (hu n)
    (hhol n) (fun w' hw' ↦ hAUn w' ⟨by linarith [hw'.1], by linarith [hw'.2, hrρ.2]⟩)
    (by rwa [h4, h2]) w ⟨by linarith [hw.1], by linarith [hw.2]⟩ z
    ⟨by linarith [hzs.1], by linarith [hzs.2]⟩
  have hzn' : dist (e (u n (equivRealProdCLM z))) (e (f z)) < ε' / 3 := hzn
  have hfr' : dist (e (f z)) (e p) < ε' / 3 := hfr
  linarith [dist_triangle4 (e (u n (equivRealProdCLM w))) (e (u n (equivRealProdCLM z)))
    (e (f z)) (e p)]

/-- **A bubble is attached at its bubbling point.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_dist_annulus_lt`, with the same threshold `δ`,
suppose moreover that the rescaled maps `w ↦ uₙ(sₙ + εₙ w)` converge pointwise near infinity to a
map `g`, and that `g(w) → q` as `w → ∞`. Then `q = p`: the limit of the bubble at infinity is the
limit at the bubbling point `z₀` of the maps off `z₀`. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℂ⦄ ⦃ε : ℕ → ℝ⦄ ⦃ρ : ℝ⦄
      ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃p : M⦄ ⦃g : ℂ → M⦄ ⦃q : M⦄,
      Tendsto ε atTop (𝓝[>] 0) → 0 < ρ → (∀ n, IsOpen (U n)) →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n)) →
      (∀ n, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        equivRealProdCLM w ∈ U n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) < η) →
      Tendsto s atTop (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀, Tendsto (fun n ↦ u n (equivRealProdCLM z)) atTop (𝓝 (f z))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 p) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ u n (equivRealProdCLM (s n + ε n • w))) atTop (𝓝 (g w))) →
      Tendsto g (cocompact ℂ) (𝓝 q) → p = q := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_annulus_lt J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun u U s ε ρ z₀ f p g q hε hρ hU hu hhol hAU hE hin hout hs hf hp hg hq ↦ ?_⟩
  by_contra hpq
  set d := dist (e p) (e q)
  have hd : 0 < d := dist_pos.2 (he_inj.ne hpq)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε
  -- The points `2R` of the rescaled plane tend to infinity.
  have hray : Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hgq := ((he q).continuousAt.tendsto.comp hq).eventually
    (ball_mem_nhds (e q) (by positivity : 0 < d / 3))
  obtain ⟨R, hRneck, ⟨hRg, hRq⟩, hR0⟩ :=
    ((hneck hε hρ hU hu hhol hAU hE hin hout hs hf hp (d / 3) (by positivity)).and
      ((hray.eventually (hg.and hgq)).and (eventually_gt_atTop 0))).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hRneck.and self_mem_nhdsWithin).exists
  have hconv := ((he _).continuousAt.tendsto.comp hRg).eventually
    (ball_mem_nhds _ (by positivity : 0 < d / 3))
  have hsmall : ∀ᶠ n in atTop, ε n * (2 * R) ≤ 3 * r / 4 := by
    have h := hε0.mul_const (2 * R)
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).mono fun n hn ↦ hn.le
  obtain ⟨n, hn, hcn, hεn, hεpos : 0 < ε n⟩ :=
    (hr.and (hconv.and (hsmall.and (hε self_mem_nhdsWithin)))).exists
  -- The point `sₙ + εₙ · 2R` lies at the inner end of the middle of the neck.
  have hw : ‖s n + ε n • ((2 * R : ℝ) : ℂ) - s n‖ = ε n * (2 * R) := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le,
      Real.norm_of_nonneg (by positivity)]
  have h1 := hn (s n + ε n • ((2 * R : ℝ) : ℂ)) ⟨by rw [hw]; linarith, by rw [hw]; exact hεn⟩
  have h2 : dist (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
      (e (g ((2 * R : ℝ) : ℂ))) < d / 3 := hcn
  have h3 : dist (e (g ((2 * R : ℝ) : ℂ))) (e q) < d / 3 := hRq
  have h4 := dist_triangle4 (e p) (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
    (e (g ((2 * R : ℝ) : ℂ))) (e q)
  rw [dist_comm (e p) (e (u n _))] at h4
  linarith

end TauCeti.SmoothTwoForm
