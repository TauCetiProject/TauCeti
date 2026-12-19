/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TubeSupport
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TransverseFlux
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.SliceLimit
import TauCeti.Analysis.Polynomial.PrescribedPowerSums

/-!
# The zero sets converge to a `J_N`-holomorphic root multigraph

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the fields
`(b, α)` are read in a tube `X × ℂ` about a curve, with base coordinate `z` and dilated normal
coordinate `w`, and their cutoff current `Θ = i F_a + d(χ(|α|²) τ)`
(`TauCeti.SeibergWitten.cutoffCurrent`) is cut into normal slices. Two descriptions of these
slices are in use:

* the normalized slice `F_z dλ / 2π` on the closed disc of radius `R`, split into its positive
  and negative parts (`TauCeti.SeibergWitten.posSliceMeasure`,
  `TauCeti.SeibergWitten.negSliceMeasure`), where `F_z` is the slice density of the normal disc
  `w ↦ (z, w)`; it is the form of the hypotheses of the support estimate
  (`TauCeti.SeibergWitten.tendsto_hausdorffEDist_rootGraph_of_tendstoUniformlyOn`);
* the slice moments `∫ g dμ_z` of the normalized current `T = Θ / 2π`
  (`TauCeti.sliceMoment`); it is the form of the hypotheses of the compactness theorem for the
  Newton coefficients and of the normalization of their root multigraph by `J_N`-holomorphic
  discs (`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn`).

When the fields are close to the vacuum outside the disc of radius `R`, `|α|² > 1 / 2` there,
the current vanishes outside the tube `X × closedBall 0 R`, and the two descriptions agree: the
positive and negative slice measures are the measures with densities the positive and negative
parts of the slice of `T` (`TauCeti.SeibergWitten.posSliceMeasure_sliceDensity_prodMk`,
`TauCeti.SeibergWitten.negSliceMeasure_sliceDensity_prodMk`), so their moments differ by the
slice moments of `T`
(`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`).

This file joins the two results. First, for any sequence of fields along a filter, if over a
compact set `s` of base points the moments of the normalized slices converge uniformly to the
power sums of multisets `R₀ z` of `m` points, then the zero sets `Z i` converge in the Hausdorff
distance of the tube to the multigraph `{(z, w) | z ∈ s, w ∈ R₀ z}`
(`TauCeti.SeibergWitten.tendsto_hausdorffEDist_setOf_mem_of_tendstoUniformlyOn`); limits of
marked points at which `|α|` is small lie on it
(`TauCeti.SeibergWitten.mem_of_tendsto_of_normSq_le_of_tendstoUniformlyOn`), and a zero of
normal modulus `a` in every `Z i` leaves a point of normal modulus `a` on it
(`TauCeti.SeibergWitten.exists_mem_norm_eq_of_tendstoUniformlyOn`). The limiting polynomials are
the Newton polynomials of the limiting power sums; their coefficients are uniform limits of
those of the fields (`TauCeti.tendstoUniformlyOn_coeff_newtonPolynomial`).

Second, for a sequence of smooth fields on `ℂ × ℂ` satisfying the hypotheses of both results,
there are a subsequence and multisets `R₀ z` of `m` points such that the root multigraph of the
`R₀ z` is normalized by `J_N`-holomorphic discs, for the almost complex structure `J_N` of the
limiting operator `\bar∂ + ν₀ W + μ₀ \bar W`, and the zero sets of the subsequence, lying over a
compact set `s` of base points, converge to its part over `s` in the Hausdorff distance, keeping
marked points of small `|α|` and the zeros of largest normal modulus
(`TauCeti.SeibergWitten.exists_strictMono_isJHolomorphicOn_tendsto_hausdorffEDist`).

The inputs that the coupled equations have to supply are hypotheses, as in
`TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TubeSupport` and
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.SliceLimit`: the smallness of the negative mass
and of the Newton variance, the `Lᵖ` smallness of the part of the current anti-invariant under
the model complex structures, the off-zero bound and the winding of the fields around their
zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §6.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Complex Filter Metric MeasureTheory Polynomial Set Topology
open scoped Real ContDiff NNReal ComplexConjugate

namespace TauCeti.SeibergWitten

universe u

/-! ### The slice measures as slices of the normalized current -/

section Slice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {χ : ℝ → ℝ}
  {b : X × ℂ → (X × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : X × ℂ → ℂ} {R : ℝ}

/-- The slice density of the normal disc `w ↦ (z, w)` is the coefficient of the cutoff current on
the fibre frame `((0, 1), (0, i))`. -/
@[simp]
theorem sliceDensity_prodMk (z : X) (w : ℂ) :
    sliceDensity χ b α (Prod.mk z) w = cutoffCurrent χ b α (z, w) ![(0, 1), (0, I)] := by
  have hframe :
      ⇑(ContinuousLinearMap.inr ℝ X ℂ) ∘ ![(1 : ℂ), I] = ![((0 : X), (1 : ℂ)), (0, I)] := by
    ext i : 1
    fin_cases i <;> simp
  rw [sliceDensity_def, (hasFDerivAt_prodMk_right z w).fderiv,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hframe]

/-- `ENNReal.ofReal` truncates at `0`, so it takes the same value at `x⁺ / 2π` and at `x / 2π`. -/
private theorem ofReal_posPart_div_two_pi (x : ℝ) :
    ENNReal.ofReal (x⁺ / (2 * π)) = ENNReal.ofReal ((2 * π)⁻¹ * x) := by
  rw [posPart_def, ← max_div_div_right (by positivity), ENNReal.ofReal_max, zero_div,
    ENNReal.ofReal_zero]
  simp [div_eq_inv_mul]

/-- **The positive slice measure is the positive part of the normalized slice.** If the cutoff
current vanishes on the normal fibre over `z` outside the closed disc of radius `R`, the positive
slice measure of the normal disc over `z` is the measure with density the positive part of the
slice of the normalized current `Θ / 2π`. -/
theorem posSliceMeasure_sliceDensity_prodMk {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R = volume.withDensity fun w ↦
      ENNReal.ofReal (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) := by
  rw [posSliceMeasure_def, ← withDensity_indicator measurableSet_closedBall]
  congr 1
  funext w
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hw, sliceDensity_prodMk, ofReal_posPart_div_two_pi]
    simp
  · rw [indicator_of_notMem hw]
    simp [hΘ w hw]

/-- **The negative slice measure is the negative part of the normalized slice.** If the cutoff
current vanishes on the normal fibre over `z` outside the closed disc of radius `R`, the negative
slice measure of the normal disc over `z` is the measure with density the negative part of the
slice of the normalized current `Θ / 2π`. -/
theorem negSliceMeasure_sliceDensity_prodMk {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R = volume.withDensity fun w ↦
      ENNReal.ofReal (-((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) := by
  rw [negSliceMeasure_def, ← withDensity_indicator measurableSet_closedBall]
  congr 1
  funext w
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hw, sliceDensity_prodMk, ← posPart_neg, ofReal_posPart_div_two_pi]
    simp
  · rw [indicator_of_notMem hw]
    simp [hΘ w hw]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The moments of the normalized slices are the slice moments of `Θ / 2π`.** If `α` is `C²`,
`b` is `C¹`, the cutoff `χ` is `C¹` and vanishes near `0`, and the cutoff current vanishes outside
the tube `X × closedBall 0 R`, then over every base point `z` the moments of the positive and
negative slice measures of the normal disc differ by the slice moment of the normalized current
`Θ / 2π`, for every continuous weight `g`. -/
theorem integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) {g : ℂ → F}
    (hg : Continuous g) :
    ∫ w, g w ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R -
        ∫ w, g w ∂negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ b α) g z := by
  rw [posSliceMeasure_sliceDensity_prodMk (hΘ z), negSliceMeasure_sliceDensity_prodMk (hΘ z)]
  exact integral_withDensity_sub_integral_withDensity_eq_sliceMoment (isCompact_closedBall 0 R)
    (continuous_const.smul (continuous_cutoffCurrent hα hb hχ hχ₀))
    (fun z w hw ↦ by simp [hΘ z w hw]) z hg

/-- **The flux of the normalized slice is its mass.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`,
the flux of the slice of `Θ / 2π` over `z` is the mass of the positive slice measure minus that of
the negative one. -/
theorem integral_slice_eq_measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) :
    ∫ w, ((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)] =
      (posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ -
        (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ := by
  rw [posSliceMeasure_sliceDensity_prodMk (hΘ z), negSliceMeasure_sliceDensity_prodMk (hΘ z)]
  exact (measureReal_withDensity_sub_measureReal_withDensity_eq_integral (isCompact_closedBall 0 R)
    (continuous_const.smul (continuous_cutoffCurrent hα hb hχ hχ₀))
    (fun z w hw ↦ by simp [hΘ z w hw]) z).symm

/-- **The negative mass of the normalized slice.** The mass of the negative part of the slice of
`Θ / 2π` over `z` is the mass of the negative slice measure, when the cutoff current vanishes on
the fibre over `z` outside the closed disc of radius `R`. -/
theorem integral_max_neg_slice_eq_measureReal_negSliceMeasure (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) :
    ∫ w, max (-((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) 0 =
      (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ := by
  rw [negSliceMeasure_sliceDensity_prodMk hΘ]
  exact (measureReal_withDensity_slice (continuous_const.smul
    (continuous_cutoffCurrent hα hb hχ hχ₀)) z continuous_neg).symm

/-- **Integrals against the positive slice measure.** Integrating a weight `g` against the
positive slice measure over `z` is integrating it against the positive part of the slice of
`Θ / 2π`, when the cutoff current vanishes on the fibre over `z` outside the closed disc of
radius `R`. -/
theorem integral_posSliceMeasure_sliceDensity_prodMk (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {z : X}
    (hΘ : ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (g : ℂ → F) :
    ∫ w, g w ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      ∫ w, max (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) 0 • g w := by
  rw [posSliceMeasure_sliceDensity_prodMk hΘ]
  exact integral_withDensity_slice (continuous_const.smul
    (continuous_cutoffCurrent hα hb hχ hχ₀)) z continuous_id g

/-- **A bound for the moments of a normalized slice.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`,
if over `z` the positive and negative slice measures have masses differing by `m` and the negative
one has mass at most `δ`, then the moments `∫ wᵏ dμ⁺ - ∫ wᵏ dμ⁻` are at most
`(m + 2 δ) (max R 0)ᵏ`. -/
theorem norm_integral_pow_posSliceMeasure_sub_integral_pow_negSliceMeasure_le
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) {m δ : ℝ}
    (hm : (posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ -
      (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ = m)
    (hδ : (negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R).real univ ≤ δ) (k : ℕ) :
    ‖∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R‖ ≤
      (m + 2 * δ) * max R 0 ^ k := by
  have hTc : Continuous ((2 * π)⁻¹ • cutoffCurrent χ b α) :=
    continuous_const.smul (continuous_cutoffCurrent hα hb hχ hχ₀)
  have hT (z : X) (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) R) :
      ((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) = 0 := by
    simp [hΘ z w hw]
  rw [integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk hα hb hχ hχ₀ hΘ z
    (continuous_pow k)]
  -- The moment is at most the total variation `m + 2 δ` of the slice times `(max R 0)ᵏ`.
  refine (norm_sliceMoment_le_integral_abs_mul (isCompact_closedBall 0 R) hTc hT z
    fun w hw ↦ ?_).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_max_right R 0) k))
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) ((mem_closedBall_zero_iff.1 hw).trans
      (le_max_left R 0)) k
  · refine integral_abs_slice_le (isCompact_closedBall 0 R) hTc hT z ?_ ?_
    · rw [integral_slice_eq_measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure hα hb hχ
        hχ₀ hΘ z, hm]
    · rw [integral_max_neg_slice_eq_measureReal_negSliceMeasure hα hb hχ hχ₀ (hΘ z)]
      exact hδ

/-- **The Newton variance of a normalized slice.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk`,
the Newton variance of the normalized slice over `z`, the integral of `‖P(w)‖²` against the
positive slice measure for the Newton polynomial `P` of degree `m` of its moments, is the
integral of `‖P(w)‖²` against the positive part of the slice of `Θ / 2π`, with `P` the Newton
polynomial of the slice moments of `Θ / 2π`. -/
theorem integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_prodMk
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hΘ : ∀ z, ∀ w ∉ closedBall (0 : ℂ) R, cutoffCurrent χ b α (z, w) = 0) (z : X) (m : ℕ) :
    ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α (Prod.mk z)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ b α (Prod.mk z)) R =
      ∫ w, max (((2 * π)⁻¹ • cutoffCurrent χ b α) (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ b α) (· ^ k) z)
          m).eval w‖ ^ 2 := by
  simp_rw [integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk hα hb hχ hχ₀
    hΘ z (continuous_pow _), integral_posSliceMeasure_sliceDensity_prodMk hα hb hχ hχ₀ (hΘ z),
    smul_eq_mul]

end Slice

/-! ### Convergence of the zero sets to the multigraph of the limiting roots -/

section Sequence

variable {ι : Type*} {l : Filter ι} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m : ℕ} {R C c c₀ : ℝ} {χ : ℝ → ℝ} {b : ι → X × ℂ → (X × ℂ) [⋀^Fin 1]→L[ℝ] ℝ}
  {α : ι → X × ℂ → ℂ} {s : Set X} {R₀ : X → Multiset ℂ} {Z : ι → Set (X × ℂ)} {r h ρ : ι → ℝ}

/-- **The limiting polynomials.** If the moments of the normalized slices of the fields over `s`
converge uniformly to the power sums of multisets `R₀ x` of `m` points, then the Newton
polynomials of the fields converge coefficientwise, uniformly on `s`, to the polynomials
`q x = ∏_{w ∈ R₀ x} (X - w)`, which are monic of degree `m`, have continuous coefficients on `s`,
and whose root graph over `s` is `{(x, w) | x ∈ s, w ∈ R₀ x}`. -/
private theorem exists_newtonPolynomial_tendstoUniformlyOn [l.NeBot]
    (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ i z w, R < ‖w‖ → 1 / 2 < normSq (α i (z, w)))
    (hmass : ∀ᶠ i in l, ∀ x ∈ s,
      (posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s,
      (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ ≤ δ)
    (hR₀ : ∀ x ∈ s, Multiset.card (R₀ x) = m)
    (hmom : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R)
      (fun x ↦ ((R₀ x).map (· ^ k)).sum) l s) :
    ∃ q : X → ℂ[X], (∀ x ∈ s, (q x).Monic ∧ (q x).natDegree = m) ∧
      (∀ k < m, ContinuousOn (fun x ↦ (q x).coeff k) s) ∧
      (∀ j < m, TendstoUniformlyOn (fun i x ↦ (newtonPolynomial (fun k ↦
          ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
            ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R) m).coeff j)
        (fun x ↦ (q x).coeff j) l s) ∧
      rootGraph q s = {y | y.1 ∈ s ∧ y.2 ∈ R₀ y.1} := by
  have hΘ (i : ι) (z : X) (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) R) :
      cutoffCurrent χ (b i) (α i) (z, w) = 0 :=
    cutoffCurrent_eq_zero_of_notMem_closedBall (by norm_num) (hα i) hχ₁ (hR i) z hw
  have hmomT (i : ι) (x : X) (k : ℕ) :
      ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R =
        sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ (b i) (α i)) (· ^ k) x :=
    integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk (hα i) (hb i) hχ
      hχ₀ (hΘ i) x (continuous_pow k)
  -- The moments of the fields are eventually at most `(m + 2) (max R 0)ᵏ`, hence so are their
  -- limits, the power sums of the `R₀ x`.
  have hM₀ (x : X) (hx : x ∈ s) (k : ℕ) (hk : k ≠ 0) (hkm : k ≤ m) :
      ‖((R₀ x).map (· ^ k)).sum‖ ≤ (m + 2 * 1) * max R 0 ^ k := by
    refine le_of_tendsto ((hmom k hk hkm).tendsto_at hx).norm ?_
    filter_upwards [hmass, hneg 1 one_pos] with i hmi hni
    exact norm_integral_pow_posSliceMeasure_sub_integral_pow_negSliceMeasure_le (hα i) (hb i) hχ
      hχ₀ (hΘ i) x (hmi x hx) (hni x hx) k
  have hconv := tendstoUniformlyOn_coeff_newtonPolynomial (by positivity) (le_max_right R 0) hM₀
    hmom
  refine ⟨fun x ↦ newtonPolynomial (fun k ↦ ((R₀ x).map (· ^ k)).sum) m,
    fun _ _ ↦ ⟨monic_newtonPolynomial _ _, natDegree_newtonPolynomial _ _⟩,
    fun k hk ↦ (hconv k).continuousOn (Frequently.of_forall fun i ↦ ?_),
    fun j _ ↦ hconv j, ?_⟩
  · -- The coefficients of the Newton polynomials of the fields are continuous in the base point.
    obtain ⟨j, hj, rfl⟩ : ∃ j ≤ m, k = m - j := ⟨m - k, Nat.sub_le m k, by omega⟩
    simp_rw [hmomT, coeff_newtonPolynomial_sub _ hj]
    exact (continuous_const.mul (contDiff_newtonCoeff_sliceMoment (n := 0)
      (isCompact_closedBall 0 R) (contDiff_zero.2 (continuous_const.smul
        (continuous_cutoffCurrent (hα i) (hb i) hχ hχ₀))) (fun z w hw ↦ by simp [hΘ i z w hw])
        j).continuous).continuousOn
  · ext ⟨x, w⟩
    simp only [mem_rootGraph, mem_ofPred_eq, and_congr_right_iff]
    intro hx
    rw [← hR₀ x hx, ← mem_roots (monic_newtonPolynomial _ _).ne_zero,
      roots_newtonPolynomial_sum_map_pow]

/-- The three conclusions of the support estimate for the multigraph of the limiting roots:
Hausdorff convergence, retention of marked points and retention of a zero of given normal
modulus. -/
private theorem tendsto_hausdorffEDist_setOf_mem_and_retention [l.NeBot]
    (hc : 0 < c) (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ i z w, R < ‖w‖ → 1 / 2 < normSq (α i (z, w)))
    (hr : Tendsto r l atTop) (hh₀ : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0))
    (hmass : ∀ᶠ i in l, ∀ x ∈ s,
      (posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s,
      (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R ≤ δ)
    (hbound : ∀ᶠ i in l, ∀ y ∈ s ×ˢ closedBall (0 : ℂ) R, ∀ R', c₀ * h i ≤ R' →
      (∀ z ∈ Z i, R' ≤ dist y z) →
      max (1 - normSq (α i y)) 0 ≤
        C / r i * max (1 - normSq (α i y)) 0 + C / r i + C * Real.exp (-(c * R' / h i)))
    (hZ : ∀ᶠ i in l, ∀ z ∈ Z i, z.1 ∈ s ∧ ∃ ρ₁, 0 ≤ ρ₁ ∧ ρ₁ ≤ ρ i ∧
      closedBall z.2 ρ₁ ⊆ closedBall 0 R ∧
      (∀ θ, χ (normSq (α i (z.1, circleMap z.2 ρ₁ θ))) = 1) ∧
      0 < (Contour.windingNumber (α i ∘ Prod.mk z.1 ∘ circleMap z.2 ρ₁) (-π) π 0).re)
    (hs : IsCompact s) (hR₀ : ∀ x ∈ s, Multiset.card (R₀ x) = m)
    (hmom : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R)
      (fun x ↦ ((R₀ x).map (· ^ k)).sum) l s) :
    Tendsto (fun i ↦ hausdorffEDist (Z i) {y | y.1 ∈ s ∧ y.2 ∈ R₀ y.1}) l (𝓝 0) ∧
      (∀ σ < 1, ∀ y : ι → X × ℂ,
        (∀ᶠ i in l, y i ∈ s ×ˢ closedBall (0 : ℂ) R ∧ normSq (α i (y i)) ≤ σ) →
        ∀ y₀, Tendsto y l (𝓝 y₀) → y₀.1 ∈ s ∧ y₀.2 ∈ R₀ y₀.1) ∧
      ∀ a : ℝ, (∀ᶠ i in l, ∃ z ∈ Z i, ‖z.2‖ = a) → ∃ x ∈ s, ∃ w ∈ R₀ x, ‖w‖ = a := by
  obtain ⟨q, hq, hqc, hpq, hqR₀⟩ :=
    exists_newtonPolynomial_tendstoUniformlyOn hα hb hχ hχ₀ hχ₁ hR hmass hneg hR₀ hmom
  have hZq := tendsto_hausdorffEDist_rootGraph_of_tendstoUniformlyOn hc hα hb hχ hχ₀ hχ₁ hr hh₀
    hh hρ hmass hneg hvar hbound hZ hs hq hqc hpq
  refine ⟨hqR₀ ▸ hZq, fun σ hσ y hy y₀ hy₀ ↦ ?_, fun a ha ↦ ?_⟩
  · have hmem := mem_rootGraph_of_tendsto_of_normSq_le hc hα hb hχ hχ₀ hχ₁ hr hh₀ hh hρ hmass
      hneg hvar hbound hZ hs hq hqc hpq hσ hy hy₀
    rwa [hqR₀] at hmem
  · obtain ⟨y, hy, hya⟩ :=
      Polynomial.exists_mem_rootGraph_norm_snd_eq_of_tendsto_hausdorffEDist hs hq hqc hZq ha
    rw [hqR₀] at hy
    exact ⟨y.1, hy.1, y.2, hy.2, hya⟩

/-- **Two-sided convergence to the multigraph of the limiting roots.** Along a filter, let
`(b i, α i)` be `C²` pairs on the tube `X × ℂ` whose sections satisfy `|α i|² > 1 / 2` outside
the closed disc of radius `R` in every normal fibre, with a common `C¹` cutoff `χ` vanishing near
`0` and equal to `1` above `1 / 2`. Assume the hypotheses of
`TauCeti.SeibergWitten.tendsto_hausdorffEDist_rootGraph_newtonPolynomial` over a compact set `s`
of base points (eventually mass `m`, negative masses and Newton variances tending to zero, the
off-zero bound and the winding of `α i` around the points of `Z i`), and that the moments
`∫ wᵏ dμ⁺ - ∫ wᵏ dμ⁻` of the normalized slices converge uniformly on `s`, for `1 ≤ k ≤ m`, to the
power sums of multisets `R₀ x` of `m` points. Then the sets `Z i` converge in the Hausdorff
distance of `X × ℂ` to the multigraph `{(x, w) | x ∈ s, w ∈ R₀ x}`. -/
theorem tendsto_hausdorffEDist_setOf_mem_of_tendstoUniformlyOn
    (hc : 0 < c) (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ i z w, R < ‖w‖ → 1 / 2 < normSq (α i (z, w)))
    (hr : Tendsto r l atTop) (hh₀ : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0))
    (hmass : ∀ᶠ i in l, ∀ x ∈ s,
      (posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s,
      (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R ≤ δ)
    (hbound : ∀ᶠ i in l, ∀ y ∈ s ×ˢ closedBall (0 : ℂ) R, ∀ R', c₀ * h i ≤ R' →
      (∀ z ∈ Z i, R' ≤ dist y z) →
      max (1 - normSq (α i y)) 0 ≤
        C / r i * max (1 - normSq (α i y)) 0 + C / r i + C * Real.exp (-(c * R' / h i)))
    (hZ : ∀ᶠ i in l, ∀ z ∈ Z i, z.1 ∈ s ∧ ∃ ρ₁, 0 ≤ ρ₁ ∧ ρ₁ ≤ ρ i ∧
      closedBall z.2 ρ₁ ⊆ closedBall 0 R ∧
      (∀ θ, χ (normSq (α i (z.1, circleMap z.2 ρ₁ θ))) = 1) ∧
      0 < (Contour.windingNumber (α i ∘ Prod.mk z.1 ∘ circleMap z.2 ρ₁) (-π) π 0).re)
    (hs : IsCompact s) (hR₀ : ∀ x ∈ s, Multiset.card (R₀ x) = m)
    (hmom : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R)
      (fun x ↦ ((R₀ x).map (· ^ k)).sum) l s) :
    Tendsto (fun i ↦ hausdorffEDist (Z i) {y | y.1 ∈ s ∧ y.2 ∈ R₀ y.1}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  · exact (tendsto_hausdorffEDist_setOf_mem_and_retention hc hα hb hχ hχ₀ hχ₁ hR hr hh₀ hh hρ hmass
      hneg hvar hbound hZ hs hR₀ hmom).1

/-- **Retention of marked points.** Under the hypotheses of
`TauCeti.SeibergWitten.tendsto_hausdorffEDist_setOf_mem_of_tendstoUniformlyOn`, let `y i` be
points of the tube `s × closedBall 0 R` at which eventually `|α i (y i)|² ≤ σ`, for some
`σ < 1`, such as marked points at which `α i` is small. If `y i → y₀`, then `y₀` lies on the
multigraph of the limiting roots: its base point lies in `s` and its normal coordinate is a point
of `R₀` over it. -/
theorem mem_of_tendsto_of_normSq_le_of_tendstoUniformlyOn [l.NeBot]
    (hc : 0 < c) (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ i z w, R < ‖w‖ → 1 / 2 < normSq (α i (z, w)))
    (hr : Tendsto r l atTop) (hh₀ : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0))
    (hmass : ∀ᶠ i in l, ∀ x ∈ s,
      (posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s,
      (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R ≤ δ)
    (hbound : ∀ᶠ i in l, ∀ y ∈ s ×ˢ closedBall (0 : ℂ) R, ∀ R', c₀ * h i ≤ R' →
      (∀ z ∈ Z i, R' ≤ dist y z) →
      max (1 - normSq (α i y)) 0 ≤
        C / r i * max (1 - normSq (α i y)) 0 + C / r i + C * Real.exp (-(c * R' / h i)))
    (hZ : ∀ᶠ i in l, ∀ z ∈ Z i, z.1 ∈ s ∧ ∃ ρ₁, 0 ≤ ρ₁ ∧ ρ₁ ≤ ρ i ∧
      closedBall z.2 ρ₁ ⊆ closedBall 0 R ∧
      (∀ θ, χ (normSq (α i (z.1, circleMap z.2 ρ₁ θ))) = 1) ∧
      0 < (Contour.windingNumber (α i ∘ Prod.mk z.1 ∘ circleMap z.2 ρ₁) (-π) π 0).re)
    (hs : IsCompact s) (hR₀ : ∀ x ∈ s, Multiset.card (R₀ x) = m)
    (hmom : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R)
      (fun x ↦ ((R₀ x).map (· ^ k)).sum) l s)
    {σ : ℝ} (hσ : σ < 1)
    {y : ι → X × ℂ} (hy : ∀ᶠ i in l, y i ∈ s ×ˢ closedBall (0 : ℂ) R ∧ normSq (α i (y i)) ≤ σ)
    {y₀ : X × ℂ} (hy₀ : Tendsto y l (𝓝 y₀)) :
    y₀.1 ∈ s ∧ y₀.2 ∈ R₀ y₀.1 :=
  (tendsto_hausdorffEDist_setOf_mem_and_retention hc hα hb hχ hχ₀ hχ₁ hR hr hh₀ hh hρ hmass hneg
    hvar hbound hZ hs hR₀ hmom).2.1 σ hσ y hy y₀ hy₀

/-- **Retention of a zero of given normal modulus.** Under the hypotheses of
`TauCeti.SeibergWitten.tendsto_hausdorffEDist_setOf_mem_of_tendstoUniformlyOn`, if eventually
some point of `Z i` has normal modulus `a`, then some point of the limiting roots has modulus `a`.
With the normal coordinate dilated so that the zeros of largest normal modulus have modulus one,
a maximal zero keeps normal modulus one in the limit. -/
theorem exists_mem_norm_eq_of_tendstoUniformlyOn [l.NeBot]
    (hc : 0 < c) (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ i z w, R < ‖w‖ → 1 / 2 < normSq (α i (z, w)))
    (hr : Tendsto r l atTop) (hh₀ : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0))
    (hmass : ∀ᶠ i in l, ∀ x ∈ s,
      (posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s,
      (negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R).real univ ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ s, ∫ w, ‖(newtonPolynomial (fun k ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R ≤ δ)
    (hbound : ∀ᶠ i in l, ∀ y ∈ s ×ˢ closedBall (0 : ℂ) R, ∀ R', c₀ * h i ≤ R' →
      (∀ z ∈ Z i, R' ≤ dist y z) →
      max (1 - normSq (α i y)) 0 ≤
        C / r i * max (1 - normSq (α i y)) 0 + C / r i + C * Real.exp (-(c * R' / h i)))
    (hZ : ∀ᶠ i in l, ∀ z ∈ Z i, z.1 ∈ s ∧ ∃ ρ₁, 0 ≤ ρ₁ ∧ ρ₁ ≤ ρ i ∧
      closedBall z.2 ρ₁ ⊆ closedBall 0 R ∧
      (∀ θ, χ (normSq (α i (z.1, circleMap z.2 ρ₁ θ))) = 1) ∧
      0 < (Contour.windingNumber (α i ∘ Prod.mk z.1 ∘ circleMap z.2 ρ₁) (-π) π 0).re)
    (hs : IsCompact s) (hR₀ : ∀ x ∈ s, Multiset.card (R₀ x) = m)
    (hmom : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦
        ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b i) (α i) (Prod.mk x)) R)
      (fun x ↦ ((R₀ x).map (· ^ k)).sum) l s)
    {a : ℝ} (ha : ∀ᶠ i in l, ∃ z ∈ Z i, ‖z.2‖ = a) :
    ∃ x ∈ s, ∃ w ∈ R₀ x, ‖w‖ = a :=
  (tendsto_hausdorffEDist_setOf_mem_and_retention hc hα hb hχ hχ₀ hχ₁ hR hr hh₀ hh hρ hmass hneg
    hvar hbound hZ hs hR₀ hmom).2.2 a ha

end Sequence

/-! ### The limiting `J_N`-holomorphic curve -/

/-- Scaling a two-form `T` on `E × ℂ` by a constant `c` scales by `|c|` the `Lᵖ` norm over the
base of the fibre integrals of its part anti-invariant under fields `L` of linear maps. -/
private theorem eLpNorm_integral_norm_smul_sub_compContinuousLinearMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (c : ℝ)
    (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (L : E × ℂ → E × ℂ →L[ℝ] E × ℂ) (p : ENNReal)
    (μ : Measure E) :
    eLpNorm (fun z ↦ ∫ w, ‖(c • T) (z, w) - ((c • T) (z, w)).compContinuousLinearMap (L (z, w))‖)
      p μ = ‖c‖ₑ *
        eLpNorm (fun z ↦ ∫ w, ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L (z, w))‖) p μ := by
  rw [← Real.eNorm_abs, ← eLpNorm_const_smul]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext w
  have hsub : c • T (z, w) - (c • T (z, w)).compContinuousLinearMap (L (z, w)) =
      c • (T (z, w) - (T (z, w)).compContinuousLinearMap (L (z, w))) := by
    ext v
    simp [smul_sub]
  rw [Pi.smul_apply, hsub, norm_smul, Real.norm_eq_abs]

/-- **The zero sets converge to a `J_N`-holomorphic root multigraph.** Let `(b n, α n)` be smooth
pairs on the tube `ℂ × ℂ`, with base coordinate `z` and normal coordinate `w`, whose sections
satisfy `|α n|² > 1 / 2` outside the closed disc of radius `R` in every normal fibre, with a
common smooth cutoff `χ` vanishing near `0` and equal to `1` above `1 / 2`. Over a connected open
set `U` of base points assume:

* the hypotheses of
  `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn` for the
  normalized cutoff currents `Θ n / 2π`, written for the normalized slices: their mass is `m`,
  their negative masses tend to zero uniformly on `U`, their Newton variances uniformly on
  compact subsets of `U`, and the parts of `Θ n` anti-invariant under the complex structures
  `L n` of `\bar∂ + ν n W + μ n \bar W` tend to zero in `Lᵖ`, `p > 2`, on compact subsets, with
  `ν n → ν₀` and `μ n → μ₀` Hölder;
* over a compact set `s ⊆ U`, the hypotheses of
  `TauCeti.SeibergWitten.tendsto_hausdorffEDist_rootGraph_newtonPolynomial`: the off-zero bound
  relative to sets `Z n` lying over `s`, with `r n → ∞` and `h n → 0`, and the positive winding
  of `α n` around every point of `Z n` on circles of radii at most `ρ n → 0`.

Then there are a subsequence `φ` and multisets `R₀ z` of `m` points such that:

* the root multigraph `{(y, w) | y ∈ U, w ∈ R₀ y}` is normalized at every point of `U` by
  finitely many injective `C¹` discs, holomorphic for the almost complex structure `J_N` of the
  limiting operator `\bar∂ + ν₀ W + μ₀ \bar W`, as in
  `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn`;
* the sets `Z (φ n)` converge to its part `{(z, w) | z ∈ s, w ∈ R₀ z}` over `s` in the Hausdorff
  distance;
* every limit of points of the tube over `s` at which `|α (φ n)|² ≤ σ < 1`, such as marked points
  of small `|α|`, lies on it;
* if eventually some point of `Z n` has normal modulus `a`, so does some point of it. -/
theorem exists_strictMono_isJHolomorphicOn_tendsto_hausdorffEDist {R C c c₀ : ℝ} {m : ℕ}
    {p : ℝ≥0} (hp : 2 < p) {U s : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : IsCompact s) (hsU : s ⊆ U) (hc : 0 < c) {Λ : ℝ≥0} {χ : ℝ → ℝ}
    {b : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → ℂ × ℂ → ℂ}
    {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ}
    {ν₀ μ₀ : ℂ → ℂ →L⋆[ℂ] ℂ} {Z : ℕ → Set (ℂ × ℂ)} {r h ρ : ℕ → ℝ}
    (hα : ∀ n, ContDiff ℝ ∞ (α n)) (hb : ∀ n, ContDiff ℝ ∞ (b n)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : EqOn χ 1 (Ioi (1 / 2)))
    (hR : ∀ n z w, R < ‖w‖ → 1 / 2 < normSq (α n (z, w)))
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) U)
    (hμc : ∀ n, ContinuousOn (μ n) U) (hνΛ : ∀ n, ∀ z ∈ U, ‖ν n z‖ ≤ Λ)
    (hμΛ : ∀ n, ∀ z ∈ U, ‖μ n z‖ ≤ Λ) (hν : TendstoLocallyUniformlyOn ν ν₀ atTop U)
    (hν₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) ν₀ S)
    (hμ : TendstoLocallyUniformlyOn μ μ₀ atTop U)
    (hμ₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) μ₀ S)
    (hmass : ∀ n, ∀ z ∈ U,
      (posSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R).real univ -
        (negSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R).real univ = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ U,
      (negSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R).real univ ≤ δ)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S, ∫ w, ‖(newtonPolynomial
        (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R) m).eval w‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R ≤ δ)
    (hΔ : ∀ S ⊆ U, IsCompact S → Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖cutoffCurrent χ (b n) (α n) (z, w) -
        (cutoffCurrent χ (b n) (α n) (z, w)).compContinuousLinearMap (L n (z, w))‖) p
        (volume.restrict S)) atTop (𝓝 0))
    (hr : Tendsto r atTop atTop) (hh₀ : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ y ∈ s ×ˢ closedBall (0 : ℂ) R, ∀ R', c₀ * h n ≤ R' →
      (∀ z ∈ Z n, R' ≤ dist y z) →
      max (1 - normSq (α n y)) 0 ≤
        C / r n * max (1 - normSq (α n y)) 0 + C / r n + C * Real.exp (-(c * R' / h n)))
    (hZ : ∀ᶠ n in atTop, ∀ z ∈ Z n, z.1 ∈ s ∧ ∃ ρ₁, 0 ≤ ρ₁ ∧ ρ₁ ≤ ρ n ∧
      closedBall z.2 ρ₁ ⊆ closedBall 0 R ∧
      (∀ θ, χ (normSq (α n (z.1, circleMap z.2 ρ₁ θ))) = 1) ∧
      0 < (Contour.windingNumber (α n ∘ Prod.mk z.1 ∘ circleMap z.2 ρ₁) (-π) π 0).re) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ : ℂ → Multiset ℂ,
      (∀ z ∈ U, Multiset.card (R₀ z) = m) ∧
      (∀ x ∈ U, ∃ (ι : Type) (_ : Fintype ι) (k N : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
        (∀ a, 0 < k a) ∧ (∀ a, 0 < N a) ∧ ∑ a, N a * k a = m ∧
        (∀ s ∈ ball (0 : ℂ) ε, R₀ (x + s) = ∑ a, N a • (nthRoots (k a) s).map (v a)) ∧
        (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ nthRoots (k a) s, t ∈ ball (0 : ℂ) δ) ∧
        (∀ a, InjOn (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
        (∀ a a', a ≠ a' → ∀ t ∈ ball (0 : ℂ) δ, ∀ t' ∈ ball (0 : ℂ) δ, t ≠ 0 →
          (x + t ^ k a, v a t) ≠ (x + t' ^ k a', v a' t')) ∧
        (∀ a, MapsTo (fun t ↦ x + t ^ k a) (ball 0 δ) U) ∧
        (∀ a, ContDiffOn ℝ 1 (v a) (ball 0 δ)) ∧
        (∀ a, IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
          (normalModelStructure (ν₀ · 1) (μ₀ · 1)) (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
        ((R₀ x).Nodup → ∀ a, k a = 1 ∧ N a = 1)) ∧
      Tendsto (fun n ↦ hausdorffEDist (Z (φ n)) {y | y.1 ∈ s ∧ y.2 ∈ R₀ y.1}) atTop (𝓝 0) ∧
      (∀ σ < 1, ∀ y : ℕ → ℂ × ℂ, (∀ᶠ n in atTop,
          y n ∈ s ×ˢ closedBall (0 : ℂ) R ∧ normSq (α (φ n) (y n)) ≤ σ) →
        ∀ y₀, Tendsto y atTop (𝓝 y₀) → y₀.1 ∈ s ∧ y₀.2 ∈ R₀ y₀.1) ∧
      ∀ a : ℝ, (∀ᶠ n in atTop, ∃ z ∈ Z n, ‖z.2‖ = a) → ∃ x ∈ s, ∃ w ∈ R₀ x, ‖w‖ = a := by
  have hα₂ (n : ℕ) : ContDiff ℝ 2 (α n) := (hα n).of_le (by simp)
  have hb₁ (n : ℕ) : ContDiff ℝ 1 (b n) := (hb n).of_le (by simp)
  have hχ₁' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hΘ (n : ℕ) (z : ℂ) (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) R) :
      cutoffCurrent χ (b n) (α n) (z, w) = 0 :=
    cutoffCurrent_eq_zero_of_notMem_closedBall (by norm_num) (hα₂ n) hχ₁ (hR n) z hw
  have hmom (n : ℕ) (z : ℂ) (k : ℕ) :
      ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ (b n) (α n) (Prod.mk z)) R =
        sliceMoment ((2 * π)⁻¹ • cutoffCurrent χ (b n) (α n)) (· ^ k) z :=
    integral_posSliceMeasure_sub_integral_negSliceMeasure_sliceDensity_prodMk (hα₂ n) (hb₁ n) hχ₁'
      hχ₀ (hΘ n) z (continuous_pow k)
  -- The compactness theorem for the normalized currents `Θ n / 2π`, whose hypotheses are those
  -- on the normalized slices.
  obtain ⟨φ, hφ, R₀, hcard, hslice, hJ, -⟩ :=
    exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn hp hU hUc
      (T := fun n ↦ (2 * π)⁻¹ • cutoffCurrent χ (b n) (α n)) (R := R)
      (fun n ↦ (contDiff_cutoffCurrent (m := ∞) (n := ∞) ((hα n).of_le (by simp)) (hb n) hχ hχ₀
        (by simp)).const_smul (2 * π)⁻¹)
      (fun n z w hw ↦ by simp [hΘ n z w hw])
      (fun n z _ w ↦ by
        rw [extDeriv_smul, extDeriv_cutoffCurrent ((hα n).of_le (by simp)) ((hb n).of_le (by simp))
          (hχ.of_le (by simp)) hχ₀, Pi.zero_apply, smul_zero])
      hL₁ hL₂ hνc hμc hνΛ hμΛ hν hν₀ hμ hμ₀
      (fun n z hz ↦ (integral_slice_eq_measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
        (hα₂ n) (hb₁ n) hχ₁' hχ₀ (hΘ n) z).trans (hmass n z hz))
      (fun δ hδ ↦ (hneg δ hδ).mono fun n hn z hz ↦
        (integral_max_neg_slice_eq_measureReal_negSliceMeasure (hα₂ n) (hb₁ n) hχ₁' hχ₀
          (hΘ n z)).trans_le (hn z hz))
      (fun S hSU hS δ hδ ↦ (hvar S hSU hS δ hδ).mono fun n hn z hz ↦
        (integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_prodMk (hα₂ n)
          (hb₁ n) hχ₁' hχ₀ (hΘ n) z m).symm.trans_le (hn z hz))
      (fun S hSU hS ↦ by
        simp_rw [eLpNorm_integral_norm_smul_sub_compContinuousLinearMap]
        simpa using ENNReal.Tendsto.const_mul (a := ‖(2 * π)⁻¹‖ₑ) (hΔ S hSU hS)
          (Or.inr eNorm_ne_top))
  -- Along the subsequence, the moments of the normalized slices converge uniformly on `s` to the
  -- power sums of the `R₀ z`, and the hypotheses of the support estimate hold over `s`.
  have hφt := hφ.tendsto_atTop
  have hsupp := tendsto_hausdorffEDist_setOf_mem_and_retention (b := fun n ↦ b (φ n))
    (α := fun n ↦ α (φ n)) (Z := fun n ↦ Z (φ n)) (r := fun n ↦ r (φ n)) (R₀ := R₀) hc
    (fun n ↦ hα₂ _) (fun n ↦ hb₁ _) hχ₁' hχ₀ hχ₁ (fun n ↦ hR _) (hr.comp hφt)
    (hφt.eventually hh₀) (hh.comp hφt) (hρ.comp hφt)
    (Eventually.of_forall fun n x hx ↦ hmass (φ n) x (hsU hx))
    (fun δ hδ ↦ hφt.eventually ((hneg δ hδ).mono fun n hn x hx ↦ hn x (hsU hx)))
    (fun δ hδ ↦ hφt.eventually (hvar s hsU hs δ hδ)) (hφt.eventually hbound)
    (hφt.eventually hZ) hs (fun x hx ↦ hcard x (hsU hx)) fun k _ _ ↦
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hslice _ (continuous_pow k)) s hsU
        hs).congr (Eventually.of_forall fun n x _ ↦ (hmom (φ n) x k).symm)
  exact ⟨φ, hφ, R₀, hcard, hJ, hsupp.1, hsupp.2.1, fun a ha ↦ hsupp.2.2 a (hφt.eventually ha)⟩

end TauCeti.SeibergWitten
