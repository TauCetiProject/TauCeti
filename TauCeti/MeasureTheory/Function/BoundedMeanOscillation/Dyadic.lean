/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Lp
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration
public import TauCeti.Probability.Process.JohnNirenberg.Terminal
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Differentiation

/-!
# Mean oscillation along a shifted dyadic filtration, and the John–Nirenberg inequality on cubes

Let `μ` be an additive Haar measure on `ℝᵈ = ι → ℝ`, `f : ℝᵈ → F` and `0 < q`. Along the shifted
dyadic filtration with shift `a` (`TauCeti.shiftedDyadicFiltration`), write
`fₙ(x) = ⨍_{Q(n, x)} f dμ` for the average of `f` over the cube `Q(n, x)` of side `2⁻ⁿ` of the
grid containing `x`. For a locally integrable `f` this is the conditional expectation of `f` at
time `n` (`TauCeti.isRelativeCondExp_shiftedDyadicFiltration`).

Each cube of the grid agrees almost everywhere with an open sup-norm ball
(`TauCeti.shiftedDyadicCube_ae_eq_ball`), so the `q`-th order mean oscillation of `f` on it is at
most the `BMO^q` seminorm `‖f‖_{BMO^q}` (`TauCeti.bmoSeminormLp`). A set `A` measurable at time `n`
is a disjoint union of cubes of side `2⁻ⁿ`, on each of which `fₙ` is the average of `f`. Summing
over these cubes gives

`∫_A ‖f - fₙ‖ ^ q dμ ≤ ‖f‖_{BMO^q} ^ q μ(A)`

(`TauCeti.setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul`),
with no measurability or integrability assumption on `f`. Dividing by `μ(A)`, every power mean
`(⨍_A ‖f - fₙ‖ ^ q dμ) ^ (1 / q)` is at most `‖f‖_{BMO^q}`
(`TauCeti.setLAverage_enorm_sub_setAverage_shiftedDyadicCube_rpow_rpow_inv_le_bmoSeminormLp`).
For a locally integrable `f` these power means, taken over all times `n` and all such `A`, define
the martingale `BMO^q` norm of `f` along the filtration (the terminal conditional oscillation
`TauCeti.terminalConditionalOscillation`), so that norm is at most the `BMO^q` seminorm on cubes
(`TauCeti.terminalConditionalOscillation_shiftedDyadicFiltration_le_bmoSeminormLp`). Conversely,
every cube of the grid is a test set of the martingale norm
(`TauCeti.setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_terminalConditionalOscillation`).

## Comparison of orders

With the regularity of the filtration for Haar measures
(`TauCeti.exists_shiftedDyadicFiltration_sub_one_superset_addHaar_le`, constant `2ᵈ` in dimension
`d`) and Lebesgue differentiation along the grid, the John–Nirenberg inequality for martingale
`BMO` on regular filtrations compares the martingale norms of different orders. Moving an arbitrary
cube onto the unit dyadic cube by a dilation and a translation, which leave the `BMO^q` seminorm
unchanged, gives the John–Nirenberg inequality on cubes. For a locally integrable `f`, `p > 0` and
`κ(p, q) = TauCeti.johnNirenbergFactor p q`:

* `‖f‖_{BMO^p} ≤ κ(p, q) 2 ^ (d / q) ‖f‖_{BMO^q}` for `q ≥ 1`
  (`TauCeti.bmoSeminormLp_le_johnNirenbergFactor_mul_of_one_le`);
* `‖f‖_{BMO^p} ≤ κ(p, q) (1 + 2ᵈ) ^ (1 / q) ‖f‖_{BMO^q}` for `0 < q ≤ 1`
  (`TauCeti.bmoSeminormLp_le_johnNirenbergFactor_mul_of_le_one`).

Together with the monotonicity `‖f‖_{BMO^q} ≤ ‖f‖_{BMO^p}` for `0 < q ≤ p`
(`TauCeti.bmoSeminormLp_le_bmoSeminormLp_of_exponent_le`), all the seminorms of positive order are
equivalent on locally integrable functions with values in a Banach space `F`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 187–191 and 196–199.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {q : ℝ}

/-- **Dyadic cube averages oscillate by at most the `BMO^q` seminorm.** For `0 < q` and a set `A`
measurable at time `n` of a shifted dyadic filtration, the `q`-th power of the distance between `f`
and its average over the cube of side `2⁻ⁿ` containing the point integrates over `A` to at most
`‖f‖_{BMO^q} ^ q μ(A)`. -/
theorem setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul
    (hq : 0 < q) (f : (ι → ℝ) → F) {a : ι → Fin 3} {n : ℤ} {A : Set (ι → ℝ)}
    (hA : MeasurableSet[shiftedDyadicFiltration a n] A) :
    ∫⁻ x in A, ‖f x - ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ‖ₑ ^ q
      ∂μ ≤ bmoSeminormLp f q μ ^ q * μ A := by
  -- `A` is the disjoint union of the cubes of level `-n` that it meets.
  have hAU := biUnion_shiftedDyadicCube_image_shiftedDyadicIndex hA
  set T := shiftedDyadicIndex a (-n) '' A
  have hT : T.Countable := T.to_countable
  have hdisj : T.PairwiseDisjoint (shiftedDyadicCube a (-n)) :=
    fun _ _ _ _ h => disjoint_shiftedDyadicCube.2 h
  have hmeas : ∀ m ∈ T, MeasurableSet (shiftedDyadicCube a (-n) m) :=
    fun m _ => measurableSet_shiftedDyadicCube a _ m
  rw [← hAU, lintegral_biUnion hT hmeas hdisj, measure_biUnion hT hdisj hmeas,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  -- On the cube at position `m`, the cube of level `-n` containing the point is that cube.
  rw [setLIntegral_congr_fun (measurableSet_shiftedDyadicCube a _ m) fun x hx => by
    rw [mem_shiftedDyadicCube.1 hx]]
  -- The cube agrees a.e. with a ball, so its mean oscillation is at most the `BMO^q` seminorm.
  rw [← measure_mul_setLAverage _ (measure_shiftedDyadicCube_ne_top a _ _), mul_comm]
  gcongr
  exact (ENNReal.rpow_inv_le_iff hq).1
    (setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp_of_ae_eq_ball
      (shiftedDyadicCube_ae_eq_ball μ a _ _))

/-- **Dyadic cube averages oscillate by at most the `BMO^q` seminorm**, in power-mean form. For
`0 < q` and a set `A` measurable at time `n` of a shifted dyadic filtration, the power mean over
`A` of order `q` of the distance between `f` and its average over the cube of side `2⁻ⁿ`
containing the point is at most `‖f‖_{BMO^q}`. -/
theorem setLAverage_enorm_sub_setAverage_shiftedDyadicCube_rpow_rpow_inv_le_bmoSeminormLp
    (hq : 0 < q) (f : (ι → ℝ) → F) {a : ι → Fin 3} {n : ℤ} {A : Set (ι → ℝ)}
    (hA : MeasurableSet[shiftedDyadicFiltration a n] A) :
    (⨍⁻ x in A, ‖f x - ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ‖ₑ ^ q
      ∂μ) ^ q⁻¹ ≤ bmoSeminormLp f q μ := by
  rw [ENNReal.rpow_inv_le_iff hq, setLAverage_eq]
  exact ENNReal.div_le_of_le_mul
    (setLIntegral_enorm_sub_setAverage_shiftedDyadicCube_rpow_le_bmoSeminormLp_rpow_mul hq f hA)

/-- **The martingale `BMO^q` norm along a shifted dyadic filtration is at most the `BMO^q` seminorm
on cubes.** For `0 < q`, the terminal conditional `q`-oscillation of `f` about its averages over
the cubes of the grid is at most `‖f‖_{BMO^q}`. -/
theorem terminalConditionalOscillation_shiftedDyadicFiltration_le_bmoSeminormLp (hq : 0 < q)
    (f : (ι → ℝ) → F) (a : ι → Fin 3) :
    terminalConditionalOscillation μ (shiftedDyadicFiltration a)
        (fun n x => ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) f q ≤
      bmoSeminormLp f q μ :=
  terminalConditionalOscillation_le_iff.2 fun _ _ hA _ _ =>
    setLAverage_enorm_sub_setAverage_shiftedDyadicCube_rpow_rpow_inv_le_bmoSeminormLp hq f hA

omit [Fintype ι] [μ.IsAddHaarMeasure] in
/-- **Each cube of a shifted dyadic grid tests the terminal conditional oscillation.** The `p`-th
order mean oscillation of `f` on a cube of the grid with shift `a` is at most the terminal
conditional `p`-oscillation of `f` about its cube averages along the shifted dyadic filtration
with shift `a`. -/
theorem setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_terminalConditionalOscillation
    [Finite ι] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] (f : (ι → ℝ) → F) (p : ℝ)
    (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    (⨍⁻ x in shiftedDyadicCube a k m, ‖f x - ⨍ y in shiftedDyadicCube a k m, f y ∂μ‖ₑ ^ p ∂μ) ^
        p⁻¹ ≤
      terminalConditionalOscillation μ (shiftedDyadicFiltration a)
        (fun n x => ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) f p := by
  have := Fintype.ofFinite ι
  -- The cube is measurable at time `-k`, where the cube average at each of its points is the
  -- average over the cube itself.
  have hD := measurableSet_shiftedDyadicFiltration_shiftedDyadicCube a (n := -k) (neg_neg k).le m
  have hpos : 0 < μ (shiftedDyadicCube a k m) :=
    (measure_ball_pos μ _ (by positivity)).trans_le
      (measure_mono (ball_subset_shiftedDyadicCube a k m))
  refine le_trans (le_of_eq ?_)
    (le_terminalConditionalOscillation hD hpos (measure_shiftedDyadicCube_ne_top a k m).lt_top)
  congr 1
  refine setLAverage_congr_fun (measurableSet_shiftedDyadicCube a k m) fun x hx => ?_
  simp only [neg_neg, mem_shiftedDyadicCube.1 hx]

section Comparison

/-! ### Comparison of the `BMO^p` seminorms of different orders -/

variable {p : ℝ}

/-- If the terminal conditional oscillations along the standard dyadic filtration satisfy
`T_p ≤ C T_q` for every locally integrable function, then `‖f‖_{BMO^p} ≤ C ‖f‖_{BMO^q}`: every
cube is the image of the unit dyadic cube under a dilation followed by a translation, which leave
the `BMO^q` seminorm unchanged. -/
private theorem bmoSeminormLp_le_mul_of_terminalConditionalOscillation_le {C : ℝ≥0∞}
    (hp : 0 < p) (hq : 0 < q)
    (hC : ∀ g : (ι → ℝ) → F, LocallyIntegrable g μ →
      terminalConditionalOscillation μ (shiftedDyadicFiltration 0)
          (fun n x => ⨍ y in shiftedDyadicCube 0 (-n) (shiftedDyadicIndex 0 (-n) x), g y ∂μ) g p ≤
        C * terminalConditionalOscillation μ (shiftedDyadicFiltration 0)
          (fun n x => ⨍ y in shiftedDyadicCube 0 (-n) (shiftedDyadicIndex 0 (-n) x), g y ∂μ) g q)
    {f : (ι → ℝ) → F} (hf : LocallyIntegrable f μ) :
    bmoSeminormLp f p μ ≤ C * bmoSeminormLp f q μ := by
  refine bmoSeminormLp_le fun c r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]
  -- Move the ball `B(c, r)` onto the ball `B(c₀, 1 / 2)`, which is a.e. the unit dyadic cube.
  set c₀ : ι → ℝ := fun _ => 2⁻¹
  set t : ℝ := 2 * r with ht_def
  have ht : t ≠ 0 := by positivity
  have hcr : ball c r = ball (t • c₀ + (c - t • c₀)) (‖t‖ * 2⁻¹) := by
    rw [add_sub_cancel, Real.norm_of_nonneg (by positivity), ht_def]
    ring_nf
  set g : (ι → ℝ) → F := fun x => f (t • x + (c - t • c₀))
  have hg : LocallyIntegrable g μ := by
    have h₁ : LocallyIntegrable (fun y => f (y + (c - t • c₀))) μ :=
      locallyIntegrableOn_univ.1
        ((hf.locallyIntegrableOn univ).comp_add_right_of_mapsTo (mapsTo_univ _ _))
    exact locallyIntegrableOn_univ.1
      ((h₁.locallyIntegrableOn univ).comp_smul_of_mapsTo ht (mapsTo_univ _ _))
  have hbmo : bmoSeminormLp g q μ = bmoSeminormLp f q μ :=
    (bmoSeminormLp_comp_smul (fun y => f (y + (c - t • c₀))) ht).trans
      (bmoSeminormLp_comp_add_right f _)
  have hae : ball c₀ 2⁻¹ =ᵐ[μ] shiftedDyadicCube (0 : ι → Fin 3) 0 0 := by
    simpa [c₀] using (shiftedDyadicCube_ae_eq_ball μ (0 : ι → Fin 3) 0 0).symm
  rw [hcr, ← setLAverage_enorm_sub_setAverage_rpow_comp_smul_add_ball f p ht, setAverage_congr hae,
    setLAverage_congr hae, ← hbmo]
  calc _ ≤ terminalConditionalOscillation μ (shiftedDyadicFiltration 0)
          (fun n x => ⨍ y in shiftedDyadicCube 0 (-n) (shiftedDyadicIndex 0 (-n) x), g y ∂μ) g p :=
        setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_terminalConditionalOscillation g p 0 0 0
    _ ≤ _ := hC g hg
    _ ≤ C * bmoSeminormLp g q μ := by
        gcongr
        exact terminalConditionalOscillation_shiftedDyadicFiltration_le_bmoSeminormLp hq g 0

variable [CompleteSpace F]

/-- The hypotheses of the John–Nirenberg inequality for terminal oscillations hold along a shifted
dyadic filtration: the cube averages of a locally integrable `f` are strongly adapted, converge to
`f` almost everywhere, and the filtration is regular with constant `2ᵈ`. -/
private theorem stronglyAdapted_tendsto_regular_shiftedDyadicFiltration {f : (ι → ℝ) → F}
    (hf : LocallyIntegrable f μ) (a : ι → Fin 3) :
    StronglyAdapted (shiftedDyadicFiltration a)
        (fun n x => ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℤ =>
        ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) atTop (𝓝 (f x))) ∧
      ∀ (k : ℤ) (A : Set (ι → ℝ)), MeasurableSet[shiftedDyadicFiltration a k] A → 0 < μ A →
        μ A < ∞ → ∃ G, MeasurableSet[shiftedDyadicFiltration a (k - 1)] G ∧ A ⊆ G ∧
          μ G ≤ ((2 ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) * μ A := by
  refine ⟨fun n => stronglyMeasurable_comp_shiftedDyadicIndex a n
    (fun m => ⨍ y in shiftedDyadicCube a (-n) m, f y ∂μ),
    hf.ae_tendsto_setAverage_shiftedDyadicCube a, fun k A hA _ _ => ?_⟩
  obtain ⟨G, hG, hAG, hGA⟩ := exists_shiftedDyadicFiltration_sub_one_superset_addHaar_le μ hA
  exact ⟨G, hG, hAG, by rwa [ENNReal.coe_pow, ENNReal.coe_ofNat]⟩

/-- **The John–Nirenberg inequality on cubes, orders `q ≥ 1`.** For a locally integrable `f` on
`ℝᵈ` with an additive Haar measure, `p > 0` and `q ≥ 1`, the `BMO^p` seminorm on cubes is at most
`κ(p, q) 2 ^ (d / q)` times the `BMO^q` seminorm, where `κ(p, q) = TauCeti.johnNirenbergFactor p q`
is the constant of the John–Nirenberg inequality for adapted sequences. -/
theorem bmoSeminormLp_le_johnNirenbergFactor_mul_of_one_le {f : (ι → ℝ) → F}
    (hf : LocallyIntegrable f μ) (hp : 0 < p) (hq : 1 ≤ q) :
    bmoSeminormLp f p μ ≤
      ENNReal.ofReal (johnNirenbergFactor p q) * 2 ^ (Fintype.card ι / q) *
        bmoSeminormLp f q μ := by
  refine bmoSeminormLp_le_mul_of_terminalConditionalOscillation_le hp (zero_lt_one.trans_le hq)
    (fun g hg => ?_) hf
  obtain ⟨hga, hlim, hK⟩ := stronglyAdapted_tendsto_regular_shiftedDyadicFiltration hg 0
  have h := terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_one_le hga
    (fun n => isRelativeCondExp_shiftedDyadicFiltration 0 hg n)
    (fun n => hg.sigmaIntegrable_shiftedDyadicFiltration 0 n) hlim hK hp hq
  rwa [ENNReal.coe_pow, ENNReal.coe_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← div_eq_mul_inv] at h

/-- **The John–Nirenberg inequality on cubes, orders `q ≤ 1`.** For a locally integrable `f` on
`ℝᵈ` with an additive Haar measure, `p > 0` and `0 < q ≤ 1`, the `BMO^p` seminorm on cubes is at
most `κ(p, q) (1 + 2ᵈ) ^ (1 / q)` times the `BMO^q` seminorm, where
`κ(p, q) = TauCeti.johnNirenbergFactor p q` is the constant of the John–Nirenberg inequality for
adapted sequences. -/
theorem bmoSeminormLp_le_johnNirenbergFactor_mul_of_le_one {f : (ι → ℝ) → F}
    (hf : LocallyIntegrable f μ) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1) :
    bmoSeminormLp f p μ ≤
      ENNReal.ofReal (johnNirenbergFactor p q) * (1 + 2 ^ Fintype.card ι) ^ q⁻¹ *
        bmoSeminormLp f q μ := by
  refine bmoSeminormLp_le_mul_of_terminalConditionalOscillation_le hp hq (fun g hg => ?_) hf
  obtain ⟨hga, hlim, hK⟩ := stronglyAdapted_tendsto_regular_shiftedDyadicFiltration hg 0
  have h := terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_le_one hga hlim hK hp hq
    hq1
  rwa [ENNReal.coe_pow, ENNReal.coe_ofNat] at h

end Comparison

end TauCeti
