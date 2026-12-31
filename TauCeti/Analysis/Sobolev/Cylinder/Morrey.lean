/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Morrey's estimate on the cylinder

Let `V` be a real Banach space. Sections of the trivial bundle with fibre `V` over the cylinder
`ℝ × S¹` are maps `ξ : ℝ × ℝ → V` of period one in the second variable `t`, and the fundamental
domain of the cylinder is the strip `ℝ × [0, 1]` with its Lebesgue measure
`TauCeti.StripSobolev.stripMeasure`. The `W^{1,p}` norm of a `C¹` section is, up to a factor
between `1` and `3 ^ (1 / p)`, the `Lᵖ` norm on the strip of its jet
`TauCeti.StripSobolev.jet ξ = (ξ, ∂s ξ, ∂t ξ)`.

The cylinder has dimension two, so for `p > 2` Morrey's inequality bounds a section pointwise by
its `W^{1,p}` norm: there is a constant `C`, depending on `p`, with

`‖ξ z‖ ≤ C ‖jet ξ‖_{Lᵖ(ℝ × [0, 1])}`

for every `C¹` section `ξ` of period one in `t` and every point `z`
(`TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_jet`). No decay of `ξ` at the ends is
assumed: if the right-hand side is finite, the bound holds anyway. Applied to differences, the
same constant bounds `‖ξ z - η z‖` by the `Lᵖ` norm of `jet (ξ - η)`, so sections whose jets
converge in `Lᵖ` converge uniformly.

The proof applies Morrey's supremum bound on the unit ball `B` about `z`
(`TauCeti.exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv`), which bounds `ξ z` by the `Lᵖ(B)`
norms of `ξ` and of its derivative, with a constant independent of `z` since all unit balls have
the same measure; so `‖ξ z‖ ≤ C ‖jet ξ‖_{Lᵖ(B)}` for every `C¹` map `ξ`, periodic or not
(`TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_jet_restrict_ball`). In the sup norm
of `ℝ × ℝ` the ball `B` is a square of side two, which lies in two consecutive strips
`ℝ × [τ, τ + 1]`. For a function of period one in `t` the integral over each of them equals the
integral over `ℝ × [0, 1]` (`TauCeti.setLIntegral_prod_Icc_add_eq_of_periodic`), so the
`Lᵖ(B)` norm of a periodic section is at most twice its `Lᵖ` norm on the strip
(`TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_two_mul_of_periodic`). Likewise the ball
lies in three periods of the window `(z.1 - 1, z.1 + 1) × [0, 1]`, so the integral over `B` of a
function of period one in `t` is at most three times its integral over that window
(`TauCeti.CylinderSobolev.setLIntegral_ball_le_three_mul_setLIntegral_Ioo_prod_of_periodic`); this
localizes Morrey's estimate to windows of the strip. By Hölder's inequality, the `L²` norms over
unit balls of the sum of a bounded measurable map and of a measurable map in `Lᵖ` on the strip of
period one in `t`, `2 ≤ p < ∞`, are bounded uniformly in the centre
(`TauCeti.CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le`); for maps measurable on
a band `A × ℝ` the same holds for the unit balls in the band
(`TauCeti.CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le_of_subset`).

For points `z` and `w` at distance at most one there is also the Hölder bound

`‖ξ z - ξ w‖ ≤ C ‖jet ξ‖_{Lᵖ(ℝ × [0, 1])} ‖z - w‖^{1 - 2 / p}`

(`TauCeti.CylinderSobolev.exists_dist_le_mul_eLpNorm_jet`). It follows from Morrey's two-point
inequality on the ball of radius `‖z - w‖` about the midpoint of `z` and `w`
(`TauCeti.dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt`), which bounds `‖ξ z - ξ w‖` by the
`Lᵖ` norm of the derivative of `ξ` on that ball. The ball lies in the unit ball about the
midpoint, where the `Lᵖ` norm of the jet is at most twice its `Lᵖ` norm on the strip, as above.

This is the Sobolev embedding that turns the `Lᵖ` form of the quadratic estimate for the Floer
operator, stated with sup norms of the increments, into a `W^{1,p}` estimate
(`exists_pos_forall_eLpNorm_floerOperator_sub_floerOperator_sub_floerLinearization_le_jet` in
`TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces.
-/

public section

namespace TauCeti.CylinderSobolev

open MeasureTheory Metric Set Module
open StripSobolev (jet stripMeasure eLpNorm_le_eLpNorm_jet eLpNorm_fderiv_le_two_mul_eLpNorm_jet
  continuous_jet)
open scoped ENNReal NNReal

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Unit balls of the cylinder.** The integral over a ball of radius one of a function
which has period one in `t` almost everywhere is at most twice its integral over the strip
`ℝ × [0, 1]`. -/
theorem setLIntegral_ball_le_two_mul_of_periodic {g : ℝ × ℝ → ℝ≥0∞}
    (hper : ∀ᵐ y : ℝ × ℝ, g (y.1, y.2 + 1) = g y) (z : ℝ × ℝ) :
    ∫⁻ y in ball z 1, g y ≤ 2 * ∫⁻ y, g y ∂stripMeasure := by
  have hsub : ball z 1 ⊆
      (univ : Set ℝ) ×ˢ Icc (z.2 - 1) (z.2 - 1 + 1) ∪ (univ : Set ℝ) ×ˢ Icc z.2 (z.2 + 1) := by
    intro y hy
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hy
    obtain ⟨-, h₁, h₂⟩ := hy
    rcases le_total y.2 z.2 with h | h
    · exact Or.inl ⟨mem_univ _, by linarith, by linarith⟩
    · exact Or.inr ⟨mem_univ _, h, by linarith⟩
  have hstrip (τ : ℝ) :
      ∫⁻ y in (univ : Set ℝ) ×ˢ Icc τ (τ + 1), g y = ∫⁻ y, g y ∂stripMeasure := by
    simpa only [zero_add, stripMeasure, Measure.volume_eq_prod] using
      setLIntegral_prod_Icc_add_eq_of_periodic (μ := volume) (ae_restrict_of_ae hper) τ 0
  calc ∫⁻ y in ball z 1, g y
      ≤ ∫⁻ y in (univ : Set ℝ) ×ˢ Icc (z.2 - 1) (z.2 - 1 + 1) ∪
          (univ : Set ℝ) ×ˢ Icc z.2 (z.2 + 1), g y := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = 2 * ∫⁻ y, g y ∂stripMeasure := by rw [hstrip, hstrip, two_mul]

/-- **`Lᵖ` norms over unit balls of the cylinder.** The `Lᵖ` norm over a ball of radius one of a
function which has period one in `t` almost everywhere is at most twice its `Lᵖ` norm on the strip,
for `1 ≤ p ≤ ∞`. No measurability is assumed. -/
theorem eLpNorm_restrict_ball_le_two_mul_of_periodic {f : ℝ × ℝ → E}
    (hper : ∀ᵐ y : ℝ × ℝ, f (y.1, y.2 + 1) = f y) {p : ℝ≥0∞} (hp : 1 ≤ p) (z : ℝ × ℝ) :
    eLpNorm f p (volume.restrict (ball z 1)) ≤ 2 * eLpNorm f p stripMeasure := by
  -- If `f` is not almost everywhere strongly measurable on the strip, the right side is infinite.
  by_cases hs : AEStronglyMeasurable f stripMeasure
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hs]
  have hf : AEStronglyMeasurable f volume := by
    obtain ⟨g, hg, hgper, hgf⟩ := exists_stronglyMeasurable_periodic_ae_eq hs
    exact ⟨g, hg, ae_of_ae_stripMeasure_of_periodic
      (hper.mono fun y hy ↦ by rw [hy, hgper]) (hgf.mono fun _ h ↦ h.symm)⟩
  rcases eq_or_ne p ∞ with rfl | hp'
  · have hbound : ∀ᵐ y : ℝ × ℝ, ‖f y‖ₑ ≤ eLpNorm f ∞ stripMeasure :=
      ae_of_ae_stripMeasure_of_periodic (hper.mono fun y hy ↦ by rw [hy]) (by
        rw [eLpNorm_exponent_top hs]
        exact ae_le_eLpNormEssSup)
    rw [eLpNorm_exponent_top hf.restrict]
    exact (essSup_le_of_ae_le _ (ae_restrict_of_ae hbound)).trans
      (le_mul_of_one_le_left zero_le one_le_two)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 / p.toReal ≤ 1 := by
    have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    exact (div_le_one (by linarith)).2 this
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hs]
  calc (∫⁻ y in ball z 1, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (2 * ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂stripMeasure) ^ (1 / p.toReal) := by
        gcongr
        exact setLIntegral_ball_le_two_mul_of_periodic (hper.mono fun y hy ↦ by rw [hy]) z
    _ = 2 ^ (1 / p.toReal) * (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂stripMeasure) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ 2 * (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂stripMeasure) ^ (1 / p.toReal) := by
        gcongr
        exact ENNReal.rpow_le_self_of_one_le one_le_two hp1

/-- **Local `L²` bounds from `L^q` bounds.** Let `f` and `g` be measurable maps on the plane with
`‖f‖ ≤ M`, and let `g` have period one in `t` and lie in `L^q` on the strip, `2 ≤ q < ∞`. Then
the integrals of `‖f + g‖²` over the balls of radius one are bounded. -/
theorem exists_forall_setLIntegral_ball_enorm_add_sq_le {q : ℝ≥0∞} (hq : 2 ≤ q) (hqt : q ≠ ∞)
    {f g : ℝ × ℝ → E} {M : ℝ} (hf : AEStronglyMeasurable f volume) (hfM : ∀ z, ‖f z‖ ≤ M)
    (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgq : MemLp g q stripMeasure) :
    ∃ E : ℝ≥0, ∀ z, ∫⁻ y in ball z 1, ‖f y + g y‖ₑ ^ 2 ≤ E := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hq1 : 1 ≤ q := one_le_two.trans hq
  set b : ℝ≥0∞ := volume (ball (0 : ℝ × ℝ) 1)
  have hb : b ≠ ∞ := measure_ball_lt_top.ne
  have hexp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (ENNReal.toReal_mono hqt hq)
  set E : ℝ≥0∞ := b ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M +
    2 * eLpNorm g q stripMeasure * b ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hE : E ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hb) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hgq.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hexp hb)⟩
  refine ⟨(E ^ 2).toNNReal, fun z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.pow_ne_top hE)]
  have hbz : volume.restrict (ball z 1) univ = b := by
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have h₁ : eLpNorm f 2 (volume.restrict (ball z 1)) ≤
      b ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M :=
    hbz ▸ eLpNorm_le_of_ae_bound hf.restrict (ae_of_all _ hfM)
  have h₂ : eLpNorm g 2 (volume.restrict (ball z 1)) ≤
      2 * eLpNorm g q stripMeasure * b ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hg.aestronglyMeasurable).trans ?_
    rw [hbz]
    lift q to ℝ≥0 using hqt
    gcongr
    exact eLpNorm_restrict_ball_le_two_mul_of_periodic
      (.of_forall fun y ↦ hgper y.1 y.2) (mod_cast hq1) z
  have h := (eLpNorm_add_le (μ := volume.restrict (ball z 1)) (f := f) (g := g)
    one_le_two).trans (add_le_add h₁ h₂)
  have hsq := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict (ball z 1)) (f := f + g)
    (p := 2) two_ne_zero (hf.add hg.aestronglyMeasurable).restrict
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat, Pi.add_apply] at hsq
  exact hsq ▸ pow_le_pow_left h 2

/-- **Local `L²` bounds from `L^q` bounds on a band.** Let `A ⊆ ℝ` be measurable, and let `f` and
`g` be measurable on the band `A × ℝ`, with `‖f‖ ≤ M` there. Let `g` have period one in `t` over `A`
and lie in `L^q` on `A × [0, 1]`, `2 ≤ q < ∞`. Then the integrals of `‖f + g‖²` over the balls of
radius one contained in the band are bounded. For `A = ℝ` this is
`TauCeti.CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le`. -/
theorem exists_forall_setLIntegral_ball_enorm_add_sq_le_of_subset {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hqt : q ≠ ∞) {A : Set ℝ} (hA : MeasurableSet A) {f g : ℝ × ℝ → E} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (A ×ˢ univ)))
    (hfM : ∀ z ∈ A ×ˢ univ, ‖f z‖ ≤ M) (hg : StronglyMeasurable ((A ×ˢ univ).indicator g))
    (hgper : ∀ s ∈ A, ∀ t, g (s, t + 1) = g (s, t))
    (hgq : MemLp g q (stripMeasure.restrict (A ×ˢ univ))) :
    ∃ E : ℝ≥0, ∀ z, ball z 1 ⊆ A ×ˢ univ → ∫⁻ y in ball z 1, ‖f y + g y‖ₑ ^ 2 ≤ E := by
  have hS : MeasurableSet (A ×ˢ (univ : Set ℝ)) := hA.prod .univ
  -- Extend `f` and `g` by zero to the plane.
  have hbd (z : ℝ × ℝ) : ‖(A ×ˢ univ).indicator f z‖ ≤ max M 0 := by
    by_cases hz : z ∈ A ×ˢ univ
    · simpa only [indicator_of_mem hz] using (hfM z hz).trans (le_max_left _ _)
    · simp [indicator_of_notMem hz]
  have hper (s t : ℝ) :
      (A ×ˢ univ).indicator g (s, t + 1) = (A ×ˢ univ).indicator g (s, t) := by
    by_cases hs : s ∈ A
    · simp [indicator, hs, hgper s hs t]
    · simp [indicator, hs]
  obtain ⟨E, hE⟩ := exists_forall_setLIntegral_ball_enorm_add_sq_le hq hqt
    ((aestronglyMeasurable_indicator_iff hS).2 hf) hbd hg hper
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hgq)
  refine ⟨E, fun z hz ↦ (setLIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_).trans_le
    (hE z)⟩
  simp only [indicator_of_mem (hz hy)]

/-- **Unit balls of the cylinder and windows.** The integral over the ball of radius one about `z`
of a function of period one in `t` is at most three times its integral over the window
`(z.1 - 1, z.1 + 1) × [0, 1]` of the strip, since the ball lies in three periods of the window. -/
theorem setLIntegral_ball_le_three_mul_setLIntegral_Ioo_prod_of_periodic {g : ℝ × ℝ → ℝ≥0∞}
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (z : ℝ × ℝ) :
    ∫⁻ y in ball z 1, g y ≤ 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, g y := by
  set n : ℤ := ⌊z.2 - 1⌋
  have hsub : ball z 1 ⊆ Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ioo (z.2 - 1) (z.2 + 1) := by
    intro y hy
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hy
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hIoo : Ioo (z.2 - 1) (z.2 + 1) ⊆ Ico (n : ℝ) (n + (3 : ℕ)) := fun t ht ↦ by
    have h₁ := Int.floor_le (z.2 - 1)
    have h₂ := Int.lt_floor_add_one (z.2 - 1)
    simp only [mem_Ioo, mem_Ico, Nat.cast_ofNat] at ht ⊢
    exact ⟨by linarith, by linarith⟩
  have hg : Function.Periodic g ((0 : ℝ), (1 : ℝ)) := fun y ↦ by
    obtain ⟨a, b⟩ := y
    simpa using hper a b
  calc ∫⁻ y in ball z 1, g y
      ≤ ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ioo (z.2 - 1) (z.2 + 1), g y := lintegral_mono_set hsub
    _ ≤ ((3 : ℕ) : ℝ≥0∞) * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, g y :=
        hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico measurableSet_Ioo hIoo
    _ = 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, g y := by norm_num

/-- **Morrey's estimate on unit balls.** For `p > 2` there is a constant `C` such that every `C¹`
map `ξ : ℝ × ℝ → V` satisfies `‖ξ z‖ ≤ C ‖jet ξ‖_{Lᵖ(B(z, 1))}` at every point `z`, where
`B(z, 1)` is the ball of radius one about `z`. -/
theorem exists_enorm_le_mul_eLpNorm_jet_restrict_ball [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ →
      ∀ z, ‖ξ z‖ₑ ≤ C * eLpNorm (jet ξ) p (volume.restrict (ball z 1)) := by
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by rw [hn]; exact_mod_cast hp
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  -- Morrey's supremum bound on the unit ball about `z`, with a constant independent of `z`
  -- since all unit balls have the same measure.
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv (μ := volume) (F := V) hp1 hp'
    1 (measure_ball_pos volume (0 : ℝ × ℝ) one_pos).ne'
  refine ⟨3 * C, fun {ξ} hξ z ↦ ?_⟩
  -- The derivative and the section are controlled by the jet.
  have hder := eLpNorm_fderiv_le_two_mul_eLpNorm_jet (μ := volume.restrict (ball z 1))
    (hξ.continuous_fderiv one_ne_zero).aestronglyMeasurable p
  have hval := eLpNorm_le_eLpNorm_jet (μ := volume.restrict (ball z 1))
    hξ.continuous.aestronglyMeasurable p
  set N := eLpNorm (jet ξ) p (volume.restrict (ball z 1))
  calc ‖ξ z‖ₑ ≤ C * (eLpNorm ξ p (volume.restrict (ball z 1)) +
        eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball z 1))) :=
        hC _ ξ z isOpen_ball ((convex_ball z 1).starConvex (mem_ball_self one_pos))
          hξ.contDiffOn (by rw [inter_self, Measure.addHaar_ball_center volume z])
    _ ≤ C * (N + 2 * N) := by gcongr
    _ = ↑(3 * C) * N := by push_cast; ring

/-- **Morrey's estimate on the cylinder.** For `p > 2` there is a constant `C` such that every
`C¹` section `ξ` of period one in `t` satisfies `‖ξ z‖ ≤ C ‖jet ξ‖_{Lᵖ(ℝ × [0, 1])}` at every
point `z`. -/
theorem exists_enorm_le_mul_eLpNorm_jet [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, ‖ξ z‖ₑ ≤ C * eLpNorm (jet ξ) p stripMeasure := by
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_jet_restrict_ball (V := V) hp
  refine ⟨2 * C, fun {ξ} hξ hper z ↦ ?_⟩
  -- The jet on the unit ball is controlled by the jet on the strip.
  have hball := eLpNorm_restrict_ball_le_two_mul_of_periodic
    (.of_forall fun y ↦ jet_add_one_of_periodic hper y.1 y.2) (ENNReal.one_le_coe_iff.2 hp1) z
  calc ‖ξ z‖ₑ ≤ C * eLpNorm (jet ξ) p (volume.restrict (ball z 1)) := hC hξ z
    _ ≤ C * (2 * eLpNorm (jet ξ) p stripMeasure) := by gcongr
    _ = ↑(2 * C) * eLpNorm (jet ξ) p stripMeasure := by push_cast; ring

/-- **Morrey's inequality on the cylinder, for nearby points.** For `p > 2` there is a constant `C`
such that every `C¹` section `ξ` of period one in `t` with jet in `Lᵖ` of the strip satisfies
`‖ξ z - ξ w‖ ≤ C ‖jet ξ‖_{Lᵖ(ℝ × [0, 1])} ‖z - w‖^{1 - 2 / p}` for `‖z - w‖ ≤ 1`. -/
theorem exists_dist_le_mul_eLpNorm_jet [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      MemLp (jet ξ) p stripMeasure → ∀ z w, dist z w ≤ 1 →
        dist (ξ z) (ξ w) ≤
          C * (eLpNorm (jet ξ) p stripMeasure).toReal * dist z w ^ (1 - 2 / (p : ℝ)) := by
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by rw [hn]; exact_mod_cast hp
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  -- Morrey's inequality on the ball about the midpoint, with a constant depending only on `p`.
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ {ξ : ℝ × ℝ → V} {z w : ℝ × ℝ} {N : ℝ≥0}, ContDiff ℝ 1 ξ →
      eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤ N →
        dist (ξ z) (ξ w) ≤ A * N * dist z w ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ)) :=
    ⟨_, fun hξ hN ↦ dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt hξ.contDiffOn hp' hN⟩
  refine ⟨A.toNNReal * 4, fun {ξ} hξ hper hj z w hzw ↦ ?_⟩
  set N := eLpNorm (jet ξ) p stripMeasure
  -- The derivative on the ball about the midpoint is controlled by the jet on the strip.
  have hN : eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤
      ((4 * N.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hj.eLpNorm_ne_top]
    calc eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖))
        ≤ eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) 1)) :=
          eLpNorm_mono_measure _
            (Measure.restrict_mono (ball_subset_ball (by rwa [← dist_eq_norm])) le_rfl)
      _ ≤ 2 * eLpNorm (jet ξ) p (volume.restrict (ball (midpoint ℝ z w) 1)) :=
          eLpNorm_fderiv_le_two_mul_eLpNorm_jet
            (hξ.continuous_fderiv one_ne_zero).aestronglyMeasurable p
      _ ≤ 2 * (2 * N) := by
          gcongr
          exact eLpNorm_restrict_ball_le_two_mul_of_periodic
            (.of_forall fun y ↦ jet_add_one_of_periodic hper y.1 y.2)
            (ENNReal.one_le_coe_iff.2 hp1) _
      _ = ((4 : ℝ≥0) : ℝ≥0∞) * N := by rw [← mul_assoc]; norm_num
  have h := hA hξ hN
  simp only [hn, Nat.cast_ofNat] at h
  refine h.trans ?_
  have hAle := Real.le_coe_toNNReal A
  push_cast
  rw [mul_assoc _ 4]
  gcongr

end TauCeti.CylinderSobolev
