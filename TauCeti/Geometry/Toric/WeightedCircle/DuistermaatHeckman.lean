/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.WeightedCircle.Area
public import TauCeti.Geometry.Toric.WeightedCircle.Sphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Duistermaat–Heckman density of a weighted circle action

Let `a, b` be natural numbers with `a > 0`. The circle acts on `ℂ²` by the weighted rotations
`u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)` (`TauCeti.Toric.weightedRotation`), with moment map
`H(z) = (a |z₁|² + b |z₂|²) / 2` (`TauCeti.Toric.weightedNormSq a b z / 2`) for the symplectic form
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂`. Its symplectic volume is Lebesgue measure on `ℂ²`, which is the measure the
statements below use. The reduced space at a level `ε > 0` is the orbit space of the ellipsoid
`E_ε = H⁻¹(ε)`, with its weighted area measure `ν_ε` (`TauCeti.Toric.weightedReducedMeasure a b ε`).
This measure weights each orbit by the inverse order of its full stabilizer, so when
`g = gcd(a, b) > 1` the ineffective generic stabilizer `ℤ / g` is counted.

This file proves that Lebesgue measure on `ℂ²` disintegrates over `H` into the reduced measures
times the orbit period `2π`. For every measurable function `F` on `ℂ²` that descends to functions
`G ε` on the reduced spaces,

`∫ F = ∫_{ε > 0} 2π ∫ G ε dν_ε dε`

(`TauCeti.Toric.lintegral_eq_setLIntegral_lintegral_weightedReducedMeasure`). Such an `F` is
invariant under the weighted rotations, and conversely every invariant `F` descends, by
`Quotient.lift`. Taking `F = φ ∘ H` shows that the **Duistermaat–Heckman measure**
`H_* (Lebesgue)` has density `2π ν_ε(E_ε / S¹)` on the chamber `(0, ∞)` of regular values
(`TauCeti.Toric.map_volume_weightedNormSq_div_two`): the density at `ε` is the orbit period times
the area of the reduced space. For `b > 0`, with `ν_ε(E_ε / S¹) = 2π ε / (a b)`
(`TauCeti.Toric.weightedReducedMeasure_univ`), this is the density `(2π)² ε / (a b)` that
`TauCeti.map_volume_sum_mul_half_sq_add_sq` computes in real coordinates. For the weights `(k, k)`
the full-isotropy area is `2π ε / k²`
(`TauCeti.Toric.map_commonFactorOrbitHomeomorph_weightedReducedMeasure`), and it is this area, not
the area `2π ε / k` of the effective quotient, that gives the density: the finite generic
stabilizer enters the density through the reduced measure.

The proof computes in the coordinates of the slice over `z₁ ≠ 0`. A rotation moves every point with
`z₁ ≠ 0` to one with `z₁ = ρ > 0`, and it preserves Lebesgue measure in `z₂`, so integrating first
in `z₂` and then in polar coordinates in `z₁` gives `∫ F = 2π ∫_{ρ > 0} ∫ F(ρ, w) dw ρ dρ`. The
substitution `ε = (a ρ² + b |w|²) / 2`, with `dε = a ρ dρ`, turns the integral in `ρ` into
`a⁻¹ ∫_{ε > b |w|² / 2} F(√((2ε - b |w|²) / a), w) dε`, and exchanging the integrals in `ε` and
`w` leaves, for each `ε`, the integral of `F` over the slice disc `b |w|² < 2ε` divided by `a`,
which is the integral of `G ε` against `ν_ε`.

## Main results

* `TauCeti.Toric.lintegral_eq_setLIntegral_lintegral_weightedReducedMeasure`: Lebesgue measure on
  `ℂ²` is `2π` times the reduced measures integrated over the levels of the moment map.
* `TauCeti.Toric.map_volume_weightedNormSq_div_two`: the Duistermaat–Heckman measure of the weighted
  circle action has density `2π ν_ε(E_ε / S¹)`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (the Duistermaat–Heckman measure, Theorem 30.3).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230.
-/

public section

noncomputable section

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace TauCeti.Toric

variable {a b : ℕ}

/-- A function that descends to the reduced spaces of all levels is invariant under the weighted
rotations: every point lies on the ellipsoid of its own level. -/
private theorem apply_weightedRotation_of_forall_mk_eq {F : ℂ × ℂ → ℝ≥0∞}
    {G : (ε : ℝ) → MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞}
    (hG : ∀ ε (z : weightedEllipsoid a b ε), G ε (Quotient.mk _ z) = F z) (u : Circle)
    (z : ℂ × ℂ) : F (weightedRotation a b u z) = F z := by
  have hz : z ∈ weightedEllipsoid a b (weightedNormSq a b z / 2) := by
    rw [mem_weightedEllipsoid_iff_weightedNormSq]
    ring
  have hz' := weightedRotation_mem_weightedEllipsoid_iff (u := u).2 hz
  have hsmul : (⟨weightedRotation a b u z, hz'⟩ : weightedEllipsoid a b _) = u • ⟨z, hz⟩ :=
    Subtype.ext (coe_smul_weightedEllipsoid u ⟨z, hz⟩).symm
  rw [← hG _ ⟨z, hz⟩, ← hG _ ⟨_, hz'⟩, hsmul]
  exact congrArg _ (Quotient.sound (MulAction.mem_orbit _ u))

/-- A function on the reduced space whose pullback to the ellipsoid is the restriction of a
measurable function is measurable for the quotient σ-algebra. -/
private theorem measurable_of_forall_mk_eq {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) {ε : ℝ}
    {G : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞}
    (hG : ∀ z : weightedEllipsoid a b ε, G (Quotient.mk _ z) = F z) : Measurable G := by
  refine measurable_from_quotient.2 ?_
  rw [show G ∘ Quotient.mk'' = F ∘ Subtype.val from funext hG]
  exact hF.comp measurable_subtypeVal

/-- **Rotating `z₁` onto the positive real axis.** For a function invariant under the weighted
rotations and `z₁ ≠ 0`, the integral of `F (z₁, ·)` over `ℂ` is the integral of `F (|z₁|, ·)`: the
rotation by `u = exp(-i arg z₁ / a)` sends `z₁` to `|z₁|` and acts on the second coordinate by a
rotation of `ℂ`, which preserves Lebesgue measure. -/
private theorem lintegral_apply_prodMk_eq_norm [NeZero a] {F : ℂ × ℂ → ℝ≥0∞}
    (hinv : ∀ u z, F (weightedRotation a b u z) = F z) (z₁ : ℂ) :
    ∫⁻ z₂, F (z₁, z₂) = ∫⁻ w, F ((‖z₁‖ : ℂ), w) := by
  set u := Circle.exp (-(Complex.arg z₁ / a))
  have hpow : (u : ℂ) ^ a = Complex.exp (-(Complex.arg z₁ * Complex.I)) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hua : (u : ℂ) ^ a * z₁ = ‖z₁‖ := by
    rw [hpow]
    nth_rewrite 2 [← z₁.norm_mul_exp_arg_mul_I]
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  calc ∫⁻ z₂, F (z₁, z₂) = ∫⁻ z₂, F ((‖z₁‖ : ℂ), rotation (u ^ b) z₂) := by
        refine lintegral_congr fun z₂ ↦ ?_
        rw [← hinv u (z₁, z₂), rotation_apply, Circle.coe_pow]
        exact congrArg F (Prod.ext (by simpa using hua) (by simp))
    _ = ∫⁻ w, F ((‖z₁‖ : ℂ), w) :=
        (rotation (u ^ b)).measurePreserving.lintegral_comp_emb
          (rotation (u ^ b)).toHomeomorph.measurableEmbedding fun w ↦ F ((‖z₁‖ : ℂ), w)

/-- **The substitution `ε = (a ρ² + b |w|²) / 2`.** For fixed `w`, the radial integral of `F (ρ, w)`
against `ρ dρ` is `a⁻¹` times the integral, over the levels `ε` above `b |w|² / 2`, of `F` at the
slice point of `E_ε` over `w`. -/
private theorem setLIntegral_Ioi_ofReal_mul_eq [NeZero a] (F : ℂ × ℂ → ℝ≥0∞) (w : ℂ) :
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F ((ρ : ℂ), w) =
      (a : ℝ≥0∞)⁻¹ * ∫⁻ ε in Ioi (b * ‖w‖ ^ 2 / 2), F (weightedSliceFst a b ε w) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast NeZero.pos a
  set c := b * ‖w‖ ^ 2
  set f : ℝ → ℝ := fun ρ ↦ (a * ρ ^ 2 + c) / 2
  have hf' : ∀ ρ, HasDerivAt f (a * ρ) ρ := fun ρ ↦ by
    convert (((hasDerivAt_pow 2 ρ).const_mul (a : ℝ)).add_const c).div_const 2 using 1
    push_cast
    ring
  have himage : f '' Ioi 0 = Ioi (c / 2) := by
    ext ε
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have : 0 < (a : ℝ) * ρ ^ 2 := mul_pos ha (pow_pos hρ 2)
      simp only [f, mem_Ioi]
      linarith
    · intro hε
      rw [mem_Ioi] at hε
      refine ⟨√((2 * ε - c) / a), Real.sqrt_pos.2 (div_pos (by linarith) ha), ?_⟩
      simp only [f]
      rw [Real.sq_sqrt (div_nonneg (by linarith) ha.le)]
      field_simp
      ring
  have hinj : InjOn f (Ioi 0) := fun x hx y hy hxy ↦ by
    have : (a : ℝ) * x ^ 2 = a * y ^ 2 := by simp only [f] at hxy; linarith
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1
      (mul_left_cancel₀ ha.ne' this)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun ρ _ ↦ (hf' ρ).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne a))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hslice : weightedSliceFst a b (f ρ) w = ((ρ : ℂ), w) := by
    refine Prod.ext ?_ (weightedSliceFst_snd w)
    rw [weightedSliceFst_fst]
    congr 1
    rw [show (2 * f ρ - b * ‖w‖ ^ 2) / a = ρ ^ 2 by simp only [f, c]; field_simp; ring,
      Real.sqrt_sq hρ.le]
  rw [hslice, abs_of_pos (mul_pos ha hρ), ENNReal.ofReal_mul ha.le, ENNReal.ofReal_natCast,
    ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne a)
      (ENNReal.natCast_ne_top a), one_mul]

/-- **Lebesgue measure on `ℂ²` in the coordinates `(ρ, w)` of the slice over `z₁ ≠ 0`.** For a
measurable function invariant under the weighted rotations,
`∫ F = 2π ∫_w ∫_{ρ > 0} F(ρ, w) ρ dρ dw`: integrate first in `z₂`, after rotating `z₁` onto the
positive real axis, then in polar coordinates in `z₁`. -/
private theorem lintegral_eq_ofReal_two_pi_mul_lintegral_setLIntegral_Ioi [NeZero a]
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) (hinv : ∀ u z, F (weightedRotation a b u z) = F z) :
    ∫⁻ z, F z =
      ENNReal.ofReal (2 * π) * ∫⁻ w, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F ((ρ : ℂ), w) := by
  have hFρ : Measurable fun p : ℝ × ℂ ↦ F ((p.1 : ℂ), p.2) :=
    hF.comp ((Complex.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)
  have hΦ : Measurable fun ρ : ℝ ↦ ∫⁻ w, F ((ρ : ℂ), w) := hFρ.lintegral_prod_right'
  have hfin : (Module.finrank ℝ ℂ : ℝ≥0∞) * volume (ball (0 : ℂ) 1) = ENNReal.ofReal (2 * π) := by
    rw [Complex.finrank_real_complex, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← NNReal.coe_real_pi,
      ENNReal.ofReal_coe_nnreal, Nat.cast_ofNat]
  calc ∫⁻ z, F z = ∫⁻ z₁ : ℂ, ∫⁻ z₂, F (z₁, z₂) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
    _ = ∫⁻ z₁ : ℂ, ∫⁻ w, F ((‖z₁‖ : ℂ), w) :=
        lintegral_congr fun z₁ ↦ lintegral_apply_prodMk_eq_norm hinv z₁
    _ = ENNReal.ofReal (2 * π) * ∫⁻ ρ in Ioi 0, ∫⁻ w, ENNReal.ofReal ρ * F ((ρ : ℂ), w) := by
        rw [lintegral_fun_norm_addHaar hΦ, hfin, Complex.finrank_real_complex]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
        rw [pow_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          hFρ).aemeasurable]

/-- **Exchanging the integrals over the levels and the slice discs.** A point `w` of `ℂ` lies in
the slice disc `b |w|² < 2ε` of the level `ε` exactly when `ε > b |w|² / 2`, so integrating the
slice points over these levels for each `w` is integrating over the slice disc of each level
`ε > 0`. -/
private theorem lintegral_setLIntegral_Ioi_eq_setLIntegral_setLIntegral_weightedSliceDisc
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, ∫⁻ ε in Ioi (b * ‖w‖ ^ 2 / 2), F (weightedSliceFst a b ε w) =
      ∫⁻ ε in Ioi 0, ∫⁻ w in weightedSliceDisc b ε, F (weightedSliceFst a b ε w) := by
  -- The integrand on the pairs `(ε, w)` with `w` in the slice disc of `ε`.
  set S : Set (ℝ × ℂ) := {p | b * ‖p.2‖ ^ 2 < 2 * p.1}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  set K : ℝ × ℂ → ℝ≥0∞ := S.indicator fun p ↦ F (weightedSliceFst a b p.1 p.2)
  have hK : Measurable K := (hF.comp continuous_uncurry_weightedSliceFst.measurable).indicator hS
  calc ∫⁻ w, ∫⁻ ε in Ioi (b * ‖w‖ ^ 2 / 2), F (weightedSliceFst a b ε w)
      = ∫⁻ w, ∫⁻ ε in Ioi 0, K (ε, w) := lintegral_congr fun w ↦ by
        rw [← inter_eq_left.2 (Ioi_subset_Ioi (by positivity) : Ioi (b * ‖w‖ ^ 2 / 2) ⊆ Ioi 0),
          ← setLIntegral_indicator measurableSet_Ioi]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ε _ ↦ ?_
        simp only [K]
        by_cases hw : b * ‖w‖ ^ 2 < 2 * ε
        · rw [indicator_of_mem (show ε ∈ Ioi (b * ‖w‖ ^ 2 / 2) by rw [mem_Ioi]; linarith),
            indicator_of_mem (show (ε, w) ∈ S from hw)]
        · rw [indicator_of_notMem (show ε ∉ Ioi (b * ‖w‖ ^ 2 / 2) by rw [mem_Ioi]; linarith),
            indicator_of_notMem (show (ε, w) ∉ S from hw)]
    _ = ∫⁻ ε in Ioi 0, ∫⁻ w, K (ε, w) :=
        lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi 0))
          (f := fun w ε ↦ K (ε, w)) (hK.comp measurable_swap).aemeasurable
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun ε _ ↦ by
        rw [← lintegral_indicator (weightedSliceDisc b ε).isOpen.measurableSet]
        refine lintegral_congr fun w ↦ ?_
        simp only [K]
        by_cases hw : b * ‖w‖ ^ 2 < 2 * ε
        · rw [indicator_of_mem (show (ε, w) ∈ S from hw),
            indicator_of_mem (mem_weightedSliceDisc.2 hw)]
        · rw [indicator_of_notMem (show (ε, w) ∉ S from hw),
            indicator_of_notMem (mt mem_weightedSliceDisc.1 hw)]

/-- **Lebesgue measure on `ℂ²` disintegrates over the moment map into the reduced measures times
the orbit period `2π`.** Let `F` be a measurable function on `ℂ²` that descends to a function `G ε`
on the reduced space `E_ε / S¹` of every level `ε` of `H = (a |z₁|² + b |z₂|²) / 2`; such an `F` is
exactly a measurable function invariant under the weighted rotations. Then

`∫ F = ∫_{ε > 0} 2π ∫ G ε dν_ε dε`,

where `ν_ε` is the weighted area measure of `E_ε / S¹`, which weights each orbit by the inverse
order of its full stabilizer (`TauCeti.Toric.weightedReducedMeasure`). This holds for every
positive weight `a` and every weight `b`, including weights with a common factor, where the action
is not effective. -/
theorem lintegral_eq_setLIntegral_lintegral_weightedReducedMeasure [NeZero a]
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F)
    (G : (ε : ℝ) → MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞)
    (hG : ∀ ε (z : weightedEllipsoid a b ε), G ε (Quotient.mk _ z) = F z) :
    ∫⁻ z, F z =
      ∫⁻ ε in Ioi 0, ENNReal.ofReal (2 * π) * ∫⁻ x, G ε x ∂weightedReducedMeasure a b ε := by
  have hainv : (a : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne a)
  rw [lintegral_eq_ofReal_two_pi_mul_lintegral_setLIntegral_Ioi (a := a) (b := b) hF
      (apply_weightedRotation_of_forall_mk_eq hG),
    lintegral_congr fun w ↦ setLIntegral_Ioi_ofReal_mul_eq (a := a) (b := b) F w,
    lintegral_const_mul' _ _ hainv,
    lintegral_setLIntegral_Ioi_eq_setLIntegral_setLIntegral_weightedSliceDisc hF,
    ← lintegral_const_mul' _ _ hainv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- The weighted slice integral is the integral against the reduced measure.
  refine setLIntegral_congr_fun measurableSet_Ioi fun ε _ ↦ ?_
  rw [lintegral_weightedReducedMeasure (measurable_of_forall_mk_eq hF (hG ε)),
    ← lintegral_subtype_comap (weightedSliceDisc b ε).isOpen.measurableSet]
  congr 2
  refine lintegral_congr fun w ↦ ?_
  rw [weightedSliceChartFst_apply, hG]

/-- **The Duistermaat–Heckman measure of the weighted circle action.** The moment map
`H = (a |z₁|² + b |z₂|²) / 2` pushes Lebesgue measure on `ℂ²` forward to the measure on the chamber
`(0, ∞)` whose density at `ε` is the orbit period `2π` times the weighted area `ν_ε(E_ε / S¹)` of
the reduced space, with every orbit weighted by the inverse order of its full stabilizer. -/
theorem map_volume_weightedNormSq_div_two [NeZero a] :
    (volume : Measure (ℂ × ℂ)).map (fun z ↦ weightedNormSq a b z / 2) =
      (volume.restrict (Ioi 0)).withDensity fun ε ↦
        ENNReal.ofReal (2 * π) * weightedReducedMeasure a b ε univ := by
  have hH : Measurable fun z : ℂ × ℂ ↦ weightedNormSq a b z / 2 :=
    ((contDiff_weightedNormSq a b (n := 0)).continuous.div_const 2).measurable
  have hT1 {T : Set ℝ} (hT : MeasurableSet T) : Measurable (T.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator hT
  ext T hT
  rw [withDensity_apply _ hT, ← lintegral_indicator hT, ← lintegral_indicator_one hT,
    lintegral_map (hT1 hT) hH]
  refine (lintegral_eq_setLIntegral_lintegral_weightedReducedMeasure (a := a) (b := b)
    ((hT1 hT).comp hH)
    (fun ε _ ↦ T.indicator 1 ε) fun ε z ↦ ?_).trans ?_
  · rw [Function.comp_apply, mem_weightedEllipsoid_iff_weightedNormSq.1 z.property,
      mul_div_cancel_left₀ _ two_ne_zero]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun ε _ ↦ ?_
    by_cases hε : ε ∈ T <;> simp [hε]

end TauCeti.Toric
