/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.HalfWave
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The Knapp example: the wave admissibility line is necessary

On a nontrivial finite-dimensional real inner product space `E` of dimension `n`, the
frequency-localized Strichartz estimates for the half-wave propagator `W₊(t) = exp(itD)`,
`D = √(-Δ)` (`TauCeti.halfWavePropagator`), hold at the wave-admissible pairs `(q, r)`: those with
`2 < q < ∞` on or below the line `2 / q + (n - 1) / r = (n - 1) / 2`, together with `q = ∞`
(`TauCeti.Analysis.PDE.Wave.Strichartz`, `TauCeti.Analysis.PDE.Wave.MixedNorm`); the endpoint
`q = 2` is in `TauCeti.Analysis.PDE.Wave.Endpoint`. This file proves that the line cannot be
crossed: if for some set `U` of frequencies with nonempty interior the estimate

`‖W₊(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`

holds with a finite constant for every `f ∈ L²` whose Fourier transform vanishes outside `U`, then
`2 / q + (n - 1) / r ≤ (n - 1) / 2`
(`TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le`). The range conditions on `q`
and the excluded endpoint are not part of this conclusion.
For `U` an annulus `{a < ‖ξ‖ < b}` this says that no Strichartz estimate for data at frequencies
`‖ξ‖ ≈ 1` holds above the line `2 / q + (n - 1) / r = (n - 1) / 2`, and for `U = E` the same for
all of `L²`. The scaling condition of `TauCeti.Analysis.PDE.Wave.Scaling` fixes the regularity of
an estimate; this condition restricts the pair `(q, r)` itself.

The same holds for the propagators `W₊(t) T_m` localized by an `L²` Fourier multiplier whose
symbol is a continuous function `ψ` that does not vanish identically, such as a Littlewood–Paley
cutoff: if `‖W₊(t) T_m f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` for every `f ∈ L²`, then `(q, r)` lies on or
below the same line
(`TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le`), since on
the open set where `|ψ|` is bounded below `T_m` has a bounded inverse.

## Main declarations

* `TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le`: a Strichartz estimate for data
  with frequencies in a set with nonempty interior forces `2 / q + (n - 1) / r ≤ (n - 1) / 2`.
* `TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le`: the same
  for the frequency-localized propagators `W₊(t) T_m`.

## The Knapp wave packet

Fix a nonzero interior point `ξ₀` of `U`, the unit vector `e = ξ₀ / ‖ξ₀‖`, and a ball
`B(ξ₀, η) ⊆ U` with `η ≤ ‖ξ₀‖ / 2`. For `0 < δ ≤ 1` the cap `Sδ` is the preimage of `B(ξ₀, η)`
under the normal dilation by `δ⁻¹` across `e`, which fixes the component along `e` and multiplies
the orthogonal component by `δ⁻¹`:

`Sδ = {ξ | (⟪e, ξ⟫ - ‖ξ₀‖)² + δ⁻² ‖ξ - ⟪e, ξ⟫ e‖² < η²}`.

This ellipsoid, of length about `1` along `e` and width `δ` across it, lies in the box
`{ξ | |⟪e, ξ⟫ - ‖ξ₀‖| ≤ η, ‖ξ - ⟪e, ξ⟫ e‖ ≤ δ η}` and in the ball `B(ξ₀, η)`. The datum `f` with
`𝓕 f = 1_{Sδ}` has `‖f‖₂ = |Sδ|^{1/2}` and `|Sδ| = δ^{n-1} |B(ξ₀, η)|`. Its evolution is
`W₊(t) f (x) = ∫_{Sδ} exp(2πi (⟪ξ, x⟫ + t ‖ξ‖)) dξ`, and on the cap the phase differs from its value
at `ξ₀` by

`(⟪e, ξ⟫ - ‖ξ₀‖) (⟪e, x⟫ + t) + ⟪ξ - ⟪e, ξ⟫ e, x - ⟪e, x⟫ e⟫ + t (‖ξ‖ - ⟪e, ξ⟫)`,

where `0 ≤ ‖ξ‖ - ⟪e, ξ⟫ ≤ ‖ξ - ⟪e, ξ⟫ e‖² / ‖ξ₀‖ ≲ δ²`. So for `|t| ≲ δ⁻²` and `x` in a slab
of length about `1` along `e`, centred at `-t e`, and width about `1 / δ` across `e`, the phase
varies by at most `1 / 8`, and `|W₊(t) f (x)| ≥ |Sδ| / 2`. The slab is likewise the preimage of a
ball `B(-t e, c)` under the normal dilation by `δ` across `e`, and has volume about
`δ^{-(n-1)}`, so the estimate gives

`δ^{n-1} δ^{-(n-1)/r} δ^{-2/q} ≲ C δ^{(n-1)/2}`

for all small `δ`, which forces `2 / q + (n - 1) / r ≤ (n - 1) / 2`. The volumes of the cap and
the slab are computed with the normal dilation along `(ℝ ∙ e)ᗮ`
(`Submodule.normalDilation`), which fixes the component along `e` and dilates the orthogonal
component, and whose determinant is a power of the dilation factor.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (the wave-admissible exponents, Theorem 2.6,
  and the necessity of the admissibility conditions).
* R. S. Strichartz, *Restrictions of Fourier transforms to quadratic surfaces and decay of
  solutions of wave equations*, Duke Math. J. 44 (1977), 705–714 (the Knapp example).
-/

public section

noncomputable section

open MeasureTheory Set Metric Complex Real
open scoped ENNReal FourierTransform RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The phase of a Knapp wave packet -/

/-- **The phase is almost constant.** Let `ζ` have component `s` along a unit vector `e` within
`η` of `ρ`, with `η ≤ ρ / 2`, and orthogonal component `p` with `‖p‖ ≤ δ η`, and let `x` have
component `a` along `e` with `|a + t| ≤ 1 / (24 η)` and orthogonal component `q` with
`δ ‖q‖ ≤ 1 / (24 η)`, at a time `|t| ≤ ρ / (24 η² δ²)`. Then the phase `⟪ζ, x⟫ + t ‖ζ‖` of the
half-wave propagator differs by at most `1 / 8` from its value `ρ a + t ρ` at `ρ e`. -/
private theorem abs_phase_sub_le {e ζ x : E} (he : ‖e‖ = 1) {ρ η δ t : ℝ} (hη : 0 < η)
    (hηρ : η ≤ ρ / 2) (hδ : 0 < δ) (hs : |⟪e, ζ⟫ - ρ| ≤ η) (hp : ‖ζ - ⟪e, ζ⟫ • e‖ ≤ δ * η)
    (ha : |⟪e, x⟫ + t| ≤ 1 / (24 * η)) (hq : δ * ‖x - ⟪e, x⟫ • e‖ ≤ 1 / (24 * η))
    (ht : |t| ≤ ρ / (24 * η ^ 2 * δ ^ 2)) :
    |(⟪ζ, x⟫ + t * ‖ζ‖) - (ρ * ⟪e, x⟫ + t * ρ)| ≤ 1 / 8 := by
  -- The inner product splits along `e`, and `‖ζ‖² = ⟪e, ζ⟫² + ‖ζ - ⟪e, ζ⟫ e‖²`.
  have hinner : ⟪ζ, x⟫ = ⟪e, ζ⟫ * ⟪e, x⟫ + ⟪ζ - ⟪e, ζ⟫ • e, x - ⟪e, x⟫ • e⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, real_inner_comm ζ e]
    ring
  have hnorm : ‖ζ‖ ^ 2 = ⟪e, ζ⟫ ^ 2 + ‖ζ - ⟪e, ζ⟫ • e‖ ^ 2 := by
    rw [(ℝ ∙ e).norm_sq_eq_add_norm_sq_starProjection ζ, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ he, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs]
  set s := ⟪e, ζ⟫
  set a := ⟪e, x⟫
  set p := ‖ζ - s • e‖
  set q := ‖x - a • e‖
  have hρ : 0 < ρ := by linarith
  have hs0 : ρ / 2 ≤ s := by linarith [(abs_le.1 hs).1]
  -- The orthogonal parts pair to at most `p q`.
  have hP : |⟪ζ - s • e, x - a • e⟫| ≤ p * q := abs_real_inner_le_norm _ _
  -- `0 ≤ ‖ζ‖ - s ≤ p² / ρ`, since `‖ζ‖² = s² + p²` and `s ≥ ρ / 2`.
  have hsζ : s ≤ ‖ζ‖ :=
    (le_abs_self s).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p]) (norm_nonneg ζ))
  have hdiff : ρ * (‖ζ‖ - s) ≤ p ^ 2 := by nlinarith
  -- The three terms of the phase difference are each at most `1 / 24`.
  have h1 : |(s - ρ) * (a + t)| ≤ 1 / 24 := by
    rw [abs_mul]
    calc |s - ρ| * |a + t| ≤ η * (1 / (24 * η)) :=
          mul_le_mul hs ha (abs_nonneg _) hη.le
      _ = 1 / 24 := by field_simp
  have h2 : |⟪ζ - s • e, x - a • e⟫| ≤ 1 / 24 := by
    calc _ ≤ p * q := hP
      _ ≤ (δ * η) * q := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = η * (δ * q) := by ring
      _ ≤ η * (1 / (24 * η)) := mul_le_mul_of_nonneg_left hq hη.le
      _ = 1 / 24 := by field_simp
  have h3 : |t * (‖ζ‖ - s)| ≤ 1 / 24 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hsζ)]
    have hpη : p ^ 2 ≤ (δ * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    calc |t| * (‖ζ‖ - s) ≤ ρ / (24 * η ^ 2 * δ ^ 2) * ((δ * η) ^ 2 / ρ) := by
          refine mul_le_mul ht ?_ (sub_nonneg.2 hsζ) (by positivity)
          rw [le_div_iff₀ hρ]
          linarith
      _ = 1 / 24 := by field_simp
  have heq : (⟪ζ, x⟫ + t * ‖ζ‖) - (ρ * a + t * ρ) =
      (s - ρ) * (a + t) + ⟪ζ - s • e, x - a • e⟫ + t * (‖ζ‖ - s) := by
    rw [hinner]
    ring
  rw [heq]
  calc _ ≤ |(s - ρ) * (a + t) + ⟪ζ - s • e, x - a • e⟫| + |t * (‖ζ‖ - s)| := abs_add_le _ _
    _ ≤ |(s - ρ) * (a + t)| + |⟪ζ - s • e, x - a • e⟫| + |t * (‖ζ‖ - s)| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ 1 / 8 := by linarith

/-! ### The cap and the slab -/

/-- The frequency cap of a Knapp wave packet: the preimage of the ball `B(ξ₀, η)` under the normal
dilation by `δ⁻¹` across `e`. For `ξ₀` on the line through `e` it is the ellipsoid
`(⟪e, ξ⟫ - ⟪e, ξ₀⟫)² + δ⁻² ‖ξ - ⟪e, ξ⟫ e‖² < η²`, which lies in the box of length `2 η` along `e`
and radius `δ η` across it. -/
private def knappCap (e ξ₀ : E) (η δ : ℝ) : Set E :=
  (ℝ ∙ e)ᗮ.normalDilation δ⁻¹ ⁻¹' ball ξ₀ η

/-- The slab where a Knapp wave packet is large at time `t`: the preimage of the ball `B(-t e, c)`
under the normal dilation by `δ` across `e`, that is the ellipsoid
`(⟪e, x⟫ + t)² + δ² ‖x - ⟪e, x⟫ e‖² < c²`, which lies in the box of length `2 c` along `e` and
radius `c / δ` across it. -/
private def knappSlab (e : E) (c δ t : ℝ) : Set E :=
  (ℝ ∙ e)ᗮ.normalDilation δ ⁻¹' ball (-(t • e)) c

private theorem isOpen_knappCap (e ξ₀ : E) (η δ : ℝ) : IsOpen (knappCap e ξ₀ η δ) :=
  isOpen_ball.preimage ((ℝ ∙ e)ᗮ.normalDilation δ⁻¹).continuous

private theorem isOpen_knappSlab (e : E) (c δ t : ℝ) : IsOpen (knappSlab e c δ t) :=
  isOpen_ball.preimage ((ℝ ∙ e)ᗮ.normalDilation δ).continuous

/-- A point of the preimage of the ball `B(-b e, c)` under the normal dilation by `t` across a unit
vector `e` has `|⟪e, x⟫ + b| ≤ c` and orthogonal component of norm at most `c / |t|`. -/
private theorem abs_inner_add_le_of_mem_preimage_ball {e x : E} (he : ‖e‖ = 1) {t b c : ℝ}
    (hx : x ∈ (ℝ ∙ e)ᗮ.normalDilation t ⁻¹' ball (-(b • e)) c) :
    |⟪e, x⟫ + b| ≤ c ∧ |t| * ‖x - ⟪e, x⟫ • e‖ ≤ c := by
  have hX : ‖(ℝ ∙ e)ᗮ.normalDilation t x + b • e‖ < c := by
    rw [← sub_neg_eq_add]
    exact mem_ball_iff_norm.1 hx
  have hc : 0 < c := (norm_nonneg _).trans_lt hX
  -- Squaring, `(⟪e, x⟫ + b)² + t² ‖x - ⟪e, x⟫ e‖² < c²`.
  have h := pow_lt_pow_left₀ hX (norm_nonneg _) two_ne_zero
  rw [Submodule.norm_normalDilation_orthogonal_span_singleton_apply_add_smul_sq he] at h
  refine ⟨abs_le_of_sq_le_sq (by nlinarith) hc.le, le_of_pow_le_pow_left₀ two_ne_zero hc.le ?_⟩
  rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (⟪e, x⟫ + b)]

/-- A frequency in the cap has component along `e` within `η` of `ρ` and orthogonal component of
norm at most `δ η`; for `δ ≤ 1` it lies in the ball `B(ρ e, η)`. -/
private theorem mem_knappCap {e ζ : E} (he : ‖e‖ = 1) {ρ η δ : ℝ} (hδ : 0 < δ)
    (hζ : ζ ∈ knappCap e (ρ • e) η δ) :
    |⟪e, ζ⟫ - ρ| ≤ η ∧ ‖ζ - ⟪e, ζ⟫ • e‖ ≤ δ * η ∧ (δ ≤ 1 → ζ ∈ ball (ρ • e) η) := by
  have hρe : ρ • e = -((-ρ) • e) := by rw [neg_smul, neg_neg]
  obtain ⟨hs, hp⟩ := abs_inner_add_le_of_mem_preimage_ball (b := -ρ) he (hρe ▸ hζ)
  rw [← sub_eq_add_neg] at hs
  rw [abs_of_pos (inv_pos.2 hδ), inv_mul_le_iff₀ hδ] at hp
  refine ⟨hs, hp, fun hδ1 ↦ ?_⟩
  -- The dilation by `δ ≤ 1` undoes the one by `δ⁻¹`, fixes `ρ e` and does not increase norms.
  have hmax : max 1 |δ| = 1 := max_eq_left (by rwa [abs_of_pos hδ])
  have hsub : ζ - ρ • e =
      (ℝ ∙ e)ᗮ.normalDilation δ ((ℝ ∙ e)ᗮ.normalDilation δ⁻¹ ζ - ρ • e) := by
    rw [map_sub, map_smul, Submodule.normalDilation_orthogonal_span_singleton_apply_self he,
      Submodule.normalDilation_normalDilation_inv _ hδ.ne']
  rw [mem_ball_iff_norm, hsub]
  calc _ ≤ max 1 |δ| * ‖(ℝ ∙ e)ᗮ.normalDilation δ⁻¹ ζ - ρ • e‖ :=
        (ℝ ∙ e)ᗮ.norm_normalDilation_apply_le δ _
    _ < η := by rw [hmax, one_mul]; exact mem_ball_iff_norm.1 hζ

/-- A point of the slab at time `t` has `|⟪e, x⟫ + t| ≤ c` and orthogonal component of norm at most
`c / δ`. -/
private theorem mem_knappSlab {e x : E} (he : ‖e‖ = 1) {c δ t : ℝ}
    (hx : x ∈ knappSlab e c δ t) :
    |⟪e, x⟫ + t| ≤ c ∧ δ * ‖x - ⟪e, x⟫ • e‖ ≤ c := by
  obtain ⟨ha, hq⟩ := abs_inner_add_le_of_mem_preimage_ball he hx
  exact ⟨ha, (mul_le_mul_of_nonneg_right (le_abs_self δ) (norm_nonneg _)).trans hq⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The cap has volume `δ ^ (n - 1) |B(ξ₀, η)|`. -/
private theorem volume_knappCap {e : E} (he : ‖e‖ = 1) (ξ₀ : E) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    volume (knappCap e ξ₀ η δ) =
      ENNReal.ofReal (δ ^ (Module.finrank ℝ E - 1)) * volume (ball ξ₀ η) := by
  have hdet := Submodule.det_normalDilation_orthogonal_span_singleton (ne_zero_of_norm_ne_zero
    (he.symm ▸ one_ne_zero)) δ⁻¹
  rw [knappCap, Measure.addHaar_preimage_continuousLinearMap _ (by rw [hdet]; positivity), hdet,
    inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- The slab has volume `δ ^ (-(n - 1)) |B(0, c)|` at every time. -/
private theorem volume_knappSlab {e : E} (he : ‖e‖ = 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    volume (knappSlab e c δ t) =
      ENNReal.ofReal (δ ^ (Module.finrank ℝ E - 1))⁻¹ * volume (ball (0 : E) c) := by
  have hdet := Submodule.det_normalDilation_orthogonal_span_singleton (ne_zero_of_norm_ne_zero
    (he.symm ▸ one_ne_zero)) δ
  rw [knappSlab, Measure.addHaar_preimage_continuousLinearMap _ (by rw [hdet]; positivity), hdet,
    Measure.addHaar_ball_center, abs_of_pos (by positivity)]

/-! ### The wave packet -/

/-- A phase within `1 / 8` of a whole number of turns has cosine at least `1 / 2`. -/
private theorem half_le_cos_two_pi_mul {D : ℝ} (hD : |D| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ Real.cos (2 * π * D) := by
  have hD2 : D ^ 2 ≤ (1 / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hπ := Real.pi_le_four
  have hπ0 := Real.pi_pos
  have h64 : (2 * π) ^ 2 ≤ 64 := by nlinarith
  have hsq : (2 * π * D) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg D, sq_nonneg (2 * π)]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * D)]

/-- **The Knapp wave packet is large on the slab.** At a time `|t| ≤ ρ / (24 η² δ²)`, the inverse
Fourier transform of `exp(2πi t ‖ξ‖)` times the indicator of the cap is at least half the volume
of the cap at every point of the slab, since its phase varies by at most `1 / 8` over the cap. -/
private theorem volume_knappCap_div_two_le {e x : E} (he : ‖e‖ = 1) {ρ η δ t : ℝ} (hη : 0 < η)
    (hηρ : η ≤ ρ / 2) (hδ : 0 < δ) (hx : x ∈ knappSlab e (1 / (24 * η)) δ t)
    (ht : |t| ≤ ρ / (24 * η ^ 2 * δ ^ 2)) :
    (volume (knappCap e (ρ • e) η δ)).toReal / 2 ≤
      ‖𝓕⁻ (fun ξ ↦ cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I) •
        (knappCap e (ρ • e) η δ).indicator (fun _ ↦ (1 : ℂ)) ξ) x‖ := by
  set S := knappCap e (ρ • e) η δ
  have hS : MeasurableSet S := (isOpen_knappCap _ _ _ _).measurableSet
  have hfin : volume S ≠ ∞ := by
    rw [volume_knappCap he _ _ hδ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  set φ : E → ℝ := fun ξ ↦ ⟪ξ, x⟫ + t * ‖ξ‖
  set φ₀ := ρ * ⟪e, x⟫ + t * ρ
  have hint : (fun ξ ↦ cexp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) •
      (cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I) • S.indicator (fun _ ↦ (1 : ℂ)) ξ)) =
      S.indicator fun ξ ↦ cexp (((2 * π * φ ξ : ℝ) : ℂ) * I) := by
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp only [indicator_of_mem hξ, smul_eq_mul, mul_one, ← Complex.exp_add, φ]
      congr 1
      push_cast
      ring
    · simp [indicator_of_notMem hξ]
  rw [Real.fourierInv_eq', hint, integral_indicator hS]
  set u : ℂ := cexp (((-(2 * π * φ₀) : ℝ) : ℂ) * I)
  have hG : IntegrableOn (fun ξ ↦ cexp (((2 * π * φ ξ : ℝ) : ℂ) * I)) S :=
    IntegrableOn.of_bound hfin.lt_top (by fun_prop) 1
      (ae_of_all _ fun ξ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos : IntegrableOn (fun ξ ↦ Real.cos (2 * π * (φ ξ - φ₀))) S :=
    IntegrableOn.of_bound hfin.lt_top (by fun_prop) 1
      (ae_of_all _ fun ξ ↦ by simpa using Real.abs_cos_le_one _)
  have hre : ∀ ξ, (u * cexp (((2 * π * φ ξ : ℝ) : ℂ) * I)).re = Real.cos (2 * π * (φ ξ - φ₀)) := by
    intro ξ
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
    ring_nf
  -- On the cap the phase is within `1 / 8` of `φ₀`, so the cosine is at least `1 / 2`.
  have hcos_ge : ∀ ξ ∈ S, (1 / 2 : ℝ) ≤ Real.cos (2 * π * (φ ξ - φ₀)) := by
    intro ξ hξ
    obtain ⟨hs, hp, -⟩ := mem_knappCap he hδ hξ
    obtain ⟨ha, hq⟩ := mem_knappSlab he hx
    have hD := abs_phase_sub_le he hη hηρ hδ hs hp ha hq ht
    exact half_le_cos_two_pi_mul hD
  calc (volume S).toReal / 2 = volume.real S • (1 / 2 : ℝ) := by
        rw [measureReal_def, smul_eq_mul]
        ring
    _ ≤ ∫ ξ in S, Real.cos (2 * π * (φ ξ - φ₀)) :=
        setIntegral_ge_of_const_le hS hfin hcos_ge hcos
    _ = (u * ∫ ξ in S, cexp (((2 * π * φ ξ : ℝ) : ℂ) * I)).re := by
        rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re (hG.const_mul u)]
        simp_rw [RCLike.re_to_complex, hre]
    _ ≤ ‖u * ∫ ξ in S, cexp (((2 * π * φ ξ : ℝ) : ℂ) * I)‖ := Complex.re_le_norm _
    _ = ‖∫ ξ in S, cexp (((2 * π * φ ξ : ℝ) : ℂ) * I)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **The datum with Fourier transform `1_S`.** For a measurable set `S` of finite volume there is
`f ∈ L²` with `𝓕 f = 1_S`, `‖f‖ = vol(S)^(1/2)` and `W₊(t) f = 𝓕⁻ (exp(2πi t ‖·‖) 1_S)` almost
everywhere for every `t`. -/
private theorem exists_fourier_ae_eq_indicator {S : Set E} (hS : MeasurableSet S)
    (hfin : volume S ≠ ∞) :
    ∃ f : Lp ℂ 2 (volume : Measure E),
      ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℂ)) ∧
      ‖f‖ₑ = volume S ^ (1 / 2 : ℝ) ∧ ∀ t : ℝ, halfWavePropagator ℂ t f =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I) • S.indicator (fun _ ↦ (1 : ℂ)) ξ) := by
  set χ := S.indicator fun _ : E ↦ (1 : ℂ)
  have hχ : MemLp χ 2 volume := memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hfin)
  have hχ1 : Integrable χ volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const (C := (1 : ℂ)) hfin)
  refine ⟨𝓕⁻ (hχ.toLp χ), ?_, ?_, fun t ↦ ?_⟩
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact hχ.coeFn_toLp
  · have h := Lp.norm_fourier_eq (𝓕⁻ (hχ.toLp χ))
    rw [FourierTransform.fourier_fourierInv_eq] at h
    rw [← ofReal_norm, ← h, ofReal_norm, Lp.eNorm_toLp,
      eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp
  · -- The Fourier transform of `W₊(t) f` is `exp(2πi t ‖·‖) 1_S`, which lies in `L¹ ∩ L²`.
    set h : E → ℂ := fun ξ ↦ cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I) • χ ξ
    have hnorm : ∀ ξ, ‖h ξ‖ = ‖χ ξ‖ := fun ξ ↦ by
      simp only [h, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmeas : AEStronglyMeasurable h volume :=
      (by fun_prop : Continuous fun ξ : E ↦ cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I))
        |>.aestronglyMeasurable.smul hχ1.aestronglyMeasurable
    have hh : MemLp h 2 volume := hχ.of_le hmeas (ae_of_all _ fun ξ ↦ (hnorm ξ).le)
    have hh1 : Integrable h volume := hχ1.mono hmeas (ae_of_all _ fun ξ ↦ (hnorm ξ).le)
    have hF : 𝓕 (halfWavePropagator ℂ t (𝓕⁻ (hχ.toLp χ))) = hh.toLp h := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fourier_halfWavePropagator t (𝓕⁻ (hχ.toLp χ)), hh.coeFn_toLp,
        hχ.coeFn_toLp] with ξ h₁ h₂ h₃
      rw [h₁, h₂, FourierTransform.fourier_fourierInv_eq, h₃]
    rw [← FourierTransform.fourierInv_fourier_eq (F := Lp ℂ 2 (volume : Measure E))
      (halfWavePropagator ℂ t _), hF]
    exact hh1.coeFn_fourierInv_toLp hh

/-! ### The necessary condition -/

/-- **The Strichartz norm of a Knapp wave packet.** If `W₊(t) f` is the inverse Fourier transform
of `exp(2πi t ‖·‖)` times the indicator of the cap of width `δ`, then its `L^q_t L^r_x` norm is at
least half the volume of the cap, times the `1 / r`-th power of the volume of the slab, times the
`1 / q`-th power of the length `2 T / δ²` of the time window, `T = ρ / (24 η²)`. -/
private theorem le_eLpNorm_eLpNorm_halfWavePropagator_of_knappCap {e : E} (he : ‖e‖ = 1)
    {ρ η δ : ℝ} (hη : 0 < η) (hηρ : η ≤ ρ / 2) (hδ : 0 < δ) {f : Lp ℂ 2 (volume : Measure E)}
    (hfW : ∀ t : ℝ, halfWavePropagator ℂ t f =ᵐ[volume] 𝓕⁻ (fun ξ ↦
      cexp (((2 * π * t * ‖ξ‖ : ℝ) : ℂ) * I) •
        (knappCap e (ρ • e) η δ).indicator (fun _ ↦ (1 : ℂ)) ξ))
    {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) :
    ENNReal.ofReal ((volume (knappCap e (ρ • e) η δ)).toReal / 2) *
        volume (knappSlab e (1 / (24 * η)) δ 0) ^ (1 / r.toReal) *
        ENNReal.ofReal (2 * (ρ / (24 * η ^ 2)) / δ ^ 2) ^ (1 / q.toReal) ≤
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume := by
  set c := 1 / (24 * η)
  set τ := ρ / (24 * η ^ 2) / δ ^ 2
  have hc : 0 < c := by positivity
  have hτ : 0 < τ := by
    have : 0 < ρ := by linarith
    positivity
  -- All slabs have the same positive volume.
  have hR : ∀ t, volume (knappSlab e c δ t) = volume (knappSlab e c δ 0) := fun t ↦ by
    rw [volume_knappSlab he c hδ, volume_knappSlab he c hδ]
  have hR0 : volume (knappSlab e c δ 0) ≠ 0 :=
    ((isOpen_knappSlab e c δ 0).measure_pos volume ⟨0, by simp [knappSlab, hc]⟩).ne'
  have hIcc : volume (Icc (-τ) τ) = ENNReal.ofReal (2 * (ρ / (24 * η ^ 2)) / δ ^ 2) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [← hIcc]
  refine mul_rpow_le_eLpNorm_of_ae_le hq measurableSet_Icc
    (by rw [hIcc, mul_div_assoc]; exact (ENNReal.ofReal_pos.2 (mul_pos two_pos hτ)).ne')
    (ae_of_all _ fun t ht ↦ ?_)
  -- At each time of the window, `W₊(t) f` is at least half the volume of the cap on the slab.
  have ht' : |t| ≤ ρ / (24 * η ^ 2 * δ ^ 2) := by
    rw [abs_le, ← div_div]
    exact ht
  rw [eNorm_eq_self, ← hR t]
  refine mul_rpow_le_eLpNorm_of_ae_le hr (isOpen_knappSlab e c δ t).measurableSet (hR t ▸ hR0) ?_
  filter_upwards [hfW t] with x hx hxS
  rw [hx, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (volume_knappCap_div_two_le he hη hηρ hδ hxS ht')

/-- The estimate tested on the Knapp wave packet with cap width `δ`: the left side bounds the
`L^q_t L^r_x` norm of `W₊(t) f` from below on the time window `|t| ≤ T / δ²`, and the right side
is `C ‖f‖₂`. -/
private theorem knapp_le {U : Set E} {ξ₀ : E} {η : ℝ} (hη : 0 < η)
    (hηρ : η ≤ ‖ξ₀‖ / 2) (hηU : ball ξ₀ η ⊆ U) {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ f : Lp ℂ 2 (volume : Measure E),
      (∀ᵐ ξ ∂volume, ξ ∉ U → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0) →
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤ C * ‖f‖ₑ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ ^ (Module.finrank ℝ E - 1) * (volume (ball ξ₀ η)).toReal / 2) *
        ((δ ^ (Module.finrank ℝ E - 1))⁻¹ * (volume (ball (0 : E) (1 / (24 * η)))).toReal) ^
          (r⁻¹).toReal *
        (2 * (‖ξ₀‖ / (24 * η ^ 2)) / δ ^ 2) ^ (q⁻¹).toReal ≤
      C.toReal * (δ ^ (Module.finrank ℝ E - 1) * (volume (ball ξ₀ η)).toReal) ^ (1 / 2 : ℝ) := by
  set ρ := ‖ξ₀‖
  have hρ : 0 < ρ := by linarith
  set e := ρ⁻¹ • ξ₀
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hρ.ne', ρ]
  have hξe : ρ • e = ξ₀ := by simp [e, smul_smul, hρ.ne']
  set D := δ ^ (Module.finrank ℝ E - 1)
  have hD : 0 < D := by positivity
  set V := (volume (ball ξ₀ η)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set S := knappCap e (ρ • e) η δ
  have hvolS : volume S = ENNReal.ofReal (D * V) := by
    rw [volume_knappCap he _ _ hδ, hξe, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul hD.le]
  have hfin : volume S ≠ ∞ := by rw [hvolS]; exact ENNReal.ofReal_ne_top
  obtain ⟨f, hfF, hfn, hfW⟩ :=
    exists_fourier_ae_eq_indicator (isOpen_knappCap _ _ _ _).measurableSet hfin
  -- The datum has frequencies in the cap, so in `B(ξ₀, η) ⊆ U`.
  have hsupp : ∀ᵐ ξ ∂volume, ξ ∉ U → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0 := by
    filter_upwards [hfF] with ξ hξ hξU
    rw [hξ, indicator_of_notMem]
    intro hξS
    exact hξU (hηU (hξe ▸ (mem_knappCap he hδ hξS).2.2 hδ1))
  have hslab : volume (knappSlab e (1 / (24 * η)) δ 0) =
      ENNReal.ofReal (D⁻¹ * (volume (ball (0 : E) (1 / (24 * η)))).toReal) := by
    rw [volume_knappSlab he _ hδ, ENNReal.ofReal_mul (inv_pos.2 hD).le,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hr' : 1 / r.toReal = (r⁻¹).toReal := by rw [ENNReal.toReal_inv, one_div]
  have hq' : 1 / q.toReal = (q⁻¹).toReal := by rw [ENNReal.toReal_inv, one_div]
  -- Both sides of the real inequality are the `ENNReal.ofReal` of the two ends of the chain
  -- `knapp lower bound ≤ ‖W₊(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`.
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc _ = ENNReal.ofReal ((volume S).toReal / 2) *
          volume (knappSlab e (1 / (24 * η)) δ 0) ^ (1 / r.toReal) *
          ENNReal.ofReal (2 * (ρ / (24 * η ^ 2)) / δ ^ 2) ^ (1 / q.toReal) := by
        rw [hvolS, ENNReal.toReal_ofReal (mul_nonneg hD.le hV), hslab, hr', hq',
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume :=
        le_eLpNorm_eLpNorm_halfWavePropagator_of_knappCap he hη hηρ hδ hfW hq hr
    _ ≤ C * ‖f‖ₑ := h f hsupp
    _ = _ := by
        rw [hfn, hvolS, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD.le hV) (by norm_num),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]

/-- **The Knapp example: Strichartz estimates for the half-wave propagator need the wave
admissibility line.** Let `E` be nontrivial, let `U` be a set of frequencies with nonempty interior,
and let `q, r ≠ 0`. If the half-wave propagator `W₊(t) = exp(itD)` satisfies the Strichartz estimate
`‖W₊(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` with a finite constant `C` for every `f ∈ L²` whose Fourier
transform vanishes outside `U`, then `(q, r)` lies on or below the admissibility line in
dimension `n`:

`2 / q + (n - 1) / r ≤ (n - 1) / 2`.

The range conditions on `q` in the definition of wave admissibility, and the excluded endpoint,
are not part of this conclusion. -/
theorem waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le [Nontrivial E] {U : Set E}
    (hU : (interior U).Nonempty) {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ f : Lp ℂ 2 (volume : Measure E),
      (∀ᵐ ξ ∂volume, ξ ∉ U → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0) →
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤ C * ‖f‖ₑ) :
    2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  -- The open set `U` contains a nonzero frequency `ξ₀`.
  obtain ⟨ξ₀, hξ₀U, hξ₀ : ξ₀ ≠ 0⟩ :=
    (dense_compl_singleton (0 : E)).inter_open_nonempty _ isOpen_interior hU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 isOpen_interior ξ₀ hξ₀U
  set ρ := ‖ξ₀‖
  set η := min ε (ρ / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηU : ball ξ₀ η ⊆ U :=
    ((ball_subset_ball (min_le_left _ _)).trans hεU).trans interior_subset
  set N : ℝ := (Module.finrank ℝ E : ℝ) - 1
  set a := (q⁻¹).toReal
  set b := (r⁻¹).toReal
  set V := (volume (ball ξ₀ η)).toReal
  set W := (volume (ball (0 : E) (1 / (24 * η)))).toReal
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hη).ne' measure_ball_lt_top.ne
  have hW : 0 < W := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  set T := ρ / (24 * η ^ 2)
  set K₀ := V / 2 * W ^ b * (2 * T) ^ a
  have hK₀ : 0 < K₀ := by positivity
  suffices h0 : 0 ≤ N / 2 - N * b - 2 * a by linarith
  refine Real.nonneg_of_forall_rpow_le (M := C.toReal * V ^ (1 / 2 : ℝ) / K₀) fun δ hδ hδ1 ↦ ?_
  have hk := knapp_le hη (min_le_right _ _) hηU hq hr hC h hδ hδ1
  have hD : δ ^ (Module.finrank ℝ E - 1) = δ ^ N := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  have e₁ : ((δ ^ N)⁻¹ * W) ^ b = δ ^ (-(N * b)) * W ^ b := by
    rw [Real.mul_rpow (by positivity) hW.le, Real.inv_rpow (by positivity), ← Real.rpow_mul hδ.le,
      Real.rpow_neg hδ.le]
  have e₂ : (2 * T / δ ^ 2) ^ a = (2 * T) ^ a * δ ^ (-(2 * a)) := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast δ 2,
      ← Real.rpow_mul hδ.le, Real.rpow_neg hδ.le, div_eq_mul_inv]
    norm_num
  have e₃ : (δ ^ N * V) ^ (1 / 2 : ℝ) = δ ^ (N / 2) * V ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hV.le, ← Real.rpow_mul hδ.le]
    ring_nf
  rw [hD, e₁, e₂, e₃] at hk
  have e₄ : δ ^ (N / 2 - N * b - 2 * a) =
      δ ^ N * δ ^ (-(N * b)) * δ ^ (-(2 * a)) / δ ^ (N / 2) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
    ring_nf
  rw [e₄, div_le_div_iff₀ (by positivity) hK₀]
  calc δ ^ N * δ ^ (-(N * b)) * δ ^ (-(2 * a)) * K₀ =
        δ ^ N * V / 2 * (δ ^ (-(N * b)) * W ^ b) * ((2 * T) ^ a * δ ^ (-(2 * a))) := by
        simp only [K₀]
        ring
    _ ≤ C.toReal * (δ ^ (N / 2) * V ^ (1 / 2 : ℝ)) := hk
    _ = C.toReal * V ^ (1 / 2 : ℝ) * δ ^ (N / 2) := by ring

/-- **The Knapp example for frequency-localized propagators.** Let `E` be nontrivial and let `T_m`
be the `L²` Fourier multiplier whose symbol `m` agrees almost everywhere with a continuous function
`ψ` that does not vanish identically, such as a Littlewood–Paley cutoff `ψⱼ`. If
`‖W₊(t) T_m f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` for every `f ∈ L²`, with `q, r ≠ 0` and a finite constant
`C`, then `(q, r)` lies on or below the admissibility line: `2 / q + (n - 1) / r ≤ (n - 1) / 2`.
The range conditions on `q` and the excluded endpoint are not part of this conclusion. -/
theorem waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le
    [Nontrivial E] {m : Lp ℂ ∞ (volume : Measure E)} {ψ : E → ℂ} (hψ : Continuous ψ)
    (hm : m =ᵐ[volume] ψ) (hψ0 : ∃ ξ, ψ ξ ≠ 0) {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r volume)
        q volume ≤ C * ‖f‖ₑ) :
    2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
  obtain ⟨ξ₁, hξ₁⟩ := hψ0
  obtain ⟨κ, hκ, hκψ⟩ : ∃ κ, 0 < κ ∧ κ < ‖ψ ξ₁‖ :=
    ⟨‖ψ ξ₁‖ / 2, by positivity, half_lt_self (norm_pos_iff.2 hξ₁)⟩
  -- The estimate holds for data with frequencies in the open set `U` where `|ψ| > κ`, which
  -- contains `ξ₁`, since such data are `T_m g` with `‖g‖₂ ≤ κ⁻¹ ‖f‖₂`.
  have hU : IsOpen {ξ | κ < ‖ψ ξ‖} := isOpen_lt continuous_const hψ.norm
  have hξ₁U : ξ₁ ∈ {ξ | κ < ‖ψ ξ‖} := by
    rw [Set.mem_ofPred_eq]
    exact hκψ
  refine waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le
    ⟨ξ₁, hU.interior_eq ▸ hξ₁U⟩ hq hr
    (C := C * ENNReal.ofReal κ⁻¹) (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) fun f hf ↦ ?_
  obtain ⟨g, hg, hgf⟩ := Lp.exists_fourierMultiplierCLM_eq hψ.measurable hm hκ hf
  calc eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume
      = eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g)) r
          volume) q volume := by rw [hg]
    _ ≤ C * ‖g‖ₑ := h g
    _ ≤ C * (ENNReal.ofReal κ⁻¹ * ‖f‖ₑ) := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
    _ = C * ENNReal.ofReal κ⁻¹ * ‖f‖ₑ := (mul_assoc _ _ _).symm

end TauCeti
