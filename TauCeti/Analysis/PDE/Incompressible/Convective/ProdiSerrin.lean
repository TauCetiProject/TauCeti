/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The trilinear estimate behind the Prodi–Serrin condition

Let `E` be a real inner product space of dimension `d ≥ 2` with its Lebesgue measure, and let
`d < p ≤ ∞`. The Prodi–Serrin class of the Navier–Stokes equations is `L^q(0, T; Lᵖ)` with
`2 / q + d / p = 1`. A weak solution `v` in this class is unique among Leray–Hopf solutions,
because the convective form `b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫` satisfies, for a divergence-free
`w ∈ H¹` and `θ = d / p`,

`|b(w, v, w)| ≤ C(d, p) ‖v‖_p ‖w‖₂ ^ (1 - θ) ‖∇w‖₂ ^ (1 + θ)`,

and `1 - θ = 2 / q`. Antisymmetry gives `b(w, v, w) = -b(w, w, v)`, Hölder's inequality with
exponents `2p / (p - 2)`, `2` and `p` bounds it by `‖w‖_{2p/(p-2)} ‖∇w‖₂ ‖v‖_p`, and the
Gagliardo–Nirenberg inequality `‖w‖_{2p/(p-2)} ≤ C ‖w‖₂ ^ (1 - θ) ‖∇w‖₂ ^ θ` finishes the estimate.

The energy method uses the estimate in the following form. Young's inequality with the exponents
`2 / (1 + θ)` and `2 / (1 - θ) = q` gives, for every `ν > 0`,

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ² + C(d, p) ν ^ (1 - q) ‖v‖_p ^ q ‖w‖₂ ²`,

so the viscous term `ν ‖∇w‖₂ ²` absorbs the gradient and Grönwall's inequality applies to `‖w‖₂ ²`
with the integrable weight `‖v‖_p ^ q`. For `p = ∞`, where `q = 2`, no interpolation is needed and
the constant is `1`: `|b(w, v, w)| ≤ ‖v‖_∞ ‖w‖₂ ‖∇w‖₂`.

The first estimate is proved for fields with values in any real inner product space, as a bound on
`∫ ‖u‖ ‖∇u‖ ‖v‖` (`TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le`). In dimension `d ≥ 3` it
also holds at the endpoint `p = d`, where it is the Sobolev inequality.

## Main declarations

* `TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le`: the bound
  `∫ ‖u‖ ‖∇u‖ ‖v‖ ≤ C ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (1 + d / p)`.
* `TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn`: the estimate of `b(w, v, w)`.
* `TauCeti.exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn`: its form after Young's
  inequality.
* `TauCeti.norm_convectiveForm_apply_le_of_isSolenoidalOn_of_memLp_top`: the case `p = ∞`.

## References

* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *The initial value problem for the Navier–Stokes equations*, in Nonlinear Problems
  (R. E. Langer, ed.), University of Wisconsin Press, 1963, 69–98.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, AMS Graduate Studies in Mathematics 225, 2022, Theorem 4.8.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G]

/-- The exponent `θ = d / p` of the Prodi–Serrin estimate lies in `[0, 1]` for `d ≤ p ≤ ∞`. -/
private theorem div_toReal_mem_Icc {d : ℕ} {p : ℝ≥0∞} (hdp : (d : ℝ≥0∞) ≤ p) :
    (d / p.toReal : ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp
  · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hpt hdp) ENNReal.toReal_nonneg

/-- The exponent `θ = d / p` is less than `1` for `d < p ≤ ∞`. -/
private theorem div_toReal_lt_one {d : ℕ} {p : ℝ≥0∞} (hdp : (d : ℝ≥0∞) < p) :
    (d / p.toReal : ℝ) < 1 := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp
  · have hdp' : (d : ℝ) < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hdp
    exact (div_lt_one ((Nat.cast_nonneg d).trans_lt hdp')).2 hdp'

/-- **The trilinear Prodi–Serrin estimate** for fields with a weak derivative. Let `E` have
dimension `d ≥ 2`, and let `d ≤ p ≤ ∞` with `2 < p`. There is a constant `C` such that every
field `u ∈ L²` with values in a real inner product space and with a weak derivative `U ∈ L²`, and
every measurable `v`, satisfy

`∫ ‖u‖ ‖U‖ ‖v‖ ≤ C ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`,

where `d / p = 0` for `p = ∞`. -/
theorem exists_lintegral_enorm_mul_enorm_mul_enorm_le (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0∞}
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F} {v : E → G}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 → AEStronglyMeasurable v →
      ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ) ≤ C * eLpNorm v p volume *
        eLpNorm u 2 volume ^ (1 - finrank ℝ E / p.toReal) *
        eLpNorm U 2 volume ^ (1 + finrank ℝ E / p.toReal) := by
  set d := finrank ℝ E
  set θ : ℝ := d / p.toReal
  -- The exponent `r = 2p / (p - 2)` of `u` in Hölder's inequality: `1 / r + 1 / p = 1 / 2`.
  set r : ℝ≥0∞ := (2⁻¹ - p⁻¹)⁻¹
  have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
  have : r.HolderTriple p 2 := ⟨by rw [inv_inv, tsub_add_cancel_of_le hp2.le]⟩
  have hr : r ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hp2).ne'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hθ : θ ∈ Icc (0 : ℝ) 1 := div_toReal_mem_Icc hdp
  have hrinv : ((r.toNNReal : ℝ))⁻¹ = 2⁻¹ - θ / d := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.toReal_inv, inv_inv,
      ENNReal.toReal_sub_of_le hp2.le (by simp), ENNReal.toReal_inv, div_div_cancel_left₀ hd0]
    norm_num
  -- The Gagliardo–Nirenberg inequality `‖u‖_r ≤ C ‖u‖₂ ^ (1 - θ) ‖U‖₂ ^ θ`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 →
      eLpNorm u r volume ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ := by
    rcases hd.eq_or_lt with h2 | h3
    · have h2r : 2 / (r.toNNReal : ℝ) = 1 - θ := by
        rw [div_eq_mul_inv, hrinv, ← h2]
        ring
      have hr2 : (2 : ℝ≥0) ≤ r.toNNReal := by
        have h : (2 : ℝ≥0∞) ≤ r := ENNReal.inv_le_inv.1 (by rw [inv_inv]; exact tsub_le_self)
        simpa [ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono hr h
      refine ⟨planarGagliardoNirenbergConst r.toNNReal, fun hu hu2 hU ↦ ?_⟩
      have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two h2.symm hr2 hu2
        hU
      rwa [ENNReal.coe_toNNReal hr, h2r, sub_sub_cancel] at h
    · refine ⟨sobolevConst d 2 ^ θ, fun hu hu2 hU ↦ ?_⟩
      have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ hrinv hu2 hU
      rwa [ENNReal.coe_toNNReal hr, ← ENNReal.coe_rpow_of_nonneg _ hθ.1] at h
  refine ⟨C, fun {u U v} hu hu2 hU hv ↦ ?_⟩
  calc ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ)
      ≤ eLpNorm u r volume * (eLpNorm U 2 volume * eLpNorm v p volume) :=
        lintegral_enorm_mul_enorm_mul_enorm_le (s := 2) hu2.aestronglyMeasurable
          hU.aestronglyMeasurable hv
    _ ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ *
        (eLpNorm U 2 volume * eLpNorm v p volume) := by
        gcongr
        exact hC hu hu2 hU
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ.1, ENNReal.rpow_one]
        ring

variable (hd : finrank ℝ E ∈ Icc 2 4)
  {w v : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- For a divergence-free field `w`, `|b(w, v, w)| ≤ ∫ ‖w‖ ‖∇w‖ ‖v‖`. -/
private theorem enorm_convectiveForm_apply_le_lintegral
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) :
    ‖convectiveForm E hd w v w‖ₑ ≤ ∫⁻ x, ‖WeakDerivStep.prev _ w x‖ₑ *
      (‖WeakDerivStep.weakFDeriv _ w x‖ₑ * ‖WeakDerivStep.prev _ v x‖ₑ) := by
  rw [convectiveForm_apply_eq_neg_of_isSolenoidalOn hd v w hw, eNorm_neg, convectiveForm_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_left_comm, ← mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

/-- **The Prodi–Serrin estimate for the convective form.** Let `E` have dimension
`d ∈ {2, 3, 4}`, and let `d ≤ p ≤ ∞` with `2 < p`. There is a constant `C` such that for every
divergence-free `w ∈ H¹(E, E)` and every `v ∈ H¹(E, E) ∩ Lᵖ`,

`|b(w, v, w)| ≤ C ‖v‖_p ‖w‖₂ ^ (1 - d / p) ‖∇w‖₂ ^ (1 + d / p)`,

where `d / p = 0` for `p = ∞`. With `2 / q + d / p = 1`, the exponent of `‖w‖₂` is `2 / q`. -/
theorem exists_norm_convectiveForm_apply_le_of_isSolenoidalOn {p : ℝ≥0∞}
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : 2 < p) :
    ∃ C : ℝ, ∀ {w v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))},
      IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w) →
      MemLp (⇑(WeakDerivStep.prev _ v)) p →
      ‖convectiveForm E hd w v w‖ ≤ C * (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal *
        ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p.toReal) *
        ‖WeakDerivStep.weakFDeriv _ w‖ ^ (1 + finrank ℝ E / p.toReal) := by
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_mul_enorm_mul_enorm_le (F := E) (G := E) hd.1 hdp hp
  refine ⟨C, fun {w v} hw hv ↦ ?_⟩
  have hw2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.prev _ w)
  have hW2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w)
  have h := (enorm_convectiveForm_apply_le_lintegral hd hw).trans
    (hC (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) hw2 hW2 hv.aestronglyMeasurable)
  rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top (WeakDerivStep.prev _ w),
    Lp.norm_eq_lpNorm_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w),
    ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eNorm]
  have hθ := div_toReal_mem_Icc hdp
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hw2.eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.1]) hW2.eLpNorm_ne_top)) h).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.coe_toReal]

/-- **The Prodi–Serrin estimate for the energy method.** Let `E` have dimension `d ∈ {2, 3, 4}`,
let `d < p ≤ ∞` and `2 / q + d / p = 1`, where `d / p = 0` for `p = ∞`. There is a constant `C`
such that for every `ν > 0`, every divergence-free `w ∈ H¹(E, E)` and every `v ∈ H¹(E, E) ∩ Lᵖ`,

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ² + C ν ^ (1 - q) ‖v‖_p ^ q ‖w‖₂ ²`.

This follows from `TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn` and Young's
inequality with the exponents `2 / (1 + d / p)` and `2 / (1 - d / p) = q`. -/
theorem exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn {p : ℝ≥0∞}
    (hdp : (finrank ℝ E : ℝ≥0∞) < p) {q : ℝ} (hq : 2 / q + finrank ℝ E / p.toReal = 1) :
    ∃ C : ℝ, ∀ {ν : ℝ}, 0 < ν → ∀ {w v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))},
      IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w) →
      MemLp (⇑(WeakDerivStep.prev _ v)) p →
      ‖convectiveForm E hd w v w‖ ≤ ν * ‖WeakDerivStep.weakFDeriv _ w‖ ^ 2 +
        C * ν ^ (1 - q) * (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal ^ q *
          ‖WeakDerivStep.prev _ w‖ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_norm_convectiveForm_apply_le_of_isSolenoidalOn hd hdp.le
    ((Nat.ofNat_le_cast.2 hd.1).trans_lt hdp)
  set θ : ℝ := finrank ℝ E / p.toReal
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := div_toReal_lt_one hdp
  have hθ1' : 1 - θ ≠ 0 := by linarith
  have hθ1'' : 1 + θ ≠ 0 := by linarith
  have hqeq : q = 2 / (1 - θ) := by
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
    field_simp at hq ⊢
    linarith
  have hq2 : (1 - θ) * q = 2 := by rw [hqeq]; field_simp
  -- Young's inequality with the exponents `P = 2 / (1 + θ)` and `q = 2 / (1 - θ)`.
  set P : ℝ := 2 / (1 + θ)
  have hP : (1 + θ) * P = 2 := by simp only [P]; field_simp
  have hPq : P.HolderConjugate q := Real.holderConjugate_iff.2
    ⟨by simp only [P]; rw [lt_div_iff₀ (by linarith)]; linarith,
      by simp only [P]; rw [hqeq, inv_div, inv_div]; ring⟩
  refine ⟨P ^ (1 - q) / q * max K 0 ^ q, fun {ν} hν {w v} hw hv ↦ ?_⟩
  set X := ‖WeakDerivStep.weakFDeriv _ w‖
  set Y := ‖WeakDerivStep.prev _ w‖
  set V := (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal
  calc ‖convectiveForm E hd w v w‖ ≤ K * V * Y ^ (1 - θ) * X ^ (1 + θ) := hK hw hv
    _ ≤ X ^ (1 + θ) * (max K 0 * V * Y ^ (1 - θ)) := by
        rw [mul_comm]
        gcongr
        exact le_max_left _ _
    _ ≤ ν * (X ^ (1 + θ)) ^ P + (P * ν) ^ (1 - q) / q * (max K 0 * V * Y ^ (1 - θ)) ^ q :=
        Real.mul_le_mul_rpow_add_div_mul_rpow (by positivity) (by positivity) hPq hν
    _ = _ := by
        rw [← Real.rpow_mul (by positivity), hP, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hq2,
          Real.rpow_two, Real.rpow_two]
        ring

/-- **The Prodi–Serrin estimate at `p = ∞`.** For a divergence-free `w ∈ H¹(E, E)` and a bounded
`v ∈ H¹(E, E)`, `|b(w, v, w)| ≤ ‖v‖_∞ ‖w‖₂ ‖∇w‖₂`. No interpolation is needed, and the constant is
`1`. -/
theorem norm_convectiveForm_apply_le_of_isSolenoidalOn_of_memLp_top
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) ∞) :
    ‖convectiveForm E hd w v w‖ ≤ (eLpNorm (⇑(WeakDerivStep.prev _ v)) ∞ volume).toReal *
      ‖WeakDerivStep.prev _ w‖ * ‖WeakDerivStep.weakFDeriv _ w‖ := by
  have hw2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.prev _ w)
  have hW2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w)
  have h := (enorm_convectiveForm_apply_le_lintegral hd hw).trans
    (lintegral_enorm_mul_enorm_mul_enorm_le (p := 2) (q := ∞) (r := 2) (s := 2)
      hw2.aestronglyMeasurable hW2.aestronglyMeasurable hv.aestronglyMeasurable)
  rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top (WeakDerivStep.prev _ w),
    Lp.norm_eq_lpNorm_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w),
    ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hw2.eLpNorm_ne_top
    (ENNReal.mul_ne_top hW2.eLpNorm_ne_top hv.eLpNorm_ne_top)) h).trans_eq ?_
  simp only [ENNReal.toReal_mul]
  ring

end TauCeti
