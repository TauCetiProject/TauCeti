/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The trilinear estimate behind the Prodi–Serrin condition

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}` (the range where the
convective form is defined) with its Lebesgue measure, and let `d < p ≤ ∞`. The Prodi–Serrin
class of the Navier–Stokes equations is `L^q(0, T; Lᵖ)` with `2 / q + d / p = 1`. A weak
solution `v` in this class is unique among Leray–Hopf solutions, because the convective form
`b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫` satisfies, for a divergence-free `w ∈ H¹` and `θ = d / p`,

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

The first estimate follows from the bound on `∫ ‖u‖ ‖∇u‖ ‖v‖` for fields with values in any real
inner product space, `TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn` in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Holder.lean`, which holds in every dimension
`d ≥ 2`. In dimension `d ∈ {3, 4}` the estimate also holds at the endpoint `p = d`, where it is
the Sobolev inequality.

## Main declarations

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

/-- For a divergence-free field `w`, a finite bound `X` on `∫ ‖w‖ ‖∇w‖ ‖v‖` gives
`|b(w, v, w)| ≤ X.toReal`. -/
private theorem norm_convectiveForm_apply_le_toReal
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) {X : ℝ≥0∞}
    (h : ∫⁻ x, ‖WeakDerivStep.prev _ w x‖ₑ *
      (‖WeakDerivStep.weakFDeriv _ w x‖ₑ * ‖WeakDerivStep.prev _ v x‖ₑ) ≤ X) (hX : X ≠ ∞) :
    ‖convectiveForm E hd w v w‖ ≤ X.toReal :=
  (toReal_eNorm _).symm.trans_le
    (ENNReal.toReal_mono hX ((enorm_convectiveForm_apply_le_lintegral hd hw).trans h))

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
  obtain ⟨C, hC⟩ := exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn
    (F := E) (G := E) hd.1 hdp hp
  refine ⟨C, fun {w v} hw hv ↦ ?_⟩
  have hw2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.prev _ w)
  have hW2 := Lp.memLp_of_restrict_coe_opens_top (WeakDerivStep.weakFDeriv _ w)
  have hθ := ENNReal.natCast_div_toReal_mem_Icc hdp
  refine (norm_convectiveForm_apply_le_toReal hd hw
    (hC (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) hw2 hW2 hv.aestronglyMeasurable)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      hv.eLpNorm_ne_top) (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hw2.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.1]) hW2.eLpNorm_ne_top))).trans_eq ?_
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_eLpNorm,
    Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]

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
  have hθ1 : θ < 1 := by
    simpa [θ, div_eq_mul_inv] using
      (ENNReal.natCast_lt_natCast_mul_iff (k := 1) (bot_le.trans_lt hdp).ne').1 (by simpa using hdp)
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
        have hX : (X ^ (1 + θ)) ^ P = X ^ 2 := by
          rw [← Real.rpow_mul (by positivity), hP, Real.rpow_two]
        have hY : (max K 0 * V * Y ^ (1 - θ)) ^ q = max K 0 ^ q * V ^ q * Y ^ 2 := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hq2,
            Real.rpow_two]
        rw [hX, hY, Real.mul_rpow (by positivity) hν.le]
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
  refine (norm_convectiveForm_apply_le_toReal hd hw
    (lintegral_enorm_mul_enorm_mul_enorm_le (p := 2) (q := ∞) (r := 2) (s := 2)
      hw2.aestronglyMeasurable hW2.aestronglyMeasurable hv.aestronglyMeasurable)
    (ENNReal.mul_ne_top hw2.eLpNorm_ne_top
      (ENNReal.mul_ne_top hW2.eLpNorm_ne_top hv.eLpNorm_ne_top))).trans_eq ?_
  simp only [ENNReal.toReal_mul, toReal_eLpNorm, Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]
  ring

end TauCeti
