/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.AnyDimension
import TauCeti.Analysis.MeanInequalities
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The convective form against a velocity in `Lᵖ`

Let `E` be a real inner product space of dimension `d ≥ 2`, and let `d < p < ∞`. The exponent
`q` with `2 / q + d / p = 1` is the time exponent of the Prodi–Serrin class `L^q(0, T; Lᵖ)`. For a
field `w ∈ H¹` and a field `v ∈ Lᵖ`, Hölder's inequality with the exponents `(2p / (p - 2), 2, p)`
and the Gagliardo–Nirenberg inequality

`‖w‖_{2p / (p - 2)} ≤ C(d, p) ‖w‖₂ ^ (1 - d / p) ‖∇w‖₂ ^ (d / p)`

give the bound

`|∫ ⟪(w · ∇) w, v⟫| ≤ C(d, p) ‖v‖_p ‖w‖₂ ^ (2 / q) ‖∇w‖₂ ^ (1 + d / p)`,

with `2 / q = 1 - d / p`. When `w` is divergence-free, `b(w, v, w) = -b(w, w, v)` for the
convective form `b`, so the same bound holds for `|b(w, v, w)|`. This is the estimate behind
weak–strong uniqueness in the Prodi–Serrin class: in the energy identity for the difference `w`
of two solutions, the term `b(w, v, w)` is absorbed by Young's inequality with the exponents
`2 / (1 + d / p)` and `q`, which gives

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ^ 2 + ν ^ (1 - q) (C(d, p) ‖v‖_p) ^ q ‖w‖₂ ^ 2`

for every `ν > 0`. At the endpoint `p = ∞`, `q = 2` no interpolation is needed, and
`|b(w, v, w)| ≤ ‖v‖_∞ ‖w‖₂ ‖∇w‖₂`.

The constant `C(d, p) = TauCeti.gagliardoNirenbergConst d p` depends only on `d` and `p`; the
Gagliardo–Nirenberg inequality with this constant is
`TauCeti.HasWeakFDerivOn.eLpNorm_two_mul_div_sub_two_le`, in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/AnyDimension.lean`. Norms of gradients are `L²` norms
of the pointwise operator norm, which is at most the Hilbert–Schmidt norm.

## Main declarations

* `TauCeti.HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp`: the bound on `∫ ⟪(w · ∇) w, v⟫`.
* `TauCeti.norm_convectiveForm_apply_le_of_memLp`: the bound on `b(w, v, w)`.
* `TauCeti.norm_convectiveForm_apply_le_add_of_memLp`: its absorbed form.
* `TauCeti.norm_convectiveForm_apply_le_of_memLp_top`: the endpoint `p = ∞`.

## References

* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *The initial value problem for the Navier–Stokes equations*, in Nonlinear Problems,
  University of Wisconsin Press, 1963, 69–98.
* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, Theorem 4.2.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, Theorem 4.8.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0}

/-- **The Prodi–Serrin bound on the convective integrand.** Let `d ≥ 2` be the dimension of `E`
and `d < p < ∞`. A field `u ∈ L²(E, E)` with a weak derivative `U ∈ L²` and a field `v ∈ Lᵖ`
satisfy

`|∫ ⟪U(x) (u(x)), v(x)⟫| ≤ C(d, p) ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`

with `C(d, p) = TauCeti.gagliardoNirenbergConst d p`. Here `U(x) (u(x))` is `(u · ∇) u` and
`‖U‖₂` is the `L²` norm of the pointwise operator norm. -/
theorem HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp (hd : 2 ≤ finrank ℝ E)
    (hp : (finrank ℝ E : ℝ) < p) {u : E → E} {U : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) {v : E → E}
    (hv : MemLp v p) :
    ‖∫ x, ⟪U x (u x), v x⟫_ℝ‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm v p volume).toReal *
      (eLpNorm u 2 volume).toReal ^ (1 - finrank ℝ E / p : ℝ) *
      (eLpNorm U 2 volume).toReal ^ (1 + finrank ℝ E / p : ℝ) := by
  have hp2 : 2 < p := by exact_mod_cast (by exact_mod_cast hd : (2 : ℝ) ≤ _).trans_lt hp
  have hθ : 0 ≤ (finrank ℝ E / p : ℝ) := by positivity
  have hθ' : 0 ≤ (1 - finrank ℝ E / p : ℝ) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 hp.le)
  have := ENNReal.HolderTriple.two_mul_div_sub_two hp2
  have hGN := hu.eLpNorm_two_mul_div_sub_two_le hd hp hu2 hU
  have hfin : (gagliardoNirenbergConst (finrank ℝ E) p : ℝ≥0∞) *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / p : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / p : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hθ' hu2.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hθ hU.eLpNorm_ne_top)
  have hus : MemLp u (2 * p / (p - 2) : ℝ≥0) := hGN.trans_lt hfin.lt_top
  refine (norm_integral_inner_apply_le_of_holderTriple hus hU hv).trans ?_
  have hreal := ENNReal.toReal_mono hfin hGN
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.coe_toReal] at hreal
  calc _ ≤ (eLpNorm v p volume).toReal * ((eLpNorm U 2 volume).toReal *
        (gagliardoNirenbergConst (finrank ℝ E) p * (eLpNorm u 2 volume).toReal ^
          (1 - finrank ℝ E / p : ℝ) * (eLpNorm U 2 volume).toReal ^ (finrank ℝ E / p : ℝ))) := by
        gcongr
    _ = _ := by
        rw [Real.rpow_one_add' ENNReal.toReal_nonneg (by positivity)]
        ring

variable (hd : finrank ℝ E ∈ Icc 2 4)
  (w v : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- For a divergence-free field `w`, the convective form `b(w, v, w)` is the integral
`-∫ ⟪(w · ∇) w, v⟫`. -/
private theorem convectiveForm_apply_eq_neg_integral
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) :
    convectiveForm E hd w v w = -∫ x, ⟪WeakDerivStep.weakFDeriv _ w x
      (WeakDerivStep.prev _ w x), WeakDerivStep.prev _ v x⟫_ℝ := by
  rw [convectiveForm_apply_eq_neg_of_isSolenoidalOn hd v w hw, convectiveForm_apply]

/-- **The Prodi–Serrin bound on the convective form.** Let `d ∈ {2, 3, 4}` be the dimension of `E`
and `d < p < ∞`. For fields `w, v ∈ H¹(E, E)` with `w` divergence-free and `v ∈ Lᵖ`,

`|b(w, v, w)| ≤ C(d, p) ‖v‖_p ‖w‖₂ ^ (1 - d / p) ‖∇w‖₂ ^ (1 + d / p)`

with `C(d, p) = TauCeti.gagliardoNirenbergConst d p`. With `2 / q + d / p = 1` the exponent of
`‖w‖₂` is `2 / q`. -/
theorem norm_convectiveForm_apply_le_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) :
    ‖convectiveForm E hd w v w‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal *
      ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p : ℝ) *
      ‖WeakDerivStep.weakFDeriv _ w‖ ^ (1 + finrank ℝ E / p : ℝ) := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, norm_neg, Lp.norm_def, Lp.norm_def,
    eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top]
  exact HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp hd.1 hp
    (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _) hv

/-- **The absorbed Prodi–Serrin bound on the convective form.** Let `d ∈ {2, 3, 4}` be the
dimension of `E`, `d < p < ∞` and `q = 2p / (p - d)`, so that `2 / q + d / p = 1`. For fields
`w, v ∈ H¹(E, E)` with `w` divergence-free and `v ∈ Lᵖ`, and every `ν > 0`,

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ^ 2 + ν ^ (1 - q) (C(d, p) ‖v‖_p) ^ q ‖w‖₂ ^ 2`

with `C(d, p) = TauCeti.gagliardoNirenbergConst d p`. In the energy identity for the difference of
two solutions with viscosity `ν`, the first term is absorbed by the dissipation, and the factor
`‖v‖_p ^ q` is integrable in time exactly when `v ∈ L^q(Lᵖ)`. -/
theorem norm_convectiveForm_apply_le_add_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) {ν : ℝ} (hν : 0 < ν) :
    ‖convectiveForm E hd w v w‖ ≤ ν * ‖WeakDerivStep.weakFDeriv _ w‖ ^ 2 +
      ν ^ (1 - 2 * p / (p - finrank ℝ E) : ℝ) * (gagliardoNirenbergConst (finrank ℝ E) p *
        (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal) ^ (2 * p / (p - finrank ℝ E) : ℝ) *
      ‖WeakDerivStep.prev _ w‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := (Nat.cast_nonneg _).trans_lt hp
  have hθ1 : (finrank ℝ E / p : ℝ) < 1 := (div_lt_one hp0).2 hp
  have hq : 2 / (1 - finrank ℝ E / p : ℝ) = 2 * p / (p - finrank ℝ E) := by
    field_simp
  refine (norm_convectiveForm_apply_le_of_memLp hd w v hp hw hv).trans ?_
  set A : ℝ := gagliardoNirenbergConst (finrank ℝ E) p *
    (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal
  have hA : 0 ≤ A := by positivity
  -- Young's inequality, with `x = A ‖w‖₂ ^ (1 - d / p)` and `x ^ q = A ^ q ‖w‖₂ ^ 2`.
  have h := Real.mul_rpow_one_add_le_mul_sq_add ((neg_nonpos.2 zero_le_one).trans (by positivity))
    hθ1
    (by positivity : 0 ≤ A * ‖WeakDerivStep.prev _ w‖ ^ (1 - finrank ℝ E / p : ℝ))
    (norm_nonneg (WeakDerivStep.weakFDeriv _ w)) hν
  rw [hq, Real.mul_rpow hA (by positivity), ← Real.rpow_mul (norm_nonneg _),
    show (1 - finrank ℝ E / p : ℝ) * (2 * p / (p - finrank ℝ E)) = (2 : ℕ) by
      field_simp [(sub_pos.2 hp).ne']; ring,
    Real.rpow_natCast] at h
  exact h.trans_eq (by ring)

/-- **The convective form against a bounded velocity**, the endpoint `p = ∞` of the Prodi–Serrin
bound: for fields `w, v ∈ H¹(E, E)` with `w` divergence-free and `v ∈ L^∞`,
`|b(w, v, w)| ≤ ‖v‖_∞ ‖w‖₂ ‖∇w‖₂`, in every dimension `d ∈ {2, 3, 4}` and with constant `1`. -/
theorem norm_convectiveForm_apply_le_of_memLp_top
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) ∞) :
    ‖convectiveForm E hd w v w‖ ≤ (eLpNorm (⇑(WeakDerivStep.prev _ v)) ∞ volume).toReal *
      ‖WeakDerivStep.prev _ w‖ * ‖WeakDerivStep.weakFDeriv _ w‖ := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, norm_neg, Lp.norm_def, Lp.norm_def,
    eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top]
  refine (norm_integral_inner_apply_le_of_holderTriple (p := ∞) (s := 2)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _) hv).trans ?_
  exact le_of_eq (by ring)

end TauCeti
