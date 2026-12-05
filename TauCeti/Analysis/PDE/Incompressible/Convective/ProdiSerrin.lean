/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.AnyDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Holder
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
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

with `2 / q = 1 - d / p`; this is
`TauCeti.HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp`, in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Holder.lean`. When `w` is divergence-free,
`b(w, v, w) = -b(w, w, v)` for the convective form `b`, so the same bound holds for
`|b(w, v, w)|`. This is the estimate behind
weak–strong uniqueness in the Prodi–Serrin class: in the energy identity for the difference `w`
of two solutions, the term `b(w, v, w)` is absorbed by Young's inequality with the exponents
`2 / (1 + d / p)` and `q`, which gives

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ^ 2 + ν ^ (1 - q) (C(d, p) ‖v‖_p) ^ q ‖w‖₂ ^ 2`

for every `ν > 0`. At the endpoint `p = ∞`, `q = 2` no interpolation is needed, and
`|b(w, v, w)| ≤ ‖v‖_∞ ‖w‖₂ ‖∇w‖₂`.

The same Hölder and Gagliardo–Nirenberg step, applied to `b(u, u, w) = -b(u, w, u)`, bounds the
convective term `B(u, u) = ℙ (u · ∇) u` of a field `u ∈ H¹_σ ∩ Lᵖ` in the dual of `H¹_σ`:

`‖B(u, u)‖_{(H¹_σ)*} ≤ C(d, p) ‖u‖_p ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (d / p)`.

For a family `u(t)` in the energy class `L^∞(L²) ∩ L²(H¹)` that also lies in `L^q(Lᵖ)`, Hölder's
inequality in time, with `‖u‖_p ∈ L^q` and `‖∇u‖₂ ^ (d / p) ∈ L^{2p / d}`, then puts `B(u, u)` in
`L²((H¹_σ)*)`, instead of the exponent `4 / d` available in the energy class alone; this holds also
at the endpoint `p = ∞`, `q = 2`. This is what makes the energy identity of the Gelfand triple
available for weak solutions in the Prodi–Serrin class.

The constant `C(d, p) = TauCeti.gagliardoNirenbergConst d p` depends only on `d` and `p`; the
Gagliardo–Nirenberg inequality with this constant is
`TauCeti.HasWeakFDerivOn.eLpNorm_two_mul_div_sub_two_le`, in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/AnyDimension.lean`. Norms of gradients are `L²` norms
of the pointwise operator norm, which is at most the Hilbert–Schmidt norm.

With an unspecified constant, the bound also holds at the endpoints. The estimate holds for
`d ≤ p ≤ ∞` with `2 < p`, where `d / p = 0` for `p = ∞`, so in dimension `d ∈ {3, 4}` it covers
the Sobolev endpoint `p = d`. It follows from the bound on `∫ ‖u‖ ‖∇u‖ ‖v‖` for fields with values
in any real inner product space,
`TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn` in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Holder.lean`. The absorbed form holds for
`d < p ≤ ∞` and every `q` with `2 / q + d / p = 1`, through Young's inequality with a parameter,
`Real.mul_le_mul_rpow_add_div_mul_rpow`.

## Main declarations

* `TauCeti.norm_convectiveForm_apply_le_of_memLp`: the bound on `b(w, v, w)`.
* `TauCeti.norm_convectiveForm_apply_le_add_of_memLp`: its absorbed form.
* `TauCeti.norm_convectiveForm_apply_le_of_memLp_top`: the endpoint `p = ∞`.
* `TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn`: the bound on `b(w, v, w)` for
  `d ≤ p ≤ ∞`, with an unspecified constant.
* `TauCeti.exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn`: its absorbed form for
  `d < p ≤ ∞`.
* `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp` and
  `TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp_top`: the bound on `B(u, u)`
  in `(H¹_σ)*`.
* `TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp_of_memLp`: in the Prodi–Serrin class,
  `B(u, u) ∈ L²((H¹_σ)*)`.
* `TauCeti.SolenoidalW1p.exists_norm_convectiveFormL_apply_self_apply_le`,
  `TauCeti.SolenoidalW1p.exists_norm_convectiveFormL_apply_le_add` and
  `TauCeti.SolenoidalW1p.memLp_const_mul_norm_rpow_mul_norm_weakFDerivL_rpow`: the bounds used for
  weak–strong uniqueness, in `TauCeti/Analysis/PDE/Incompressible/WeakStrongUniqueness.lean`.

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

/-- The Prodi–Serrin exponents: if `d < r` and `2 / q + d / r = 1`, then `0 ≤ d / r < 1` and
`2 ≤ q`. -/
theorem div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin {d : ℕ} {r : ℝ≥0∞} {q : ℝ≥0}
    (hr : (d : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + d / r.toReal = 1) :
    0 ≤ (d : ℝ) / r.toReal ∧ (d : ℝ) / r.toReal < 1 ∧ (2 : ℝ) ≤ q := by
  have hθ1 : (d : ℝ) / r.toReal < 1 := by
    simpa [div_eq_mul_inv] using
      (ENNReal.natCast_lt_natCast_mul_iff (k := 1) (bot_le.trans_lt hr).ne').1 (by simpa using hr)
  have hq : (q : ℝ) ≠ 0 := by
    rintro h
    rw [h, div_zero, zero_add] at hqr
    exact hθ1.ne hqr
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.coe_nonneg (Ne.symm hq)
  have hθ0 : 0 ≤ (d : ℝ) / r.toReal := by positivity
  exact ⟨hθ0, hθ1, (div_le_one hq0).1 (by linarith)⟩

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
    eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top,
    Real.rpow_one_add' ENNReal.toReal_nonneg (by positivity)]
  refine (HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp hd.1 hp
    (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _) hv).trans_eq ?_
  rw [ContinuousLinearMap.id_apply]
  ring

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

/-! ### The endpoints, with an unspecified constant -/

/-- For a divergence-free field `w`, `|b(w, v, w)| ≤ ∫ ‖w‖ ‖∇w‖ ‖v‖`. -/
private theorem enorm_convectiveForm_apply_le_lintegral
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w)) :
    ‖convectiveForm E hd w v w‖ₑ ≤ ∫⁻ x, ‖WeakDerivStep.prev _ w x‖ₑ *
      (‖WeakDerivStep.weakFDeriv _ w x‖ₑ * ‖WeakDerivStep.prev _ v x‖ₑ) := by
  rw [convectiveForm_apply_eq_neg_integral hd w v hw, eNorm_neg]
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
    (ENNReal.toReal_mono hX ((enorm_convectiveForm_apply_le_lintegral hd w v hw).trans h))

/-- **The Prodi–Serrin estimate for the convective form, up to the endpoints.** Let `E` have
dimension `d ∈ {2, 3, 4}`, and let `d ≤ p ≤ ∞` with `2 < p`. There is a constant `C` such that for
every divergence-free `w ∈ H¹(E, E)` and every `v ∈ H¹(E, E) ∩ Lᵖ`,

`|b(w, v, w)| ≤ C ‖v‖_p ‖w‖₂ ^ (1 - d / p) ‖∇w‖₂ ^ (1 + d / p)`,

where `d / p = 0` for `p = ∞`. With `2 / q + d / p = 1`, the exponent of `‖w‖₂` is `2 / q`. For
`d < p < ∞` the explicit constant `C(d, p)` is `TauCeti.norm_convectiveForm_apply_le_of_memLp`;
this form also covers `p = ∞` and the Sobolev endpoint `p = d` in dimension `d ∈ {3, 4}`. -/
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
  refine (norm_convectiveForm_apply_le_toReal hd w v hw
    (hC (WeakDerivStep.hasWeakFDerivOn_base_prev _ w) hw2 hW2 hv.aestronglyMeasurable)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      hv.eLpNorm_ne_top) (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hw2.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.1]) hW2.eLpNorm_ne_top))).trans_eq ?_
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_eLpNorm,
    Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]

/-- **The absorbed Prodi–Serrin estimate, up to `p = ∞`.** Let `E` have dimension `d ∈ {2, 3, 4}`,
let `d < p ≤ ∞` and `2 / q + d / p = 1`, where `d / p = 0` for `p = ∞`. There is a constant `C`
such that for every `ν > 0`, every divergence-free `w ∈ H¹(E, E)` and every `v ∈ H¹(E, E) ∩ Lᵖ`,

`|b(w, v, w)| ≤ ν ‖∇w‖₂ ² + C ν ^ (1 - q) ‖v‖_p ^ q ‖w‖₂ ²`.

This follows from `TauCeti.exists_norm_convectiveForm_apply_le_of_isSolenoidalOn` and Young's
inequality with the exponents `2 / (1 + d / p)` and `2 / (1 - d / p) = q`. For `p < ∞` the form
with the explicit constant is `TauCeti.norm_convectiveForm_apply_le_add_of_memLp`; this one also
covers `p = ∞`, `q = 2`. -/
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

/-! ### The convective term on `H¹_σ` against a velocity in `Lᵖ` -/

namespace SolenoidalW1p

variable (u : SolenoidalW1p E 2 (volume : Measure E))

/-- **The Prodi–Serrin bound on the convective term in `(H¹_σ)*`.** Let `d ∈ {2, 3, 4}` be the
dimension of `E` and `d < p < ∞`. A field `u ∈ H¹_σ(E)` that also lies in `Lᵖ` satisfies

`‖B(u, u)‖ ≤ C(d, p) ‖u‖_p ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (d / p)`

with `C(d, p) = TauCeti.gagliardoNirenbergConst d p`, where `B(u, u) = ℙ (u · ∇) u` is
`TauCeti.SolenoidalW1p.convectiveFormL` and the norm is that of the dual of `H¹_σ(E)`. -/
theorem norm_convectiveFormL_apply_self_le_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hu : MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) p) :
    ‖convectiveFormL hd u u‖ ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) p volume).toReal *
      ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / p : ℝ) *
      ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / p : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  -- `B(u, u) w = -B(u, w) u = -∫ ⟪(u · ∇) w, u⟫`.
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply_apply]
  refine (HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp hd.1 hp (hasWeakFDerivOn u)
    (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) hu).trans ?_
  rw [← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def, Submodule.norm_coe]
  grw [norm_weakFDerivL_apply_le w]
  exact le_of_eq (by ring)

/-- **The convective term in `(H¹_σ)*` against a bounded velocity**, the endpoint `p = ∞` of
`TauCeti.SolenoidalW1p.norm_convectiveFormL_apply_self_le_of_memLp`: in every dimension
`d ∈ {2, 3, 4}`, a field `u ∈ H¹_σ(E)` that is also essentially bounded satisfies
`‖B(u, u)‖ ≤ ‖u‖_∞ ‖u‖₂`. -/
theorem norm_convectiveFormL_apply_self_le_of_memLp_top
    (hu : MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) ∞) :
    ‖convectiveFormL hd u u‖ ≤
      (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) ∞ volume).toReal *
        ‖toLpL E 2 volume u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply_apply]
  refine (norm_integral_inner_apply_le_of_holderTriple (p := ∞) (s := 2) (Lp.memLp _)
    (Lp.memLp _) hu).trans ?_
  rw [← Lp.norm_def, ← Lp.norm_def, Submodule.norm_coe]
  grw [norm_weakFDerivL_apply_le w]
  exact le_of_eq (by ring)

/-- For `d < r ≤ ∞`, the two bounds above have the common form
`‖B(u, u)‖ ≤ K ‖u‖_r ‖u‖₂ ^ (1 - d / r) ‖∇u‖₂ ^ (d / r)`, with `d / ∞ = 0`. -/
private theorem exists_norm_convectiveFormL_apply_self_le {r : ℝ≥0∞}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) :
    ∃ K, 0 ≤ K ∧ ∀ u : SolenoidalW1p E 2 (volume : Measure E),
      MemLp (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) r →
      ‖convectiveFormL hd u u‖ ≤ K *
        (eLpNorm (⇑(toLpL E 2 volume u : Lp E 2 (volume : Measure E))) r volume).toReal *
        ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / r.toReal) *
        ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / r.toReal) := by
  rcases eq_or_ne r ∞ with rfl | hr'
  · refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
    simpa using norm_convectiveFormL_apply_self_le_of_memLp_top hd u hu
  · lift r to ℝ≥0 using hr'
    refine ⟨gagliardoNirenbergConst (finrank ℝ E) r, NNReal.coe_nonneg _, fun u hu ↦ ?_⟩
    rw [ENNReal.coe_toReal]
    exact norm_convectiveFormL_apply_self_le_of_memLp hd u (by exact_mod_cast hr) hu

/-- **The convective term against a field in `Lʳ`.** For `d < r ≤ ∞` and `θ = d / r`,
`B(u, u) φ` is controlled by the `Lʳ` norm of `φ ∈ H¹_σ`:
`|B(u, u) φ| = |b(u, φ, u)| ≤ K ‖u‖₂^{1 - θ} ‖∇u‖₂^{1 + θ} ‖ψ‖_r`, where `ψ ∈ Lʳ` is the class
of `φ`. -/
theorem exists_norm_convectiveFormL_apply_self_apply_le {r : ℝ≥0∞}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) :
    ∃ K : ℝ, ∀ (u φ : SolenoidalW1p E 2 (volume : Measure E)) (ψ : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume φ : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑ψ →
      ‖convectiveFormL hd u u φ‖ ≤ K * ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / r.toReal) *
        ‖weakFDerivL E 2 volume u‖ ^ (1 + finrank ℝ E / r.toReal) * ‖ψ‖ := by
  obtain ⟨K, hK⟩ := exists_norm_convectiveForm_apply_le_of_isSolenoidalOn hd hr.le
    ((Nat.ofNat_le_cast.2 hd.1).trans_lt hr)
  refine ⟨K, fun u φ ψ hφ ↦ ?_⟩
  have hφr : MemLp (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume φ))) r := by
    rw [coeFn_prev_subtypeₗᵢ]
    exact (Lp.memLp ψ).ae_eq hφ.symm
  have h := hK u.isSolenoidalOn hφr
  rw [coeFn_prev_subtypeₗᵢ, eLpNorm_congr_ae hφ, ← Lp.norm_def, norm_prev_subtypeₗᵢ,
    norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact h.trans_eq (by ring)

/-- **The absorbed Prodi–Serrin bound on `H¹_σ`.** For `d < r ≤ ∞` and `2 / q + d / r = 1`, there
is `C ≥ 0` such that for `z, v ∈ H¹_σ(E)` with `v ∈ Lʳ` and every `ν > 0`,
`|b(z, v, z)| ≤ ν ‖∇z‖² + C ν^{1-q} ‖v‖_r^q ‖z‖₂²`, with `‖∇z‖²` the gradient form
`TauCeti.SolenoidalW1p.gradientForm`. -/
theorem exists_norm_convectiveFormL_apply_le_add {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ (z v : SolenoidalW1p E 2 (volume : Measure E))
      (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn hd hr hqr
  refine ⟨max C 0, le_max_right _ _, fun {ν} hν z v W hvW ↦ ?_⟩
  have hvr : MemLp (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume v))) r := by
    rw [coeFn_prev_subtypeₗᵢ]
    exact (Lp.memLp W).ae_eq hvW.symm
  have h := hC hν z.isSolenoidalOn hvr
  rw [coeFn_prev_subtypeₗᵢ, eLpNorm_congr_ae hvW, ← Lp.norm_def, norm_prev_subtypeₗᵢ,
    norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (norm_weakFDerivL_sq_le_gradientForm (μ := volume) z) hν.le) ?_)
  gcongr
  exact le_max_left _ _

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → SolenoidalW1p E 2 (volume : Measure E)} {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}

/-- **The convective term in the Prodi–Serrin class**, in dimension `d ∈ {2, 3, 4}`: let
`d < r ≤ ∞` and `2 / q + d / r = 1`. If a family `u(t)` in `H¹_σ(E)` lies in `L^∞(L²)`, with
gradients in `L²(L²)`, and agrees almost everywhere with a family `v ∈ L^q(Lʳ)`, then `B(u, u)`
lies in `L²((H¹_σ)*)`. For a field in the energy class alone the exponent is only `4 / d`
(`TauCeti.SolenoidalW1p.memLp_convectiveFormL_comp`). -/
theorem memLp_convectiveFormL_comp_of_memLp (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν)
    {v : α → Lp E r (volume : Measure E)} (hv : MemLp v q ν)
    (huv : ∀ᵐ t ∂ν, ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] v t) :
    MemLp (fun t ↦ convectiveFormL hd (u t) (u t)) 2 ν := by
  obtain ⟨hθ, hθ1, hq2⟩ := div_nonneg_and_div_lt_one_and_two_le_of_prodiSerrin hr hqr
  set θ : ℝ := finrank ℝ E / r.toReal
  have hq : (q : ℝ) ≠ 0 := (zero_lt_two.trans_le hq2).ne'
  -- Hölder's inequality in time: `‖v‖ ∈ L^q` and `‖∇u‖ ^ θ ∈ L^{2 / θ}`, and
  -- `1 / q + θ / 2 = 1 / 2` since `2 / q + θ = 1`.
  have hT : ENNReal.HolderTriple q (2 / ENNReal.ofReal θ) 2 :=
    .of_two_div_add_eq_one (by exact_mod_cast hq) hθ hqr
  have hg : MemLp (fun t ↦ ‖weakFDerivL E 2 volume (u t)‖ ^ θ * ‖v t‖) 2 ν := by
    simpa only [ENNReal.toReal_ofReal hθ, Pi.mul_def] using
      (hU.norm_rpow_div (ENNReal.ofReal θ)).mul hv.norm
  obtain ⟨K, hK, hKu⟩ := exists_norm_convectiveFormL_apply_self_le hd hr
  refine hg.of_le_mul (c := K * lpNorm (fun t ↦ (toLpL E 2 volume (u t) :
      Lp E 2 (volume : Measure E))) ∞ ν ^ (1 - θ))
    (memLp_convectiveFormL_comp hd hu hu2 hU).aestronglyMeasurable ?_
  filter_upwards [huv, ae_le_lpNorm_exponent_top hu2] with t ht hM
  rw [Submodule.norm_coe] at hM
  refine (hKu (u t) ((Lp.memLp (v t)).ae_eq ht.symm)).trans ?_
  rw [eLpNorm_congr_ae ht, ← Lp.norm_def, Real.norm_of_nonneg (by positivity)]
  have hM' : ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) ≤
      lpNorm (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)
  calc K * ‖v t‖ * ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) * ‖weakFDerivL E 2 volume (u t)‖ ^ θ
      ≤ K * ‖v t‖ * lpNorm (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν ^
        (1 - θ) * ‖weakFDerivL E 2 volume (u t)‖ ^ θ := by gcongr
    _ = _ := by ring

/-- For `0 ≤ θ ≤ 1`, the function `K ‖u‖₂^{1 - θ} ‖∇u‖₂^{1 + θ}` lies in `L^{2 / (1 + θ)}` for a
family `u` in `H¹_σ(E)` in `L^∞(L²)` with gradients in `L²(L²)`. This is the factor that controls
`B(u, u)` against a field in `Lʳ` in
`TauCeti.SolenoidalW1p.exists_norm_convectiveFormL_apply_self_apply_le`. -/
theorem memLp_const_mul_norm_rpow_mul_norm_weakFDerivL_rpow (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν) (K : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    MemLp (fun t ↦ K * ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) *
      ‖weakFDerivL E 2 volume (u t)‖ ^ (1 + θ)) (2 / ENNReal.ofReal (1 + θ)) ν := by
  have hg := hU.norm_rpow_div (ENNReal.ofReal (1 + θ))
  rw [ENNReal.toReal_ofReal (by linarith)] at hg
  refine hg.of_le_mul (c := |K| * lpNorm (fun t ↦ (toLpL E 2 volume (u t) :
      Lp E 2 (volume : Measure E))) ∞ ν ^ (1 - θ)) ?_ ?_
  · exact ((continuous_const.mul ((toLpL E 2 (volume : Measure E)).continuous.norm.rpow_const
      fun _ ↦ .inr (by linarith))).mul
      ((weakFDerivL E 2 (volume : Measure E)).continuous.norm.rpow_const
      fun _ ↦ .inr (by linarith))).comp_aestronglyMeasurable hu
  · filter_upwards [ae_le_lpNorm_exponent_top hu2] with t hM
    rw [Submodule.norm_coe] at hM
    simp only [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)) (abs_nonneg K)) (by positivity)

end SolenoidalW1p

end TauCeti
