/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar
import TauCeti.Analysis.MeanInequalities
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

The constant `C(d, p) = TauCeti.prodiSerrinConst d p` depends only on `d` and `p`. Norms of
gradients are `L²` norms of the pointwise operator norm, which is at most the Hilbert–Schmidt
norm.

## Main declarations

* `TauCeti.prodiSerrinConst`: the constant `C(d, p)`.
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

/-- The constant `C(d, p)` in the Gagliardo–Nirenberg inequality
`‖u‖_{2p / (p - 2)} ≤ C(d, p) ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (d / p)` for `d < p`, which bounds the
convective form against a velocity in `Lᵖ`. In dimension two it is the planar constant
`TauCeti.planarGagliardoNirenbergConst (2p / (p - 2))`; otherwise it is the power `d / p` of the
constant of the Sobolev inequality `‖u‖_{2⋆} ≤ C ‖∇u‖₂`. -/
def prodiSerrinConst (d : ℕ) (p : ℝ≥0) : ℝ≥0 :=
  if d = 2 then planarGagliardoNirenbergConst (2 * p / (p - 2)) else sobolevConst d 2 ^ (d / p : ℝ)

/-- In dimension two the constant is the planar Gagliardo–Nirenberg constant. -/
@[simp]
theorem prodiSerrinConst_two (p : ℝ≥0) :
    prodiSerrinConst 2 p = planarGagliardoNirenbergConst (2 * p / (p - 2)) := by
  simp [prodiSerrinConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem prodiSerrinConst_of_ne_two {d : ℕ} (hd : d ≠ 2) (p : ℝ≥0) :
    prodiSerrinConst d p = sobolevConst d 2 ^ (d / p : ℝ) := by
  simp [prodiSerrinConst, hd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0}

/-- The space exponent `2p / (p - 2)` paired with `p` by Hölder's inequality, as a real number. -/
private theorem coe_two_mul_div_sub_two (hp : 2 < p) :
    ((2 * p / (p - 2) : ℝ≥0) : ℝ) = 2 * p / (p - 2) := by
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hp.le]
  norm_num

/-- The reciprocal of the exponent `2p / (p - 2)` is `1 / 2 - 1 / p`. -/
private theorem inv_coe_two_mul_div_sub_two (hp : 2 < p) :
    ((2 * p / (p - 2) : ℝ≥0) : ℝ)⁻¹ = 2⁻¹ - (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  rw [coe_two_mul_div_sub_two hp]
  field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]

/-- The exponents `p` and `2p / (p - 2)` are Hölder conjugate relative to `2`. -/
private theorem holderTriple_two_mul_div_sub_two (hp : 2 < p) :
    ENNReal.HolderTriple p (2 * p / (p - 2) : ℝ≥0) 2 := by
  have hp0 : p ≠ 0 := (two_pos.trans hp).ne'
  have hs : (2 * p / (p - 2) : ℝ≥0) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, coe_two_mul_div_sub_two hp]
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    exact (div_pos (by positivity) (by linarith)).ne'
  refine ⟨?_⟩
  rw [← ENNReal.coe_inv hp0, ← ENNReal.coe_inv hs, ← ENNReal.coe_add, ← ENNReal.coe_ofNat,
    ← ENNReal.coe_inv two_ne_zero, ENNReal.coe_inj, ← NNReal.coe_inj]
  rw [NNReal.coe_add, NNReal.coe_inv, NNReal.coe_inv, inv_coe_two_mul_div_sub_two hp,
    NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- **The Gagliardo–Nirenberg inequality at the exponent `2p / (p - 2)`** in dimension `d ≥ 2`,
for `d < p`: `‖u‖_{2p / (p - 2)} ≤ C(d, p) ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (d / p)`. -/
private theorem HasWeakFDerivOn.eLpNorm_le_prodiSerrinConst_mul (hd : 2 ≤ finrank ℝ E)
    (hp : (finrank ℝ E : ℝ) < p) {u : E → E} {U : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u (2 * p / (p - 2) : ℝ≥0) volume ≤ prodiSerrinConst (finrank ℝ E) p *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / p : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / p : ℝ) := by
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hp2 : 2 < p := by exact_mod_cast hd'.trans_lt hp
  have hp0 : (0 : ℝ) < p := by positivity
  rcases hd.eq_or_lt with h2 | h3
  · -- In dimension two this is the planar inequality at the exponent `q = 2p / (p - 2)`.
    have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
    have hq : (2 : ℝ≥0) ≤ 2 * p / (p - 2) := by
      rw [← NNReal.coe_le_coe, coe_two_mul_div_sub_two hp2, NNReal.coe_ofNat,
        le_div_iff₀ (by linarith)]
      linarith
    have h2q : (2 / (2 * p / (p - 2) : ℝ≥0) : ℝ) = 1 - 2 / p := by
      rw [coe_two_mul_div_sub_two hp2]
      field_simp
    have h2q' : (1 - 2 / (2 * p / (p - 2) : ℝ≥0) : ℝ) = 2 / p := by
      rw [h2q, sub_sub_cancel]
    rw [← h2, prodiSerrinConst_two, Nat.cast_ofNat, ← h2q, ← h2q']
    exact hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two h2.symm hq hu2 hU
  · -- In dimension `d ≥ 3` this is the `L²`-based inequality with `θ = d / p`.
    have hθ : (finrank ℝ E / p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hp0).2 hp.le⟩
    have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
    rw [prodiSerrinConst_of_ne_two h3.ne', ENNReal.coe_rpow_of_nonneg _ hθ.1]
    refine hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ ?_ hu2 hU
    rw [inv_coe_two_mul_div_sub_two hp2]
    field_simp

/-- **Hölder's inequality for the convective integrand** `⟪(u · ∇) u, v⟫`, for exponents with
`1 / p + 1 / s = 1 / 2`: `|∫ ⟪U(x) (u(x)), v(x)⟫| ≤ ‖v‖_p ‖U‖₂ ‖u‖_s`. -/
private theorem norm_integral_inner_apply_le_of_holderTriple {p s : ℝ≥0∞}
    [p.HolderTriple s 2] {u : E → E} {U : E → E →L[ℝ] E} {v : E → E} (hu : MemLp u s)
    (hU : MemLp U 2) (hv : MemLp v p) :
    ‖∫ x, ⟪U x (u x), v x⟫_ℝ‖ ≤
      (eLpNorm v p volume).toReal * ((eLpNorm U 2 volume).toReal * (eLpNorm u s volume).toReal) :=
  calc ‖∫ x, ⟪U x (u x), v x⟫_ℝ‖ ≤ ∫ x, ‖v x‖ * (‖U x‖ * ‖u x‖) :=
        norm_integral_le_of_norm_le (hv.integrable_norm_mul_norm_mul_norm (r := 2) (s := 2) hU hu)
          (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans (by
            rw [mul_comm]
            gcongr
            exact (U x).le_opNorm (u x)))
    _ ≤ _ := integral_norm_mul_norm_mul_norm_le (r := 2) (s := 2) hv hU hu

/-- **The Prodi–Serrin bound on the convective integrand.** Let `d ≥ 2` be the dimension of `E`
and `d < p < ∞`. A field `u ∈ L²(E, E)` with a weak derivative `U ∈ L²` and a field `v ∈ Lᵖ`
satisfy

`|∫ ⟪U(x) (u(x)), v(x)⟫| ≤ C(d, p) ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`

with `C(d, p) = TauCeti.prodiSerrinConst d p`. Here `U(x) (u(x))` is `(u · ∇) u` and `‖U‖₂` is
the `L²` norm of the pointwise operator norm. -/
theorem HasWeakFDerivOn.norm_integral_inner_apply_le_of_memLp (hd : 2 ≤ finrank ℝ E)
    (hp : (finrank ℝ E : ℝ) < p) {u : E → E} {U : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) {v : E → E}
    (hv : MemLp v p) :
    ‖∫ x, ⟪U x (u x), v x⟫_ℝ‖ ≤ prodiSerrinConst (finrank ℝ E) p * (eLpNorm v p volume).toReal *
      (eLpNorm u 2 volume).toReal ^ (1 - finrank ℝ E / p : ℝ) *
      (eLpNorm U 2 volume).toReal ^ (1 + finrank ℝ E / p : ℝ) := by
  have hp2 : 2 < p := by exact_mod_cast (by exact_mod_cast hd : (2 : ℝ) ≤ _).trans_lt hp
  have hθ : 0 ≤ (finrank ℝ E / p : ℝ) := by positivity
  have hθ' : 0 ≤ (1 - finrank ℝ E / p : ℝ) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 hp.le)
  have := holderTriple_two_mul_div_sub_two hp2
  have hGN := HasWeakFDerivOn.eLpNorm_le_prodiSerrinConst_mul hd hp hu hu2 hU
  have hfin : (prodiSerrinConst (finrank ℝ E) p : ℝ≥0∞) *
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
        (prodiSerrinConst (finrank ℝ E) p * (eLpNorm u 2 volume).toReal ^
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

with `C(d, p) = TauCeti.prodiSerrinConst d p`. With `2 / q + d / p = 1` the exponent of `‖w‖₂` is
`2 / q`. -/
theorem norm_convectiveForm_apply_le_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) :
    ‖convectiveForm E hd w v w‖ ≤ prodiSerrinConst (finrank ℝ E) p *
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

with `C(d, p) = TauCeti.prodiSerrinConst d p`. In the energy identity for the difference of two
solutions with viscosity `ν`, the first term is absorbed by the dissipation, and the factor
`‖v‖_p ^ q` is integrable in time exactly when `v ∈ L^q(Lᵖ)`. -/
theorem norm_convectiveForm_apply_le_add_of_memLp (hp : (finrank ℝ E : ℝ) < p)
    (hw : IsSolenoidalOn volume ⊤ ⇑(WeakDerivStep.prev _ w))
    (hv : MemLp (⇑(WeakDerivStep.prev _ v)) p) {ν : ℝ} (hν : 0 < ν) :
    ‖convectiveForm E hd w v w‖ ≤ ν * ‖WeakDerivStep.weakFDeriv _ w‖ ^ 2 +
      ν ^ (1 - 2 * p / (p - finrank ℝ E) : ℝ) * (prodiSerrinConst (finrank ℝ E) p *
        (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal) ^ (2 * p / (p - finrank ℝ E) : ℝ) *
      ‖WeakDerivStep.prev _ w‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := (Nat.cast_nonneg _).trans_lt hp
  have hθ1 : (finrank ℝ E / p : ℝ) < 1 := (div_lt_one hp0).2 hp
  have hq : 2 / (1 - finrank ℝ E / p : ℝ) = 2 * p / (p - finrank ℝ E) := by
    field_simp
  refine (norm_convectiveForm_apply_le_of_memLp hd w v hp hw hv).trans ?_
  set A : ℝ := prodiSerrinConst (finrank ℝ E) p *
    (eLpNorm (⇑(WeakDerivStep.prev _ v)) p volume).toReal
  have hA : 0 ≤ A := by positivity
  -- Young's inequality, with `x = A ‖w‖₂ ^ (1 - d / p)` and `x ^ q = A ^ q ‖w‖₂ ^ 2`.
  have h := Real.mul_rpow_one_add_le_mul_sq_add (by positivity) hθ1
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
