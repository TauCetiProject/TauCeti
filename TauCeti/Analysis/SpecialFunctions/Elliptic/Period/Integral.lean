/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.ComponentCount
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
-- Proof-only: `℘` commutes with conjugation, and the period lattice of a real curve is
-- conjugation-stable.
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
-- Proof-only: `℘` has derivative `℘'`, whose zeros are the half-periods.
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion
-- Proof-only: the largest real root of `Ψ₂Sq`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
-- Proof-only: Darboux's theorem, real derivatives of complex functions, and the one-dimensional
-- change of variables formula.
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The real period as an integral over the real points

Let `Λ` be a lattice stable under complex conjugation, with Weierstrass function `℘` and least
positive real period `ω` (`Submodule.leastPositiveRealPeriod`). On the real segment `(0, ω / 2)`,
`℘` is real, tends to `+∞` at `0`, and has derivative `℘'`, which is real and vanishes only at
the half-periods; so `℘` decreases strictly from `+∞` to `e = ℘(ω / 2)`. Along this segment
`℘'² = 4 ℘³ - g₂ ℘ - g₃`, and the substitution `x = ℘(t)` gives the classical
**real half-period integral**

  `∫_e^∞ dx / √(4x³ - g₂ x - g₃) = ω / 2`

(`PeriodPair.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two`), with `e` the largest real root
of the cubic.

For an elliptic curve `W` over `ℝ`, the cubic `Ψ₂Sq(x) = 4x³ + b₂x² + 2b₄x + b₆` of the real period
integral is `4X³ - g₂ X - g₃` at `X = x + b₂ / 12`, for the invariants `g₂ = c₄ / 12` and
`g₃ = c₆ / 216` of the period lattice of `W` over `ℂ`. So with `e` the largest real root of `Ψ₂Sq`,
`∫_e^∞ dx / √Ψ₂Sq(x)` is half the least positive real period
(`WeierstrassCurve.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two`). Combined with the count
of real components (`WeierstrassCurve.realPeriodLIntegral_eq_realComponentCount_mul`), this
identifies the integral real period with the lattice-theoretic one: the real period of `W` is
`realComponentCount W` times the least positive real period
(`WeierstrassCurve.realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`).

## Main results

* `PeriodPair.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two`: for a conjugation-stable
  lattice, `∫_{℘(ω / 2)}^∞ dx / √(4x³ - g₂ x - g₃) = ω / 2`.
* `WeierstrassCurve.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two`: for an elliptic curve
  over `ℝ` and the largest real root `e` of `Ψ₂Sq`, `∫_e^∞ dx / √Ψ₂Sq(x) = ω / 2`.
* `WeierstrassCurve.realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`: the real period
  of an elliptic curve over `ℝ` is `realComponentCount W` times the least positive real period of
  its period lattice.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition, Cambridge University
  Press, 1997, §3.7.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

/-! ### The real half-period integral of a conjugation-stable lattice -/

namespace PeriodPair

variable {L : PeriodPair}

/-- A real number strictly between `0` and the least positive real period is not a period. -/
private theorem ofReal_notMem_lattice {t : ℝ} (h0 : 0 < t)
    (ht : t < L.lattice.leastPositiveRealPeriod) : (t : ℂ) ∉ L.lattice :=
  fun h ↦ (Submodule.leastPositiveRealPeriod_le h0 h).not_gt ht

/-- On `(0, ω / 2]`, the real function `t ↦ Re ℘(t)` has derivative `Re ℘'(t)`. -/
private theorem hasDerivAt_re_weierstrassP {t : ℝ}
    (ht : t ∈ Ioc 0 (L.lattice.leastPositiveRealPeriod / 2)) :
    HasDerivAt (fun s : ℝ ↦ (℘[L] s).re) (℘'[L] t).re t :=
  (L.hasDerivAt_weierstrassP
    (ofReal_notMem_lattice ht.1 (by linarith [ht.1, ht.2]))).real_of_complex

/-- `Re ℘(t)` tends to `+∞` as `t → 0⁺`, since `℘(t) - 1 / t²` is continuous at `0`. -/
private theorem tendsto_re_weierstrassP :
    Tendsto (fun t : ℝ ↦ (℘[L] t).re) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (L.weierstrassPExcept 0 t).re) 0 := by
    have := (L.analyticAt_weierstrassPExcept 0).continuousAt
    rw [← ofReal_zero] at this
    exact continuous_re.continuousAt.comp (this.comp continuous_ofReal.continuousAt)
  refine (((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).atTop_add
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr fun t ↦ ?_
  -- `℘(t) = 1 / t² + (℘(t) - 1 / t²)`.
  rw [← L.weierstrassPExcept_add ⟨0, zero_mem _⟩ t]
  simp [← ofReal_pow, ← ofReal_inv, add_comm]

variable (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
include hL

/-- A conjugation-stable lattice has a nonzero real element. -/
private theorem exists_ofReal_mem_ne_zero : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ L.lattice :=
  Submodule.exists_ofReal_mem_ne_zero_of_conj_mem IsZLattice.span_top hL

/-- `℘` is real on the real line. -/
private theorem ofReal_re_weierstrassP (t : ℝ) : ((℘[L] t).re : ℂ) = ℘[L] t :=
  conj_eq_iff_re.mp (by rw [← L.weierstrassP_conj hL, conj_ofReal])

/-- `℘'` is real on the real line away from the lattice, as the derivative of the real function
`t ↦ ℘(t)`. -/
private theorem ofReal_re_derivWeierstrassP {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    ((℘'[L] t).re : ℂ) = ℘'[L] t := by
  have h := (L.hasDerivAt_weierstrassP ht).real_of_complex.ofReal_comp
  simp_rw [ofReal_re_weierstrassP hL] at h
  exact h.unique (L.hasDerivAt_weierstrassP ht).comp_ofReal

/-- The differential equation `℘'² = 4 ℘³ - g₂ ℘ - g₃` on the real line. -/
private theorem re_derivWeierstrassP_sq {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    (℘'[L] t).re ^ 2 = 4 * (℘[L] t).re ^ 3 - L.g₂.re * (℘[L] t).re - L.g₃.re := by
  have h := congrArg re (L.derivWeierstrassP_sq t ht)
  rw [← ofReal_re_derivWeierstrassP hL ht, ← ofReal_re_weierstrassP hL t] at h
  simpa [← ofReal_pow] using h

/-- `℘'(t) ≠ 0` for `0 < t < ω / 2`, since `2t` is not a period. -/
private theorem re_derivWeierstrassP_ne_zero {t : ℝ} (h0 : 0 < t)
    (ht : t < L.lattice.leastPositiveRealPeriod / 2) : (℘'[L] t).re ≠ 0 := by
  rw [Ne, ← ofReal_eq_zero, ofReal_re_derivWeierstrassP hL (ofReal_notMem_lattice h0 (by linarith)),
    derivWeierstrassP_eq_zero_iff]
  exact_mod_cast ofReal_notMem_lattice (t := 2 * t) (by linarith) (by linarith)

/-- `℘` decreases strictly on `(0, ω / 2]`: by Darboux's theorem `℘'` has constant sign on
`(0, ω / 2)`, and it is negative since `℘ → +∞` at `0⁺`. -/
private theorem strictAntiOn_re_weierstrassP :
    StrictAntiOn (fun t : ℝ ↦ (℘[L] t).re) (Ioc 0 (L.lattice.leastPositiveRealPeriod / 2)) := by
  set ω := L.lattice.leastPositiveRealPeriod
  have hω := Submodule.leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero hL)
  have hcont : ContinuousOn (fun t : ℝ ↦ (℘[L] t).re) (Ioc 0 (ω / 2)) :=
    fun t ht ↦ (hasDerivAt_re_weierstrassP ht).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ interior (Ioc 0 (ω / 2))) :
      deriv (fun t : ℝ ↦ (℘[L] t).re) t = (℘'[L] t).re ∧ t ∈ Ioo 0 (ω / 2) := by
    rw [interior_Ioc] at ht
    exact ⟨(hasDerivAt_re_weierstrassP (Ioo_subset_Ioc_self ht)).deriv, ht⟩
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo 0 (ω / 2))
    (fun t ht ↦ (hasDerivAt_re_weierstrassP (Ioo_subset_Ioc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ re_derivWeierstrassP_ne_zero hL ht.1 ht.2) with hneg | hpos
  · exact strictAntiOn_of_deriv_neg (convex_Ioc 0 (ω / 2)) hcont fun t ht ↦ by
      rw [(hderiv t ht).1]
      exact hneg t (hderiv t ht).2
  -- An increasing `℘` would be bounded by `℘(ω / 2)` near `0`.
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioc 0 (ω / 2)) hcont fun t ht ↦ by
    rw [(hderiv t ht).1]
    exact hpos t (hderiv t ht).2
  obtain ⟨t, hlt, ht⟩ := ((tendsto_re_weierstrassP (L := L)).eventually_gt_atTop
    (℘[L] (ω / 2 : ℝ)).re).and (Ioo_mem_nhdsGT (half_pos hω)) |>.exists
  exact ((hmono.monotoneOn (Ioo_subset_Ioc_self ht) (right_mem_Ioc.mpr (half_pos hω))
    ht.2.le).not_gt hlt).elim

/-- `℘` maps `(0, ω / 2)` onto `(℘(ω / 2), ∞)`. -/
private theorem image_re_weierstrassP :
    (fun t : ℝ ↦ (℘[L] t).re) '' Ioo 0 (L.lattice.leastPositiveRealPeriod / 2) =
      Ioi (℘[L] (L.lattice.leastPositiveRealPeriod / 2 : ℝ)).re := by
  set ω := L.lattice.leastPositiveRealPeriod
  have hω := Submodule.leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero hL)
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact strictAntiOn_re_weierstrassP hL (Ioo_subset_Ioc_self ht)
      (right_mem_Ioc.mpr (half_pos hω)) ht.2
  -- A value above `℘(ω / 2)` is exceeded near `0`, so it is attained by the intermediate value
  -- theorem.
  obtain ⟨a, hxa, ha⟩ := ((tendsto_re_weierstrassP (L := L)).eventually_gt_atTop x).and
    (Ioo_mem_nhdsGT (half_pos hω)) |>.exists
  have hcont : ContinuousOn (fun t : ℝ ↦ (℘[L] t).re) (Icc a (ω / 2)) := fun t ht ↦
    (hasDerivAt_re_weierstrassP ⟨ha.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcx⟩ := intermediate_value_Icc' ha.2.le hcont ⟨le_of_lt hx, hxa.le⟩
  refine ⟨c, ⟨ha.1.trans_le hc.1, lt_of_le_of_ne hc.2 ?_⟩, hcx⟩
  rintro rfl
  exact (ne_of_lt (mem_Ioi.mp hx)) hcx

/-- `e = ℘(ω / 2)` is a root of `4x³ - g₂ x - g₃`, since `℘'(ω / 2) = 0`. -/
private theorem cubic_re_weierstrassP_eq_zero :
    4 * (℘[L] (L.lattice.leastPositiveRealPeriod / 2 : ℝ)).re ^ 3 -
      L.g₂.re * (℘[L] (L.lattice.leastPositiveRealPeriod / 2 : ℝ)).re - L.g₃.re = 0 := by
  have hω := Submodule.leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero hL)
  have hzero : ℘'[L] (L.lattice.leastPositiveRealPeriod / 2 : ℝ) = 0 := by
    rw [derivWeierstrassP_eq_zero_iff]
    convert Submodule.ofReal_leastPositiveRealPeriod_mem (exists_ofReal_mem_ne_zero hL) using 1
    push_cast
    ring
  rw [← re_derivWeierstrassP_sq hL (ofReal_notMem_lattice (half_pos hω) (half_lt_self hω)), hzero,
    zero_re, sq, zero_mul]

/-- `4x³ - g₂ x - g₃` is positive beyond `e = ℘(ω / 2)`: there `x = ℘(t)` and the cubic is
`℘'(t)² > 0`. -/
private theorem cubic_pos_of_re_weierstrassP_lt {x : ℝ}
    (hx : (℘[L] (L.lattice.leastPositiveRealPeriod / 2 : ℝ)).re < x) :
    0 < 4 * x ^ 3 - L.g₂.re * x - L.g₃.re := by
  have hx' : x ∈ Ioi _ := hx
  rw [← image_re_weierstrassP hL] at hx'
  obtain ⟨t, ht, rfl⟩ := hx'
  rw [← re_derivWeierstrassP_sq hL (ofReal_notMem_lattice ht.1
    (by linarith [ht.2, Submodule.leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero hL)]))]
  exact sq_pos_of_ne_zero (re_derivWeierstrassP_ne_zero hL ht.1 ht.2)

/-- **The real half-period integral**: for a lattice stable under complex conjugation, with least
positive real period `ω`, `∫_{℘(ω / 2)}^∞ dx / √(4x³ - g₂ x - g₃) = ω / 2`. Here `℘(ω / 2)` is the
largest real root of the cubic, which is positive beyond it. -/
theorem setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two :
    ∫⁻ x in Ioi (℘[L] (L.lattice.leastPositiveRealPeriod / 2)).re,
        ENNReal.ofReal (√(4 * x ^ 3 - L.g₂.re * x - L.g₃.re))⁻¹ =
      ENNReal.ofReal (L.lattice.leastPositiveRealPeriod / 2) := by
  set ω := L.lattice.leastPositiveRealPeriod
  have hω := Submodule.leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero hL)
  rw [show (ω : ℂ) / 2 = (ω / 2 : ℝ) by push_cast; ring, ← image_re_weierstrassP hL,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t ht ↦ (hasDerivAt_re_weierstrassP (Ioo_subset_Ioc_self ht)).hasDerivWithinAt)
      ((strictAntiOn_re_weierstrassP hL).injOn.mono Ioo_subset_Ioc_self)]
  -- The substitution `x = ℘(t)` turns the integrand into `|℘'(t)| / √(℘'(t)²) = 1`.
  calc _ = ∫⁻ _ in Ioo 0 (ω / 2), 1 := setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [← re_derivWeierstrassP_sq hL (ofReal_notMem_lattice ht.1 (by linarith [ht.2])),
          Real.sqrt_sq_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
          mul_inv_cancel₀ (abs_ne_zero.mpr (re_derivWeierstrassP_ne_zero hL ht.1 ht.2)),
          ENNReal.ofReal_one]
    _ = ENNReal.ofReal (ω / 2) := by rw [setLIntegral_one, Real.volume_Ioo, sub_zero]

end PeriodPair

/-! ### The real period of an elliptic curve over `ℝ` -/

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ)

/-- `Ψ₂Sq(x) = 4X³ - (c₄ / 12) X - c₆ / 216` at `X = x + b₂ / 12`. -/
private theorem eval_Ψ₂Sq_eq (x : ℝ) :
    W.Ψ₂Sq.eval x =
      4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [Ψ₂Sq, c₄, c₆, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

variable [W.IsElliptic]

/-- A period pair spanning the period lattice of `W` over `ℂ` is conjugation-stable and has the
real invariants `g₂ = c₄ / 12` and `g₃ = c₆ / 216`. -/
private theorem exists_periodPair :
    ∃ L : PeriodPair, L.lattice = (W.map (algebraMap ℝ ℂ)).periodLattice ∧
      (∀ z ∈ L.lattice, conj z ∈ L.lattice) ∧ L.g₂.re = W.c₄ / 12 ∧ L.g₃.re = W.c₆ / 216 := by
  obtain ⟨L, hL⟩ := (W.map (algebraMap ℝ ℂ)).exists_periodPair_lattice_eq_periodLattice
  obtain ⟨h₂, h₃⟩ := periodLattice_eq_iff_g₂_eq_and_g₃_eq.mp hL.symm
  refine ⟨L, hL, fun z hz ↦ ?_, by simp [h₂, map_c₄], by simp [h₃, map_c₆]⟩
  rw [hL] at hz ⊢
  exact (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz

/-- **The real period integral over the identity component**: for an elliptic curve `W` over `ℝ`
and the largest real root `e` of `Ψ₂Sq` (a root beyond which `Ψ₂Sq` is positive),
`∫_e^∞ dx / √Ψ₂Sq(x)` is half the least positive real period of the period lattice of `W` over
`ℂ`. -/
theorem setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two {e : ℝ} (he : W.Ψ₂Sq.IsRoot e)
    (hpos : ∀ ⦃x⦄, e < x → 0 < W.Ψ₂Sq.eval x) :
    ∫⁻ x in Ioi e, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ =
      ENNReal.ofReal ((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod / 2) := by
  obtain ⟨L, hL, hconj, h₂, h₃⟩ := W.exists_periodPair
  set e' := (L.weierstrassP (L.lattice.leastPositiveRealPeriod / 2 : ℝ)).re
  -- The largest real root of `Ψ₂Sq` is `e' - b₂ / 12`, by the uniqueness of such a root.
  have hee : e = e' - W.b₂ / 12 := by
    refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ (hpos h).ne' ?_)
    · have := PeriodPair.cubic_pos_of_re_weierstrassP_lt hconj (x := e + W.b₂ / 12) (by linarith)
      rw [h₂, h₃, ← eval_Ψ₂Sq_eq, he.eq_zero] at this
      exact this.false
    · rw [eval_Ψ₂Sq_eq, ← h₂, ← h₃, sub_add_cancel]
      exact PeriodPair.cubic_re_weierstrassP_eq_zero hconj
  -- Translate by `b₂ / 12` and apply the real half-period integral.
  have himage : (fun x ↦ x + W.b₂ / 12) '' Ioi e = Ioi e' := by
    rw [image_add_const_Ioi, hee, sub_add_cancel]
  have h := PeriodPair.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two hconj
  rw [show (L.lattice.leastPositiveRealPeriod : ℂ) / 2 = (L.lattice.leastPositiveRealPeriod / 2 : ℝ)
    by push_cast; ring, ← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id' x).add_const _).hasDerivWithinAt)
    (add_left_injective _).injOn, hL] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [abs_one, ENNReal.ofReal_one, one_mul, eval_Ψ₂Sq_eq, h₂, h₃]

/-- **The real period counts the real components**: the real period
`Ω(W) = 2 ∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` of an elliptic curve `W` over `ℝ` is
`W.realComponentCount` (`2` if `Δ > 0`, `1` if `Δ < 0`) times the least positive real period of the
period lattice of `W` over `ℂ`. -/
theorem realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod :
    W.realPeriod =
      W.realComponentCount * (W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod := by
  obtain ⟨e, he, hpos⟩ := Affine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval W.toAffine
  rw [realPeriod_def, W.realPeriodLIntegral_eq_realComponentCount_mul he hpos,
    W.setLIntegral_Ioi_eq_leastPositiveRealPeriod_div_two he hpos, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (div_nonneg (Submodule.leastPositiveRealPeriod_nonneg) zero_le_two)]
  ring

end WeierstrassCurve
