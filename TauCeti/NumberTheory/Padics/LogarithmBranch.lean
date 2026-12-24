/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumberTheory.Padics.IwasawaLog
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.GroupWithZero.MapMul
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Branches of the logarithm

Let `K` be a normed field and `p` a natural number, in practice a prime with `‖p‖ < 1`. A *branch
of the logarithm with parameter `a`* (`TauCeti.IsLogBranch p a L`) is a function `L : K → K` that
is additive on nonzero products, sends `p` to `a`, and agrees with the logarithm series
`log (1 + z) = ∑ (-1) ^ (n + 1) zⁿ / n` (Mathlib's `NormedSpace.log`) on the open unit disc. The
value at `0` is not constrained.

The Iwasawa logarithm is the branch with parameter `0` that also vanishes at `0`
(`TauCeti.isIwasawaLog_iff_isLogBranch`). On a field with the Iwasawa decomposition every nonzero
`x` has a power `x ^ N` that is `p ^ m` times a principal unit, so a branch is determined on `Kˣ`
by its parameter; on `ℂ_[p]` the branch with parameter `a` is
`TauCeti.padicLogBranch p a` (in `TauCeti.NumberTheory.Padics.Complex.LogarithmBranch`).

A branch is a homomorphism `Kˣ → K`, so it turns powers into multiples, vanishes at the roots of
unity and is even. Near a nonzero point `x` it is the translate of the series,
`L z = L x + log (z / x)` for `‖z - x‖ < ‖x‖`, so over a complete field of characteristic zero it
is differentiable on `Kˣ` with `L' x = x⁻¹`. These are the properties of `log_a` that Coleman
integration and the `p`-adic polylogarithms use.

## Main definitions

* `TauCeti.IsLogBranch p a L`: `L` is a branch of the logarithm with `L p = a`.

## Main results

* `TauCeti.IsLogBranch.map_pow`, `map_zpow`, `map_inv`, `eq_zero_of_pow_eq_one` and
  `map_neg_eq_map`: a branch is a homomorphism on `Kˣ`, vanishes at roots of unity and is even.
* `TauCeti.IsLogBranch.map_eq_add_log`: the local expansion `L z = L x + log (z / x)` on the disc
  `‖z - x‖ < ‖x‖`.
* `TauCeti.IsLogBranch.exists_hasFPowerSeriesOnBall`: over a complete field of characteristic zero,
  a branch is given by one power series on each disc `‖z - x‖ < ‖x‖`.
* `TauCeti.IsLogBranch.hasDerivAt`: over a complete field of characteristic zero, `L' x = x⁻¹`
  at every nonzero `x`.
* `TauCeti.isIwasawaLog_iff_isLogBranch`: Iwasawa logarithms are the branches with parameter `0`
  that vanish at `0`.

## References

* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* A. Besser, P. Buckingham, R. de Jeu, X.-F. Roblot, *On the p-adic Beilinson conjecture for
  number fields*, Pure Appl. Math. Q. 5 (2009), §2.
* R. Coleman, *Dilogarithms, regulators and p-adic L-functions*, Invent. Math. 69 (1982), §I.
-/

public section

open Filter NormedSpace
open scoped ENNReal Topology

namespace TauCeti

/-- `L` is a *branch of the logarithm* with parameter `a`: it is additive on nonzero products,
sends `p` to `a`, and agrees with the logarithm series `log (1 + z)` on the open unit disc. Its
value at `0` is not constrained. -/
structure IsLogBranch (p : ℕ) {K : Type*} [NormedField K] (a : K) (L : K → K) : Prop where
  /-- Additivity on nonzero products. -/
  map_mul {x y : K} : x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y
  /-- The branch parameter is the value at `p`. -/
  map_p : L p = a
  /-- Agreement with the logarithm series on the open unit disc. -/
  map_one_add {z : K} : ‖z‖ < 1 → L (1 + z) = log (1 + z)

namespace IsLogBranch

variable {p : ℕ} {K : Type*} [NormedField K] {a : K} {L : K → K}

/-- A branch of the logarithm vanishes at `1`. -/
theorem map_one (hL : IsLogBranch p a L) : L 1 = 0 := by
  simpa [log_one] using hL.map_one_add (z := 0) (by simp)

/-- A branch of the logarithm is the logarithm series on the principal units. -/
theorem map_of_norm_sub_one_lt_one (hL : IsLogBranch p a L) {x : K} (hx : ‖x - 1‖ < 1) :
    L x = log x := by
  simpa using hL.map_one_add hx

/-- A branch of the logarithm turns powers of nonzero elements into multiples. -/
theorem map_pow (hL : IsLogBranch p a L) {x : K} (hx : x ≠ 0) (n : ℕ) : L (x ^ n) = n * L x := by
  rw [map_pow_of_map_mul hL.map_mul hL.map_one hx n, nsmul_eq_mul]

/-- A branch of the logarithm turns integer powers of nonzero elements into multiples. -/
theorem map_zpow (hL : IsLogBranch p a L) {x : K} (hx : x ≠ 0) (n : ℤ) :
    L (x ^ n) = n * L x := by
  rw [map_zpow_of_map_mul hL.map_mul hL.map_one hx n, zsmul_eq_mul]

/-- A branch of the logarithm turns inverses of nonzero elements into negatives. -/
theorem map_inv (hL : IsLogBranch p a L) {x : K} (hx : x ≠ 0) : L x⁻¹ = -L x :=
  map_inv_of_map_mul hL.map_mul hL.map_one hx

/-- A branch of the logarithm vanishes at the roots of unity of positive order. No assumption on
the characteristic is needed: the order of a root of unity is nonzero in the field. -/
theorem eq_zero_of_pow_eq_one (hL : IsLogBranch p a L) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n = 1) : L x = 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h
  have : NeZero (orderOf x) :=
    ⟨(orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩)).ne'⟩
  have hd := (IsPrimitiveRoot.orderOf x).neZero'.out
  have h' := hL.map_pow hx (orderOf x)
  rw [pow_orderOf_eq_one, hL.map_one, eq_comm, mul_eq_zero] at h'
  exact h'.resolve_left hd

/-- A branch of the logarithm is even on nonzero elements. At `0` the two sides are the same
value. -/
theorem map_neg_eq_map (hL : IsLogBranch p a L) (x : K) : L (-x) = L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [← neg_one_mul, hL.map_mul (neg_ne_zero.mpr one_ne_zero) hx,
    hL.eq_zero_of_pow_eq_one two_pos (by norm_num), zero_add]

/-- **Local expansion of a branch.** On the open disc `‖z - x‖ < ‖x‖` about `x` (necessarily
nonzero), a branch of the logarithm is its value at `x` plus the logarithm series at `z / x`:
`L z = L x + log (z / x)`. -/
theorem map_eq_add_log (hL : IsLogBranch p a L) {x z : K} (hz : ‖z - x‖ < ‖x‖) :
    L z = L x + log (z / x) := by
  have hx : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hzx : ‖z / x - 1‖ < 1 := by
    rwa [div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)]
  have hz0 : z / x ≠ 0 := by
    rintro h
    rw [h, zero_sub, norm_neg, norm_one] at hzx
    exact lt_irrefl _ hzx
  rw [← hL.map_of_norm_sub_one_lt_one hzx, ← hL.map_mul hx hz0, mul_div_cancel₀ _ hx]

/-- **The derivative of a branch.** Over a complete nontrivially normed field of characteristic
zero, a branch of the logarithm has derivative `x⁻¹` at every nonzero `x`. -/
theorem hasDerivAt {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {a : K}
    {L : K → K} (hL : IsLogBranch p a L) {x : K} (hx : x ≠ 0) : HasDerivAt L x⁻¹ x := by
  -- The logarithm series has derivative `1` at `1`: its linear coefficient.
  have hlog : HasDerivAt (log : K → K) 1 1 := by
    simpa [logSeries_eq_ofScalars, FormalMultilinearSeries.coeff_ofScalars] using
      (log_hasFPowerSeriesOnBall K K).hasFPowerSeriesAt.hasDerivAt
  have hdiv : HasDerivAt (fun z ↦ L x + log (z / x)) x⁻¹ x := by
    have h := hlog.comp_of_eq x ((hasDerivAt_id x).div_const x) (div_self hx).symm
    simpa [Function.comp_def] using h.const_add (L x)
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr hx)] with z hz
  exact hL.map_eq_add_log (by rwa [Metric.mem_ball, dist_eq_norm] at hz)

/-- **A branch is analytic on every disc of `Kˣ`.** Over a complete nontrivially normed field of
characteristic zero, a branch of the logarithm is given by one power series on the whole disc
`‖z - x‖ < ‖x‖` about a nonzero `x`. -/
theorem exists_hasFPowerSeriesOnBall {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] {a : K} {L : K → K} (hL : IsLogBranch p a L) {x : K} (hx : x ≠ 0) :
    ∃ q : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall L q x ‖x‖ₑ := by
  -- Compose the logarithm series about `1` with `z ↦ z / x` and add the constant `L x`.
  let u : K →L[K] K := ContinuousLinearMap.toSpanSingleton K x⁻¹
  have hu : u x = 1 := by simp [u, hx]
  have hr : (1 : ℝ≥0∞) / ‖u‖ₑ = ‖x‖ₑ := by
    rw [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton, ofReal_norm, eNorm_inv hx,
      one_div, inv_inv]
  have hlog : HasFPowerSeriesOnBall (log : K → K) (logSeries K K) (u x) 1 := by
    rw [hu]
    exact log_hasFPowerSeriesOnBall K K
  have h := hlog.compContinuousLinearMap
  rw [hr] at h
  refine ⟨_, (((hasFPowerSeriesOnBall_const (c := L x) (e := x)).mono (eNorm_pos.mpr hx)
    le_top).add h).congr fun z hz ↦ ?_⟩
  rw [Metric.mem_eball, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hx)] at hz
  simp [u, hL.map_eq_add_log hz, div_eq_mul_inv]

end IsLogBranch

variable {p : ℕ} {K : Type*} [NormedField K] {L : K → K}

/-- An Iwasawa logarithm is the branch of the logarithm with parameter `0`. -/
theorem IsIwasawaLog.isLogBranch (hL : IsIwasawaLog p L) : IsLogBranch p 0 L where
  map_mul := hL.map_mul
  map_p := hL.map_p
  map_one_add := hL.map_one_add

/-- The Iwasawa logarithms are the branches of the logarithm with parameter `0` that vanish
at `0`. -/
theorem isIwasawaLog_iff_isLogBranch : IsIwasawaLog p L ↔ IsLogBranch p 0 L ∧ L 0 = 0 :=
  ⟨fun hL ↦ ⟨hL.isLogBranch, hL.map_zero⟩, fun ⟨hL, h0⟩ ↦
    { map_zero := h0, map_p := hL.map_p, map_mul := hL.map_mul, map_one_add := hL.map_one_add }⟩

end TauCeti
