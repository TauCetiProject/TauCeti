/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.IwasawaLog
public import TauCeti.NumberTheory.Padics.Complex.Valuation
public import TauCeti.NumberTheory.Padics.LogarithmBranch
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# The branches `log_a` of the `p`-adic logarithm on `ℂ_[p]`

The logarithm series `log (1 + z)` converges only on the open unit disc of `ℂ_[p]`. A
homomorphism `ℂ_[p]ˣ → ℂ_[p]` extending it is determined by its value at `p`: every nonzero `x`
has an *admissible pair* `(N, m)`, with `N > 0` and `x ^ N p ^ (-m)` a principal unit, and then
`N log x = log (x ^ N p ^ (-m)) + m log p`. For `a ∈ ℂ_[p]` the branch with `log_a p = a` is

`log_a x = log_p x + a v_p(x)`,

where `log_p = TauCeti.localIwasawaLog p ℂ_[p]` is the Iwasawa logarithm (the branch with
`log_p p = 0`) and `v_p(x) ∈ ℚ` is the valuation `PadicComplex.addValuation p` normalised by
`v_p(p) = 1`. This is `TauCeti.padicLogBranch p a`; its value at `0` is `0`.

The ratio `m / N` of an admissible pair is the valuation `v_p(x)`
(`PadicComplex.addValuation_eq_of_norm_pow_mul_zpow_sub_one_lt_one`), so the branch comparison
`TauCeti.IsIwasawaLog.natCast_mul_eq_of_map_mul` shows that every branch of the logarithm with
parameter `a` (`TauCeti.IsLogBranch p a`) agrees with `log_a` on `ℂ_[p]ˣ`. Two branches differ
by a multiple of the valuation, `log_b x - log_a x = (b - a) v_p(x)`, so all branches agree on the
units of `𝓞_ℂ_[p]`. Near a nonzero `x` every branch is `log_a z = log_a x + log (z / x)`, so
`log_a` is given by one power series on each disc `‖z - x‖ < ‖x‖` and is differentiable on
`ℂ_[p]ˣ` with `d log_a = dz / z`.

## Main definitions

* `TauCeti.padicLogBranch p a`: the branch `log_a` of the `p`-adic logarithm on `ℂ_[p]`.

## Main results

* `PadicComplex.addValuation_eq_of_norm_pow_mul_zpow_sub_one_lt_one`: an admissible pair `(N, m)`
  of `x` has `v_p(x) = m / N`.
* `TauCeti.isLogBranch_padicLogBranch`: `log_a` is a branch of the logarithm with `log_a p = a`.
* `TauCeti.IsLogBranch.eq_padicLogBranch` and `TauCeti.isLogBranch_iff_eqOn_padicLogBranch`:
  uniqueness, the branches with parameter `a` are the functions that agree with `log_a` on
  `ℂ_[p]ˣ`.
* `TauCeti.padicLogBranch_zero`: `log_0` is the Iwasawa logarithm.
* `TauCeti.padicLogBranch_sub_padicLogBranch` and `TauCeti.IsLogBranch.sub_eq_sub_mul`: the
  change of branch `log_b x - log_a x = (b - a) v_p(x)`.
* `TauCeti.padicLogBranch_of_norm_eq_one`: all branches agree on the units of `𝓞_ℂ_[p]`.
* `TauCeti.hasDerivAt_padicLogBranch`: `log_a` has derivative `x⁻¹` at every nonzero `x`. The
  local expansion and the power series on each disc of `ℂ_[p]ˣ` are
  `TauCeti.IsLogBranch.map_eq_add_log` and `TauCeti.IsLogBranch.exists_hasFPowerSeriesOnBall`
  applied to `TauCeti.isLogBranch_padicLogBranch`.

## References

* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* A. Besser, P. Buckingham, R. de Jeu, X.-F. Roblot, *On the p-adic Beilinson conjecture for
  number fields*, Pure Appl. Math. Q. 5 (2009), §2.
-/

public section

open NormedSpace

variable {p : ℕ} [Fact p.Prime]

namespace PadicComplex

/-- **The valuation through an admissible pair.** If `x ^ N p ^ (-m)` is a principal unit with
`N > 0`, then `v_p(x) = m / N`. -/
theorem addValuation_eq_of_norm_pow_mul_zpow_sub_one_lt_one {x : ℂ_[p]} {N : ℕ} {m : ℤ}
    (hN : 0 < N) (h : ‖x ^ N * (p : ℂ_[p]) ^ (-m) - 1‖ < 1) :
    addValuation p x = ((m / N : ℚ) : WithTop ℚ) := by
  rw [addValuation_def]
  refine TauCeti.NormedRing.PseudoUniformizer.ratAddValuation_eq_of_norm_pow_eq _ hN ?_
  rw [coe_unit_pseudoUniformizer, ← zpow_natCast,
    TauCeti.norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one h]

end PadicComplex

namespace TauCeti

open PadicComplex

variable (p) in
/-- The branch `log_a` of the `p`-adic logarithm on `ℂ_[p]` with `log_a p = a`: the Iwasawa
logarithm plus `a` times the valuation, `log_a x = log_p x + a v_p(x)`. Its value at `0` is `0`
(`TauCeti.padicLogBranch_apply_zero`). It is the unique branch of the logarithm with parameter `a`
on `ℂ_[p]ˣ` (`TauCeti.IsLogBranch.eq_padicLogBranch`). -/
noncomputable def padicLogBranch (a : ℂ_[p]) (x : ℂ_[p]) : ℂ_[p] :=
  localIwasawaLog p ℂ_[p] x + a * ((addValuation p x).untop₀ : ℂ_[p])

/-- The defining formula `log_a x = log_p x + a v_p(x)`. -/
theorem padicLogBranch_def (a x : ℂ_[p]) :
    padicLogBranch p a x = localIwasawaLog p ℂ_[p] x + a * ((addValuation p x).untop₀ : ℂ_[p]) :=
  (rfl)

/-- Every branch `log_a` takes the value `0` at `0`. -/
@[simp]
theorem padicLogBranch_apply_zero (a : ℂ_[p]) : padicLogBranch p a 0 = 0 := by
  simp [padicLogBranch_def]

variable (p) in
/-- The branch with parameter `0` is the Iwasawa logarithm, including at `0`. -/
@[simp]
theorem padicLogBranch_zero : padicLogBranch p 0 = localIwasawaLog p ℂ_[p] := by
  ext x
  simp [padicLogBranch_def]

/-- The branch parameter: `log_a p = a`. -/
@[simp]
theorem padicLogBranch_natCast_p (a : ℂ_[p]) : padicLogBranch p a p = a := by
  simp [padicLogBranch_def]

/-- On the units of `𝓞_ℂ_[p]` every branch is the Iwasawa logarithm. -/
theorem padicLogBranch_of_norm_eq_one (a : ℂ_[p]) {x : ℂ_[p]} (hx : ‖x‖ = 1) :
    padicLogBranch p a x = localIwasawaLog p ℂ_[p] x := by
  have hv : addValuation p x = ((0 : ℚ) : WithTop ℚ) := by
    rw [addValuation_eq_coe_iff, hx, Rat.cast_zero, neg_zero, Real.rpow_zero]
  simp [padicLogBranch_def, hv]

/-- On the principal units every branch is the logarithm series. -/
theorem padicLogBranch_of_norm_sub_one_lt_one (a : ℂ_[p]) {x : ℂ_[p]} (hx : ‖x - 1‖ < 1) :
    padicLogBranch p a x = log x := by
  rw [padicLogBranch_of_norm_eq_one a (norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])),
    localIwasawaLog_of_norm_sub_one_lt_one hx]

/-- Every branch turns products of nonzero elements into sums. -/
theorem padicLogBranch_mul (a : ℂ_[p]) {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicLogBranch p a (x * y) = padicLogBranch p a x + padicLogBranch p a y := by
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  simp only [padicLogBranch_def, hL.map_mul hx hy, (addValuation p).map_mul,
    WithTop.untop₀_add ((addValuation p).ne_top_iff.2 hx) ((addValuation p).ne_top_iff.2 hy),
    Rat.cast_add]
  ring

variable (p) in
/-- `log_a` is a branch of the logarithm with parameter `a`. -/
theorem isLogBranch_padicLogBranch (a : ℂ_[p]) : IsLogBranch p a (padicLogBranch p a) where
  map_mul := padicLogBranch_mul a
  map_p := padicLogBranch_natCast_p a
  map_one_add {z} hz := padicLogBranch_of_norm_sub_one_lt_one a (by rwa [add_sub_cancel_left])

/-- **Uniqueness of the branch.** A branch of the logarithm on `ℂ_[p]` with parameter `a` is `log_a`
at every nonzero point. -/
theorem IsLogBranch.eq_padicLogBranch {a : ℂ_[p]} {L : ℂ_[p] → ℂ_[p]} (hL : IsLogBranch p a L)
    {x : ℂ_[p]} (hx : x ≠ 0) : L x = padicLogBranch p a x := by
  have hK := hasIwasawaDecomposition_padicComplex p
  obtain ⟨N, hN, m, h⟩ := hasIwasawaDecomposition_iff.mp hK x hx
  -- The branch comparison: `N L x = N log_p x + m a`.
  have hcmp := (isIwasawaLog_localIwasawaLog hK).natCast_mul_eq_of_map_mul hL.map_mul
    hL.map_one_add hx h
  rw [hL.map_p] at hcmp
  have hN0 : (N : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply mul_left_cancel₀ hN0
  rw [hcmp, padicLogBranch_def, addValuation_eq_of_norm_pow_mul_zpow_sub_one_lt_one hN h,
    WithTop.untop₀_coe]
  push_cast
  field_simp

/-- **Characterisation of the branches.** A function on `ℂ_[p]` is a branch of the logarithm with
parameter `a` exactly when it agrees with `log_a` away from `0`. -/
theorem isLogBranch_iff_eqOn_padicLogBranch {a : ℂ_[p]} {L : ℂ_[p] → ℂ_[p]} :
    IsLogBranch p a L ↔ Set.EqOn L (padicLogBranch p a) {0}ᶜ := by
  refine ⟨fun hL x hx ↦ hL.eq_padicLogBranch hx, fun h ↦ ?_⟩
  have hb := isLogBranch_padicLogBranch p a
  -- Principal units are nonzero.
  have hu {z : ℂ_[p]} (hz : ‖z‖ < 1) : (1 + z : ℂ_[p]) ≠ 0 := by
    rintro h0
    rw [← neg_eq_of_add_eq_zero_right h0, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  exact
    { map_mul := fun {x y} hx hy ↦ by
        rw [h (mul_ne_zero hx hy), h hx, h hy, hb.map_mul hx hy]
      map_p := by rw [h (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), hb.map_p]
      map_one_add := fun {z} hz ↦ by rw [h (hu hz), hb.map_one_add hz] }

/-- **Changing the branch.** `log_b x - log_a x = (b - a) v_p(x)`. Both sides vanish at `0`. -/
theorem padicLogBranch_sub_padicLogBranch (a b x : ℂ_[p]) :
    padicLogBranch p b x - padicLogBranch p a x =
      (b - a) * ((addValuation p x).untop₀ : ℂ_[p]) := by
  simp only [padicLogBranch_def]
  ring

/-- **Changing the branch.** Two branches of the logarithm on `ℂ_[p]` with parameters `a` and `b`
differ by `(b - a) v_p(x)` at every nonzero `x`. -/
theorem IsLogBranch.sub_eq_sub_mul {a b : ℂ_[p]} {L L' : ℂ_[p] → ℂ_[p]} (hL : IsLogBranch p a L)
    (hL' : IsLogBranch p b L') {x : ℂ_[p]} (hx : x ≠ 0) :
    L' x - L x = (b - a) * ((addValuation p x).untop₀ : ℂ_[p]) := by
  rw [hL.eq_padicLogBranch hx, hL'.eq_padicLogBranch hx, padicLogBranch_sub_padicLogBranch]

/-- **The derivative of `log_a`.** Every branch of the `p`-adic logarithm has derivative `x⁻¹` at
every nonzero `x`, so `d log_a = dz / z` on `ℂ_[p]ˣ`. -/
theorem hasDerivAt_padicLogBranch (a : ℂ_[p]) {x : ℂ_[p]} (hx : x ≠ 0) :
    HasDerivAt (padicLogBranch p a) x⁻¹ x :=
  (isLogBranch_padicLogBranch p a).hasDerivAt hx

end TauCeti
