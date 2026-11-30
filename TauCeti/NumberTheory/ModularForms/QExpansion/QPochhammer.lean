/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.RingTheory.PowerSeries.QPochhammer
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-!
# `q`-expansions of shifted `q`-Pochhammer products

For `h > 0`, `0 < N`, and `c : ℕ`, the cusp function of
`τ ↦ shiftedQPochhammerFun N c w (𝕢 h τ)` agrees near `0` with `shiftedQPochhammerFun N c w`
(`analyticAt_cuspFunction_shiftedQPochhammerFun`). Splitting off a finite `q`-Pochhammer factor
via `tprod_one_sub_mul_pow_eq_qPochhammer_mul` and mapping through `qExpansionRingHom` gives
`qExpansion_shiftedQPochhammerFun`: the `q`-expansion equals
`TauCeti.shiftedQPochhammerSeries N c w`.
-/

public noncomputable section

open UpperHalfPlane Filter Topology

namespace TauCeti.UpperHalfPlane

local notation "𝕢" => Function.Periodic.qParam

variable {h : ℝ}

/-- For `0 < h` and `0 < N`, the cusp function of `τ ↦ shiftedQPochhammerFun N c w (𝕢 h τ)` is
analytic at `0`. -/
theorem analyticAt_cuspFunction_shiftedQPochhammerFun (hh : 0 < h) {N : ℕ} (hN : 0 < N) (c : ℕ)
    (w : ℂ) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ shiftedQPochhammerFun N c w (𝕢 h τ)) 0 :=
  (analyticAt_shiftedQPochhammerFun hN c w).congr
    (cuspFunction_comp_qParam_eventuallyEq hh
      (analyticAt_shiftedQPochhammerFun hN c w).continuousAt).symm

/-- For `0 < h` and `0 < N`, splitting off the first `m` factors of
`shiftedQPochhammerFun N c w (𝕢 h τ)` in `qExpansion`. -/
private theorem qExpansion_shiftedQPochhammerFun_eq_prod_range_mul (hh : 0 < h) {N : ℕ}
    (hN : 0 < N) (c m : ℕ) (w : ℂ) :
    qExpansion h (fun τ : ℍ ↦ shiftedQPochhammerFun N c w (𝕢 h τ)) =
      (∏ n ∈ Finset.range m, (1 - PowerSeries.C w * PowerSeries.X ^ (N * n + c))) *
        qExpansion h (fun τ : ℍ ↦ shiftedQPochhammerFun N (N * m + c) w (𝕢 h τ)) := by
  let f : ℕ → _root_.TauCeti.UpperHalfPlane.analyticAtCuspSubring h := fun n ↦
    ⟨fun τ : ℍ ↦ 1 - w * 𝕢 h τ ^ (N * n + c),
      _root_.TauCeti.UpperHalfPlane.mem_analyticAtCuspSubring.mpr
        (_root_.TauCeti.UpperHalfPlane.analyticAt_cuspFunction_one_sub_mul_qParam_pow h
          (N * n + c) w)⟩
  let g : _root_.TauCeti.UpperHalfPlane.analyticAtCuspSubring h :=
    ⟨fun τ : ℍ ↦ shiftedQPochhammerFun N (N * m + c) w (𝕢 h τ),
      _root_.TauCeti.UpperHalfPlane.mem_analyticAtCuspSubring.mpr
        (analyticAt_cuspFunction_shiftedQPochhammerFun hh hN (N * m + c) w)⟩
  let p : _root_.TauCeti.UpperHalfPlane.analyticAtCuspSubring h :=
    ⟨fun τ : ℍ ↦ shiftedQPochhammerFun N c w (𝕢 h τ),
      _root_.TauCeti.UpperHalfPlane.mem_analyticAtCuspSubring.mpr
        (analyticAt_cuspFunction_shiftedQPochhammerFun hh hN c w)⟩
  have hmul : p = (∏ n ∈ Finset.range m, f n) * g := by
    ext τ
    change p.val τ = (((_root_.TauCeti.UpperHalfPlane.analyticAtCuspSubring h).subtype
      ((∏ n ∈ Finset.range m, f n) * g)) τ)
    rw [map_mul, map_prod]
    simpa [Subring.subtype_apply, Pi.mul_apply, Finset.prod_apply, p, f, g] using
      shiftedQPochhammerFun_eq_prod_range_mul hN c m w
        (Function.Periodic.norm_qParam_lt_one hh τ.im_pos)
  have hhom := congrArg (_root_.TauCeti.UpperHalfPlane.qExpansionRingHom h) hmul
  rw [map_mul, map_prod] at hhom
  simp only [_root_.TauCeti.UpperHalfPlane.qExpansionRingHom_apply, p, f, g] at hhom
  refine hhom.trans ?_
  congr 1
  exact Finset.prod_congr rfl fun n _ ↦
    _root_.TauCeti.UpperHalfPlane.qExpansion_one_sub_mul_qParam_pow hh (N * n + c) w

/-- **The `q`-expansion of a shifted `q`-Pochhammer product.** For `0 < h` and `0 < N`, the
`q`-expansion of `τ ↦ ∏_{n ≥ 0} (1 - w 𝕢 h τ^{N n + c})` equals the formal power series
`shiftedQPochhammerSeries N c w`. -/
theorem qExpansion_shiftedQPochhammerFun (hh : 0 < h) {N : ℕ} (hN : 0 < N) (c : ℕ) (w : ℂ) :
    qExpansion h (fun τ : ℍ ↦ shiftedQPochhammerFun N c w (𝕢 h τ)) =
      shiftedQPochhammerSeries N c w := by
  ext m
  set c' := N * (m + 1) + c
  have hc' : m < c' := by have := Nat.mul_le_mul_right (m + 1) hN; omega
  have han1 : AnalyticAt ℂ (cuspFunction h (1 : ℍ → ℂ)) 0 := by
    rw [Pi.one_def]; exact analyticAt_cuspFunction_const h 1
  have hanP := analyticAt_cuspFunction_shiftedQPochhammerFun hh hN c' w
  have hzero : ∀ k < c',
      (qExpansion h ((fun τ : ℍ ↦ shiftedQPochhammerFun N c' w (𝕢 h τ)) - 1)).coeff k = 0 := by
    refine (cuspFunction_isBigO_pow_iff_qExpansion_coeff_eq_zero
      (analyticAt_cuspFunction_sub hanP han1)).mp ?_
    refine (isBigO_shiftedQPochhammerFun_sub_one hN (by omega) w).congr' ?_ EventuallyEq.rfl
    have hsub := _root_.UpperHalfPlane.cuspFunction_sub (h := h) hanP.continuousAt han1.continuousAt
    filter_upwards [cuspFunction_comp_qParam_eventuallyEq hh
      (analyticAt_shiftedQPochhammerFun hN c' w).continuousAt] with z hz₁
    rw [hsub, Pi.sub_apply, cuspFunction_one, Pi.one_apply, hz₁]
  have hcoeff (k : ℕ) (hk : k < c') :
      (qExpansion h (fun τ : ℍ ↦ shiftedQPochhammerFun N c' w (𝕢 h τ))).coeff k =
        (1 : PowerSeries ℂ).coeff k := by
    have h := hzero k hk
    rwa [_root_.UpperHalfPlane.qExpansion_sub hanP han1, _root_.UpperHalfPlane.qExpansion_one,
      map_sub, sub_eq_zero] at h
  rw [qExpansion_shiftedQPochhammerFun_eq_prod_range_mul hh hN c (m + 1) w,
    coeff_shiftedQPochhammerSeries, PowerSeries.coeff_mul]
  rw [Finset.sum_congr rfl fun p hp ↦ by
    rw [hcoeff p.2 ((by have := Finset.mem_antidiagonal.mp hp; omega : p.2 ≤ m).trans_lt hc')],
    ← PowerSeries.coeff_mul, mul_one]

end TauCeti.UpperHalfPlane
