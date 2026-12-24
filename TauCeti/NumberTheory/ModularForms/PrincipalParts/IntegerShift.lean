/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
import all TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic

/-! # Rowwise changes of exponent and finite principal-part coordinates -/

noncomputable section

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- Change each exponent by an independent integer, keeping the same translation matrix. -/
def Exponent.addRows {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ) : Exponent ρ where
  value j := e.value j + s j
  t_eq := e.t_eq.trans (congrArg Matrix.diagonal (funext fun j ↦ by
    rw [mul_add, Complex.exp_add, mul_comm _ (↑(s j) : ℂ), Complex.exp_intCast_mul,
      Complex.exp_two_pi_mul_I, one_zpow, mul_one]))

/-- The value of the shifted exponent in a row. -/
theorem Exponent.addRows_value {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (j : Fin d) :
    (e.addRows s).value j = e.value j + s j := by
  unfold Exponent.addRows
  rfl

/-- Opposite row increments recover the original exponent. -/
theorem Exponent.addRows_neg {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ) :
    (e.addRows s).addRows (-s) = e := by
  have hv : ((e.addRows s).addRows (-s)).value = e.value := by
    funext j
    simp [Exponent.addRows]
  cases e
  simpa only [Exponent.addRows, Exponent.mk.injEq] using hv

/-- The previous all-rows shift is the constant-one case. -/
theorem Exponent.addRows_one {d : ℕ} {ρ : Rep d} (e : Exponent ρ) :
    e.addRows 1 = e.shift := by
  unfold Exponent.addRows Exponent.shift
  congr 1
  funext j
  simp

/-- The shifted gauge is obtained by multiplication by the corresponding q-power. -/
theorem gaugeFunction_addRows {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    (F : Values d) (j : Fin d) :
    gaugeFunction (e.addRows s) F j =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) ^ (-s j) * gaugeFunction e F j := by
  rw [gaugeFunction_eq_exponentGauge, gaugeFunction_eq_exponentGauge]
  have h : (1 : ℂ) * e.value j - (e.addRows s).value j = (-s j : ℤ) := by
    rw [Exponent.addRows_value]
    push_cast
    ring
  have he := TauCeti.UpperHalfPlane.exponentGauge_pnat_mul (t := 1) (h := 1)
    (r := e.value j) (s := (e.addRows s).value j) (d := -s j)
    (f := fun τ ↦ F τ j) (by simpa using h)
  funext τ
  simpa [Pi.mul_apply, Pi.pow_apply] using congrFun he τ

/-- Recover the original gauge by undoing the signed q-power on each row. -/
theorem gaugeFunction_addRows_inverse {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d) (j : Fin d) :
    (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) ^ (s j) *
      gaugeFunction (e.addRows s) F j = gaugeFunction e F j := by
  simpa only [Pi.neg_apply, neg_neg, Exponent.addRows_neg] using
    (gaugeFunction_addRows (e.addRows s) (-s) F j).symm

/-- Undoing the shifted gauge's exponential factor recovers the same actual function. -/
theorem restoreGauge_addRows {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d) (j : Fin d) (τ : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * (e.addRows s).value j * τ) *
      gaugeFunction (e.addRows s) F j τ = F τ j := by
  rw [gaugeFunction_eq_exponentGauge]
  simpa only [Complex.ofReal_one, div_one] using
    TauCeti.UpperHalfPlane.exp_mul_exponentGauge 1 ((e.addRows s).value j)
      (fun z ↦ F z j) τ

/-- Multiplication by the integral q-power translates coefficients. Meromorphy of the
original gauged row suffices even when only that one row is being considered. -/
theorem gaugeCoeff_addRows {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    (F : Values d) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (n : ℤ) :
    gaugeCoeff (e.addRows s) F j n = gaugeCoeff e F j (n + s j) := by
  let Q : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ
  have hq : AnalyticAt ℂ (cuspFunction 1 Q) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  unfold gaugeCoeff
  rw [gaugeFunction_addRows, TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq.meromorphicAt (-s j)) hm,
    TauCeti.UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos, HahnSeries.ofPowerSeries_X,
    ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]

/-- The main principal map after a branch shift reads the displaced old Laurent coefficient. -/
theorem principalMap_addRows_apply {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    {W : Submodule ℂ (Values d)} {P : W →ₗ[ℂ] PrincipalParts d}
    (hP : ExactPrincipalMap (e.addRows s) W P) (F : W) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F.val j)) 0) (r : ℕ) :
    P F j r = gaugeCoeff e F.val j (-(r : ℤ) + s j) := by
  rw [ExactPrincipalMap] at hP
  rw [hP F, principalPart_apply]
  exact gaugeCoeff_addRows e s F.val j hm _

/-- The new full principal part vanishes beyond the translated bound. -/
theorem principalMap_addRows_eq_zero_of_lt {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) {W : Submodule ℂ (Values d)}
    {P : W →ₗ[ℂ] PrincipalParts d} (hP : ExactPrincipalMap (e.addRows s) W P)
    (F : W) (j : Fin d) (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F.val j)) 0)
    {b : ℤ} (hb : ∀ n < b, gaugeCoeff e F.val j n = 0) {r : ℕ}
    (hr : s j - b < (r : ℤ)) :
    P F j r = 0 := by
  rw [principalMap_addRows_apply e s hP F j hm r]
  exact hb _ (by omega)

/-- Translate new principal-part degrees to the inclusive old Laurent window. -/
def rowWindowIndex (N : ℕ) (s : ℤ) : Fin (N + 1) ≃ Set.Icc (s - (N : ℤ)) s where
  toFun r := ⟨s - r.val, by
    have hr := r.isLt
    constructor <;> omega⟩
  invFun n := ⟨(s - n.val).toNat, by
    obtain ⟨hl, hu⟩ := n.property
    omega⟩
  left_inv r := by
    apply Fin.ext
    simp
  right_inv n := by
    apply Subtype.ext
    have hu := n.property.2
    change s - (↑(s - n.val).toNat : ℤ) = n.val
    omega

/-- The forward index map subtracts the recorded degree from the branch increment. -/
theorem rowWindowIndex_apply (N : ℕ) (s : ℤ) (r : Fin (N + 1)) :
    (rowWindowIndex N s r).val = s - r.val := by
  unfold rowWindowIndex
  rfl

/-- The inverse index map subtracts the old Laurent index from the branch increment. -/
theorem rowWindowIndex_symm_apply (N : ℕ) (s : ℤ) (n : Set.Icc (s - (N : ℤ)) s) :
    ((rowWindowIndex N s).symm n).val = (s - n.val).toNat := by
  unfold rowWindowIndex
  rfl

/-- Independent row windows are linearly equivalent to the new finite principal coordinates. -/
def rowWindowCoordinates {d : ℕ} (N : ℕ) (s : Fin d → ℤ) :
    ((j : Fin d) → Set.Icc (s j - (N : ℤ)) (s j) → ℂ) ≃ₗ[ℂ]
      (Fin d → Fin (N + 1) → ℂ) :=
  LinearEquiv.piCongrRight fun j ↦ LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ)
    (rowWindowIndex N (s j)).symm

/-- Read each old coefficient at its translated index. -/
theorem rowWindowCoordinates_apply {d N : ℕ} (s : Fin d → ℤ)
    (c : (j : Fin d) → Set.Icc (s j - (N : ℤ)) (s j) → ℂ)
    (j : Fin d) (r : Fin (N + 1)) :
    rowWindowCoordinates N s c j r = c j (rowWindowIndex N (s j) r) := by
  unfold rowWindowCoordinates
  rfl

/-- Reading the new coordinates of the actual map equals reindexing the old row windows. -/
theorem principalCoordinates_addRows {d N : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) {W : Submodule ℂ (Values d)}
    {P : W →ₗ[ℂ] PrincipalParts d} (hP : ExactPrincipalMap (e.addRows s) W P)
    (F : W) (hm : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e F.val j)) 0) :
    ((principalPartCoordinates d N).comp P) F =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff e F.val j n.val) := by
  funext j r
  rw [LinearMap.comp_apply, principalPartCoordinates_apply, rowWindowCoordinates_apply,
    rowWindowIndex_apply, principalMap_addRows_apply e s hP F j (hm j)]
  congr 1
  omega

/-- On the actual weak carrier, the existing cusp-regularity proof supplies every row. -/
theorem principalCoordinates_addRows_of_weak {d N : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) {W : Submodule ℂ (Values d)}
    {P : W →ₗ[ℂ] PrincipalParts d} (hP : ExactPrincipalMap (e.addRows s) W P)
    (F : W) (hF : NativeWeak k ρ F.val) :
    ((principalPartCoordinates d N).comp P) F =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff e F.val j n.val) :=
  principalCoordinates_addRows e s hP F (hF.meromorphicAt_gauge e)

/-- Increasing the chosen exponent by one shifts every gauged Laurent coefficient down by one:
the new coefficient at `n` is the old coefficient at `n + 1`. -/
theorem gaugeCoeff_shift {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    {F : Values d} (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (n : ℤ) :
    gaugeCoeff e.shift F j n = gaugeCoeff e F j (n + 1) := by
  rw [← Exponent.addRows_one]
  simpa using gaugeCoeff_addRows e 1 F j hm n

/-- The index-zero boundary moves across an exponent shift: vanishing through degree zero
is equivalent to vanishing in strictly negative degrees after the shift. -/
theorem gaugeCoeff_nonpos_iff_shift_neg {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    {F : Values d} (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) :
    (∀ n, n ≤ 0 → gaugeCoeff e F j n = 0) ↔
      (∀ n, n < 0 → gaugeCoeff e.shift F j n = 0) := by
  constructor
  · intro h n hn
    rw [gaugeCoeff_shift e j hm n]
    exact h (n + 1) (by omega)
  · intro h n hn
    have hx := h (n - 1) (by omega)
    rw [gaugeCoeff_shift e j hm (n - 1)] at hx
    simpa only [sub_add_cancel] using hx

/-- The degree-zero-inclusive principal-part kernel is exactly the
gauged-holomorphic carrier for the exponent shifted by one. -/
theorem principalPart_kernel_eq_shift_holomorphic {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) (W : Submodule ℂ (Values d))
    (P : W →ₗ[ℂ] PrincipalParts d) (H : Submodule ℂ (Values d))
    (hW : ∀ F ∈ W, NativeWeak k ρ F) (hP : ExactPrincipalMap e W P)
    (hH : ∀ F : W, F.val ∈ H ↔ HolomorphicWeak k ρ e.shift F.val) :
    P.ker = H.comap W.subtype := by
  ext F
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change P F = 0 ↔ F.val ∈ H
  rw [hP F, hH F]
  have hNative : NativeWeak k ρ F.val := hW F.val F.property
  constructor
  · intro hzero
    refine ⟨hNative, ?_⟩
    intro j n hn
    apply (gaugeCoeff_nonpos_iff_shift_neg e j (hNative.meromorphicAt_gauge e j)).mp ?_ n hn
    intro r hr
    let m : ℕ := (-r).toNat
    have hm : (m : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    have hcoeff : gaugeCoeff e F.val j (-(m : ℤ)) = 0 := by
      simpa only [principalPart_apply, Pi.zero_apply, zero_apply] using
        congrArg (fun p : PrincipalParts d ↦ p j m) hzero
    rwa [hm, neg_neg] at hcoeff
  · rintro ⟨_hNative, hneg⟩
    funext j
    apply Finsupp.ext
    intro m
    rw [principalPart_apply]
    exact (gaugeCoeff_nonpos_iff_shift_neg e j (hNative.meromorphicAt_gauge e j)).mpr (hneg j)
      (-(m : ℤ)) (by omega)

end TauCeti.PrincipalPartsOfVectorValuedModularForms
