/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic

/-!
# Rowwise changes of exponent and finite principal-part coordinates

Exponents for a fixed diagonal translation matrix can vary by integers in each row.
These changes translate Laurent coefficients and identify the finite windows that
contribute to the new principal part. The kernel of the inclusive map consists of
forms holomorphic in the gauge whose exponent has increased by one in each row.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.2, equation (12), and §3.2, equation (23).
-/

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
@[simp]
theorem Exponent.addRows_value {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (j : Fin d) :
    (e.addRows s).value j = e.value j + s j := by
  unfold Exponent.addRows
  rfl

/-- Opposite row increments recover the original exponent. -/
@[simp]
theorem Exponent.addRows_addRows_neg {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ) :
    (e.addRows s).addRows (-s) = e := by
  have hv : ((e.addRows s).addRows (-s)).value = e.value := by
    funext j
    simp [Exponent.addRows]
  cases e
  simpa only [Exponent.addRows, Exponent.mk.injEq] using hv

/-- The shifted gauge is obtained by multiplication by the corresponding q-power. -/
theorem gaugeFunction_addRows {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    (F : Values d) (j : Fin d) :
    gaugeFunction (e.addRows s) F j =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) ^ (-s j) * gaugeFunction e F j := by
  simp only [gaugeFunction_def]
  have he := TauCeti.UpperHalfPlane.exponentGauge_pnat_mul (t := 1) (h := 1)
    (r := e.value j) (s := (e.addRows s).value j) (d := -s j)
    (f := fun τ ↦ F τ j) (by simp)
  funext τ
  simpa [Pi.mul_apply, Pi.pow_apply] using congrFun he τ

/-- Recover the original gauge by undoing the signed q-power on each row. -/
theorem qParam_zpow_mul_gaugeFunction_addRows {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d) (j : Fin d) :
    (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) ^ (s j) *
      gaugeFunction (e.addRows s) F j = gaugeFunction e F j := by
  simpa only [Pi.neg_apply, neg_neg, Exponent.addRows_addRows_neg] using
    (gaugeFunction_addRows (e.addRows s) (-s) F j).symm

/-- Shifting the exponent by `s` shifts the `j`-th gauged Laurent coefficients: the coefficient
of degree `n` for `e.addRows s` is the coefficient of degree `n + s j` for `e`. Only the original
`j`-th gauged row needs to be meromorphic at the cusp. -/
theorem gaugeCoeff_addRows {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    (F : Values d) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (n : ℤ) :
    gaugeCoeff (e.addRows s) F j n = gaugeCoeff e F j (n + s j) := by
  let Q : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ
  have hq : AnalyticAt ℂ (cuspFunction 1 Q) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  simp only [gaugeCoeff_def]
  rw [gaugeFunction_addRows, TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq.meromorphicAt (-s j)) hm,
    TauCeti.UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos, HahnSeries.ofPowerSeries_X,
    ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]

/-- The shifted principal part in one row reads a translated old Laurent coefficient. -/
theorem principalPart_addRows_apply {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (s : Fin d → ℤ)
    (F : Values d) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (r : ℕ) :
    principalPart (e.addRows s) F j r = gaugeCoeff e F j (-(r : ℤ) + s j) := by
  rw [principalPart_apply, gaugeCoeff_addRows e s F j hm]

/-- An exact map reads the translated coefficient of the actual input function. -/
theorem ExactPrincipalMap.addRows_apply {d : ℕ} {ρ : Rep d} {e : Exponent ρ} {s : Fin d → ℤ}
    {W : Submodule ℂ (Values d)} {P : W →ₗ[ℂ] PrincipalParts d}
    (hP : ExactPrincipalMap (e.addRows s) W P) (F : W) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F.val j)) 0) (r : ℕ) :
    P F j r = gaugeCoeff e F.val j (-(r : ℤ) + s j) := by
  rw [hP.apply F, principalPart_addRows_apply e s F.val j hm]

/-- Each gauged Laurent row has a lower bound on its nonzero coefficient indices. -/
theorem exists_gaugeCoeff_eq_zero_of_lt {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) :
    ∃ b : ℤ, ∀ n < b, gaugeCoeff e F j n = 0 := by
  obtain ⟨N, hN⟩ :=
    TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1
      (gaugeFunction e F j)
  refine ⟨-(N : ℤ), fun n hn ↦ ?_⟩
  rw [gaugeCoeff_def]
  exact TauCeti.UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hn

/-- The new principal part vanishes beyond the translated lower bound of the old row. -/
theorem principalPart_addRows_eq_zero_of_lt {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d) (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0)
    {b : ℤ} (hb : ∀ n < b, gaugeCoeff e F j n = 0) {r : ℕ}
    (hr : s j - b < (r : ℤ)) : principalPart (e.addRows s) F j r = 0 := by
  rw [principalPart_addRows_apply e s F j hm r]
  exact hb _ (by omega)

/-- The old and shifted principal parts admit compatible lower bounds in every row. -/
theorem exists_principalPart_addRows_eq_zero_of_lt {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d) :
    ∃ b : Fin d → ℤ, (∀ j n, n < b j → gaugeCoeff e F j n = 0) ∧
      ∀ (j : Fin d) (r : ℕ), s j - b j < (r : ℤ) →
        principalPart (e.addRows s) F j r = 0 := by
  choose b hb using fun j ↦ exists_gaugeCoeff_eq_zero_of_lt e F j
  choose c hc using fun j ↦ exists_gaugeCoeff_eq_zero_of_lt (e.addRows s) F j
  refine ⟨fun j ↦ min (b j) (c j + s j), ?_, ?_⟩
  · intro j n hn
    exact hb j n (hn.trans_le (min_le_left _ _))
  · intro j r hr
    rw [principalPart_apply]
    apply hc j
    have h := min_le_right (b j) (c j + s j)
    dsimp only at hr
    omega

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
    -- Subtype extensionality leaves the composite of the two index formulas on values.
    change s - (↑(s - n.val).toNat : ℤ) = n.val
    omega

/-- The forward index map subtracts the recorded degree from the branch increment. -/
@[simp]
theorem rowWindowIndex_apply (N : ℕ) (s : ℤ) (r : Fin (N + 1)) :
    (rowWindowIndex N s r).val = s - r.val := by
  unfold rowWindowIndex
  rfl

/-- The inverse index map subtracts the old Laurent index from the branch increment. -/
@[simp]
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
@[simp]
theorem rowWindowCoordinates_apply {d N : ℕ} (s : Fin d → ℤ)
    (c : (j : Fin d) → Set.Icc (s j - (N : ℤ)) (s j) → ℂ)
    (j : Fin d) (r : Fin (N + 1)) :
    rowWindowCoordinates N s c j r = c j (rowWindowIndex N (s j) r) := by
  unfold rowWindowCoordinates
  rfl

/-- Read each new coordinate at its original index. -/
@[simp]
theorem rowWindowCoordinates_symm_apply {d N : ℕ} (s : Fin d → ℤ)
    (v : Fin d → Fin (N + 1) → ℂ) (j : Fin d) (n : Set.Icc (s j - (N : ℤ)) (s j)) :
    (rowWindowCoordinates N s).symm v j n = v j ((rowWindowIndex N (s j)).symm n) := by
  suffices h : (rowWindowCoordinates N s).symm v =
      fun j n ↦ v j ((rowWindowIndex N (s j)).symm n) from congrFun (congrFun h j) n
  rw [LinearEquiv.symm_apply_eq]
  funext j r
  rw [rowWindowCoordinates_apply, Equiv.symm_apply_apply]

/-- Shifted finite coordinates reindex the original coefficients row by row. -/
theorem principalPartCoordinates_addRows {d N : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) (F : Values d)
    (hm : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) :
    principalPartCoordinates d N (principalPart (e.addRows s) F) =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff e F j n.val) := by
  funext j r
  rw [principalPartCoordinates_apply, rowWindowCoordinates_apply,
    rowWindowIndex_apply, principalPart_addRows_apply e s F j (hm j)]
  congr 1
  omega

/-- For a native weak form, shifted degrees from zero through N read the
old Laurent coefficients in the inclusive windows from s j - N to s j. -/
theorem principalPartCoordinates_addRows_of_nativeWeak {d N : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) (s : Fin d → ℤ) {F : Values d} (hF : NativeWeak k ρ F) :
    principalPartCoordinates d N (principalPart (e.addRows s) F) =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff e F j n.val) :=
  principalPartCoordinates_addRows e s F (hF.meromorphicAt_gauge e)

/-- Increasing every row exponent by `1` (`e.addRows 1`) moves the index-zero boundary: the
`j`-th gauged coefficients for `e` vanish in all degrees `n ≤ 0` exactly when those for
`e.addRows 1` vanish in all degrees `n < 0`. -/
theorem forall_nonpos_gaugeCoeff_eq_zero_iff_shift {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    {F : Values d} (j : Fin d)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) :
    (∀ n, n ≤ 0 → gaugeCoeff e F j n = 0) ↔
      (∀ n, n < 0 → gaugeCoeff (e.addRows 1) F j n = 0) := by
  constructor
  · intro h n hn
    rw [gaugeCoeff_addRows e 1 F j hm n, Pi.one_apply]
    exact h (n + 1) (by omega)
  · intro h n hn
    have hx := h (n - 1) (by omega)
    rw [gaugeCoeff_addRows e 1 F j hm (n - 1), Pi.one_apply] at hx
    simpa only [sub_add_cancel] using hx

/-- If the kernel of an exact principal-part map consists of weak forms, it equals the
preimage of the carrier for which increasing every row exponent by one gives a holomorphic
gauge. In particular the weak-form hypothesis holds for any subspace of weak forms. -/
theorem ExactPrincipalMap.ker_eq_comap {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) (W : Submodule ℂ (Values d))
    (P : W →ₗ[ℂ] PrincipalParts d) (H : Submodule ℂ (Values d))
    (hW : ∀ F ∈ P.ker, NativeWeak k ρ F.val) (hP : ExactPrincipalMap e W P)
    (hH : ∀ F : W, F.val ∈ H ↔ HolomorphicWeak k ρ (e.addRows 1) F.val) :
    P.ker = H.comap W.subtype := by
  ext F
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hP.apply F, hH F,
    holomorphicWeak_iff]
  constructor
  · intro hzero
    have hNative := hW F (LinearMap.mem_ker.mpr ((hP.apply F).trans hzero))
    refine ⟨hNative, ?_⟩
    intro j n hn
    have hshift := forall_nonpos_gaugeCoeff_eq_zero_iff_shift e j (hNative.meromorphicAt_gauge e j)
    apply hshift.mp ?_ n hn
    intro r hr
    let m : ℕ := (-r).toNat
    have hm : (m : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    have hcoeff : gaugeCoeff e F.val j (-(m : ℤ)) = 0 := by
      simpa only [principalPart_apply, Pi.zero_apply, zero_apply] using
        congrArg (fun p : PrincipalParts d ↦ p j m) hzero
    rwa [hm, neg_neg] at hcoeff
  · rintro ⟨hNative, hneg⟩
    funext j
    apply Finsupp.ext
    intro m
    rw [principalPart_apply, Pi.zero_apply, zero_apply]
    have hshift := forall_nonpos_gaugeCoeff_eq_zero_iff_shift e j (hNative.meromorphicAt_gauge e j)
    exact hshift.mpr (hneg j) (-(m : ℤ)) (by omega)

/-- The exponent −1 for the trivial scalar representation. -/
def scalarNegOneExponent : Exponent (1 : Rep 1) := scalarZeroExponent.addRows (-1)

/-- The unique row of the negative-one exponent has value −1. -/
@[simp]
theorem scalarNegOneExponent_value (j : Fin 1) : scalarNegOneExponent.value j = -1 := by
  simp [scalarNegOneExponent]

/-- A scalar constant has zero inclusive principal part in the exponent −1 gauge. -/
theorem principalPart_scalarNegOneExponent_const (c : ℂ) :
    principalPart scalarNegOneExponent (fun _ _ ↦ c) = 0 := by
  funext j
  apply Finsupp.ext
  intro r
  have h := congrArg (fun p : PrincipalParts 1 ↦ p j (r + 1))
    (principalPart_scalarZeroExponent_const c)
  simp only [principalPart_apply] at h
  rw [scalarNegOneExponent, principalPart_addRows_apply scalarZeroExponent (-1) _ j
    ((nativeWeak_scalar_const c).meromorphicAt_gauge scalarZeroExponent j),
    Pi.zero_apply, zero_apply]
  have hr : -(r : ℤ) + (-1 : Fin 1 → ℤ) j = -((r + 1 : ℕ) : ℤ) := by
    simp only [Pi.neg_apply, Pi.one_apply]
    omega
  rw [hr, h]
  simp

end TauCeti.PrincipalPartsOfVectorValuedModularForms
