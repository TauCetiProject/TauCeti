/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EllipticQuotient
public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Multiplicative theta, characters, and q-logarithm in the meromorphic function field

This file lifts the analytic functions `TauCeti.multTheta`, `TauCeti.qChar`,
`TauCeti.qCharEllipticFactor`, and `TauCeti.qLog` from `ℂˣ → ℂ` to elements of
`TauCeti.RiemannSurface.MeromorphicFunction ℂˣ`, for any parameter `q : ℂˣ` with `‖(q : ℂ)‖ < 1`:

* `multThetaFun q hq`: the multiplicative theta function `Θ_q`, satisfying
  `rescale q (multThetaFun q hq) = (restrictRatFunc RatFunc.X)⁻¹ * multThetaFun q hq`.
* `qCharFun q hq c`: the `q`-character `e_c = Θ_q / rescale c Θ_q`, solving
  `rescale q (qCharFun q hq c) = algebraMap ℂ _ c * qCharFun q hq c` and the parameter shift
  `qCharFun q hq (q * c) = algebraMap ℂ _ c * restrictRatFunc RatFunc.X * qCharFun q hq c`.
* `qCharEllipticFactorFun q hq c d`: the tensor comparison factor `e_c e_d / e_{c d}`, which is
  `rescale q`-invariant and therefore descends to the multiplicative elliptic quotient
  `ℂˣ ⧸ Subgroup.zpowers q`.
* `qLogFun q hq`: the `q`-logarithm `ℓ_q`, solving `rescale q (qLogFun q hq) = qLogFun q hq + 1`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier 50 (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. 36
  (2003), §1.2.2.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)

private theorem restrictRatFunc_X_ne_zero : restrictRatFunc RatFunc.X ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : MeromorphicFunction ℂˣ ↦ f (1 : ℂˣ)) h
  simp at h1

private theorem restrictRatFunc_X_apply (z : ℂˣ) :
    restrictRatFunc RatFunc.X z = ((z : ℂ) : OnePoint ℂ) := by
  simp

@[simp]
private theorem finitePart_restrictRatFunc_X (z : ℂˣ) :
    (restrictRatFunc RatFunc.X).finitePart z = (z : ℂ) :=
  finitePart_of_eq_coe (restrictRatFunc_X_apply z)

private theorem rescale_restrictRatFunc_X (c : ℂˣ) :
    rescale c (restrictRatFunc RatFunc.X) =
      algebraMap ℂ (MeromorphicFunction ℂˣ) (c : ℂ) * restrictRatFunc RatFunc.X := by
  rw [rescale_restrictRatFunc, RatFunc.rescale_X, map_mul, ← _root_.RatFunc.algebraMap_eq_C,
    AlgHom.commutes]

/-! ### Multiplicative theta function -/

/-- The multiplicative theta function `Θ_q` as a meromorphic function on `ℂˣ`. -/
def multThetaFun : MeromorphicFunction ℂˣ :=
  ofMeromorphicOnUnits fun z hz ↦ (analyticOnNhd_multTheta hq z hz).meromorphicAt

/-- Since `Θ_q` is holomorphic on `ℂˣ`, `multThetaFun` takes the finite value `multTheta q z`
at every point `z : ℂˣ`. -/
theorem multThetaFun_apply (z : ℂˣ) :
    multThetaFun q hq z = multTheta (q : ℂ) z :=
  ofMeromorphicOnUnits_apply_of_continuousAt _ (analyticOnNhd_multTheta hq z z.ne_zero).continuousAt

/-- At every `z : ℂˣ`, the finite part of `multThetaFun` is `multTheta q z`. -/
@[simp]
theorem finitePart_multThetaFun (z : ℂˣ) :
    (multThetaFun q hq).finitePart z = multTheta (q : ℂ) z :=
  finitePart_of_eq_coe (multThetaFun_apply q hq z)

/-- The multiplicative theta function is nonzero in `MeromorphicFunction ℂˣ`. -/
theorem multThetaFun_ne_zero : multThetaFun q hq ≠ 0 := by
  have h1 : ∀ k : ℤ, (1 : ℂ) ≠ -((q : ℂ) ^ k) := by
    intro k hk
    have hnorm : ‖(q : ℂ) ^ k‖ = 1 := by rw [← norm_neg ((q : ℂ) ^ k), ← hk, norm_one]
    rcases k with (_ | m) | m
    · norm_num at hk
    · have hpow : ‖(q : ℂ) ^ ((m + 1 : ℕ) : ℤ)‖ = 1 := hnorm
      rw [zpow_natCast, norm_pow] at hpow
      exact (pow_lt_one₀ (norm_nonneg _) hq m.succ_ne_zero).ne hpow
    · rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, norm_inv, norm_pow,
        inv_eq_one] at hnorm
      exact (pow_lt_one₀ (norm_nonneg _) hq m.succ_ne_zero).ne hnorm
  have hval : multTheta (q : ℂ) 1 ≠ 0 := multTheta_ne_zero hq q.ne_zero one_ne_zero h1
  intro hz
  have h' := congrArg (fun f : MeromorphicFunction ℂˣ ↦ f (1 : ℂˣ)) hz
  rw [multThetaFun_apply] at h'
  simp only [coe_zero, OnePoint.coe_eq_coe] at h'
  exact hval h'

include hq in
/-- On a punctured neighbourhood of any `z : ℂˣ`, `multTheta q` is nonzero. -/
theorem eventually_multTheta_ne_zero (z : ℂˣ) :
    ∀ᶠ w : ℂˣ in 𝓝[≠] z, multTheta (q : ℂ) w ≠ 0 := by
  filter_upwards [(multThetaFun q hq).eventually_finitePart_ne_zero (multThetaFun_ne_zero q hq) z]
    with w hw
  simpa [finitePart_multThetaFun] using hw

/-- Shift equation for the multiplicative theta function:
`rescale q (multThetaFun q hq) = (restrictRatFunc RatFunc.X)⁻¹ * multThetaFun q hq`. -/
theorem rescale_multThetaFun :
    rescale q (multThetaFun q hq) = (restrictRatFunc RatFunc.X)⁻¹ * multThetaFun q hq := by
  refine eq_of_eventuallyEq_finitePart fun z ↦ ?_
  have hmul := finitePart_mul_eventuallyEq (restrictRatFunc RatFunc.X)⁻¹ (multThetaFun q hq) z
  have hinv := finitePart_inv_eventuallyEq (restrictRatFunc RatFunc.X) z
  filter_upwards [hmul, hinv] with w hw1 hw2
  rw [finitePart_rescale, finitePart_multThetaFun, Units.val_mul,
    multTheta_mul_left q.ne_zero w.ne_zero, hw1, Pi.mul_apply, hw2, Pi.inv_apply,
    finitePart_restrictRatFunc_X, finitePart_multThetaFun]

/-! ### The q-character `e_c` -/

/-- The `q`-character `e_c(z) = Θ_q(z) / Θ_q(c z)` in `MeromorphicFunction ℂˣ`. -/
def qCharFun (c : ℂˣ) : MeromorphicFunction ℂˣ :=
  multThetaFun q hq / rescale c (multThetaFun q hq)

/-- Defining formula for `qCharFun`. -/
theorem qCharFun_def (c : ℂˣ) :
    qCharFun q hq c = multThetaFun q hq / rescale c (multThetaFun q hq) :=
  (rfl)

/-- For every `c : ℂˣ`, `qCharFun q hq c` is nonzero in `MeromorphicFunction ℂˣ`. -/
theorem qCharFun_ne_zero (c : ℂˣ) : qCharFun q hq c ≠ 0 :=
  div_ne_zero (multThetaFun_ne_zero q hq)
    ((map_ne_zero (rescale c)).mpr (multThetaFun_ne_zero q hq))

/-- At `c = 1`, the `q`-character is `1`. -/
@[simp]
theorem qCharFun_one : qCharFun q hq 1 = 1 := by
  simp [qCharFun, div_self (multThetaFun_ne_zero q hq)]

/-- Identification of `qCharFun` with `ofMeromorphicOnUnits` applied to `TauCeti.qChar`. -/
theorem qCharFun_eq_ofMeromorphicOnUnits (c : ℂˣ) :
    qCharFun q hq c = ofMeromorphicOnUnits fun z hz ↦ meromorphicOn_qChar hq c.ne_zero z hz := by
  refine eq_of_eventuallyEq_finitePart fun z ↦ ?_
  have hmul := finitePart_mul_eventuallyEq (multThetaFun q hq) (rescale c (multThetaFun q hq))⁻¹ z
  have hinv := finitePart_inv_eventuallyEq (rescale c (multThetaFun q hq)) z
  have hof := finitePart_ofMeromorphicOnUnits_eventuallyEq
    (fun w hw ↦ meromorphicOn_qChar hq c.ne_zero w hw) z
  filter_upwards [hmul, hinv, hof] with w hw1 hw2 hw3
  rw [qCharFun_def, div_eq_mul_inv, hw1, Pi.mul_apply, hw2, Pi.inv_apply, finitePart_rescale,
    finitePart_multThetaFun, finitePart_multThetaFun, hw3, qChar_def, div_eq_mul_inv, Units.val_mul]

/-- Away from the poles `Θ_q(c z) = 0`, `qCharFun` evaluates to `qChar q c z`. -/
theorem qCharFun_apply_of_ne_zero (c : ℂˣ) {z : ℂˣ} (hcz : multTheta (q : ℂ) (c * z) ≠ 0) :
    qCharFun q hq c z = qChar (q : ℂ) c z := by
  rw [qCharFun_eq_ofMeromorphicOnUnits]
  exact ofMeromorphicOnUnits_apply_of_continuousAt _
    (analyticAt_qChar hq c.ne_zero z.ne_zero hcz).continuousAt

/-- Shift equation for `qCharFun`:
`rescale q (qCharFun q hq c) = algebraMap ℂ _ c * qCharFun q hq c`. -/
theorem rescale_qCharFun (c : ℂˣ) :
    rescale q (qCharFun q hq c) =
      algebraMap ℂ (MeromorphicFunction ℂˣ) (c : ℂ) * qCharFun q hq c := by
  have hcomm : rescale q (rescale c (multThetaFun q hq)) =
      rescale c (rescale q (multThetaFun q hq)) := by
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_comm q c, map_mul, AlgEquiv.mul_apply]
  have hθ : multThetaFun q hq ≠ 0 := multThetaFun_ne_zero q hq
  have hX : restrictRatFunc RatFunc.X ≠ 0 := restrictRatFunc_X_ne_zero
  have hθc : rescale c (multThetaFun q hq) ≠ 0 :=
    (map_ne_zero (rescale c)).mpr hθ
  rw [qCharFun_def, map_div₀, hcomm, rescale_multThetaFun, map_mul, map_inv₀,
    rescale_restrictRatFunc_X]
  field_simp

/-- Parameter-shift equation for `qCharFun`:
`qCharFun q hq (q * c) = algebraMap ℂ _ c * restrictRatFunc RatFunc.X * qCharFun q hq c`. -/
theorem qCharFun_mul_param_left (c : ℂˣ) :
    qCharFun q hq (q * c) =
      algebraMap ℂ (MeromorphicFunction ℂˣ) (c : ℂ) * restrictRatFunc RatFunc.X *
        qCharFun q hq c := by
  have hcomp : rescale (q * c) (multThetaFun q hq) =
      rescale c (rescale q (multThetaFun q hq)) := by
    rw [mul_comm q c, map_mul, AlgEquiv.mul_apply]
  have hθ : multThetaFun q hq ≠ 0 := multThetaFun_ne_zero q hq
  have hX : restrictRatFunc RatFunc.X ≠ 0 := restrictRatFunc_X_ne_zero
  have hθc : rescale c (multThetaFun q hq) ≠ 0 :=
    (map_ne_zero (rescale c)).mpr hθ
  rw [qCharFun_def, hcomp, rescale_multThetaFun, map_mul, map_inv₀, rescale_restrictRatFunc_X,
    qCharFun_def]
  field_simp

/-! ### The elliptic comparison factor `e_c e_d / e_{c d}` -/

/-- The elliptic factor `e_c e_d / e_{c d}` in `MeromorphicFunction ℂˣ`. -/
def qCharEllipticFactorFun (c d : ℂˣ) : MeromorphicFunction ℂˣ :=
  qCharFun q hq c * qCharFun q hq d / qCharFun q hq (c * d)

/-- Defining formula for `qCharEllipticFactorFun`. -/
theorem qCharEllipticFactorFun_def (c d : ℂˣ) :
    qCharEllipticFactorFun q hq c d = qCharFun q hq c * qCharFun q hq d / qCharFun q hq (c * d) :=
  (rfl)

/-- Every elliptic comparison factor `qCharEllipticFactorFun` is nonzero. -/
theorem qCharEllipticFactorFun_ne_zero (c d : ℂˣ) :
    qCharEllipticFactorFun q hq c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (qCharFun_ne_zero q hq c) (qCharFun_ne_zero q hq d))
    (qCharFun_ne_zero q hq (c * d))

/-- Symmetry of the elliptic comparison factor in `c` and `d`. -/
theorem qCharEllipticFactorFun_comm (c d : ℂˣ) :
    qCharEllipticFactorFun q hq c d = qCharEllipticFactorFun q hq d c := by
  rw [qCharEllipticFactorFun_def, qCharEllipticFactorFun_def, mul_comm c d,
    mul_comm (qCharFun q hq c)]

/-- At `c = 1`, the elliptic comparison factor is `1`. -/
@[simp]
theorem qCharEllipticFactorFun_one_left (d : ℂˣ) :
    qCharEllipticFactorFun q hq 1 d = 1 := by
  simp [qCharEllipticFactorFun_def, div_self (qCharFun_ne_zero q hq d)]

/-- At `d = 1`, the elliptic comparison factor is `1`. -/
@[simp]
theorem qCharEllipticFactorFun_one_right (c : ℂˣ) :
    qCharEllipticFactorFun q hq c 1 = 1 := by
  simp [qCharEllipticFactorFun_def, div_self (qCharFun_ne_zero q hq c)]

/-- Tensor product comparison for two `q`-characters in `MeromorphicFunction ℂˣ`. -/
theorem qCharFun_mul_eq (c d : ℂˣ) :
    qCharFun q hq c * qCharFun q hq d =
      qCharEllipticFactorFun q hq c d * qCharFun q hq (c * d) := by
  rw [qCharEllipticFactorFun_def, div_mul_cancel₀ _ (qCharFun_ne_zero q hq (c * d))]

/-- Dual comparison for a `q`-character and its reciprocal parameter in `MeromorphicFunction ℂˣ`. -/
theorem qCharFun_mul_inv_eq (c : ℂˣ) :
    qCharFun q hq c * qCharFun q hq c⁻¹ = qCharEllipticFactorFun q hq c c⁻¹ := by
  simp [qCharEllipticFactorFun_def]

/-- Identification of `qCharEllipticFactorFun` with `ofMeromorphicOnUnits` applied to
`TauCeti.qCharEllipticFactor`. -/
theorem qCharEllipticFactorFun_eq_ofMeromorphicOnUnits (c d : ℂˣ) :
    qCharEllipticFactorFun q hq c d =
      ofMeromorphicOnUnits fun z hz ↦
        meromorphicOn_qCharEllipticFactor hq c.ne_zero d.ne_zero z hz := by
  refine eq_of_eventuallyEq_finitePart fun z ↦ ?_
  have h1 := finitePart_mul_eventuallyEq (qCharFun q hq c * qCharFun q hq d)
    (qCharFun q hq (c * d))⁻¹ z
  have h2 := finitePart_mul_eventuallyEq (qCharFun q hq c) (qCharFun q hq d) z
  have hinv := finitePart_inv_eventuallyEq (qCharFun q hq (c * d)) z
  have hc := (qCharFun_eq_ofMeromorphicOnUnits q hq c) ▸
    finitePart_ofMeromorphicOnUnits_eventuallyEq
      (fun w hw ↦ meromorphicOn_qChar hq c.ne_zero w hw) z
  have hd := (qCharFun_eq_ofMeromorphicOnUnits q hq d) ▸
    finitePart_ofMeromorphicOnUnits_eventuallyEq
      (fun w hw ↦ meromorphicOn_qChar hq d.ne_zero w hw) z
  have hcd := (qCharFun_eq_ofMeromorphicOnUnits q hq (c * d)) ▸
    finitePart_ofMeromorphicOnUnits_eventuallyEq
      (fun w hw ↦ meromorphicOn_qChar hq (c * d).ne_zero w hw) z
  have hof := finitePart_ofMeromorphicOnUnits_eventuallyEq
    (fun w hw ↦ meromorphicOn_qCharEllipticFactor hq c.ne_zero d.ne_zero w hw) z
  filter_upwards [h1, h2, hinv, hc, hd, hcd, hof] with w hw1 hw2 hwi hwc hwd hwcd hwof
  rw [qCharEllipticFactorFun_def, div_eq_mul_inv, hw1, Pi.mul_apply, hw2, Pi.mul_apply, hwi,
    Pi.inv_apply, hwc, hwd, hwcd, hwof, qCharEllipticFactor_def, div_eq_mul_inv, Units.val_mul]

/-- The elliptic comparison factor is invariant under `rescale q`. -/
theorem rescale_qCharEllipticFactorFun (c d : ℂˣ) :
    rescale q (qCharEllipticFactorFun q hq c d) = qCharEllipticFactorFun q hq c d := by
  rw [qCharEllipticFactorFun_def, map_div₀, map_mul, rescale_qCharFun, rescale_qCharFun,
    rescale_qCharFun]
  have hqc0 : qCharFun q hq (c * d) ≠ 0 := qCharFun_ne_zero q hq (c * d)
  rw [Units.val_mul, map_mul]
  field_simp

/-- The elliptic comparison factor descends to the multiplicative elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem qCharEllipticFactorFun_mem_fieldRange_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (c d : ℂˣ) :
    qCharEllipticFactorFun q Fact.out c d ∈ (comapQuotientZPowers q).fieldRange := by
  rw [fieldRange_comapQuotientZPowers, IntermediateField.mem_fixedField_zpowers_iff]
  exact rescale_qCharEllipticFactorFun q Fact.out c d

/-! ### The q-logarithm `ℓ_q` -/

/-- The `q`-logarithm `ℓ_q(z) = -z Θ_q'(z) / Θ_q(z)` as a meromorphic function on `ℂˣ`. -/
def qLogFun : MeromorphicFunction ℂˣ :=
  ofMeromorphicOnUnits fun z hz ↦ meromorphicOn_qLog hq z hz

/-- Away from the zeros of `Θ_q`, `qLogFun` evaluates to `qLog q z`. -/
theorem qLogFun_apply_of_ne_zero {z : ℂˣ} (hθ : multTheta (q : ℂ) z ≠ 0) :
    qLogFun q hq z = qLog q z :=
  ofMeromorphicOnUnits_apply_of_continuousAt _ (analyticAt_qLog hq z.ne_zero hθ).continuousAt

/-- Shift equation for the `q`-logarithm: `rescale q (qLogFun q hq) = qLogFun q hq + 1`. -/
theorem rescale_qLogFun :
    rescale q (qLogFun q hq) = qLogFun q hq + 1 := by
  let h₂ : ℂ → ℂ := fun w ↦ qLog q w + 1
  have hh₂ : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h₂ z :=
    fun z hz ↦ (meromorphicOn_qLog hq z hz).add (_root_.MeromorphicAt.const 1 z)
  have hres : rescale q (qLogFun q hq) = ofMeromorphicOnUnits hh₂ := by
    refine rescale_ofMeromorphicOnUnits q (fun z hz ↦ meromorphicOn_qLog hq z hz) hh₂ fun z ↦ ?_
    filter_upwards [eventually_multTheta_ne_zero q hq z] with w hw
    exact qLog_mul_left hq q.ne_zero w.ne_zero hw
  rw [hres]
  refine eq_of_eventuallyEq_finitePart fun z ↦ ?_
  have hadd := finitePart_add_eventuallyEq (qLogFun q hq) 1 z
  have h1 := finitePart_ofMeromorphicOnUnits_eventuallyEq hh₂ z
  have h2 : (qLogFun q hq).finitePart =ᶠ[𝓝[≠] z] fun w : ℂˣ ↦ qLog q w :=
    finitePart_ofMeromorphicOnUnits_eventuallyEq _ z
  filter_upwards [hadd, h1, h2] with w hwa hw1 hw2
  rw [hw1, hwa, Pi.add_apply, finitePart_one, Pi.one_apply, hw2]

end TauCeti.RiemannSurface.MeromorphicFunction
