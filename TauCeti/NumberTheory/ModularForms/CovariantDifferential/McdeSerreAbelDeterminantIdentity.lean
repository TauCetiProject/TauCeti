/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.ODE.Complex.LinearSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The connection matrix of actual Serre jets

The diagonal retains the changing weights `k + 2 * j`; the final row records the actual
monic equation. Its trace is the coefficient in the higher-order Serre--Abel equation.
No invertibility or nonzero determinant hypothesis is needed for the algebraic identity.
-/

public noncomputable section

open scoped BigOperators Topology

namespace TauCeti.ModularCovariant

/-- The connection matrix for `n + 1` actual covariant jet rows. -/
@[expose] def jetConnection (n : ℕ) (k e₂ : ℂ) (b : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j ↦
  (if i = j then (k + 2 * (i.val : ℂ)) * e₂ / 12 else 0) +
    if i = Fin.last n then -b j else if j.val = i.val + 1 then 1 else 0

/-- The actual monic relation identifies the connection action on all the jet rows,
including the final row; no inverse matrix or nonvanishing is assumed. -/
theorem jetConnection_mul_covariantRows (n : ℕ) (k e₂ : ℂ)
    (b : Fin (n + 1) → ℂ) (rows : Fin (n + 2) → Fin (n + 1) → ℂ)
    (hmonic : rows (Fin.last (n + 1)) + ∑ j : Fin (n + 1), b j • rows j.castSucc = 0)
    (i : Fin (n + 1)) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (fun j : Fin (n + 1) ↦ rows j.castSucc)
    (jetConnection n k e₂ b * A) i =
      rows i.succ + ((k + 2 * (i.val : ℂ)) * e₂ / 12) • rows i.castSucc := by
  change (jetConnection n k e₂ b * Matrix.of (fun j : Fin (n + 1) ↦ rows j.castSucc)) i =
    rows i.succ + ((k + 2 * (i.val : ℂ)) * e₂ / 12) • rows i.castSucc
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · funext t
    have hm := congr_fun hmonic t
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hm
    have hfinal := eq_neg_of_add_eq_zero_left hm
    have hi : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.val_last,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconnection :
        (∑ x, jetConnection n k e₂ b (Fin.last n) x * rows x.castSucc t) =
          (k + 2 * (n : ℂ)) * e₂ / 12 * rows (Fin.last n).castSucc t +
            -(∑ x, b x * rows x.castSucc t) := by
      simp [jetConnection, add_mul, Finset.sum_add_distrib, ite_mul, eq_comm]
    rw [hconnection, hfinal]
    ring
  · funext t
    have hlast : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have hs (l : Fin (n + 1)) : l.val = j.val + 1 ↔ l = j.succ := by
      simp [Fin.ext_iff]
    have hi : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    rw [Matrix.mul_apply]
    simp [jetConnection, hlast, add_mul, Finset.sum_add_distrib, ite_mul, hs,
      hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eq_comm, add_comm]

private theorem sum_jet_weights (n : ℕ) (k : ℂ) :
    (∑ j : Fin n, (k + 2 * (j.val : ℂ))) = (n : ℂ) * (k + n - 1) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    have h : (fun j : Fin n ↦ k + 2 * ((j.val : ℂ) + 1)) =
        (fun j : Fin n ↦ (k + 2) + 2 * (j.val : ℂ)) := by
      funext j
      ring
    rw [h, ih]
    ring

/-- The trace has determinant weight `(n + 1) * (k + n)` and the negative final coefficient. -/
theorem trace_jetConnection (n : ℕ) (k e₂ : ℂ) (b : Fin (n + 1) → ℂ) :
    (jetConnection n k e₂ b).trace =
      ((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n) := by
  have hdiag (i : Fin (n + 1)) : jetConnection n k e₂ b i i =
      (k + 2 * (i.val : ℂ)) * e₂ / 12 +
        if i = Fin.last n then -b (Fin.last n) else 0 := by
    by_cases h : i = Fin.last n <;> simp [jetConnection, h]
  have hlast : (∑ i : Fin (n + 1), if i = Fin.last n then -b (Fin.last n) else 0) =
      -b (Fin.last n) := by simp
  change (∑ i, jetConnection n k e₂ b i i) = _
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, hlast]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_jet_weights]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem sum_det_updateRow_mul {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, (A.updateRow i ((X * A) i)).det) = X.trace * A.det := by
  have hrow (i : Fin n) : (X * A) i = ∑ j, (X i j) • A j := by
    funext t
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  rw [← Finset.sum_mul]
  rfl

/-- The rowwise determinant derivative sum has the exact Serre--Abel coefficient,
including when the determinant vanishes. -/
theorem sum_det_updateRow_jetConnection (n : ℕ) (k e₂ : ℂ)
    (b : Fin (n + 1) → ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∑ i, (A.updateRow i ((jetConnection n k e₂ b * A) i)).det) =
      (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n)) * A.det := by
  rw [sum_det_updateRow_mul, trace_jetConnection]

private def continuousDet (s : ℕ) : (Fin s → ℂ) [⋀^Fin s]→L[ℂ] ℂ :=
  { (Matrix.detRowAlternating : (Fin s → ℂ) [⋀^Fin s]→ₗ[ℂ] ℂ) with
    cont := continuous_id.matrix_det }

/-- Differentiate an actual matrix of jet rows without assuming its determinant is nonzero. -/
private theorem hasDerivAt_det_rows (s : ℕ) (J : ℂ → Matrix (Fin s) (Fin s) ℂ)
    (J' : Matrix (Fin s) (Fin s) ℂ) (z : ℂ)
    (hJ : ∀ i, HasDerivAt (fun t ↦ J t i) (J' i) z) :
    HasDerivAt (fun t ↦ (J t).det)
      (∑ i, ((J z).updateRow i (J' i)).det) z := by
  have hc : HasFDerivAt (𝕜 := ℂ) (fun _ : ℂ ↦ continuousDet s) 0 z :=
    hasFDerivAt_const (𝕜 := ℂ) (continuousDet s) z
  have hd := hc.continuousAlternatingMap_apply (fun i ↦ (hJ i).hasFDerivAt)
  convert hd.hasDerivAt using 1 <;>
    simp [continuousDet, Matrix.det, Matrix.updateRow] <;> rfl

/-- The determinant of actual Serre jet rows satisfies the higher-order Abel equation. -/
theorem hasDerivAt_serreJet_determinant (n : ℕ) (k e₂ : ℂ)
    (b : Fin (n + 1) → ℂ) (J : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ)
    (hJ : ∀ i, HasDerivAt (fun t ↦ J t i) ((jetConnection n k e₂ b * J z) i) z) :
    HasDerivAt (fun t ↦ (J t).det)
      ((((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n)) * (J z).det) z := by
  rw [← sum_det_updateRow_jetConnection]
  exact hasDerivAt_det_rows (n + 1) J (jetConnection n k e₂ b * J z) z hJ

/-- Retain the normalization constant of the actual scalar derivative operator. -/
theorem hasDerivAt_normalized_serreJet_determinant (n : ℕ) (k e₂ c : ℂ)
    (b : Fin (n + 1) → ℂ) (J : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ)
    (hJ : ∀ i, HasDerivAt (fun t ↦ J t i) (c • ((jetConnection n k e₂ b * J z) i)) z) :
    HasDerivAt (fun t ↦ (J t).det)
      (c * ((((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n)) * (J z).det)) z := by
  have hd := hasDerivAt_det_rows (n + 1) J
    (fun i ↦ c • ((jetConnection n k e₂ b * J z) i)) z hJ
  simpa only [Matrix.det_updateRow_smul, ← Finset.mul_sum,
    sum_det_updateRow_jetConnection] using hd

/-- The normalized derivative has the exact changing-weight Serre--Abel coefficient. -/
theorem normalized_deriv_serreJet_determinant (n : ℕ) (k e₂ c : ℂ) (hc : c ≠ 0)
    (b : Fin (n + 1) → ℂ) (J : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : ℂ)
    (hJ : ∀ i, HasDerivAt (fun t ↦ J t i) (c • ((jetConnection n k e₂ b * J z) i)) z) :
    c⁻¹ * deriv (fun t ↦ (J t).det) z =
      (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n)) * (J z).det := by
  rw [(hasDerivAt_normalized_serreJet_determinant n k e₂ c b J z hJ).deriv,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The higher-order Serre--Abel equation for the separate actual covariant rows
and their monic equation, with the classical normalization `D=(2πi)⁻¹ deriv`. -/
theorem normalized_deriv_covariantRows (n : ℕ) (k e₂ : ℂ)
    (b : Fin (n + 1) → ℂ) (rows : ℂ → Fin (n + 2) → Fin (n + 1) → ℂ) (z : ℂ)
    (hmonic : rows z (Fin.last (n + 1)) + ∑ j, b j • rows z j.castSucc = 0)
    (hrows : ∀ i : Fin (n + 1), HasDerivAt (fun t ↦ rows t i.castSucc)
      ((2 * (Real.pi : ℂ) * Complex.I) •
        (rows z i.succ + ((k + 2 * (i.val : ℂ)) * e₂ / 12) • rows z i.castSucc)) z) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun t ↦ Matrix.det (fun i : Fin (n + 1) ↦ rows t i.castSucc)) z =
      (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ / 12 - b (Fin.last n)) *
        Matrix.det (fun i : Fin (n + 1) ↦ rows z i.castSucc) := by
  have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply normalized_deriv_serreJet_determinant n k e₂
    (2 * (Real.pi : ℂ) * Complex.I) hc b
    (fun t ↦ Matrix.of (fun i ↦ rows t i.castSucc)) z
  intro i
  rw [jetConnection_mul_covariantRows n k e₂ b (rows z) hmonic i]
  exact hrows i

/-- An actual primitive gives the normalized exponential formula for a scalar Abel
equation on an open connected domain. No simply-connected hypothesis is needed once
the primitive has been supplied. -/
private theorem eq_initial_mul_exp_of_primitive {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (W A P : ℂ → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hW : ∀ z ∈ U, HasDerivAt W (A z * W z) z)
    (hP : ∀ z ∈ U, HasDerivAt P (A z) z) {z : ℂ} (hz : z ∈ U) :
    W z = W z₀ * Complex.exp (P z - P z₀) := by
  let g : ℂ → ℂ := fun t ↦ W t * Complex.exp (P z₀ - P t)
  have hg (t : ℂ) (ht : t ∈ U) : HasDerivAt g 0 t := by
    change HasDerivAt (fun u ↦ W u * Complex.exp (P z₀ - P u)) 0 t
    convert (hW t ht).mul (((hP t ht).const_sub (P z₀)).cexp) using 1
    · ring
  have hd : DifferentiableOn ℂ g U :=
    fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv g) 0 := fun t ht ↦ (hg t ht).deriv
  have hconstant : W z * Complex.exp (P z₀ - P z) = W z₀ := by
    simpa [g] using hU.is_const_of_deriv_eq_zero hUc hd hzero hz hz₀
  have hexp : Complex.exp (P z₀ - P z) * Complex.exp (P z - P z₀) = 1 := by
    rw [← Complex.exp_add]
    have h : P z₀ - P z + (P z - P z₀) = 0 := by ring
    rw [h, Complex.exp_zero]
  calc
    W z = (W z * Complex.exp (P z₀ - P z)) * Complex.exp (P z - P z₀) := by
      rw [mul_assoc, hexp, mul_one]
    _ = W z₀ * Complex.exp (P z - P z₀) := by rw [hconstant]

/-- A nonzero initial determinant stays nonzero throughout the domain of its actual
primitive, including the zero-primitive normalization. -/
private theorem ne_zero_of_initial_ne_zero_of_primitive {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (W A P : ℂ → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hW : ∀ z ∈ U, HasDerivAt W (A z * W z) z)
    (hP : ∀ z ∈ U, HasDerivAt P (A z) z) (hW₀ : W z₀ ≠ 0)
    {z : ℂ} (hz : z ∈ U) : W z ≠ 0 := by
  rw [eq_initial_mul_exp_of_primitive hU hUc W A P z₀ hz₀ hW hP hz]
  exact mul_ne_zero hW₀ (Complex.exp_ne_zero _)

/-- The actual jet determinant has the exponential formula for a primitive of its
changing-weight Serre--Abel coefficient, normalized at the given initial point. -/
theorem serreJet_determinant_eq_initial_mul_exp {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (n : ℕ) (k c : ℂ) (e₂ : ℂ → ℂ)
    (b : ℂ → Fin (n + 1) → ℂ) (J : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (P : ℂ → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hJ : ∀ z ∈ U, ∀ i, HasDerivAt (fun t ↦ J t i)
      (c • ((jetConnection n k (e₂ z) (b z) * J z) i)) z)
    (hP : ∀ z ∈ U, HasDerivAt P
      (c * (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ z / 12 - b z (Fin.last n))) z)
    {z : ℂ} (hz : z ∈ U) :
    (J z).det = (J z₀).det * Complex.exp (P z - P z₀) := by
  exact eq_initial_mul_exp_of_primitive hU hUc (fun t ↦ (J t).det)
    (fun t ↦ c * (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ t / 12 - b t (Fin.last n)))
    P z₀ hz₀ (fun t ht ↦ by simpa only [mul_assoc] using
      hasDerivAt_normalized_serreJet_determinant n k (e₂ t) c (b t) J t (hJ t ht)) hP hz

/-- A nonzero initial Serre-jet determinant stays nonzero on the whole connected
holomorphic domain. This uses the native linear-system uniqueness theorem and does
not assume a global primitive or assume the desired nonvanishing. -/
theorem serreJet_determinant_ne_zero {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (n : ℕ) (k c : ℂ) (e₂ : ℂ → ℂ)
    (b : ℂ → Fin (n + 1) → ℂ) (J : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (he₂ : DifferentiableOn ℂ e₂ U)
    (hb : DifferentiableOn ℂ (fun t ↦ b t (Fin.last n)) U)
    (hJ : ∀ z ∈ U, ∀ i, HasDerivAt (fun t ↦ J t i)
      (c • ((jetConnection n k (e₂ z) (b z) * J z) i)) z)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hW₀ : (J z₀).det ≠ 0)
    {z : ℂ} (hz : z ∈ U) : (J z).det ≠ 0 := by
  let W : ℂ → ℂ := fun t ↦ (J t).det
  let A : ℂ → ℂ := fun t ↦
    c * (((n + 1 : ℕ) : ℂ) * (k + n) * e₂ t / 12 - b t (Fin.last n))
  have hW (t : ℂ) (ht : t ∈ U) : HasDerivAt W (A t * W t) t := by
    simpa only [W, A, mul_assoc] using
      hasDerivAt_normalized_serreJet_determinant n k (e₂ t) c (b t) J t (hJ t ht)
  have hWd : DifferentiableOn ℂ W U :=
    fun t ht ↦ (hW t ht).differentiableAt.differentiableWithinAt
  have hAd : DifferentiableOn ℂ A U :=
    (differentiableOn_const c).mul
      (((differentiableOn_const (((n + 1 : ℕ) : ℂ) * (k + n))).mul he₂).div_const 12 |>.sub hb)
  intro hzero
  have hA : AnalyticAt ℂ
      (fun t ↦ A t • ContinuousLinearMap.id ℂ ℂ) z :=
    (hAd.analyticOnNhd hU z hz).smul analyticAt_const
  have hodeW : ∀ᶠ t in 𝓝 z,
      HasDerivAt W ((A t • ContinuousLinearMap.id ℂ ℂ) (W t) + 0) t := by
    have hmem : ∀ᶠ t in 𝓝 z, t ∈ U := hU.mem_nhds hz
    exact hmem.mono fun t ht ↦ by simpa [smul_eq_mul] using hW t ht
  have hodeZero : ∀ᶠ t in 𝓝 z,
      HasDerivAt (fun _ : ℂ ↦ (0 : ℂ))
        ((A t • ContinuousLinearMap.id ℂ ℂ) 0 + 0) t :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_const t (0 : ℂ)
  have heq := TauCeti.eqOn_of_hasDerivAt_clm_apply_add hU hUc hz hA hWd
    (differentiableOn_const (0 : ℂ)) hodeW hodeZero hzero
  exact hW₀ (heq hz₀)

private theorem prod_integer_jet_weights (n : ℕ) (k : ℤ) (q : ℂ) (hq : q ≠ 0) :
    (∏ i : Fin n, q ^ (k + 2 * (i.val : ℤ))) = q ^ ((n : ℤ) * (k + n - 1)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    have h : (fun i : Fin n ↦ q ^ (k + 2 * ((i.val : ℤ) + 1))) =
        (fun i : Fin n ↦ q ^ ((k + 2) + 2 * (i.val : ℤ))) := by
      funext i
      congr 1
      ring
    rw [h, ih, ← zpow_add₀ hq]
    congr 1
    ring

/-- Actual covariance of the changing-weight jet rows gives determinant weight
`(n + 1) * (k + n)` and the determinant of the representation matrix. -/
theorem det_serreJet_covariance (n : ℕ) (k : ℤ) (q : ℂ) (hq : q ≠ 0)
    (J Jγ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hJ : Jγ = Matrix.diagonal (fun i ↦ q ^ (k + 2 * (i.val : ℤ))) * J * R) :
    Jγ.det = q ^ (((n + 1 : ℕ) : ℤ) * (k + n)) * R.det * J.det := by
  rw [hJ, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    prod_integer_jet_weights (n + 1) k q hq]
  have h : ((n + 1 : ℕ) : ℤ) * (k + ((n + 1 : ℕ) : ℤ) - 1) =
      ((n + 1 : ℕ) : ℤ) * (k + n) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [h]
  ring

end TauCeti.ModularCovariant
