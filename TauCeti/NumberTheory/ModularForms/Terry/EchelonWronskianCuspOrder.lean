/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.ActualMultiplier
public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.AnalyticClosure
public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.GlobalBlockEchelon

/-!
# Exact cusp order of an echelon Wronskian

This file joins the coefficient-echelon/Serre–Vandermonde calculation to the actual determinant
of holomorphic functions with finite principal parts.  The hypotheses identify the row-reduced
formal Serre matrix with the Laurent expansions of the actual entries.  The exact order and
leading coefficient are then conclusions, while native Taylor convergence supplies the genuine
function expansion.
-/

public noncomputable section

open Finset Function Matrix ModularForm
open UpperHalfPlane
open scoped Manifold

namespace TauCeti.EchelonWronskian

/-- Repackage an integer-indexed finite-principal-part coefficient sequence as the residual
power series starting at a chosen lower bound. -/
@[expose]
public def coefficientPowerSeries (a : ℤ → ℂ) (lower : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ a (lower + m)

@[simp]
theorem coeff_coefficientPowerSeries (a : ℤ → ℂ) (lower : ℤ) (m : ℕ) :
    (coefficientPowerSeries a lower).coeff m = a (lower + m) := by
  simp [coefficientPowerSeries]

/-- Removing a finite zero prefix from a shifted expansion increases its integral shift by the
length of that prefix and leaves the represented function unchanged. -/
theorem shiftedExpansion_coefficientPowerSeries_natAdd (width alpha : ℂ)
    (a : ℤ → ℂ) (lower : ℤ) (d : ℕ)
    (hzero : ∀ r < d, a (lower + r) = 0)
    (hsum : ∀ τ : ℍ, Summable fun r ↦
      shiftedExponentialTerm width alpha (fun k ↦ a (lower + k)) r τ) :
    shiftedExpansion width alpha (coefficientPowerSeries a lower) =
      shiftedExpansion width (alpha + d) (coefficientPowerSeries a (lower + d)) := by
  funext τ
  rw [shiftedExpansion, shiftedExpansion]
  simp_rw [coeff_coefficientPowerSeries]
  rw [← (hsum τ).sum_add_tsum_nat_add d]
  have hprefix : ∑ r ∈ Finset.range d,
      shiftedExponentialTerm width alpha (fun k ↦ a (lower + k)) r τ = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [shiftedExponentialTerm, hzero r (Finset.mem_range.mp hr)]
  rw [hprefix, zero_add]
  apply tsum_congr
  intro r
  simp only [shiftedExponentialTerm]
  rw [show a (lower + ↑(r + d)) = a (lower + ↑d + ↑r) by
    congr 1
    push_cast
    ring_nf]
  congr 1
  push_cast
  ring_nf

/-- Integer-indexed form of `shiftedExpansion_coefficientPowerSeries_natAdd`, used at the
echelon pivot produced from an a priori lower bound. -/
theorem shiftedExpansion_coefficientPowerSeries_of_le (width alpha : ℂ)
    (a : ℤ → ℂ) (lower p : ℤ) (hle : lower ≤ p)
    (hzero : ∀ k < p, a k = 0)
    (hsum : ∀ τ : ℍ, Summable fun r ↦
      shiftedExponentialTerm width alpha (fun k ↦ a (lower + k)) r τ) :
    shiftedExpansion width alpha (coefficientPowerSeries a lower) =
      shiftedExpansion width (alpha + ((p - lower : ℤ) : ℂ))
        (coefficientPowerSeries a p) := by
  let d := (p - lower).toNat
  have hd : (d : ℤ) = p - lower := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  have hzero' : ∀ r < d, a (lower + r) = 0 := by
    intro r hr
    apply hzero
    omega
  have h := shiftedExpansion_coefficientPowerSeries_natAdd width alpha a lower d hzero' hsum
  have hdC : (d : ℂ) = ((p - lower : ℤ) : ℂ) := by exact_mod_cast hd
  have hlower : lower + (d : ℤ) = p := by omega
  simpa [hdC, hlower] using h

/-- A finite linear combination supported in one equal-shift block is represented by the
same linear combination of its coefficient sequences.  This is the analytic bridge from the
original supplied component expansions to coefficient uniqueness and row reduction. -/
theorem sum_smul_originalExpansion_eq {β : Type*} [DecidableEq β]
    {m : β → ℕ} {n : ℕ} (e : Fin n ≃ (Σ b, Fin (m b)))
    (a : Fin n → ℤ → ℂ) (shift : β → ℂ) (lower : β → ℤ)
    (width : ℂ) (f : Fin n → ℍ → ℂ)
    (hf : ∀ i, f i = shiftedExpansion width ((lower (e i).1 : ℂ) + shift (e i).1)
      (coefficientPowerSeries (a i) (lower (e i).1)))
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (x : Fin n → ℂ) (b : β) (hx : ∀ j, (e j).1 ≠ b → x j = 0) :
    ∑ j, x j • f j = shiftedExpansion width ((lower b : ℂ) + shift b)
      (coefficientPowerSeries (fun k ↦ coefficientEval a k x) (lower b)) := by
  funext τ
  have hs (j : Fin n) : Summable fun r ↦ x j *
      shiftedExponentialTerm width ((lower (e j).1 : ℂ) + shift (e j).1)
        (fun k ↦ a j (lower (e j).1 + k)) r τ :=
    (hnorm j τ τ.im_pos).of_norm.mul_left (x j)
  calc
    (∑ j, x j • f j) τ = ∑ j, x j * shiftedExpansion width
        ((lower (e j).1 : ℂ) + shift (e j).1)
          (coefficientPowerSeries (a j) (lower (e j).1)) τ := by
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, hf j]
    _ = ∑ j, ∑' r, x j * shiftedExponentialTerm width
        ((lower (e j).1 : ℂ) + shift (e j).1)
          (fun k ↦ a j (lower (e j).1 + k)) r τ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [shiftedExpansion]
      simp_rw [coeff_coefficientPowerSeries]
      rw [← (hnorm j τ τ.im_pos).of_norm.tsum_mul_left]
    _ = ∑' r, ∑ j, x j * shiftedExponentialTerm width
        ((lower (e j).1 : ℂ) + shift (e j).1)
          (fun k ↦ a j (lower (e j).1 + k)) r τ := by
      rw [Summable.tsum_finsetSum]
      exact fun j _ ↦ hs j
    _ = shiftedExpansion width ((lower b : ℂ) + shift b)
        (coefficientPowerSeries (fun k ↦ coefficientEval a k x) (lower b)) τ := by
      rw [shiftedExpansion]
      apply tsum_congr
      intro r
      simp only [coeff_coefficientPowerSeries, shiftedExponentialTerm,
        coefficientEval_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (e j).1 = b
      · simp [hj, mul_assoc]
      · simp [hx j hj]

/-- A block-supported constant row change preserves absolute convergence of the original
equal-shift expansions. -/
theorem summable_transformCoefficients_shiftedExponentialTerm {β : Type*}
    [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hblock : ∀ i j, (e i).1 ≠ (e j).1 → U i j = 0)
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (i : Fin n) (z : ℍ) : Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ transformCoefficients U a i (lower (e i).1 + k)) r z‖ := by
  classical
  have hs (j : Fin n) : Summable fun r ↦ ‖U i j *
      shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a j (lower (e i).1 + k)) r z‖ := by
    by_cases hij : (e i).1 = (e j).1
    · simpa [hij, norm_mul] using (hnorm j z z.im_pos).mul_left ‖U i j‖
    · simp [hblock i j hij]
  have htotal (s : Finset (Fin n)) : Summable fun r ↦ ∑ j ∈ s, ‖U i j *
      shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a j (lower (e i).1 + k)) r z‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simpa [Finset.sum_insert hj] using (hs j).add ih
  have hall : Summable fun r ↦ ∑ j, ‖U i j *
      shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a j (lower (e i).1 + k)) r z‖ := by
    simpa using htotal Finset.univ
  apply Summable.of_norm_bounded hall
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [show shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
      (fun k ↦ transformCoefficients U a i (lower (e i).1 + k)) r z =
      ∑ j, U i j * shiftedExponentialTerm width
        ((lower (e i).1 : ℂ) + shift (e i).1)
          (fun k ↦ a j (lower (e i).1 + k)) r z by
    simp only [shiftedExponentialTerm, transformCoefficients, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  exact norm_sum_le _ _

/-- After the finite zero prefix removed by echelonization, the residual shifted expansion is
still absolutely convergent. -/
theorem summable_echelonResidualSeries_shiftedExponentialTerm {β : Type*}
    [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℤ)
    (hp : ∀ i, lower (e i).1 ≤ p i)
    (hblock : ∀ i j, (e i).1 ≠ (e j).1 → U i j = 0)
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (i : Fin n) (z : ℍ) : Summable fun r ↦
      ‖shiftedExponentialTerm width ((p i : ℂ) + shift (e i).1)
        (fun k ↦ (echelonResidualSeries U a p i).coeff k) r z‖ := by
  let d := (p i - lower (e i).1).toNat
  have hd : (d : ℤ) = p i - lower (e i).1 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hp i))
  have hbase := summable_transformCoefficients_shiftedExponentialTerm
    e a shift lower width U hblock hnorm i z
  have htail := (summable_nat_add_iff d).mpr hbase
  apply htail.congr
  intro r
  congr 1
  simp only [shiftedExponentialTerm, echelonResidualSeries, PowerSeries.coeff_mk]
  have hpivot : lower (e i).1 + (d : ℤ) = p i := by omega
  rw [show lower (e i).1 + (↑(r + d) : ℤ) = p i + (r : ℤ) by omega]
  congr 2
  rw [← hpivot]
  push_cast
  ring

/-- The row relation needed by the analytic Wronskian is a consequence of the original
expansions, block support, and the echelon zero conditions. -/
theorem rowChange_eq_shiftedExpansion_echelonResidualSeries {β : Type*}
    [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width : ℂ) (f : Fin n → ℍ → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℤ)
    (hf : ∀ i, f i = shiftedExpansion width ((lower (e i).1 : ℂ) + shift (e i).1)
      (coefficientPowerSeries (a i) (lower (e i).1)))
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (hp : ∀ i, lower (e i).1 ≤ p i)
    (hzero : ∀ i k, k < p i → transformCoefficients U a i k = 0)
    (hblock : ∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) :
    rowChange U f = fun i ↦ shiftedExpansion width ((p i : ℂ) + shift (e i).1)
      (echelonResidualSeries U a p i) := by
  funext i
  have hsupport : ∀ j, (e j).1 ≠ (e i).1 → U i j = 0 := by
    intro j hji
    exact hblock i j hji.symm
  rw [rowChange]
  rw [sum_smul_originalExpansion_eq e a shift lower width f hf hnorm
    (fun j ↦ U i j) (e i).1 hsupport]
  have hcoeff : coefficientPowerSeries (fun k ↦ coefficientEval a k (fun j ↦ U i j))
      (lower (e i).1) = coefficientPowerSeries (transformCoefficients U a i)
        (lower (e i).1) := by
    ext r
    rfl
  rw [hcoeff]
  have hsum : ∀ τ : ℍ, Summable fun r ↦ shiftedExponentialTerm width
      ((lower (e i).1 : ℂ) + shift (e i).1)
      (fun k ↦ transformCoefficients U a i (lower (e i).1 + k)) r τ :=
    fun τ ↦ summable_transformCoefficients_shiftedExponentialTerm
      e a shift lower width U hblock hnorm i τ |>.of_norm
  have h := shiftedExpansion_coefficientPowerSeries_of_le width
    ((lower (e i).1 : ℂ) + shift (e i).1) (transformCoefficients U a i)
    (lower (e i).1) (p i) (hp i) (hzero i) hsum
  have hres : coefficientPowerSeries (transformCoefficients U a i) (p i) =
      echelonResidualSeries U a p i := by
    ext r
    rfl
  rw [hres] at h
  rw [h]
  apply congrArg (fun alpha : ℂ ↦
    shiftedExpansion width alpha (echelonResidualSeries U a p i))
  push_cast
  ring_nf

/-- Linear independence of the actual functions forces coefficient uniqueness inside every
equal-shift block.  Thus the echelon construction needs no independent coefficient-separation
hypothesis once the original convergent expansions are supplied. -/
theorem equalShift_coefficient_unique_of_linearIndependent {β : Type*}
    [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width : ℂ) (f : Fin n → ℍ → ℂ)
    (hf : ∀ i, f i = shiftedExpansion width ((lower (e i).1 : ℂ) + shift (e i).1)
      (coefficientPowerSeries (a i) (lower (e i).1)))
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (hlin : LinearIndependent ℂ f) :
    ∀ b (x : Fin (m b) → ℂ),
      (∀ k, coefficientEval (fun i t ↦ a (e.symm ⟨b, i⟩) t) k x = 0) → x = 0 := by
  classical
  intro b x hx
  let y : Fin n → ℂ := ∑ i, x i • Pi.single (e.symm ⟨b, i⟩) 1
  have hy_support : ∀ j, (e j).1 ≠ b → y j = 0 := by
    intro j hj
    simp only [y, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hne : e.symm ⟨b, i⟩ ≠ j := by
      intro hij
      apply hj
      have := congrArg (fun s ↦ s.1) (congrArg e hij)
      simpa using this.symm
    simp [hne.symm]
  have hy_coeff : ∀ k, coefficientEval a k y = 0 := by
    intro k
    simp only [y, map_sum, map_smul]
    rw [← hx k, coefficientEval_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [coefficientEval, Pi.single_apply]
  have hy_sum : ∑ j, y j • f j = 0 := by
    rw [sum_smul_originalExpansion_eq e a shift lower width f hf hnorm y b hy_support]
    funext τ
    rw [shiftedExpansion]
    simp [shiftedExponentialTerm, hy_coeff]
  have hy_zero : y = 0 := by
    funext j
    exact Fintype.linearIndependent_iffₛ.mp hlin y 0 (by simpa using hy_sum) j
  funext i
  have hi := congrFun hy_zero (e.symm ⟨b, i⟩)
  simpa [y, Pi.single_apply] using hi

/-- Starting from coefficient uniqueness in every equal-shift block, construct the global
echelon basis and prove the exact Serre–Vandermonde order and leading coefficient.  In
particular, neither the finite separating windows nor nonvanishing of the determinant's expected
leading coefficient are hypotheses. -/
theorem exists_exact_formalSerreWronskian_of_equalShift_unique {β : Type*}
    [Fintype β] [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width weight : ℂ) (E : PowerSeries ℂ)
    (hbelow : ∀ i k, k < lower (e i).1 → a i k = 0)
    (hsep : ∀ b (x : Fin (m b) → ℂ),
      (∀ k, coefficientEval (fun i t ↦ a (e.symm ⟨b, i⟩) t) k x = 0) → x = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ ↦ (z : ℂ)))
    (hwidth : width ≠ 0) (hE : E.constantCoeff = 1) :
    ∃ (upper : β → ℤ) (p : Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ i, lower (e i).1 ≤ p i ∧ p i ≤ upper (e i).1) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) ∧
      Function.Injective (fun i ↦ (p i : ℂ) + shift (e i).1) ∧
      (shiftedLaurentMatrix p (formalSerreMatrix width weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E (echelonResidualSeries U a p))).det.order =
          ∑ i, p i ∧
      (shiftedLaurentMatrix p (formalSerreMatrix width weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E (echelonResidualSeries U a p))).det.coeff
          (∑ i, p i) =
        width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i,
            (((p j : ℂ) + shift (e j).1) - ((p i : ℂ) + shift (e i).1)) := by
  classical
  obtain ⟨upper, p, U, c, hp, hU, hlead, hc, hzero, hblock, halpha⟩ :=
    exists_reindexed_equalShift_echelon_of_unique e a shift lower hbelow hsep hdiff
  let alpha : Fin n → ℂ := fun i ↦ (p i : ℂ) + shift (e i).1
  let B : Fin n → PowerSeries ℂ := echelonResidualSeries U a p
  have hleading : ∀ i j, (formalSerreMatrix width weight alpha E B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width) := by
    intro i j
    rw [constantCoeff_formalSerreMatrix width weight alpha E B hE i j]
    rw [show (B i).constantCoeff = c i by
      change (echelonResidualSeries U a p i).constantCoeff = c i
      rw [constantCoeff_echelonResidualSeries]
      exact (hlead i).symm]
  have hexact := exact_det_shiftedLaurentMatrix_of_serreLeading p
    (formalSerreMatrix width weight alpha E B) width weight alpha c hleading hwidth halpha hc
  refine ⟨upper, p, U, c, hp, hU, hlead, hc, hzero, hblock, halpha, ?_, ?_⟩
  · simpa [alpha, B] using hexact.1
  · simpa [alpha, B] using hexact.2

/-- The same exact formal endpoint starting from the actual independent functions and their
normally convergent expansions.  The coefficient-uniqueness premise is derived, not assumed. -/
theorem exists_exact_formalSerreWronskian_of_linearIndependent {β : Type*}
    [Fintype β] [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (width weight : ℂ) (E : PowerSeries ℂ)
    (f : Fin n → ℍ → ℂ)
    (hf : ∀ i, f i = shiftedExpansion width
      ((lower (e i).1 : ℂ) + shift (e i).1)
      (coefficientPowerSeries (a i) (lower (e i).1)))
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (hlin : LinearIndependent ℂ f)
    (hbelow : ∀ i k, k < lower (e i).1 → a i k = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ ↦ (z : ℂ)))
    (hwidth : width ≠ 0) (hE : E.constantCoeff = 1) :
    ∃ (upper : β → ℤ) (p : Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ i, lower (e i).1 ≤ p i ∧ p i ≤ upper (e i).1) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) ∧
      Function.Injective (fun i ↦ (p i : ℂ) + shift (e i).1) ∧
      (shiftedLaurentMatrix p (formalSerreMatrix width weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E (echelonResidualSeries U a p))).det.order =
          ∑ i, p i ∧
      (shiftedLaurentMatrix p (formalSerreMatrix width weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E (echelonResidualSeries U a p))).det.coeff
          (∑ i, p i) =
        width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i,
            (((p j : ℂ) + shift (e j).1) - ((p i : ℂ) + shift (e i).1)) := by
  apply exists_exact_formalSerreWronskian_of_equalShift_unique e a shift lower width weight E
    hbelow (equalShift_coefficient_unique_of_linearIndependent
      e a shift lower width f hf hnorm hlin) hdiff hwidth hE

/-- Full source-to-endpoint theorem: actual independent functions and their normal expansions
produce the echelon basis, the exact formal order, and the expansion of the original actual
Serre Wronskian.  The row relation and all algebraic echelon data are conclusions. -/
theorem exists_actual_serreWronskian_of_linearIndependent {β : Type*}
    [Fintype β] [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ) (w : ℝ) (hw : 0 < w)
    (weight : ℂ) (E : PowerSeries ℂ)
    (f : Fin n → ℍ → ℂ)
    (hf : ∀ i, f i = shiftedExpansion (w : ℂ)
      ((lower (e i).1 : ℂ) + shift (e i).1)
      (coefficientPowerSeries (a i) (lower (e i).1)))
    (hnorm : ∀ i z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm (w : ℂ) ((lower (e i).1 : ℂ) + shift (e i).1)
        (fun k ↦ a i (lower (e i).1 + k)) r z‖)
    (hlin : LinearIndependent ℂ f) (hMDiff : ∀ i, MDiff (f i))
    (hbelow : ∀ i k, k < lower (e i).1 → a i k = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ ↦ (z : ℂ)))
    (hE2 : ∀ τ, EisensteinSeries.E2 τ = shiftedExpansion (w : ℂ) 0 E τ)
    (hEconv : ∀ z ∈ upperHalfPlaneSet, Summable fun r ↦
      ‖shiftedExponentialTerm (w : ℂ) 0 (fun k ↦ E.coeff k) r z‖)
    (hEconst : E.constantCoeff = 1) :
    ∃ (upper : β → ℤ) (p : Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ i, lower (e i).1 ≤ p i ∧ p i ≤ upper (e i).1) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧ (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) ∧
      Function.Injective (fun i ↦ (p i : ℂ) + shift (e i).1) ∧
      rowChange U f = (fun i ↦ shiftedExpansion (w : ℂ)
        ((p i : ℂ) + shift (e i).1) (echelonResidualSeries U a p i)) ∧
      (∀ τ, serreWronskian weight f τ = U.det⁻¹ *
        (shiftExponential (w : ℂ) (∑ i, ((p i : ℂ) + shift (e i).1)) τ *
          ∑' r, powerSeriesTerm (formalSerreMatrix (w : ℂ) weight
            (fun i ↦ (p i : ℂ) + shift (e i).1) E
              (echelonResidualSeries U a p)).det
            (complexCuspParameter (w : ℂ) τ) r)) ∧
      (shiftedLaurentMatrix p (formalSerreMatrix (w : ℂ) weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E
          (echelonResidualSeries U a p))).det.order = ∑ i, p i ∧
      (shiftedLaurentMatrix p (formalSerreMatrix (w : ℂ) weight
        (fun i ↦ (p i : ℂ) + shift (e i).1) E
          (echelonResidualSeries U a p))).det.coeff (∑ i, p i) =
        (w : ℂ)⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i,
            (((p j : ℂ) + shift (e j).1) - ((p i : ℂ) + shift (e i).1)) := by
  classical
  let width : ℂ := w
  have hwidth : width ≠ 0 := by
    dsimp [width]
    exact_mod_cast ne_of_gt hw
  obtain ⟨upper, p, U, c, hp, hU, hlead, hc, hzero, hblock, halpha,
      horder, hcoeff⟩ := exists_exact_formalSerreWronskian_of_linearIndependent
    e a shift lower width weight E f hf hnorm hlin hbelow hdiff hwidth hEconst
  let alpha : Fin n → ℂ := fun i ↦ (p i : ℂ) + shift (e i).1
  let B : Fin n → PowerSeries ℂ := echelonResidualSeries U a p
  have hrow := rowChange_eq_shiftedExpansion_echelonResidualSeries
    e a shift lower width f U p hf hnorm (fun i ↦ (hp i).1) hzero hblock
  have hBbase (i : Fin n) (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : Summable fun r ↦
      ‖shiftedExponentialTerm width (alpha i) (fun k ↦ (B i).coeff k) r z‖ := by
    let τ : ℍ := ⟨z, hz⟩
    simpa [width, alpha, B, τ] using
      (summable_echelonResidualSeries_shiftedExponentialTerm
        e a shift lower width U p (fun i ↦ (hp i).1) hblock hnorm i τ)
  have hclosure (i : Fin n) := serreIterate_convergence_of_positive_width
    w hw weight (alpha i) E (B i) hEconv (hBbase i)
  have hBconv : ∀ i j z, z ∈ upperHalfPlaneSet → Summable fun r ↦
      ‖shiftedExponentialTerm width (alpha i)
        (fun k ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff k) r z‖ :=
    fun i j z hz ↦ (hclosure i).1 j z hz
  have hderiv : ∀ i j, SummableLocallyUniformlyOn
      (fun r z ↦ (2 * Real.pi * Complex.I * (((alpha i + r) / width))) *
        shiftedExponentialTerm width (alpha i)
          (fun k ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff k) r z)
      upperHalfPlaneSet := fun i j ↦ (hclosure i).2 j
  have hBconst : ∀ i, (B i).constantCoeff ≠ 0 := by
    intro i
    rw [show (B i).constantCoeff = c i by
      change (echelonResidualSeries U a p i).constantCoeff = c i
      rw [constantCoeff_echelonResidualSeries]
      exact (hlead i).symm]
    exact hc i
  have hanalytic := analytic_and_exact_serreWronskian_shiftedExpansion
    width weight p alpha E B hE2 hEconv hBconv hderiv hEconst hwidth halpha hBconst
  have hrowW : ∀ τ, serreWronskian weight (rowChange U f) τ =
      shiftExponential width (∑ i, alpha i) τ *
        ∑' r, powerSeriesTerm (formalSerreMatrix width weight alpha E B).det
          (complexCuspParameter width τ) r := by
    intro τ
    rw [hrow]
    exact hanalytic.1 τ
  have hchange := serreWronskian_rowChange weight U f hMDiff
  have hactual : ∀ τ, serreWronskian weight f τ = U.det⁻¹ *
      (shiftExponential width (∑ i, alpha i) τ *
        ∑' r, powerSeriesTerm (formalSerreMatrix width weight alpha E B).det
          (complexCuspParameter width τ) r) := by
    intro τ
    have hchangeτ := congrFun hchange τ
    simp only [Pi.smul_apply, smul_eq_mul] at hchangeτ
    calc
      serreWronskian weight f τ = U.det⁻¹ * (U.det * serreWronskian weight f τ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hU, one_mul]
      _ = U.det⁻¹ * serreWronskian weight (rowChange U f) τ := by rw [hchangeτ]
      _ = _ := by rw [hrowW τ]
  refine ⟨upper, p, U, c, hp, hU, hlead, hc, hzero, hblock, halpha, hrow, ?_,
    horder, hcoeff⟩
  simpa [alpha, B] using hactual

/-- Complete analytic/formal endpoint for an actual finite-principal-part Wronskian matrix.
The row relation records the coefficient-echelon construction; it does not assume that the
determinant or its expected leading coefficient is nonzero. -/
theorem exact_functionMatrixDet_of_echelon_serreLeading {n : ℕ} {h : ℝ} (hh : 0 < h)
    (pole : Fin n → ℕ) (F : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (nu : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (U : Matrix (Fin n) (Fin n) ℂ) (width weight : ℂ) (alpha c : Fin n → ℂ)
    (han : ∀ i j, AnalyticAt ℂ (cuspFunction h (rowTwist h pole F i j)) 0)
    (hper : Periodic
      ((functionMatrixDet (rowTwist h pole F)) ∘ UpperHalfPlane.ofComplex) h)
    (hhol : MDiff (functionMatrixDet (rowTwist h pole F)))
    (hbdd : IsBoundedAtImInfty (functionMatrixDet (rowTwist h pole F)))
    (hrow : shiftedLaurentMatrix nu B = constantLaurentMatrix U *
      rowFinitePartLaurentMatrix h pole F)
    (hleading : ∀ i j, (B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width))
    (hU : U.det ≠ 0) (hwidth : width ≠ 0) (halpha : Function.Injective alpha)
    (hc : ∀ i, c i ≠ 0) :
    (rowFinitePartLaurentMatrix h pole F).det.order = ∑ i, nu i ∧
      (rowFinitePartLaurentMatrix h pole F).det.coeff (∑ i, nu i) = U.det⁻¹ *
        (width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) ∧
      qExpansion h (fun τ ↦ Function.Periodic.qParam h τ ^ (∑ i, pole i) *
        functionMatrixDet F τ) =
          (Matrix.of fun i j ↦ qExpansion h (rowTwist h pole F i j)).det ∧
      ∀ τ : ℍ, HasSum (fun m : ℕ ↦
        ((Matrix.of fun i j ↦ qExpansion h (rowTwist h pole F i j)).det).coeff m *
          Function.Periodic.qParam h τ ^ m)
        (Function.Periodic.qParam h τ ^ (∑ i, pole i) * functionMatrixDet F τ) := by
  have hexact := exact_original_of_echelon_serreLeading nu B
    (rowFinitePartLaurentMatrix h pole F) U width weight alpha c hrow hleading hU hwidth
      halpha hc
  refine ⟨hexact.1, hexact.2, qExpansion_rowTwist_det h pole F han, ?_⟩
  exact fun τ ↦ hasSum_rowTwist_det hh pole F han hper hhol hbdd τ

/-- The analytic/formal endpoint specialized to the actual changing-weight Serre Wronskian.
Thus the function in the conclusion is definitionally the determinant of the successive
changing-weight Serre derivatives, rather than an arbitrary matrix determinant. -/
theorem exact_serreWronskian_of_echelon_serreLeading {n : ℕ} {h : ℝ} (hh : 0 < h)
    (pole : Fin n → ℕ) (f : Fin n → ℍ → ℂ)
    (nu : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (U : Matrix (Fin n) (Fin n) ℂ) (width weight : ℂ) (alpha c : Fin n → ℂ)
    (han : ∀ i j, AnalyticAt ℂ
      (cuspFunction h (rowTwist h pole (serreJetMatrix weight f) i j)) 0)
    (hper : Periodic ((functionMatrixDet
      (rowTwist h pole (serreJetMatrix weight f))) ∘ UpperHalfPlane.ofComplex) h)
    (hhol : MDiff (functionMatrixDet (rowTwist h pole (serreJetMatrix weight f))))
    (hbdd : IsBoundedAtImInfty
      (functionMatrixDet (rowTwist h pole (serreJetMatrix weight f))))
    (hrow : shiftedLaurentMatrix nu B = constantLaurentMatrix U *
      rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f))
    (hleading : ∀ i j, (B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width))
    (hU : U.det ≠ 0) (hwidth : width ≠ 0) (halpha : Function.Injective alpha)
    (hc : ∀ i, c i ≠ 0) :
    (rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f)).det.order = ∑ i, nu i ∧
      (rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f)).det.coeff (∑ i, nu i) =
        U.det⁻¹ * (width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) ∧
      qExpansion h (fun τ => Function.Periodic.qParam h τ ^ (∑ i, pole i) *
        serreWronskian weight f τ) =
          (Matrix.of fun i j => qExpansion h
            (rowTwist h pole (serreJetMatrix weight f) i j)).det ∧
      ∀ τ : ℍ, HasSum (fun m : ℕ =>
        ((Matrix.of fun i j => qExpansion h
          (rowTwist h pole (serreJetMatrix weight f) i j)).det).coeff m *
            Function.Periodic.qParam h τ ^ m)
        (Function.Periodic.qParam h τ ^ (∑ i, pole i) * serreWronskian weight f τ) := by
  simpa [serreWronskian] using
    (exact_functionMatrixDet_of_echelon_serreLeading hh pole (serreJetMatrix weight f)
      nu B U width weight alpha c han hper hhol hbdd hrow hleading hU hwidth halpha hc)

/-- Complete actual endpoint when the jet expansions are obtained by formal Serre iteration.
The leading-coefficient identity is now a theorem of `formalSerreMatrix`, rather than a premise. -/
theorem exact_serreWronskian_of_formalSerreMatrix {n : ℕ} {h : ℝ} (hh : 0 < h)
    (pole : Fin n → ℕ) (f : Fin n → ℍ → ℂ) (nu : Fin n → ℤ)
    (E : PowerSeries ℂ) (B₀ : Fin n → PowerSeries ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (width weight : ℂ) (alpha : Fin n → ℂ)
    (han : ∀ i j, AnalyticAt ℂ
      (cuspFunction h (rowTwist h pole (serreJetMatrix weight f) i j)) 0)
    (hper : Periodic ((functionMatrixDet
      (rowTwist h pole (serreJetMatrix weight f))) ∘ UpperHalfPlane.ofComplex) h)
    (hhol : MDiff (functionMatrixDet (rowTwist h pole (serreJetMatrix weight f))))
    (hbdd : IsBoundedAtImInfty
      (functionMatrixDet (rowTwist h pole (serreJetMatrix weight f))))
    (hrow : shiftedLaurentMatrix nu (formalSerreMatrix width weight alpha E B₀) =
      constantLaurentMatrix U *
        rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f))
    (hE : E.constantCoeff = 1) (hU : U.det ≠ 0) (hwidth : width ≠ 0)
    (halpha : Function.Injective alpha) (hc : ∀ i, (B₀ i).constantCoeff ≠ 0) :
    (rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f)).det.order = ∑ i, nu i ∧
      (rowFinitePartLaurentMatrix h pole (serreJetMatrix weight f)).det.coeff (∑ i, nu i) =
        U.det⁻¹ * (width⁻¹ ^ n.choose 2 * (∏ i, (B₀ i).constantCoeff) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) ∧
      qExpansion h (fun τ => Function.Periodic.qParam h τ ^ (∑ i, pole i) *
        serreWronskian weight f τ) =
          (Matrix.of fun i j => qExpansion h
            (rowTwist h pole (serreJetMatrix weight f) i j)).det ∧
      ∀ τ : ℍ, HasSum (fun m : ℕ =>
        ((Matrix.of fun i j => qExpansion h
          (rowTwist h pole (serreJetMatrix weight f) i j)).det).coeff m *
            Function.Periodic.qParam h τ ^ m)
        (Function.Periodic.qParam h τ ^ (∑ i, pole i) * serreWronskian weight f τ) := by
  apply exact_serreWronskian_of_echelon_serreLeading hh pole f nu
    (formalSerreMatrix width weight alpha E B₀) U width weight alpha
    (fun i => (B₀ i).constantCoeff) han hper hhol hbdd hrow
  · exact fun i j => constantCoeff_formalSerreMatrix width weight alpha E B₀ hE i j
  · exact hU
  · exact hwidth
  · exact halpha
  · exact hc

/-- Translating by the cusp width multiplies an actual shifted expansion by the exponential
of its shifted order.  This is derived term by term from the supplied expansion. -/
theorem shiftedExpansion_vadd_width (w : ℝ) (hw : w ≠ 0) (alpha : ℂ)
    (P : PowerSeries ℂ) (τ : ℍ)
    (hP : Summable fun r ↦
      ‖shiftedExponentialTerm (w : ℂ) alpha (fun k ↦ P.coeff k) r τ‖) :
    shiftedExpansion (w : ℂ) alpha P (w +ᵥ τ) =
      Complex.exp ((2 * Real.pi * Complex.I) * alpha) *
        shiftedExpansion (w : ℂ) alpha P τ := by
  simp only [shiftedExpansion]
  rw [← hP.of_norm.tsum_mul_left
    (Complex.exp ((2 * Real.pi * Complex.I) * alpha))]
  apply tsum_congr
  intro r
  simp only [shiftedExponentialTerm, UpperHalfPlane.coe_vadd]
  rw [show 2 * Real.pi * Complex.I * ((alpha + (r : ℂ)) / (w : ℂ)) *
      ((w : ℂ) + (τ : ℂ)) =
      (2 * Real.pi * Complex.I) * alpha +
        (r : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((alpha + (r : ℂ)) / (w : ℂ)) * (τ : ℂ) by
    field_simp [Complex.ofReal_ne_zero.mpr hw]]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I]
  ring

private theorem summable_norm_and_tsum_powerSeriesTerm_pow (P : PowerSeries ℂ) (q : ℂ)
    (hP : Summable fun r ↦ ‖powerSeriesTerm P q r‖) (t : ℕ) :
    Summable (fun r ↦ ‖powerSeriesTerm (P ^ t) q r‖) ∧
      (∑' r, powerSeriesTerm (P ^ t) q r) =
        (∑' r, powerSeriesTerm P q r) ^ t := by
  induction t with
  | zero =>
      have hone : Summable (fun r ↦
          ‖powerSeriesTerm (1 : PowerSeries ℂ) q r‖) := by
        apply summable_of_ne_finset_zero (s := {0})
        intro r hr
        simp only [Finset.mem_singleton] at hr
        simp [powerSeriesTerm, hr]
      refine ⟨by simpa using hone, ?_⟩
      simp [powerSeriesTerm]
  | succ t ih =>
      have hmul := summable_norm_powerSeriesTerm_mul (P ^ t) P q ih.1 hP
      refine ⟨by simpa [pow_succ] using hmul, ?_⟩
      calc
        (∑' r, powerSeriesTerm (P ^ (t + 1)) q r) =
            ∑' r, powerSeriesTerm (P ^ t * P) q r := by rw [pow_succ]
        _ = (∑' r, powerSeriesTerm (P ^ t) q r) *
            ∑' r, powerSeriesTerm P q r :=
          (tsum_powerSeriesTerm_mul (P ^ t) P q ih.1 hP).symm
        _ = (∑' r, powerSeriesTerm P q r) ^ (t + 1) := by rw [ih.2, pow_succ]

/-- The multiplier-killing conclusion for the same actual shifted expansion.  The residual
series, its nonzero constant term, the translation multiplier, and the resulting Laurent series
of `W ^ t` are linked by the expansion, which identifies the exact `q_w` order. -/
theorem exact_order_power_of_actual_shiftedExpansion (w : ℝ) (hw : 0 < w)
    (W : ℍ → ℂ) (P : PowerSeries ℂ) (mu alpha : ℂ) (t : ℕ)
    (hW : W = shiftedExpansion (w : ℂ) alpha P)
    (hconv : ∀ τ : ℍ, Summable fun r ↦
      ‖shiftedExponentialTerm (w : ℂ) alpha (fun k ↦ P.coeff k) r τ‖)
    (hP : P.constantCoeff ≠ 0) (hnonzero : ∃ τ, W τ ≠ 0)
    (hmult : ∀ τ, W (w +ᵥ τ) = mu * W τ) (hkill : mu ^ t = 1) :
    ∃ m : ℤ, ((m : ℂ) = (t : ℂ) * alpha) ∧
      (poweredShiftedLaurentSeries m P t).order = m ∧
      ∀ τ, W τ ^ t = shiftExponential (w : ℂ) (m : ℂ) τ *
        ∑' r, powerSeriesTerm (P ^ t) (complexCuspParameter (w : ℂ) τ) r := by
  have hshift : ∀ τ, W (w +ᵥ τ) =
      Complex.exp ((2 * Real.pi * Complex.I) * alpha) * W τ := by
    intro τ
    rw [hW, shiftedExpansion_vadd_width w (ne_of_gt hw) alpha P τ (hconv τ)]
  have hres (τ : ℍ) : Summable fun r ↦
      ‖powerSeriesTerm P (complexCuspParameter (w : ℂ) τ) r‖ :=
    summable_norm_powerSeriesTerm_of_shifted (w : ℂ) alpha P τ (hconv τ)
  obtain ⟨m, hm⟩ := multiplier_killing_power_integral_of_actual_multiplier
    W (fun τ ↦ w +ᵥ τ) mu alpha t hnonzero hmult hshift hkill
  refine ⟨m, ?_, order_poweredShiftedLaurentSeries m P t hP, ?_⟩
  · exact hm
  · intro τ
    rw [hW, shiftedExpansion_eq_shift_mul_tsum (w : ℂ) alpha P τ (hres τ)]
    rw [mul_pow, (summable_norm_and_tsum_powerSeriesTerm_pow P
      (complexCuspParameter (w : ℂ) τ) (hres τ) t).2]
    congr 1
    simp only [shiftExponential, ← Complex.exp_natCast_mul]
    congr 1
    calc
      (t : ℂ) * (2 * Real.pi * Complex.I / (w : ℂ) * (τ : ℂ) * alpha) =
          2 * Real.pi * Complex.I / (w : ℂ) * (τ : ℂ) * ((t : ℂ) * alpha) := by ring
      _ = 2 * Real.pi * Complex.I / (w : ℂ) * (τ : ℂ) * (m : ℂ) := by rw [← hm]

/-- Width-one ordinary cusp order, justified by an independently supplied period-one law for
the actual power `W ^ t`.  Unlike the finite-index multiplier result, this theorem uses that
actual period law and derives its exponential comparison from the same shifted expansion. -/
theorem exact_ordinary_order_power_of_actual_period_one
    (W : ℍ → ℂ) (P : PowerSeries ℂ) (alpha : ℂ) (t : ℕ)
    (hW : W = shiftedExpansion (1 : ℂ) alpha P)
    (hconv : ∀ τ : ℍ, Summable fun r ↦
      ‖shiftedExponentialTerm (1 : ℂ) alpha (fun k ↦ P.coeff k) r τ‖)
    (hP : P.constantCoeff ≠ 0) (hnonzero : ∃ τ, W τ ≠ 0)
    (hperiod : ∀ τ, W ((1 : ℝ) +ᵥ τ) ^ t = W τ ^ t) :
    ∃ m : ℤ, ((m : ℂ) = (t : ℂ) * alpha) ∧
      (poweredShiftedLaurentSeries m P t).order = m ∧
      ∀ τ, W τ ^ t = shiftExponential (1 : ℂ) (m : ℂ) τ *
        ∑' r, powerSeriesTerm (P ^ t) (complexCuspParameter (1 : ℂ) τ) r := by
  have hshiftW : ∀ τ, W ((1 : ℝ) +ᵥ τ) =
      Complex.exp ((2 * Real.pi * Complex.I) * alpha) * W τ := by
    intro τ
    rw [hW]
    simpa using
      shiftedExpansion_vadd_width (1 : ℝ) one_ne_zero alpha P τ (hconv τ)
  have hshift : ∀ τ, W ((1 : ℝ) +ᵥ τ) ^ t =
      Complex.exp ((2 * Real.pi * Complex.I) * ((t : ℂ) * alpha)) * W τ ^ t := by
    intro τ
    rw [hshiftW, mul_pow, ← Complex.exp_natCast_mul]
    congr 2
    ring
  have hnonzeroPower : ∃ τ, W τ ^ t ≠ 0 := by
    obtain ⟨τ, hτ⟩ := hnonzero
    exact ⟨τ, pow_ne_zero t hτ⟩
  obtain ⟨m, hm⟩ := period_one_shiftedOrder_integral_of_actual_period
    (fun τ ↦ W τ ^ t) (fun τ ↦ (1 : ℝ) +ᵥ τ) ((t : ℂ) * alpha)
      hnonzeroPower hperiod hshift
  have hres (τ : ℍ) : Summable fun r ↦
      ‖powerSeriesTerm P (complexCuspParameter (1 : ℂ) τ) r‖ :=
    summable_norm_powerSeriesTerm_of_shifted (1 : ℂ) alpha P τ (hconv τ)
  refine ⟨m, hm, order_poweredShiftedLaurentSeries m P t hP, ?_⟩
  intro τ
  rw [hW, shiftedExpansion_eq_shift_mul_tsum (1 : ℂ) alpha P τ (hres τ)]
  rw [mul_pow, (summable_norm_and_tsum_powerSeriesTerm_pow P
    (complexCuspParameter (1 : ℂ) τ) (hres τ) t).2]
  congr 1
  simp only [shiftExponential, ← Complex.exp_natCast_mul]
  congr 1
  calc
    (t : ℂ) * (2 * Real.pi * Complex.I / 1 * (τ : ℂ) * alpha) =
        2 * Real.pi * Complex.I / 1 * (τ : ℂ) * ((t : ℂ) * alpha) := by ring
    _ = 2 * Real.pi * Complex.I / 1 * (τ : ℂ) * (m : ℂ) := by rw [← hm]

end TauCeti.EchelonWronskian

end
