/-
Copyright (c) 2026 Guojincheng Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guojincheng Yu
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Algebra of scalar gauge conjugation

This file isolates the finite recurrence behind conjugation of a changing-weight differential
operator by a scalar.  Analytic realization on the upper half-plane and at singular points is
developed in the other files of this module.
-/

namespace ModularForm
namespace MeromorphicScalarGauge

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

@[expose] public noncomputable section

/-! ### Native Serre calculus on the upper half-plane -/

/-- Pointwise product rule for the normalized derivative. -/
theorem normalizedDerivOfComplex_mul_apply
    {F G : ℍ → ℂ} {z : ℍ} (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z) :
    Derivative.normalizedDerivOfComplex (F * G) z =
      Derivative.normalizedDerivOfComplex F z * G z +
        F z * Derivative.normalizedDerivOfComplex G z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  have hGz := UpperHalfPlane.mdifferentiableAt_iff.mp hG
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (F * G) ∘ ofComplex = (F ∘ ofComplex) * (G ∘ ofComplex) from rfl,
    deriv_mul hFz hGz]
  simp [Function.comp_apply, ofComplex_apply]
  ring

/-- Pointwise changing-weight product rule for the native Serre derivative. -/
theorem serreDerivative_mul_apply (k l : ℤ) {F G : ℍ → ℂ} {z : ℍ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z) :
    Derivative.serreDerivative (k + l) (F * G) z =
      Derivative.serreDerivative k F z * G z +
        F z * Derivative.serreDerivative l G z := by
  simp only [Derivative.serreDerivative_apply, normalizedDerivOfComplex_mul_apply hF hG,
    Pi.mul_apply]
  ring

/-- Pointwise inverse rule for the normalized derivative away from a zero. -/
theorem normalizedDerivOfComplex_inv_apply
    {F : ℍ → ℂ} {z : ℍ} (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z)
    (hz : F z ≠ 0) :
    Derivative.normalizedDerivOfComplex F⁻¹ z =
      -(F z)⁻¹ ^ 2 * Derivative.normalizedDerivOfComplex F z := by
  have hFz := UpperHalfPlane.mdifferentiableAt_iff.mp hF
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show F⁻¹ ∘ ofComplex = (F ∘ ofComplex)⁻¹ from rfl, deriv_inv'' hFz]
  · simp only [Function.comp_apply, ofComplex_apply]
    field_simp
  · simpa [Function.comp_apply, ofComplex_apply] using hz

/-- Pointwise inverse rule for the native Serre derivative. -/
theorem serreDerivative_inv_apply (l : ℤ) {F : ℍ → ℂ} {z : ℍ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) (hz : F z ≠ 0) :
    Derivative.serreDerivative (-l) F⁻¹ z =
      -(F z)⁻¹ ^ 2 * Derivative.serreDerivative l F z := by
  simp only [Derivative.serreDerivative_apply, normalizedDerivOfComplex_inv_apply hF hz,
    Pi.inv_apply]
  field_simp
  ring

/-- Genuine changing-weight Serre iteration on scalar functions on `ℍ`. -/
def nativeSerreIterate (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, F => F
  | n + 1, F => Derivative.serreDerivative (k + 2 * n) (nativeSerreIterate k n F)

/-- Actual logarithmic Serre derivative of a scalar function. -/
def nativeLogDerivative (l : ℤ) (g : ℍ → ℂ) : ℍ → ℂ :=
  Derivative.serreDerivative l g / g

/-- The actual logarithmic Serre derivative turns multiplication of nowhere-zero holomorphic
scalars into addition.  This is the native scalar identity used when composing gauges; it is not
an instance of the later abstract `WeightedDerivation` interface. -/
theorem nativeLogDerivative_mul (l m : ℤ) {g h : ℍ → ℂ} (hg : MDiff g) (hh : MDiff h)
    (hg0 : ∀ z, g z ≠ 0) (hh0 : ∀ z, h z ≠ 0) :
    nativeLogDerivative (l + m) (g * h) =
      nativeLogDerivative l g + nativeLogDerivative m h := by
  funext z
  rw [nativeLogDerivative, nativeLogDerivative, nativeLogDerivative]
  rw [show ((l + m : ℤ) : ℂ) = (l : ℂ) + (m : ℂ) by push_cast; ring,
    Derivative.serreDerivative_mul (l : ℂ) (m : ℂ) hg hh]
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]
  field_simp [hg0 z, hh0 z]

/-- Actual scalar-gauged Serre jet recurrence. -/
def nativeGaugeJet (k l : ℤ) (q : ℍ → ℂ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, F => F
  | n + 1, F =>
      Derivative.serreDerivative (k + l + 2 * n) (nativeGaugeJet k l q n F) -
        q * nativeGaugeJet k l q n F

@[simp] theorem nativeSerreIterate_zero (k : ℤ) (F : ℍ → ℂ) :
    nativeSerreIterate k 0 F = F := rfl

@[simp] theorem nativeGaugeJet_zero (k l : ℤ) (q F : ℍ → ℂ) :
    nativeGaugeJet k l q 0 F = F := rfl

/-- The first gauged jet is native scalar conjugation wherever the scalar is nonzero. -/
theorem nativeGaugeJet_one_apply_eq_mul_serreDerivative_inv_mul
    (k l : ℤ) {g F : ℍ → ℂ} {z : ℍ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) (hz : g z ≠ 0) :
    nativeGaugeJet k l (nativeLogDerivative l g) 1 F z =
      g z * Derivative.serreDerivative k (g⁻¹ * F) z := by
  have hginv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g⁻¹ z := hg.inv hz
  have hprod : Derivative.serreDerivative k (g⁻¹ * F) z =
      Derivative.serreDerivative (-l) g⁻¹ z * F z +
        (g z)⁻¹ * Derivative.serreDerivative (k + l) F z := by
    convert serreDerivative_mul_apply (-l) (k + l) hginv hF using 1 <;>
      (try simp only [Pi.inv_apply]) <;> push_cast <;> ring_nf
  rw [hprod, serreDerivative_inv_apply l hg hz]
  simp only [nativeGaugeJet, nativeLogDerivative, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Nat.cast_zero, mul_zero, add_zero]
  field_simp [hz]
  ring1

/-- Genuine changing-weight Serre iterates preserve holomorphy. -/
theorem nativeSerreIterate_mdifferentiable {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ) :
    MDiff (nativeSerreIterate k n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact Derivative.serreDerivative_mdifferentiable _ ih

/-- The actual logarithmic Serre derivative is holomorphic on a zero-free domain. -/
theorem nativeLogDerivative_mdifferentiable {l : ℤ} {g : ℍ → ℂ} (hg : MDiff g)
    (hgne : ∀ z, g z ≠ 0) : MDiff (nativeLogDerivative l g) :=
  (Derivative.serreDerivative_mdifferentiable l hg).div hg hgne

/-- Native gauged jets preserve holomorphy when their coefficient does. -/
theorem nativeGaugeJet_mdifferentiable {k l : ℤ} {q F : ℍ → ℂ}
    (hq : MDiff q) (hF : MDiff F) (n : ℕ) : MDiff (nativeGaugeJet k l q n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact (Derivative.serreDerivative_mdifferentiable _ ih).sub (hq.mul ih)

/-- The arbitrary-order native gauged jet is scalar conjugation by a genuine holomorphic,
nowhere-zero scalar. -/
theorem nativeGaugeJet_eq_mul_nativeSerreIterate_inv_mul
    (k l : ℤ) {g F : ℍ → ℂ} (hg : MDiff g) (hF : MDiff F)
    (hgne : ∀ z, g z ≠ 0) (n : ℕ) :
    nativeGaugeJet k l (nativeLogDerivative l g) n F =
      g * nativeSerreIterate k n (g⁻¹ * F) := by
  have hginv : MDiff g⁻¹ := hg.inv hgne
  have hinvF : MDiff (g⁻¹ * F) := hginv.mul hF
  induction n with
  | zero =>
      ext z
      simp [nativeGaugeJet, nativeSerreIterate, hgne z]
  | succ n ih =>
      rw [nativeGaugeJet, ih]
      have hit : MDiff (nativeSerreIterate k n (g⁻¹ * F)) :=
        nativeSerreIterate_mdifferentiable hinvF n
      have hprod :
          Derivative.serreDerivative (k + l + 2 * n)
              (g * nativeSerreIterate k n (g⁻¹ * F)) =
            Derivative.serreDerivative l g * nativeSerreIterate k n (g⁻¹ * F) +
              g * Derivative.serreDerivative (k + 2 * n)
                (nativeSerreIterate k n (g⁻¹ * F)) := by
        convert Derivative.serreDerivative_mul l (k + 2 * n) hg hit using 1; ring_nf
      rw [hprod, nativeSerreIterate]
      ext z
      simp only [nativeLogDerivative, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
      field_simp [hgne z]
      ring

/-- A genuine changing-weight Serre operator on functions on the upper half-plane. -/
structure NativeMonicOperator where
  /-- Differential order. -/
  order : ℕ
  /-- The operator has positive order. -/
  positive_order : 0 < order
  /-- Coefficient of the indicated changing-weight Serre iterate. -/
  coeff : ℕ → ℍ → ℂ
  /-- Coefficients above the order vanish. -/
  coeff_eq_zero : ∀ j, order < j → coeff j = 0
  /-- The leading coefficient is the constant function one. -/
  monic : coeff order = 1

/-- Evaluation of a native changing-weight Serre operator. -/
def NativeMonicOperator.eval (L : NativeMonicOperator) (k : ℤ) (F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * nativeSerreIterate k i F

/-- Evaluation after scalar conjugation, expressed by native gauged jets. -/
def NativeMonicOperator.gaugeEval (L : NativeMonicOperator) (k l : ℤ)
    (q F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * nativeGaugeJet k l q i F

/-- Full actual scalar-conjugation identity for the native operator. -/
theorem NativeMonicOperator.gaugeEval_eq_mul_eval_inv_mul
    (L : NativeMonicOperator) (k l : ℤ) {g F : ℍ → ℂ}
    (hg : MDiff g) (hF : MDiff F) (hgne : ∀ z, g z ≠ 0) :
    L.gaugeEval k l (nativeLogDerivative l g) F = g * L.eval k (g⁻¹ * F) := by
  rw [NativeMonicOperator.gaugeEval, NativeMonicOperator.eval]
  simp_rw [nativeGaugeJet_eq_mul_nativeSerreIterate_inv_mul k l hg hF hgne]
  ext z
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- Pointwise two-way solution equivalence away from the scalar zero locus. -/
theorem NativeMonicOperator.gaugeEval_apply_eq_zero_iff
    (L : NativeMonicOperator) (k l : ℤ) {g F : ℍ → ℂ}
    (hg : MDiff g) (hF : MDiff F) (hgne : ∀ z, g z ≠ 0) (z : ℍ) :
    L.gaugeEval k l (nativeLogDerivative l g) F z = 0 ↔
      L.eval k (g⁻¹ * F) z = 0 := by
  rw [congrFun (L.gaugeEval_eq_mul_eval_inv_mul k l hg hF hgne) z]
  simp [hgne z]

end

public noncomputable section

/-- Native differential-polynomial coefficients in the triangular gauged-jet expansion. -/
def nativeGaugeCoeff (q : ℍ → ℂ) : ℕ → ℕ → (ℍ → ℂ)
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j =>
      Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
          (nativeGaugeCoeff q n j) -
        q * nativeGaugeCoeff q n j +
          if j = 0 then 0 else nativeGaugeCoeff q n (j - 1)

/-- The initial row of the native recurrence is supported at index zero. -/
theorem nativeGaugeCoeff_zero (q : ℍ → ℂ) (j : ℕ) :
    nativeGaugeCoeff q 0 j = if j = 0 then 1 else 0 := by
  rw [nativeGaugeCoeff]

/-- The next native recurrence row applies the weighted derivative and adds the shifted term. -/
theorem nativeGaugeCoeff_succ (q : ℍ → ℂ) (n j : ℕ) :
    nativeGaugeCoeff q (n + 1) j =
      Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
          (nativeGaugeCoeff q n j) -
        q * nativeGaugeCoeff q n j +
          if j = 0 then 0 else nativeGaugeCoeff q n (j - 1) := by
  rw [nativeGaugeCoeff]

end

@[expose] public noncomputable section

@[simp] theorem nativeGaugeCoeff_zero_zero (q : ℍ → ℂ) :
    nativeGaugeCoeff q 0 0 = 1 := by simp [nativeGaugeCoeff]

@[simp] theorem nativeGaugeCoeff_zero_succ (q : ℍ → ℂ) (j : ℕ) :
    nativeGaugeCoeff q 0 (j + 1) = 0 := by simp [nativeGaugeCoeff]

/-- Native recurrence coefficients above the triangular range vanish. -/
theorem nativeGaugeCoeff_eq_zero_of_lt (q : ℍ → ℂ) {n j : ℕ} (h : n < j) :
    nativeGaugeCoeff q n j = 0 := by
  induction n generalizing j with
  | zero =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp
  | succ n ih =>
      have hj : j ≠ 0 := by omega
      have hnj : n < j := by omega
      have hpred : n < j - 1 := by omega
      have hDzero : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
        change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
        exact Derivative.normalizedDerivOfComplex_const 0
      rw [nativeGaugeCoeff, ih hnj, ih hpred]
      ext z
      simp [Derivative.serreDerivative_eq, hj, hDzero]

/-- The leading native triangular coefficient is the constant function one. -/
theorem nativeGaugeCoeff_self (q : ℍ → ℂ) (n : ℕ) :
    nativeGaugeCoeff q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hz : nativeGaugeCoeff q n (n + 1) = 0 :=
        nativeGaugeCoeff_eq_zero_of_lt q (Nat.lt_succ_self n)
      have hDzero : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
        change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
        exact Derivative.normalizedDerivOfComplex_const 0
      simp only [nativeGaugeCoeff, hz, Nat.add_sub_cancel, ih,
        Nat.add_one_ne_zero, ite_false]
      ext z
      simp [Derivative.serreDerivative_eq, hDzero]

/-- Every native recurrence coefficient is holomorphic when the logarithmic derivative is. -/
theorem nativeGaugeCoeff_mdifferentiable {q : ℍ → ℂ} (hq : MDiff q) (n j : ℕ) :
    MDiff (nativeGaugeCoeff q n j) := by
  induction n generalizing j with
  | zero =>
      by_cases hj : j = 0
      · simp only [nativeGaugeCoeff, hj, ite_true]
        change MDiff (fun _ : ℍ ↦ (1 : ℂ))
        exact mdifferentiable_const
      · simp only [nativeGaugeCoeff, hj, ite_false]
        change MDiff (fun _ : ℍ ↦ (0 : ℂ))
        exact mdifferentiable_const
  | succ n ih =>
      exact ((Derivative.serreDerivative_mdifferentiable _ (ih j)).sub
        (hq.mul (ih j))).add (by
          by_cases hj : j = 0
          · simp only [hj, ite_true]
            change MDiff (fun _ : ℍ ↦ (0 : ℂ))
            exact mdifferentiable_const
          · simpa [hj] using ih (j - 1))

/-- The native Serre derivative distributes over a finite sum of holomorphic functions. -/
private theorem serreDerivative_sum {ι : Type*} (w : ℂ) (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    Derivative.serreDerivative w (∑ i ∈ s, f i) =
      ∑ i ∈ s, Derivative.serreDerivative w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hDzero : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
        change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
        exact Derivative.normalizedDerivOfComplex_const 0
      simp only [Finset.sum_empty]
      ext z
      simp [hDzero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Derivative.serreDerivative_add w (hf a (Finset.mem_insert_self a s))
          (MDifferentiable.sum fun i hi ↦
            hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Leibniz step in the native triangular expansion. -/
private theorem serreDerivative_nativeGaugeCoeff_mul_iterate
    (k l : ℤ) {q F : ℍ → ℂ} (hq : MDiff q) (hF : MDiff F) (n j : ℕ) :
    Derivative.serreDerivative (k + l + 2 * (n : ℤ))
        (nativeGaugeCoeff q n j * nativeSerreIterate (k + l) j F) =
      Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
          (nativeGaugeCoeff q n j) *
          nativeSerreIterate (k + l) j F +
        nativeGaugeCoeff q n j * nativeSerreIterate (k + l) (j + 1) F := by
  have hmul := Derivative.serreDerivative_mul
    ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
    ((k : ℂ) + (l : ℂ) + 2 * ((j : ℤ) : ℂ))
    (nativeGaugeCoeff_mdifferentiable hq n j)
    (nativeSerreIterate_mdifferentiable (k := k + l) hF j)
  rw [show (k : ℂ) + (l : ℂ) + 2 * ((n : ℤ) : ℂ) =
      ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ) +
        ((k : ℂ) + (l : ℂ) + 2 * ((j : ℤ) : ℂ)) by
        push_cast
        ring]
  rw [hmul, nativeSerreIterate]
  rw [show (k : ℂ) + (l : ℂ) + 2 * ((j : ℤ) : ℂ) =
      ((k + l : ℤ) : ℂ) + 2 * (j : ℂ) by push_cast; ring]

/-- The non-shift part of a native recurrence row extends by its vanishing last term. -/
private theorem nativeGaugeCoeff_main_sum_extend
    (k l : ℤ) {q F : ℍ → ℂ} (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2),
        (Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
            (nativeGaugeCoeff q n j) -
            q * nativeGaugeCoeff q n j) * nativeSerreIterate (k + l) j F) =
      ∑ j ∈ Finset.range (n + 1),
        (Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
            (nativeGaugeCoeff q n j) -
            q * nativeGaugeCoeff q n j) * nativeSerreIterate (k + l) j F := by
  have hDzero : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
    change Derivative.normalizedDerivOfComplex (fun _ : ℍ ↦ (0 : ℂ)) = 0
    exact Derivative.normalizedDerivOfComplex_const 0
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
  rw [nativeGaugeCoeff_eq_zero_of_lt q (Nat.lt_succ_self n)]
  ext z
  simp [Derivative.serreDerivative_eq, hDzero]

private theorem native_sum_range_succ_shift {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), f j) =
      ∑ j ∈ Finset.range (n + 2), if j = 0 then 0 else f (j - 1) := by
  symm
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
  simp

/-- Reindex the shifted native recurrence row. -/
private theorem nativeGaugeCoeff_shift_sum (k l : ℤ) {q F : ℍ → ℂ} (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
        nativeGaugeCoeff q n j * nativeSerreIterate (k + l) (j + 1) F) =
      ∑ j ∈ Finset.range (n + 2),
        (if j = 0 then 0 else nativeGaugeCoeff q n (j - 1)) *
          nativeSerreIterate (k + l) j F := by
  rw [native_sum_range_succ_shift]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hzero : j = 0
  · simp [hzero]
  · simp only [hzero, ite_false]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hzero)]

/-- Every native gauged jet has the finite differential-polynomial coefficient expansion. -/
theorem nativeGaugeJet_eq_sum_nativeGaugeCoeff
    (k l : ℤ) {q F : ℍ → ℂ} (hq : MDiff q) (hF : MDiff F) (n : ℕ) :
    nativeGaugeJet k l q n F =
      ∑ j ∈ Finset.range (n + 1),
        nativeGaugeCoeff q n j * nativeSerreIterate (k + l) j F := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [nativeGaugeJet, ih]
      calc
        Derivative.serreDerivative (k + l + 2 * (n : ℤ))
              (∑ j ∈ Finset.range (n + 1),
                nativeGaugeCoeff q n j * nativeSerreIterate (k + l) j F) -
            q * ∑ j ∈ Finset.range (n + 1),
                nativeGaugeCoeff q n j * nativeSerreIterate (k + l) j F =
            (∑ j ∈ Finset.range (n + 1),
              (Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
                    (nativeGaugeCoeff q n j) - q * nativeGaugeCoeff q n j) *
                nativeSerreIterate (k + l) j F) +
            ∑ j ∈ Finset.range (n + 1),
              nativeGaugeCoeff q n j * nativeSerreIterate (k + l) (j + 1) F := by
                rw [serreDerivative_sum
                  ((k : ℂ) + (l : ℂ) + 2 * ((n : ℤ) : ℂ))]
                · rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
                    ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro j _hj
                  rw [serreDerivative_nativeGaugeCoeff_mul_iterate k l hq hF]
                  ring
                · intro j _hj
                  exact (nativeGaugeCoeff_mdifferentiable hq n j).mul
                    (nativeSerreIterate_mdifferentiable hF j)
        _ = ∑ j ∈ Finset.range (n + 2),
              nativeGaugeCoeff q (n + 1) j * nativeSerreIterate (k + l) j F := by
                rw [← nativeGaugeCoeff_main_sum_extend k l,
                  nativeGaugeCoeff_shift_sum k l, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro j _hj
                rw [nativeGaugeCoeff]
                ring

/-- Coefficient of derivative order `j` in the actually constructed native conjugate operator. -/
def NativeMonicOperator.conjugateCoeff
    (L : NativeMonicOperator) (q : ℍ → ℂ) (j : ℕ) : ℍ → ℂ :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * nativeGaugeCoeff q i j

/-- Scalar conjugation preserves the native leading coefficient. -/
theorem NativeMonicOperator.conjugateCoeff_order
    (L : NativeMonicOperator) (q : ℍ → ℂ) :
    L.conjugateCoeff q L.order = 1 := by
  rw [NativeMonicOperator.conjugateCoeff]
  have hzero : ∀ i ∈ Finset.range L.order,
      L.coeff i * nativeGaugeCoeff q i L.order = 0 := by
    intro i hi
    rw [nativeGaugeCoeff_eq_zero_of_lt q]
    · simp
    · simpa using Finset.mem_range.mp hi
  rw [Finset.sum_range_succ, Finset.sum_eq_zero hzero, L.monic,
    nativeGaugeCoeff_self]
  simp

/-- The native monic operator whose coefficients are constructed by the finite recurrence. -/
def NativeMonicOperator.conjugate
    (L : NativeMonicOperator) (q : ℍ → ℂ) : NativeMonicOperator where
  order := L.order
  positive_order := L.positive_order
  coeff := L.conjugateCoeff q
  coeff_eq_zero j hj := by
    rw [NativeMonicOperator.conjugateCoeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [nativeGaugeCoeff_eq_zero_of_lt q]
    · simp
    · exact lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj
  monic := L.conjugateCoeff_order q

/-- Evaluation using the explicitly constructed native coefficients agrees with gauged-jet
evaluation. -/
theorem NativeMonicOperator.conjugate_eval_eq_gaugeEval
    (L : NativeMonicOperator) (k l : ℤ) {q F : ℍ → ℂ}
    (hq : MDiff q) (hF : MDiff F) :
    (L.conjugate q).eval (k + l) F = L.gaugeEval k l q F := by
  have hext (i : ℕ) (hi : i ∈ Finset.range (L.order + 1)) :
      (∑ j ∈ Finset.range (i + 1),
          nativeGaugeCoeff q i j * nativeSerreIterate (k + l) j F) =
        ∑ j ∈ Finset.range (L.order + 1),
          nativeGaugeCoeff q i j * nativeSerreIterate (k + l) j F := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hi))
    intro j _hjL hji
    rw [nativeGaugeCoeff_eq_zero_of_lt q]
    · simp
    · have hj : i + 1 ≤ j := by simpa [Finset.mem_range] using hji
      omega
  rw [NativeMonicOperator.gaugeEval]
  simp_rw [nativeGaugeJet_eq_sum_nativeGaugeCoeff k l hq hF]
  have hrewrite :
      (∑ i ∈ Finset.range (L.order + 1), L.coeff i *
          ∑ j ∈ Finset.range (i + 1),
            nativeGaugeCoeff q i j * nativeSerreIterate (k + l) j F) =
        ∑ i ∈ Finset.range (L.order + 1), L.coeff i *
          ∑ j ∈ Finset.range (L.order + 1),
            nativeGaugeCoeff q i j * nativeSerreIterate (k + l) j F := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hext i hi]
  rw [hrewrite]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, NativeMonicOperator.eval]
  apply Finset.sum_congr rfl
  intro j _hj
  change
    (∑ i ∈ Finset.range (L.order + 1), L.coeff i * nativeGaugeCoeff q i j) *
        nativeSerreIterate (k + l) j F = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- Full actual operator identity for the recurrence-constructed native conjugate coefficients. -/
theorem NativeMonicOperator.conjugate_eval_eq_mul_eval_inv_mul
    (L : NativeMonicOperator) (k l : ℤ) {g F : ℍ → ℂ}
    (hg : MDiff g) (hF : MDiff F) (hgne : ∀ z, g z ≠ 0) :
    (L.conjugate (nativeLogDerivative l g)).eval (k + l) F =
      g * L.eval k (g⁻¹ * F) := by
  rw [L.conjugate_eval_eq_gaugeEval k l
    (nativeLogDerivative_mdifferentiable hg hgne) hF]
  exact L.gaugeEval_eq_mul_eval_inv_mul k l hg hF hgne

/-! ### Actual modular weights of the native coefficients -/

/-- Genuine slash-invariance of a scalar function at integral weight `w` on `Γ`. -/
def NativeHasWeight (Γ : Subgroup SL(2, ℤ)) (w : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[w] γ = f

theorem NativeHasWeight.zero (Γ : Subgroup SL(2, ℤ)) (w : ℤ) :
    NativeHasWeight Γ w 0 := by
  intro γ _hγ
  simp

theorem NativeHasWeight.one (Γ : Subgroup SL(2, ℤ)) :
    NativeHasWeight Γ 0 1 := by
  intro γ _hγ
  ext z
  simp [_root_.ModularForm.SL_slash_apply]

theorem NativeHasWeight.add {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {f g : ℍ → ℂ}
    (hf : NativeHasWeight Γ w f) (hg : NativeHasWeight Γ w g) :
    NativeHasWeight Γ w (f + g) := by
  intro γ hγ
  rw [SlashAction.add_slash, hf γ hγ, hg γ hγ]

theorem NativeHasWeight.sub {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {f g : ℍ → ℂ}
    (hf : NativeHasWeight Γ w f) (hg : NativeHasWeight Γ w g) :
    NativeHasWeight Γ w (f - g) := by
  intro γ hγ
  rw [SlashAction.sub_slash, hf γ hγ, hg γ hγ]

theorem NativeHasWeight.mul {Γ : Subgroup SL(2, ℤ)} {u v : ℤ} {f g : ℍ → ℂ}
    (hf : NativeHasWeight Γ u f) (hg : NativeHasWeight Γ v g) :
    NativeHasWeight Γ (u + v) (f * g) := by
  intro γ hγ
  rw [ModularForm.mul_slash_SL2, hf γ hγ, hg γ hγ]

theorem NativeHasWeight.sum {Γ : Subgroup SL(2, ℤ)} {ι : Type*} {w : ℤ}
    (s : Finset ι) (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, NativeHasWeight Γ w (f i)) :
    NativeHasWeight Γ w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NativeHasWeight.zero Γ w
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Serre differentiation raises a genuine modular weight by two. -/
theorem NativeHasWeight.serreDerivative {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {f : ℍ → ℂ}
    (hf : MDiff f) (hw : NativeHasWeight Γ w f) :
    NativeHasWeight Γ (w + 2) (Derivative.serreDerivative w f) := by
  intro γ hγ
  rw [Derivative.serreDerivative_slash_equivariant hf, hw γ hγ]

/-- The actual logarithmic Serre derivative of a scalar of weight `l` has weight two. -/
theorem nativeLogDerivative_hasWeight {Γ : Subgroup SL(2, ℤ)} {l : ℤ} {g : ℍ → ℂ}
    (hg : MDiff g) (hw : NativeHasWeight Γ l g) :
    NativeHasWeight Γ 2 (nativeLogDerivative l g) := by
  intro γ hγ
  rw [show (2 : ℤ) = (l + 2) - l by ring, nativeLogDerivative,
    ModularForm.div_slash_SL2,
    Derivative.serreDerivative_slash_equivariant hg, hw γ hγ]

/-- Every coefficient produced by the native triangular recurrence has its true modular weight. -/
theorem nativeGaugeCoeff_hasWeight {Γ : Subgroup SL(2, ℤ)} {q : ℍ → ℂ}
    (hq : MDiff q) (hqw : NativeHasWeight Γ 2 q) {n j : ℕ} (hj : j ≤ n) :
    NativeHasWeight Γ (2 * ((n : ℤ) - j)) (nativeGaugeCoeff q n j) := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      simpa [nativeGaugeCoeff] using NativeHasWeight.one Γ
  | succ n ih =>
      by_cases htop : j = n + 1
      · subst j
        rw [nativeGaugeCoeff_self]
        simpa using NativeHasWeight.one Γ
      · have hjn : j ≤ n := by omega
        have hc := ih hjn
        have hd := hc.serreDerivative (nativeGaugeCoeff_mdifferentiable hq n j)
        have hqmul := hqw.mul hc
        have hmain : NativeHasWeight Γ (2 * (((n + 1 : ℕ) : ℤ) - j))
            (Derivative.serreDerivative ((2 * ((n : ℤ) - (j : ℤ)) : ℤ) : ℂ)
                (nativeGaugeCoeff q n j) - q * nativeGaugeCoeff q n j) := by
          apply NativeHasWeight.sub
          · rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 * ((n : ℤ) - j) + 2 by push_cast; ring]
            exact hd
          · rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 + 2 * ((n : ℤ) - j) by push_cast; ring]
            exact hqmul
        by_cases hzero : j = 0
        · subst j
          simpa [nativeGaugeCoeff] using
            hmain.add (NativeHasWeight.zero Γ (2 * ((n + 1 : ℕ) : ℤ)))
        · have hpred : j - 1 ≤ n := by omega
          have hp := ih hpred
          have hp' : NativeHasWeight Γ (2 * (((n + 1 : ℕ) : ℤ) - j))
              (nativeGaugeCoeff q n (j - 1)) := by
            rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 * ((n : ℤ) - (j - 1 : ℕ)) by push_cast; omega]
            exact hp
          simpa [nativeGaugeCoeff, hzero] using hmain.add hp'

/-- The recurrence-constructed coefficient of an order-`s` native operator has true weight
`2(s-j)` when the original coefficients have their prescribed weights. -/
theorem NativeMonicOperator.conjugateCoeff_hasWeight
    {Γ : Subgroup SL(2, ℤ)} (L : NativeMonicOperator)
    (hL : ∀ i : ℕ,
      NativeHasWeight Γ (2 * ((L.order : ℤ) - (i : ℤ))) (L.coeff i))
    {q : ℍ → ℂ} (hq : MDiff q) (hqw : NativeHasWeight Γ 2 q) (j : ℕ) :
    NativeHasWeight Γ (2 * ((L.order : ℤ) - (j : ℤ))) (L.conjugateCoeff q j) := by
  rw [NativeMonicOperator.conjugateCoeff]
  apply NativeHasWeight.sum
  intro i _hi
  by_cases hji : j ≤ i
  · have hc := nativeGaugeCoeff_hasWeight hq hqw hji
    have hmul := (hL i).mul hc
    rw [show 2 * ((L.order : ℤ) - (j : ℤ)) =
        2 * ((L.order : ℤ) - (i : ℤ)) + 2 * ((i : ℤ) - (j : ℤ)) by ring]
    exact hmul
  · rw [nativeGaugeCoeff_eq_zero_of_lt q (by omega), mul_zero]
    exact NativeHasWeight.zero Γ (2 * ((L.order : ℤ) - (j : ℤ)))

/-- A derivation whose source and target are indexed by integral weights. -/
structure WeightedDerivation (R : Type*) [Field R] where
  /-- The derivative acting on an expression of the indicated weight. -/
  deriv : ℤ → R → R
  deriv_zero : ∀ w, deriv w 0 = 0
  deriv_add : ∀ w x y, deriv w (x + y) = deriv w x + deriv w y
  leibniz : ∀ a b x y,
    deriv (a + b) (x * y) = deriv a x * y + x * deriv b y
  deriv_inv : ∀ a x, x ≠ 0 → deriv (-a) x⁻¹ = -(x⁻¹ ^ 2 * deriv a x)

variable {R : Type*} [Field R]

/-- A weighted derivation distributes over every finite sum. -/
theorem WeightedDerivation.deriv_sum {ι : Type*} (D : WeightedDerivation R) (w : ℤ)
    (s : Finset ι) (f : ι → R) :
    D.deriv w (∑ i ∈ s, f i) = ∑ i ∈ s, D.deriv w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.deriv_zero]
  | @insert a s ha ih => simp [ha, D.deriv_add, ih]

/-- The changing-weight iterate of a weighted derivation. -/
def WeightedDerivation.iterate (D : WeightedDerivation R) (k : ℤ) : ℕ → R → R
  | 0, x => x
  | n + 1, x => D.deriv (k + 2 * n) (D.iterate k n x)

@[simp]
theorem WeightedDerivation.iterate_zero (D : WeightedDerivation R) (k : ℤ) (x : R) :
    D.iterate k 0 x = x := rfl

@[simp]
theorem WeightedDerivation.iterate_succ (D : WeightedDerivation R) (k : ℤ) (n : ℕ)
    (x : R) :
    D.iterate k (n + 1) x = D.deriv (k + 2 * n) (D.iterate k n x) := rfl

/-- The logarithmic weighted derivative of a nonzero gauge. -/
def logDerivative (D : WeightedDerivation R) (l : ℤ) (g : R) : R :=
  D.deriv l g / g

/-- The native first-order recurrence for the scalar-conjugated jet. -/
def gaugeJet (D : WeightedDerivation R) (k l : ℤ) (q : R) : ℕ → R → R
  | 0, y => y
  | n + 1, y => D.deriv (k + l + 2 * n) (gaugeJet D k l q n y) -
      q * gaugeJet D k l q n y

@[simp]
theorem gaugeJet_zero (D : WeightedDerivation R) (k l : ℤ) (q y : R) :
    gaugeJet D k l q 0 y = y := rfl

@[simp]
theorem gaugeJet_succ (D : WeightedDerivation R) (k l : ℤ) (q : R) (n : ℕ) (y : R) :
    gaugeJet D k l q (n + 1) y =
      D.deriv (k + l + 2 * n) (gaugeJet D k l q n y) -
        q * gaugeJet D k l q n y := rfl

/-- The recurrence is exactly conjugation of the changing-weight iterate by `g`. -/
theorem gaugeJet_eq_mul_iterate_inv_mul (D : WeightedDerivation R) (k l : ℤ) (g y : R)
    (hg : g ≠ 0) (n : ℕ) :
    gaugeJet D k l (logDerivative D l g) n y =
      g * D.iterate k n (g⁻¹ * y) := by
  induction n with
  | zero => simp [hg]
  | succ n ih =>
      rw [gaugeJet_succ, ih]
      have hweight : k + l + 2 * (n : ℤ) = l + (k + 2 * (n : ℤ)) := by ring
      rw [hweight, D.leibniz l (k + 2 * n)]
      simp only [logDerivative, div_eq_mul_inv, WeightedDerivation.iterate_succ]
      field_simp
      ring

/-- Coefficients of the triangular expansion of the conjugated jet. -/
def gaugeCoeff (D : WeightedDerivation R) (q : R) : ℕ → ℕ → R
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j =>
      D.deriv (2 * ((n : ℤ) - j)) (gaugeCoeff D q n j) - q * gaugeCoeff D q n j +
        if j = 0 then 0 else gaugeCoeff D q n (j - 1)

@[simp]
theorem gaugeCoeff_zero_zero (D : WeightedDerivation R) (q : R) :
    gaugeCoeff D q 0 0 = 1 := by simp [gaugeCoeff]

@[simp]
theorem gaugeCoeff_zero_succ (D : WeightedDerivation R) (q : R) (j : ℕ) :
    gaugeCoeff D q 0 (j + 1) = 0 := by simp [gaugeCoeff]

/-- Coefficients above the triangular range vanish. -/
theorem gaugeCoeff_eq_zero_of_lt (D : WeightedDerivation R) (q : R) {n j : ℕ}
    (h : n < j) :
    gaugeCoeff D q n j = 0 := by
  induction n generalizing j with
  | zero =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp
  | succ n ih =>
      have hj : j ≠ 0 := by omega
      have hnj : n < j := by omega
      have hpred : n < j - 1 := by omega
      simp [gaugeCoeff, ih hnj, ih hpred, D.deriv_zero, hj]

/-- The top coefficient of every conjugated jet is one. -/
theorem gaugeCoeff_self (D : WeightedDerivation R) (q : R) (n : ℕ) :
    gaugeCoeff D q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hz : gaugeCoeff D q n (n + 1) = 0 :=
        gaugeCoeff_eq_zero_of_lt D q (Nat.lt_succ_self n)
      simp [gaugeCoeff, hz, ih, D.deriv_zero]

/-- The elementary grading rules needed to track the weights of scalar-gauge coefficients. -/
structure WeightCalculus (D : WeightedDerivation R) where
  /-- `hasWeight w x` records that `x` has integral weight `w`. -/
  hasWeight : ℤ → R → Prop
  weight_zero : ∀ w, hasWeight w 0
  weight_one : hasWeight 0 1
  weight_add : ∀ {w x y}, hasWeight w x → hasWeight w y → hasWeight w (x + y)
  weight_sub : ∀ {w x y}, hasWeight w x → hasWeight w y → hasWeight w (x - y)
  weight_mul : ∀ {a b x y}, hasWeight a x → hasWeight b y → hasWeight (a + b) (x * y)
  weight_inv : ∀ {w x}, hasWeight w x → hasWeight (-w) x⁻¹
  weight_deriv : ∀ {w x}, hasWeight w x → hasWeight (w + 2) (D.deriv w x)

/-- A finite sum of expressions of one weight has that weight. -/
theorem WeightCalculus.weight_sum {D : WeightedDerivation R}
    (W : WeightCalculus D) {I : Type*} (s : Finset I) (w : ℤ) (f : I → R)
    (hf : ∀ i ∈ s, W.hasWeight w (f i)) : W.hasWeight w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.weight_zero w
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact W.weight_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The logarithmic derivative of a scalar of weight `l` has weight two. -/
theorem WeightCalculus.logDerivative {D : WeightedDerivation R}
    (W : WeightCalculus D) {l : ℤ} {g : R} (hg : W.hasWeight l g) :
    W.hasWeight 2 (MeromorphicScalarGauge.logDerivative D l g) := by
  rw [MeromorphicScalarGauge.logDerivative, div_eq_mul_inv]
  have hmul := W.weight_mul (W.weight_deriv hg) (W.weight_inv hg)
  rw [show (2 : ℤ) = (l + 2) + -l by ring]
  exact hmul

/-- If the logarithmic derivative has weight two, the coefficient in row `n` and column `j` of
the triangular gauge recurrence has weight `2(n-j)`. -/
theorem WeightCalculus.gaugeCoeff {D : WeightedDerivation R}
    (W : WeightCalculus D) {q : R} (hq : W.hasWeight 2 q) {n j : ℕ} (hj : j ≤ n) :
    W.hasWeight (2 * ((n : ℤ) - j)) (MeromorphicScalarGauge.gaugeCoeff D q n j) := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      simpa [MeromorphicScalarGauge.gaugeCoeff] using W.weight_one
  | succ n ih =>
      by_cases htop : j = n + 1
      · subst j
        rw [MeromorphicScalarGauge.gaugeCoeff_self]
        simpa using W.weight_one
      · have hjn : j ≤ n := by omega
        have hc := ih hjn
        have hd := W.weight_deriv hc
        have hqmul := W.weight_mul hq hc
        have hmain : W.hasWeight (2 * (((n + 1 : ℕ) : ℤ) - j))
            (D.deriv (2 * ((n : ℤ) - j))
                (MeromorphicScalarGauge.gaugeCoeff D q n j) -
              q * MeromorphicScalarGauge.gaugeCoeff D q n j) := by
          apply W.weight_sub
          · rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 * ((n : ℤ) - j) + 2 by push_cast; ring]
            exact hd
          · rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 + 2 * ((n : ℤ) - j) by push_cast; ring]
            exact hqmul
        by_cases hzero : j = 0
        · subst j
          simpa [MeromorphicScalarGauge.gaugeCoeff] using
            W.weight_add hmain (W.weight_zero (2 * ((n + 1 : ℕ) : ℤ)))
        · have hpred : j - 1 ≤ n := by omega
          have hp := ih hpred
          have hp' : W.hasWeight (2 * (((n + 1 : ℕ) : ℤ) - j))
              (MeromorphicScalarGauge.gaugeCoeff D q n (j - 1)) := by
            rw [show 2 * (((n + 1 : ℕ) : ℤ) - j) =
                2 * ((n : ℤ) - (j - 1 : ℕ)) by push_cast; omega]
            exact hp
          simpa [MeromorphicScalarGauge.gaugeCoeff, hzero] using W.weight_add hmain hp'

/-- The Leibniz step used in the triangular jet expansion. -/
private theorem deriv_gaugeCoeff_mul_iterate (D : WeightedDerivation R) (k l : ℤ)
    (q y : R) (n j : ℕ) :
    D.deriv (k + l + 2 * (n : ℤ))
        (gaugeCoeff D q n j * D.iterate (k + l) j y) =
      D.deriv (2 * ((n : ℤ) - j)) (gaugeCoeff D q n j) *
          D.iterate (k + l) j y +
        gaugeCoeff D q n j * D.iterate (k + l) (j + 1) y := by
  rw [show k + l + 2 * (n : ℤ) =
      2 * ((n : ℤ) - j) + (k + l + 2 * (j : ℤ)) by ring,
    D.leibniz, WeightedDerivation.iterate_succ]

/-- Extending the non-shift part of row `n` by its vanishing final term. -/
private theorem gaugeCoeff_main_sum_extend (D : WeightedDerivation R) (k l : ℤ)
    (q y : R) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2),
        (D.deriv (2 * ((n : ℤ) - j)) (gaugeCoeff D q n j) -
            q * gaugeCoeff D q n j) * D.iterate (k + l) j y) =
      ∑ j ∈ Finset.range (n + 1),
        (D.deriv (2 * ((n : ℤ) - j)) (gaugeCoeff D q n j) -
            q * gaugeCoeff D q n j) * D.iterate (k + l) j y := by
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
  simp [gaugeCoeff_eq_zero_of_lt, D.deriv_zero]

/-- Reindexing the shifted part of row `n` into row `n+1`. -/
private theorem gaugeCoeff_shift_sum (D : WeightedDerivation R) (k l : ℤ)
    (q y : R) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
        gaugeCoeff D q n j * D.iterate (k + l) (j + 1) y) =
      ∑ j ∈ Finset.range (n + 2),
        (if j = 0 then 0 else gaugeCoeff D q n (j - 1)) *
          D.iterate (k + l) j y := by
  rw [native_sum_range_succ_shift]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hzero : j = 0
  · simp [hzero]
  · simp only [hzero, ite_false]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hzero)]

/-- Every conjugated jet is the triangular combination given by `gaugeCoeff`. -/
theorem gaugeJet_eq_sum_gaugeCoeff (D : WeightedDerivation R) (k l : ℤ)
    (q y : R) (n : ℕ) :
    gaugeJet D k l q n y =
      ∑ j ∈ Finset.range (n + 1), gaugeCoeff D q n j * D.iterate (k + l) j y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [gaugeJet_succ, ih]
      calc
        D.deriv (k + l + 2 * (n : ℤ))
              (∑ j ∈ Finset.range (n + 1),
                gaugeCoeff D q n j * D.iterate (k + l) j y) -
            q * ∑ j ∈ Finset.range (n + 1),
                gaugeCoeff D q n j * D.iterate (k + l) j y =
            (∑ j ∈ Finset.range (n + 1),
              (D.deriv (2 * ((n : ℤ) - j)) (gaugeCoeff D q n j) -
                  q * gaugeCoeff D q n j) * D.iterate (k + l) j y) +
            ∑ j ∈ Finset.range (n + 1),
              gaugeCoeff D q n j * D.iterate (k + l) (j + 1) y := by
                rw [D.deriv_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
                  ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro j _hj
                rw [deriv_gaugeCoeff_mul_iterate]
                ring
        _ = ∑ j ∈ Finset.range (n + 2),
              gaugeCoeff D q (n + 1) j * D.iterate (k + l) j y := by
                rw [← gaugeCoeff_main_sum_extend D k l q y n,
                  gaugeCoeff_shift_sum D k l q y n, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro j _hj
                rw [gaugeCoeff]
                ring

/-- A monic changing-weight scalar operator, presented by all of its coefficients. -/
structure MonicOperator (R : Type*) [Field R] where
  /-- The order of the operator. -/
  order : ℕ
  positive_order : 0 < order
  /-- Coefficient of the derivative of order `j`. -/
  coeff : ℕ → R
  coeff_eq_zero : ∀ j, order < j → coeff j = 0
  monic : coeff order = 1

/-- Coefficients after scalar gauge conjugation. -/
def MonicOperator.gaugeCoeff (L : MonicOperator R) (D : WeightedDerivation R) (q : R)
    (j : ℕ) : R :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * MeromorphicScalarGauge.gaugeCoeff D q i j

/-- Scalar conjugation preserves the leading coefficient. -/
theorem MonicOperator.gaugeCoeff_order (L : MonicOperator R) (D : WeightedDerivation R)
    (q : R) :
    L.gaugeCoeff D q L.order = 1 := by
  rw [MonicOperator.gaugeCoeff]
  have hzero : ∀ i ∈ Finset.range L.order,
      L.coeff i * MeromorphicScalarGauge.gaugeCoeff D q i L.order = 0 := by
    intro i hi
    rw [MeromorphicScalarGauge.gaugeCoeff_eq_zero_of_lt D q]
    · simp
    · simpa using Finset.mem_range.mp hi
  rw [Finset.sum_range_succ, Finset.sum_eq_zero hzero, L.monic,
    MeromorphicScalarGauge.gaugeCoeff_self]
  simp

/-- If the old order-`s` coefficient of derivative order `i` has weight `2(s-i)`, then the
constructed conjugate coefficient of derivative order `j` has the required weight `2(s-j)`. -/
theorem WeightCalculus.monicOperator_gaugeCoeff {D : WeightedDerivation R}
    (W : WeightCalculus D) (L : MonicOperator R)
    (hL : ∀ i : ℕ, W.hasWeight (2 * ((L.order : ℤ) - (i : ℤ))) (L.coeff i))
    {q : R} (hq : W.hasWeight 2 q) (j : ℕ) :
    W.hasWeight (2 * ((L.order : ℤ) - (j : ℤ))) (L.gaugeCoeff D q j) := by
  rw [MonicOperator.gaugeCoeff]
  apply W.weight_sum
  intro i _hi
  by_cases hji : j ≤ i
  · have hc := W.gaugeCoeff hq hji
    have hmul := W.weight_mul (hL i) hc
    rw [show 2 * ((L.order : ℤ) - (j : ℤ)) =
        2 * ((L.order : ℤ) - (i : ℤ)) + 2 * ((i : ℤ) - (j : ℤ)) by ring]
    exact hmul
  · rw [MeromorphicScalarGauge.gaugeCoeff_eq_zero_of_lt D q (by omega), mul_zero]
    exact W.weight_zero (2 * ((L.order : ℤ) - (j : ℤ)))

/-- The monic operator whose coefficients are constructed by the scalar-gauge recurrence. -/
def MonicOperator.gauge (L : MonicOperator R) (D : WeightedDerivation R) (q : R) :
    MonicOperator R where
  order := L.order
  positive_order := L.positive_order
  coeff := L.gaugeCoeff D q
  coeff_eq_zero j hj := by
    rw [MonicOperator.gaugeCoeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [MeromorphicScalarGauge.gaugeCoeff_eq_zero_of_lt D q]
    · simp
    · exact lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj
  monic := L.gaugeCoeff_order D q

/-- Evaluation of a changing-weight monic operator on an element of initial weight `k`. -/
def MonicOperator.eval (L : MonicOperator R) (D : WeightedDerivation R) (k : ℤ)
    (y : R) : R :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * D.iterate k i y

/-- Evaluation of the scalar-conjugated operator through its native finite jet recurrence. -/
def MonicOperator.gaugeEval (L : MonicOperator R) (D : WeightedDerivation R)
    (k l : ℤ) (q y : R) : R :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * gaugeJet D k l q i y

/-- Evaluation using the constructed conjugate coefficients agrees with the native jet
recurrence. -/
theorem MonicOperator.gauge_eval_eq_gaugeEval (L : MonicOperator R)
    (D : WeightedDerivation R) (k l : ℤ) (q y : R) :
    (L.gauge D q).eval D (k + l) y = L.gaugeEval D k l q y := by
  have hext (i : ℕ) (hi : i ∈ Finset.range (L.order + 1)) :
      (∑ j ∈ Finset.range (i + 1),
          MeromorphicScalarGauge.gaugeCoeff D q i j * D.iterate (k + l) j y) =
        ∑ j ∈ Finset.range (L.order + 1),
          MeromorphicScalarGauge.gaugeCoeff D q i j * D.iterate (k + l) j y := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hi))
    intro j _hjL hji
    rw [gaugeCoeff_eq_zero_of_lt D q]
    · simp
    · have hj : i + 1 ≤ j := by
        simpa [Finset.mem_range] using hji
      omega
  rw [MonicOperator.gaugeEval]
  simp_rw [gaugeJet_eq_sum_gaugeCoeff]
  have hrewrite :
      (∑ i ∈ Finset.range (L.order + 1), L.coeff i *
          ∑ j ∈ Finset.range (i + 1),
            MeromorphicScalarGauge.gaugeCoeff D q i j * D.iterate (k + l) j y) =
        ∑ i ∈ Finset.range (L.order + 1), L.coeff i *
          ∑ j ∈ Finset.range (L.order + 1),
            MeromorphicScalarGauge.gaugeCoeff D q i j * D.iterate (k + l) j y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hext i hi]
  rw [hrewrite]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [MonicOperator.eval]
  apply Finset.sum_congr rfl
  intro j _hj
  change
    (∑ i ∈ Finset.range (L.order + 1),
        L.coeff i * MeromorphicScalarGauge.gaugeCoeff D q i j) *
          D.iterate (k + l) j y = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- The finite gauge recurrence realizes the full scalar-conjugation identity. -/
theorem MonicOperator.gaugeEval_eq_mul_eval_inv_mul (L : MonicOperator R)
    (D : WeightedDerivation R) (k l : ℤ) (g y : R) (hg : g ≠ 0) :
    L.gaugeEval D k l (logDerivative D l g) y = g * L.eval D k (g⁻¹ * y) := by
  rw [MonicOperator.gaugeEval, MonicOperator.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [gaugeJet_eq_mul_iterate_inv_mul D k l g y hg i]
  ring

/-- Away from the zero locus of the gauge, the old and conjugated equations have exactly the
same solutions after division by the gauge. -/
theorem MonicOperator.gaugeEval_eq_zero_iff (L : MonicOperator R)
    (D : WeightedDerivation R) (k l : ℤ) (g y : R) (hg : g ≠ 0) :
    L.gaugeEval D k l (logDerivative D l g) y = 0 ↔
      L.eval D k (g⁻¹ * y) = 0 := by
  rw [L.gaugeEval_eq_mul_eval_inv_mul D k l g y hg, mul_eq_zero]
  simp [hg]

/-- Multiplication by a nonzero scalar sends every old solution to a conjugated solution. -/
theorem MonicOperator.gaugeEval_mul_eq_zero_iff (L : MonicOperator R)
    (D : WeightedDerivation R) (k l : ℤ) (g y : R) (hg : g ≠ 0) :
    L.gaugeEval D k l (logDerivative D l g) (g * y) = 0 ↔
      L.eval D k y = 0 := by
  rw [L.gaugeEval_eq_zero_iff D k l g (g * y) hg]
  field_simp

/-- Complete algebraic data for a monic changing-weight operator and a nonzero scalar gauge. -/
structure Problem (R : Type*) [Field R] where
  /-- The weighted derivation on the meromorphic function field. -/
  derivation : WeightedDerivation R
  /-- Initial weight of the old equation. -/
  initialWeight : ℤ
  /-- Weight of the scalar gauge. -/
  gaugeWeight : ℤ
  /-- The old monic operator. -/
  operator : MonicOperator R
  /-- The meromorphic scalar gauge. -/
  gauge : R
  /-- The gauge is a nonzero meromorphic germ. -/
  gauge_ne_zero : gauge ≠ 0

/-- Logarithmic weighted derivative of the gauge. -/
def Problem.q (P : Problem R) : R :=
  logDerivative P.derivation P.gaugeWeight P.gauge

/-- The explicitly constructed coefficient of derivative order `j` in the conjugate. -/
def Problem.conjugateCoeff (P : Problem R) (j : ℕ) : R :=
  P.operator.gaugeCoeff P.derivation P.q j

/-- The actual monic conjugate operator constructed from the finite coefficient recurrence. -/
def Problem.conjugateOperator (P : Problem R) : MonicOperator R :=
  P.operator.gauge P.derivation P.q

/-- Evaluation of the constructed conjugate operator. -/
def Problem.conjugateEval (P : Problem R) (y : R) : R :=
  P.conjugateOperator.eval P.derivation (P.initialWeight + P.gaugeWeight) y

/-- The conjugate remains monic of the same positive order. -/
@[simp]
theorem Problem.conjugateCoeff_order (P : Problem R) :
    P.conjugateCoeff P.operator.order = 1 :=
  P.operator.gaugeCoeff_order P.derivation P.q

/-- The constructed coefficient of derivative order `j` has weight `2(s-j)`. -/
theorem Problem.conjugateCoeff_weight (P : Problem R) (W : WeightCalculus P.derivation)
    (hL : ∀ i : ℕ,
      W.hasWeight (2 * ((P.operator.order : ℤ) - (i : ℤ))) (P.operator.coeff i))
    (hg : W.hasWeight P.gaugeWeight P.gauge) (j : ℕ) :
    W.hasWeight (2 * ((P.operator.order : ℤ) - (j : ℤ))) (P.conjugateCoeff j) := by
  exact W.monicOperator_gaugeCoeff P.operator hL (W.logDerivative hg) j

@[simp]
theorem Problem.conjugateOperator_order (P : Problem R) :
    P.conjugateOperator.order = P.operator.order := rfl

/-- The full operator identity over the meromorphic function field. -/
theorem Problem.conjugateEval_eq (P : Problem R) (y : R) :
    P.conjugateEval y =
      P.gauge * P.operator.eval P.derivation P.initialWeight (P.gauge⁻¹ * y) := by
  rw [Problem.conjugateEval, Problem.conjugateOperator,
    P.operator.gauge_eval_eq_gaugeEval]
  exact P.operator.gaugeEval_eq_mul_eval_inv_mul P.derivation P.initialWeight
    P.gaugeWeight P.gauge y P.gauge_ne_zero

/-- Division by the gauge gives the exact two-way solution equivalence. -/
theorem Problem.conjugateEval_eq_zero_iff (P : Problem R) (y : R) :
    P.conjugateEval y = 0 ↔
      P.operator.eval P.derivation P.initialWeight (P.gauge⁻¹ * y) = 0 := by
  rw [P.conjugateEval_eq, mul_eq_zero]
  simp [P.gauge_ne_zero]

/-- Multiplication by the gauge and division by it are inverse on the two solution sets. -/
theorem Problem.conjugateEval_mul_eq_zero_iff (P : Problem R) (y : R) :
    P.conjugateEval (P.gauge * y) = 0 ↔
      P.operator.eval P.derivation P.initialWeight y = 0 := by
  rw [P.conjugateEval_eq_zero_iff]
  have hcancel : P.gauge⁻¹ * (P.gauge * y) = y := by simp [P.gauge_ne_zero]
  rw [hcancel]

end

end MeromorphicScalarGauge
end ModularForm
