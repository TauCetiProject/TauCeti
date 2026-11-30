/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Gaussian sums on lattice translates

The Gaussian mass of a lattice translate is the sum of its real Gaussian weights.
Poisson summation expresses it through the dual lattice at reciprocal scale. This
shows that centering maximizes the sum and controls its growth as the scale increases,
the inputs to Gaussian tail estimates in lattice transference.

The estimates follow Oded Regev, *Transference Theorems*, Lecture 11, equations (1)–(2)
and Lemmas 5–7. We use `SchwartzMap.tsum_eq_tsum_dual_fourier` for Poisson summation.
-/

public noncomputable section

open Complex Module
open scoped FourierTransform Pointwise Real RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

/-- The sum of the Gaussian `exp(-π ‖x‖²/s²)` over the translate `u + L`, at scale `s`. -/
def latticeGaussianSum (s : ℝ) (u : E) : ℝ :=
  ∑' x : L, Real.exp (-(Real.pi / s ^ 2) * ‖u + (x : E)‖ ^ 2)

/-- The Gaussian mass is a sum over the lattice subtype. -/
theorem latticeGaussianSum_def (s : ℝ) (u : E) :
    latticeGaussianSum L s u = ∑' x : L, Real.exp (-(Real.pi / s ^ 2) * ‖u + (x : E)‖ ^ 2) :=
  (rfl)

/-- The Gaussian sum does not depend on the representative of a lattice coset. -/
theorem latticeGaussianSum_eq_of_sub_mem (s : ℝ) {u v : E} (h : u - v ∈ L) :
    latticeGaussianSum L s u = latticeGaussianSum L s v := by
  rw [latticeGaussianSum_def, latticeGaussianSum_def]
  conv_rhs => rw [← (Equiv.addLeft (⟨u - v, h⟩ : L)).tsum_eq]
  have huv : v + (u - v) = u := by abel
  exact tsum_congr fun x ↦ by
    simp only [Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc, huv]

/-- In a zero-dimensional space the Gaussian mass is the contribution of the zero vector. -/
@[simp] theorem latticeGaussianSum_of_subsingleton [Subsingleton E] (s : ℝ) (u : E) :
    latticeGaussianSum L s u = 1 := by
  rw [latticeGaussianSum_def, tsum_eq_single (0 : L) fun x hx ↦ (hx (Subsingleton.elim x 0)).elim]
  simp [Subsingleton.elim u 0]

/-- The Gaussian mass of a translate is nonnegative. -/
theorem latticeGaussianSum_nonneg (s : ℝ) (u : E) : 0 ≤ latticeGaussianSum L s u :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

section NormedSpace

variable [NormedSpace ℝ E]

/-- Scaling the lattice, shift, and Gaussian scale by the same nonzero scalar preserves mass. -/
theorem latticeGaussianSum_smul {c : ℝ} (hc : c ≠ 0) (s : ℝ) (u : E) :
    latticeGaussianSum (c • L) (c * s) (c • u) = latticeGaussianSum L s u := by
  let f := DistribSMul.toLinearMap ℤ E c
  have hf : Function.Injective f := by
    intro x y h
    exact smul_right_injective E hc (by simpa only [f, DistribSMul.toLinearMap_apply] using h)
  let e := (L.equivMapOfInjective f hf).trans
    (LinearEquiv.ofEq _ _ (Submodule.pointwise_smul_def (a := c) (S := L)).symm)
  rw [latticeGaussianSum_def, latticeGaussianSum_def, ← e.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [e, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, f, DistribSMul.toLinearMap_apply]
  simp only [← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp [hc]

/-- At nonzero scale, the Gaussian weights of a discrete lattice translate sum to its mass. -/
theorem hasSum_latticeGaussianSum [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) (u : E) :
    HasSum (fun x : L ↦ Real.exp (-(π / s ^ 2) * ‖u + (x : E)‖ ^ 2))
      (latticeGaussianSum L s u) := by
  rw [latticeGaussianSum_def]
  exact (summable_exp_neg_mul_norm_add_sq L (div_pos Real.pi_pos (sq_pos_of_ne_zero hs)) u).hasSum

/-- The zero vector contributes `1` to the unshifted Gaussian mass of a discrete lattice. -/
theorem one_le_latticeGaussianSum_zero [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) : 1 ≤ latticeGaussianSum L s 0 := by
  simpa [latticeGaussianSum_def] using
    (hasSum_latticeGaussianSum L hs 0).summable.le_tsum (0 : L) (fun _ _ ↦ Real.exp_nonneg _)

/-- Gaussian mass is monotone in the positive scale. -/
theorem latticeGaussianSum_mono [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (u : E) :
    latticeGaussianSum L s u ≤ latticeGaussianSum L t u := by
  rw [latticeGaussianSum_def, latticeGaussianSum_def]
  refine (hasSum_latticeGaussianSum L hs.ne' u).summable.tsum_le_tsum (fun x ↦ ?_)
    (hasSum_latticeGaussianSum L (hs.trans_le hst).ne' u).summable
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_ne_zero hs.ne')
    (pow_le_pow_left₀ hs.le hst 2)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Poisson summation for a shifted Gaussian. The dual sum has reciprocal scale and the
positive Fourier phase. -/
theorem latticeGaussianSum_eq_tsum_dual [MeasurableSpace E] [BorelSpace E] {s : ℝ}
    (hs : 0 < s) (u : E) :
    (latticeGaussianSum L s u : ℂ) = (covolume L : ℂ)⁻¹ * (s : ℂ) ^ finrank ℝ E *
      ∑' y : dual L, (Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫) := by
  have hb : 0 < ((Real.pi / s ^ 2 : ℝ) : ℂ).re := div_pos Real.pi_pos (sq_pos_of_ne_zero hs.ne')
  have hsum : (latticeGaussianSum L s u : ℂ) = ∑' x : L, SchwartzMap.gaussian hb (u + x) := by
    rw [latticeGaussianSum_def, ofReal_tsum]
    simp only [SchwartzMap.coe_gaussian_ofReal, neg_mul]
  -- The Fourier multiplier at positive scale is the integer power `s^dim`.
  have hF (w : E) : 𝓕 (SchwartzMap.gaussian hb : E → ℂ) w =
      (s : ℂ) ^ finrank ℝ E * (Real.exp (-(π * s ^ 2) * ‖w‖ ^ 2) : ℂ) := by
    have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hbase : (π : ℂ) / (↑(π / s ^ 2 : ℝ) : ℂ) = (s : ℂ) ^ 2 := by
      push_cast
      field_simp
    have hpow : ((s : ℂ) ^ 2) ^ (finrank ℝ E / 2 : ℂ) = (s : ℂ) ^ finrank ℝ E := by
      have hr : (s ^ 2) ^ ((finrank ℝ E : ℝ) / 2) = s ^ finrank ℝ E := by
        rw [← Real.rpow_two s, ← Real.rpow_mul hs.le, mul_div_cancel₀ _ (by norm_num),
          Real.rpow_natCast]
      simpa only [ofReal_pow, ofReal_div, ofReal_natCast, ofReal_ofNat,
        ofReal_cpow (sq_nonneg s)] using congrArg Complex.ofReal hr
    rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb, hbase, hpow, ofReal_exp]
    congr 2
    push_cast
    field_simp
  rw [hsum, SchwartzMap.tsum_eq_tsum_dual_fourier]
  simp_rw [hF, inv_pow, div_inv_eq_mul, mul_assoc]
  rw [tsum_mul_left]

/-- The unshifted Gaussian sum is the dual sum at reciprocal scale, multiplied by
`s^dim / covolume L`. -/
theorem latticeGaussianSum_zero_eq [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) :
    latticeGaussianSum L s 0 = (covolume L)⁻¹ * s ^ finrank ℝ E *
      latticeGaussianSum (dual L) s⁻¹ 0 := by
  apply ofReal_injective
  simpa only [zero_add, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, ofReal_mul, ofReal_inv, ofReal_pow, latticeGaussianSum_def (dual L), ofReal_tsum]
    using latticeGaussianSum_eq_tsum_dual L hs (0 : E)

/-- Among all translates of a full lattice, the unshifted lattice maximizes Gaussian mass. -/
theorem latticeGaussianSum_le_latticeGaussianSum_zero {s : ℝ} (hs : 0 < s) (u : E) :
    latticeGaussianSum L s u ≤ latticeGaussianSum L s 0 := by
  borelize E
  have hn (v : E) : ‖(latticeGaussianSum L s v : ℂ)‖ = latticeGaussianSum L s v := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (latticeGaussianSum_nonneg L s v)]
  have hterm (y : dual L) :
      ‖(Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫)‖ =
      Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    simp [mul_assoc]
  have hvol : 0 ≤ covolume L := covolume_nonneg L
  rw [← hn u, latticeGaussianSum_eq_tsum_dual L hs, latticeGaussianSum_zero_eq L hs]
  simp only [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs.le, abs_of_nonneg hvol]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr hvol) (pow_nonneg hs.le _))
  rw [latticeGaussianSum_def]
  have hsum := norm_tsum_le_tsum_norm
    ((hasSum_latticeGaussianSum (dual L) (inv_ne_zero hs.ne') 0).summable.congr
      fun y ↦ by rw [hterm, zero_add])
  simp_rw [hterm] at hsum
  simpa only [zero_add] using hsum

/-- Increasing the scale from `t` to `s` increases the Gaussian mass of any translate by
at most the volume scaling factor `(s/t)^dim`, relative to the unshifted lattice at `t`. -/
theorem latticeGaussianSum_le_div_pow_mul {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (u : E) :
    latticeGaussianSum L s u ≤ (s / t) ^ finrank ℝ E * latticeGaussianSum L t 0 := by
  borelize E
  have hs := ht.trans_le hts
  have hscale := latticeGaussianSum_mono (dual L) (inv_pos.mpr hs) (inv_anti₀ ht hts) (0 : E)
  calc
    _ ≤ latticeGaussianSum L s 0 := latticeGaussianSum_le_latticeGaussianSum_zero L hs u
    _ = (covolume L)⁻¹ * s ^ finrank ℝ E * latticeGaussianSum (dual L) s⁻¹ 0 :=
      latticeGaussianSum_zero_eq L hs
    _ ≤ (covolume L)⁻¹ * s ^ finrank ℝ E * latticeGaussianSum (dual L) t⁻¹ 0 :=
      mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (inv_nonneg.mpr (covolume_nonneg L)) (pow_nonneg hs.le _))
    _ = _ := by rw [latticeGaussianSum_zero_eq L ht, div_pow]; field_simp

/-- Outside the open ball of radius `r`, the unit-scale Gaussian mass on a translate is bounded
by the unshifted unit-scale mass times `σ^dim exp(-π(1 - 1/σ²)r²)` for any `σ ≥ 1`. -/
theorem tsum_gaussian_outside_le {σ r : ℝ} (hσ : 1 ≤ σ) (hr : 0 ≤ r) (u : E) :
    (∑' x : {x : L // r ≤ ‖u + (x : E)‖}, Real.exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤
      Real.exp (-(π - π / σ ^ 2) * r ^ 2) * (σ ^ finrank ℝ E * latticeGaussianSum L 1 0) := by
  let A : Set L := {x | r ≤ ‖u + (x : E)‖}
  let g : L → ℝ := fun x ↦ Real.exp (-(π / σ ^ 2) * ‖u + (x : E)‖ ^ 2)
  let c := Real.exp (-(π - π / σ ^ 2) * r ^ 2)
  have hσpos := zero_lt_one.trans_le hσ
  have hg : Summable g := (hasSum_latticeGaussianSum L hσpos.ne' u).summable
  have hc : 0 ≤ c := Real.exp_nonneg _
  calc
    _ ≤ ∑' x : A, c * g x := by
      refine ((summable_exp_neg_mul_norm_add_sq L Real.pi_pos u).subtype (· ∈ A)).tsum_le_tsum
        (fun x ↦ ?_) ((hg.subtype (· ∈ A)).mul_left c)
      dsimp only [c, g]
      rw [← Real.exp_add, Real.exp_le_exp]
      have hcoeff : 0 ≤ π - π / σ ^ 2 := sub_nonneg.mpr <|
        div_le_self Real.pi_pos.le (one_le_pow₀ hσ)
      have hx := pow_le_pow_left₀ hr x.property 2
      linarith only [mul_le_mul_of_nonneg_left hx hcoeff]
    _ ≤ c * latticeGaussianSum L σ u := by
      rw [tsum_mul_left, latticeGaussianSum_def]
      exact mul_le_mul_of_nonneg_left (hg.tsum_subtype_le g A (fun _ ↦ Real.exp_nonneg _)) hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [div_one] using latticeGaussianSum_le_div_pow_mul L zero_lt_one hσ u) hc

/-- The unit-scale Gaussian mass of the points outside the open ball of radius `√dim`, on any
translate, is at most `(2 exp(-3π/4))^dim` times the total unshifted mass. -/
theorem tsum_gaussian_outside_sqrt_finrank_le (u : E) :
    (∑' x : {x : L // √(finrank ℝ E : ℝ) ≤ ‖u + (x : E)‖},
      Real.exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤
        (2 * Real.exp (-3 * π / 4)) ^ finrank ℝ E * latticeGaussianSum L 1 0 := by
  refine (tsum_gaussian_outside_le L one_le_two (Real.sqrt_nonneg _) u).trans_eq ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← Real.exp_natCast_mul]
  have h : -(π - π / (2 : ℝ) ^ 2) = -3 * π / 4 := by ring
  rw [h, mul_comm (finrank ℝ E : ℝ) (-3 * π / 4)]
  ac_rfl

end ZLattice
