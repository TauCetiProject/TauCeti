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
import TauCeti.Analysis.Fourier.Poisson.Lattice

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
def gaussianSum (s : ℝ) (u : E) : ℝ :=
  ∑' x : L, Real.exp (-(Real.pi / s ^ 2) * ‖u + (x : E)‖ ^ 2)

/-- The Gaussian mass is a sum over the lattice subtype. -/
theorem gaussianSum_def (s : ℝ) (u : E) :
    gaussianSum L s u = ∑' x : L, Real.exp (-(Real.pi / s ^ 2) * ‖u + (x : E)‖ ^ 2) :=
  (rfl)

/-- The unit-scale Gaussian mass of the unshifted lattice, written with the plain weights. -/
theorem gaussianSum_one_zero :
    gaussianSum L 1 0 = ∑' x : L, Real.exp (-π * ‖(x : E)‖ ^ 2) := by
  simp only [gaussianSum_def, one_pow, div_one, zero_add]

/-- The Gaussian sum does not depend on the representative of a lattice coset. -/
theorem gaussianSum_eq_of_sub_mem (s : ℝ) {u v : E} (h : u - v ∈ L) :
    gaussianSum L s u = gaussianSum L s v := by
  rw [gaussianSum_def, gaussianSum_def]
  conv_rhs => rw [← (Equiv.addLeft (⟨u - v, h⟩ : L)).tsum_eq]
  have huv : v + (u - v) = u := by abel
  exact tsum_congr fun x ↦ by
    simp only [Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc, huv]

/-- In a zero-dimensional space the Gaussian mass is the contribution of the zero vector. -/
@[simp] theorem gaussianSum_of_subsingleton [Subsingleton E] (s : ℝ) (u : E) :
    gaussianSum L s u = 1 := by
  rw [gaussianSum_def, tsum_eq_single (0 : L) fun x hx ↦ (hx (Subsingleton.elim x 0)).elim]
  simp [Subsingleton.elim u 0]

/-- The Gaussian mass of a translate is nonnegative. -/
theorem gaussianSum_nonneg (s : ℝ) (u : E) : 0 ≤ gaussianSum L s u :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

section NormedSpace

variable [NormedSpace ℝ E]

/-- Scaling the lattice, shift, and Gaussian scale by the same nonzero scalar preserves mass. -/
theorem gaussianSum_smul {c : ℝ} (hc : c ≠ 0) (s : ℝ) (u : E) :
    gaussianSum (c • L) (c * s) (c • u) = gaussianSum L s u := by
  let f := DistribSMul.toLinearMap ℤ E c
  have hf : Function.Injective f := by
    intro x y h
    exact smul_right_injective E hc (by simpa only [f, DistribSMul.toLinearMap_apply] using h)
  let e := (L.equivMapOfInjective f hf).trans
    (LinearEquiv.ofEq _ _ (Submodule.pointwise_smul_def (a := c) (S := L)).symm)
  rw [gaussianSum_def, gaussianSum_def, ← e.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [e, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, f, DistribSMul.toLinearMap_apply]
  simp only [← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp [hc]

/-- At nonzero scale, the Gaussian weights of a discrete lattice translate sum to its mass. -/
theorem hasSum_gaussianSum [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) (u : E) :
    HasSum (fun x : L ↦ Real.exp (-(π / s ^ 2) * ‖u + (x : E)‖ ^ 2))
      (gaussianSum L s u) := by
  rw [gaussianSum_def]
  exact (summable_exp_neg_mul_norm_add_sq L (div_pos Real.pi_pos (sq_pos_of_ne_zero hs)) u).hasSum

/-- The unshifted Gaussian mass at nonzero scale is `1` plus the mass of the nonzero vectors. -/
theorem gaussianSum_zero_eq_one_add_tsum_ne_zero [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) :
    gaussianSum L s 0 = 1 + ∑' x : {x : L // x ≠ 0},
      Real.exp (-(π / s ^ 2) * ‖(x.val : E)‖ ^ 2) := by
  classical
  let f (x : L) := Real.exp (-(π / s ^ 2) * ‖(x : E)‖ ^ 2)
  calc
    gaussianSum L s 0 = 1 + ∑' x : L, ({y : L | y ≠ 0} : Set L).indicator f x := by
      simpa only [gaussianSum_def, zero_add, Submodule.coe_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, Real.exp_zero, Set.indicator_apply, Set.mem_ofPred_eq, ite_not, f] using
        (hasSum_gaussianSum L hs 0).summable.tsum_eq_add_tsum_ite (0 : L)
    -- The subtype of nonzero vectors is the coercion of the set used in `tsum_subtype`.
    _ = _ := congrArg (1 + ·) (tsum_subtype {y : L | y ≠ 0} f).symm

/-- The zero vector contributes `1` to the unshifted Gaussian mass of a discrete lattice. -/
theorem one_le_gaussianSum_zero [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) : 1 ≤ gaussianSum L s 0 := by
  simpa [gaussianSum_def] using
    (hasSum_gaussianSum L hs 0).summable.le_tsum (0 : L) (fun _ _ ↦ Real.exp_nonneg _)

/-- Gaussian mass is monotone in the positive scale. -/
theorem gaussianSum_mono [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (u : E) :
    gaussianSum L s u ≤ gaussianSum L t u := by
  rw [gaussianSum_def, gaussianSum_def]
  refine (hasSum_gaussianSum L hs.ne' u).summable.tsum_le_tsum (fun x ↦ ?_)
    (hasSum_gaussianSum L (hs.trans_le hst).ne' u).summable
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_ne_zero hs.ne')
    (pow_le_pow_left₀ hs.le hst 2)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Poisson summation for a shifted Gaussian. The dual sum has reciprocal scale and the
positive Fourier phase. -/
theorem gaussianSum_eq_tsum_dual [MeasurableSpace E] [BorelSpace E] {s : ℝ}
    (hs : 0 < s) (u : E) :
    (gaussianSum L s u : ℂ) = (covolume L : ℂ)⁻¹ * (s : ℂ) ^ finrank ℝ E *
      ∑' y : dual L, (Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫) := by
  have hb : 0 < ((Real.pi / s ^ 2 : ℝ) : ℂ).re := div_pos Real.pi_pos (sq_pos_of_ne_zero hs.ne')
  have hsum : (gaussianSum L s u : ℂ) = ∑' x : L, SchwartzMap.gaussian hb (u + x) := by
    rw [gaussianSum_def, ofReal_tsum]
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

/-- **Poisson summation in cosine form.** The Gaussian mass of the translate `u + L` at scale `s`
is `s ^ dim / covolume L` times the cosine-weighted Gaussian sum over the dual lattice at
reciprocal scale. -/
theorem gaussianSum_eq_tsum_dual_cos [MeasurableSpace E] [BorelSpace E] {s : ℝ}
    (hs : 0 < s) (u : E) :
    gaussianSum L s u = (covolume L)⁻¹ * s ^ finrank ℝ E *
      ∑' y : dual L, Real.exp (-(π / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) *
        Real.cos (2 * π * ⟪(y : E), u⟫) := by
  have h := congrArg Complex.re (gaussianSum_eq_tsum_dual L hs u)
  have hsum : Summable fun y : dual L ↦
      (Real.exp (-(π / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫) := by
    refine (summable_exp_neg_mul_norm_add_sq (dual L)
      (div_pos Real.pi_pos (sq_pos_of_pos (inv_pos.mpr hs))) 0).of_norm_bounded fun y ↦ le_of_eq ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      show 2 * (π : ℂ) * I * ⟪u, (y : E)⟫ = ((2 * π * ⟪u, (y : E)⟫ : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  simp only [ofReal_re, ← ofReal_inv, ← ofReal_pow, ← ofReal_mul, re_ofReal_mul,
    re_tsum hsum] at h
  rw [h]
  congr 1
  refine tsum_congr fun y ↦ ?_
  rw [show 2 * (π : ℂ) * I * ⟪u, (y : E)⟫ = ((2 * π * ⟪(y : E), u⟫ : ℝ) : ℂ) * I by
      rw [real_inner_comm]; push_cast; ring,
    exp_ofReal_mul_I_re, neg_mul]

/-- The unshifted Gaussian sum is the dual sum at reciprocal scale, multiplied by
`s^dim / covolume L`. -/
theorem gaussianSum_zero_eq [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) :
    gaussianSum L s 0 = (covolume L)⁻¹ * s ^ finrank ℝ E *
      gaussianSum (dual L) s⁻¹ 0 := by
  apply ofReal_injective
  simpa only [zero_add, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, ofReal_mul, ofReal_inv, ofReal_pow, gaussianSum_def (dual L), ofReal_tsum]
    using gaussianSum_eq_tsum_dual L hs (0 : E)

/-- Among all translates of a full lattice, the unshifted lattice maximizes Gaussian mass. -/
theorem gaussianSum_le_gaussianSum_zero {s : ℝ} (hs : 0 < s) (u : E) :
    gaussianSum L s u ≤ gaussianSum L s 0 := by
  borelize E
  have hn (v : E) : ‖(gaussianSum L s v : ℂ)‖ = gaussianSum L s v := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianSum_nonneg L s v)]
  have hterm (y : dual L) :
      ‖(Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * I * ⟪u, (y : E)⟫)‖ =
      Real.exp (-(Real.pi / (s⁻¹) ^ 2) * ‖(y : E)‖ ^ 2) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    simp [mul_assoc]
  have hvol : 0 ≤ covolume L := covolume_nonneg L
  rw [← hn u, gaussianSum_eq_tsum_dual L hs, gaussianSum_zero_eq L hs]
  simp only [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs.le, abs_of_nonneg hvol]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr hvol) (pow_nonneg hs.le _))
  rw [gaussianSum_def]
  have hsum := norm_tsum_le_tsum_norm
    ((hasSum_gaussianSum (dual L) (inv_ne_zero hs.ne') 0).summable.congr
      fun y ↦ by rw [hterm, zero_add])
  simp_rw [hterm] at hsum
  simpa only [zero_add] using hsum

/-- Increasing the scale from `t` to `s` increases the Gaussian mass of any translate by
at most the volume scaling factor `(s/t)^dim`, relative to the unshifted lattice at `t`. -/
theorem gaussianSum_le_div_pow_mul {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (u : E) :
    gaussianSum L s u ≤ (s / t) ^ finrank ℝ E * gaussianSum L t 0 := by
  borelize E
  have hs := ht.trans_le hts
  have hscale := gaussianSum_mono (dual L) (inv_pos.mpr hs) (inv_anti₀ ht hts) (0 : E)
  calc
    _ ≤ gaussianSum L s 0 := gaussianSum_le_gaussianSum_zero L hs u
    _ = (covolume L)⁻¹ * s ^ finrank ℝ E * gaussianSum (dual L) s⁻¹ 0 :=
      gaussianSum_zero_eq L hs
    _ ≤ (covolume L)⁻¹ * s ^ finrank ℝ E * gaussianSum (dual L) t⁻¹ 0 :=
      mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (inv_nonneg.mpr (covolume_nonneg L)) (pow_nonneg hs.le _))
    _ = _ := by rw [gaussianSum_zero_eq L ht, div_pow]; field_simp

/-- Outside the open ball of radius `r`, the unit-scale Gaussian mass on a translate is bounded
by the unshifted unit-scale mass times `σ^dim exp(-π(1 - 1/σ²)r²)` for any `σ ≥ 1`. -/
theorem tsum_gaussian_outside_le {σ r : ℝ} (hσ : 1 ≤ σ) (hr : 0 ≤ r) (u : E) :
    (∑' x : {x : L // r ≤ ‖u + (x : E)‖}, Real.exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤
      Real.exp (-(π - π / σ ^ 2) * r ^ 2) * (σ ^ finrank ℝ E * gaussianSum L 1 0) := by
  let A : Set L := {x | r ≤ ‖u + (x : E)‖}
  let g : L → ℝ := fun x ↦ Real.exp (-(π / σ ^ 2) * ‖u + (x : E)‖ ^ 2)
  let c := Real.exp (-(π - π / σ ^ 2) * r ^ 2)
  have hσpos := zero_lt_one.trans_le hσ
  have hg : Summable g := (hasSum_gaussianSum L hσpos.ne' u).summable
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
    _ ≤ c * gaussianSum L σ u := by
      rw [tsum_mul_left, gaussianSum_def]
      exact mul_le_mul_of_nonneg_left (hg.tsum_subtype_le g A (fun _ ↦ Real.exp_nonneg _)) hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [div_one] using gaussianSum_le_div_pow_mul L zero_lt_one hσ u) hc

/-- The unit-scale Gaussian mass of the points outside the open ball of radius `√dim`, on any
translate, is at most `(2 exp(-3π/4))^dim` times the total unshifted mass. -/
theorem tsum_gaussian_outside_sqrt_finrank_le (u : E) :
    (∑' x : {x : L // √(finrank ℝ E : ℝ) ≤ ‖u + (x : E)‖},
      Real.exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤
        (2 * Real.exp (-3 * π / 4)) ^ finrank ℝ E * gaussianSum L 1 0 := by
  refine (tsum_gaussian_outside_le L one_le_two (Real.sqrt_nonneg _) u).trans_eq ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← Real.exp_natCast_mul]
  have h : -(π - π / (2 : ℝ) ^ 2) = -3 * π / 4 := by ring
  rw [h, mul_comm (finrank ℝ E : ℝ) (-3 * π / 4)]
  ac_rfl

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A translate by a vector orthogonal to `x` moves `x` perpendicularly away from the origin. -/
theorem exp_neg_pi_mul_norm_add_sq_of_inner_eq_zero {u x : E} (h : ⟪x, u⟫ = 0) :
    Real.exp (-π * ‖u + x‖ ^ 2) = Real.exp (-π * ‖u‖ ^ 2) * Real.exp (-π * ‖x‖ ^ 2) := by
  rw [← Real.exp_add, norm_add_sq_real, real_inner_comm, h]
  ring_nf

/-- If `u` has norm at most `r` and is orthogonal to every vector of `L` of norm less than `r`,
then for every `σ ≥ 1` the Gaussian mass of `u + L` is at most
`exp(-π‖u‖²) + σⁿ exp(-π(1 - 1/σ²)(r - ‖u‖)²)` times the mass of `L`. The short vectors are
moved perpendicularly by `u`, and the long ones stay outside the ball of radius `r - ‖u‖`. -/
theorem gaussianSum_le_of_forall_inner_eq_zero {r σ : ℝ} (hσ : 1 ≤ σ) {u : E} (hur : ‖u‖ ≤ r)
    (hu : ∀ x ∈ L, ‖x‖ < r → ⟪x, u⟫ = 0) :
    gaussianSum L 1 u ≤ (Real.exp (-π * ‖u‖ ^ 2) +
      Real.exp (-(π - π / σ ^ 2) * (r - ‖u‖) ^ 2) * σ ^ finrank ℝ E) * gaussianSum L 1 0 := by
  classical
  set S : Set L := {x | ‖(x : E)‖ < r}
  let f (x : L) : ℝ := Real.exp (-π * ‖u + (x : E)‖ ^ 2)
  let g (x : L) : ℝ := Real.exp (-π * ‖(x : E)‖ ^ 2)
  have hf : Summable f := summable_exp_neg_mul_norm_add_sq L Real.pi_pos u
  have hg : Summable g := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos 0
  have hmass : gaussianSum L 1 u = ∑' x : L, f x := by
    simp only [gaussianSum_def, one_pow, div_one, f]
  -- Short vectors: the translate is perpendicular.
  have hshort : ∑' x : L, S.indicator f x ≤ Real.exp (-π * ‖u‖ ^ 2) * gaussianSum L 1 0 := by
    rw [gaussianSum_one_zero, ← tsum_mul_left]
    refine (hf.indicator S).tsum_le_tsum (fun x ↦ ?_) (hg.mul_left _)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (exp_neg_pi_mul_norm_add_sq_of_inner_eq_zero (hu x x.property hx)).le
    · rw [Set.indicator_of_notMem hx]
      positivity
  -- Long vectors: their translates avoid the ball of radius `r - ‖u‖`.
  have hlong : ∑' x : L, Sᶜ.indicator f x ≤
      Real.exp (-(π - π / σ ^ 2) * (r - ‖u‖) ^ 2) * σ ^ finrank ℝ E * gaussianSum L 1 0 := by
    let T : Set L := {x | r - ‖u‖ ≤ ‖u + (x : E)‖}
    have hST : Sᶜ ⊆ T := fun x hx ↦ by
      have hx : r ≤ ‖(x : E)‖ := not_lt.mp hx
      have := norm_sub_norm_le (x : E) (-u)
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      simp only [T, Set.mem_ofPred_eq]
      linarith
    calc
      _ ≤ ∑' x : L, T.indicator f x :=
        (hf.indicator _).tsum_le_tsum (Set.indicator_le_indicator_of_subset hST
          fun _ ↦ Real.exp_nonneg _) (hf.indicator _)
      _ = ∑' x : T, f x := (tsum_subtype T f).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact tsum_gaussian_outside_le L hσ (sub_nonneg.mpr hur) u
  rw [hmass, ← hf.tsum_subtype_add_tsum_subtype_compl S, tsum_subtype, tsum_subtype, add_mul]
  linarith

end ZLattice
