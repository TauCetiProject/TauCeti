/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The unit circle: the unit sphere of `ℂ`, the exponential and the coordinate function

Mathlib's unit circle `Circle` is a type synonym for the unit sphere `sphere (0 : ℂ) 1`, carrying
its group structure.  This file records the identification as a homeomorphism, so that results
stated for unit spheres of real normed spaces (such as their CW structures) apply to `Circle`
without unfolding the synonym.

It also packages the exponential `t ↦ exp (i t)` as a continuous homomorphism from the real line,
computes its velocity `i exp (i t)`, and records that the coordinate function `z ↦ z` is a
unitary element of `C(S¹, ℂ)`. Finally, it parametrizes the upper semicircle by the real part, so
that the circle is two closed intervals glued at their endpoints `±1`.

## Main declarations

* `Circle.coe_mul_zpow_injective`: recovery of a circle point and an integer exponent from
  their scaled product for a nonzero base of norm different from one.
* `Circle.homeomorphSphere`: `Circle ≃ₜ sphere (0 : ℂ) 1`, the identity on underlying complex
  numbers, with `Circle.homeomorphSphere_one` (it sends `1` to `1`),
  `Circle.coe_homeomorphSphere_exp_re` and `Circle.coe_homeomorphSphere_exp_im`
  computing the real and imaginary parts of `exp (i x)` on the sphere, and
  `Circle.pathConnectedSpace_sphere`: the unit sphere of `ℂ` is path-connected.
* `AddCircle.homeomorphUnitSphere`: `AddCircle T ≃ₜ sphere (0 : ℂ) 1`, `[s] ↦ e^{2πis/T}`, with
  its values `1` and `-1` at `0` and `T / 2`.
* `Circle.expContinuousMonoidHom`: `t ↦ exp (i t)` as a continuous homomorphism
  `Multiplicative ℝ →ₜ* Circle`.
* `Circle.coordinate`: the coordinate function `z ↦ z` in `C(S¹, ℂ)`, and
  `Circle.coordinate_mem_unitary`.
* `Circle.conj_coe_mul_mul_coe_mul`: `conj (a z) * (a w) = conj z * w` for `a` on the circle.
* `Circle.re_sq_add_im_sq`, `Circle.coe_mul_conj` and `Circle.coe_add_inv_coe`:
  `Re z ^ 2 + Im z ^ 2 = 1`, `z * conj z = 1` and `z + z⁻¹ = 2 Re z` on the circle,
  and `Complex.re_sq_add_im_sq_of_mem_sphere`, the first identity for a point of
  `sphere (0 : ℂ) 1`.
* `Circle.coe_sub_ne_zero` and `Circle.one_sub_mul_inv_coe_ne_zero`: `z - w ≠ 0` and
  `1 - w z⁻¹ ≠ 0` for `z` on the circle and `‖w‖ ≠ 1`.
* `Complex.zpow_mul_conj_zpow_of_mem_sphere`: `z ^ k * conj (z ^ m) = z ^ (k - m)` for a point
  of `sphere (0 : ℂ) 1`, and `Complex.zpow_mul_conj_sub_eq_neg_of_mem_sphere`: there
  `z ^ k * conj a - a = -(z ^ k * conj (z ^ k * conj a - a))`.
* `Circle.conj_coe_mul_self`: `conj z * z = 1`
  on the circle, `Circle.inv_conj_coe` and `Complex.inv_conj_eq_self_of_norm_eq_one`:
  `(conj z)⁻¹ = z` on the circle and for `‖z‖ = 1`,
  `Circle.add_mul_coe_eq_coe_mul_conj_mul_add`: `p + t u = u (conj u · p + t)`, and
  `Circle.im_conj_mul_ne_zero_iff`: the line `t ↦ p + t u` avoids `0` iff `conj u · p` is not real.
* `Circle.im_conj_mul_add_smul` and `Circle.im_conj_mul_smul_I_mul`: `Im (conj e · z)` is constant
  along the direction `e`, and equals `r` at the point `r i e`.
* `Complex.exists_eq_exp_two_mul_I_of_norm_eq_one`: a point of modulus one other than `±1`
  has the form `exp (± 2 φ i)` with `0 < φ < π / 2`.
* `Circle.exp_pow_eq_neg_one` and `Circle.mixed_power_rotation_factor`: power identities for
  complex exponentials on the circle.
* `Complex.exists_circle_eq_add_div_two`: every point of the closed unit disc is the midpoint of
  two points of the circle.
* `Circle.exists_pow_nat_eq` and `Circle.instIsRootableByNat`: the circle group has roots of every
  positive integral degree.
* `Circle.isSquare`: every point of the circle is a square.
* `Circle.exp_pow_eq_one_iff`: `exp (i θ)` is an `n`-th root of unity exactly when `θ` is an
  integer multiple of `2π / n`.
* `Circle.exp_mul_eq_exp_mul_iff`: for `c ≠ 0`, the map `t ↦ exp (i c t)` takes equal values exactly
  at parameters that differ by an integer multiple of `2π / c`.
* `Circle.isOfFinOrder_exp_two_pi_mul_iff`: `exp (2π i x)` has finite order exactly when `x` is
  rational, and `Circle.exists_not_isOfFinOrder`: the circle has a point of infinite order.
* `Circle.denseRange_zpow_of_not_isOfFinOrder`: the integer powers of a point of infinite order are
  dense in the circle.
* `Circle.exp_neg_arg_mul_self`: rotating `x : ℂ` by `exp (-i arg x)` gives `‖x‖`, and
  `Circle.continuousAt_exp_neg_arg`: the phase `x ↦ exp (-i arg x)` is continuous away from `0`.
* `Circle.norm_exp_neg_arg_conj_mul_mul_sub`: rotating `z` by `exp (-i arg (conj a * z))` moves it
  to the ray through `a`, at distance `|‖z‖ - ‖a‖|` from `a`.
* `Circle.inv_eq_self_iff`: the points of the circle equal to their inverses are `1` and `-1`,
  and `Circle.sq_eq_one_iff`: so are its square roots of unity.
* `Circle.instInfinite`: the circle is infinite.
* `Circle.finite_setOf_sq_eq_one_pi`, `Circle.infinite_setOf_sq_eq_one_pi`: a power of the circle
  has finitely many elements of order at most two exactly when the exponent is finite. Hence an
  infinite power of the circle does not embed in a finite one
  (`MonoidHom.not_injective_pi_circle`, `Circle.isEmpty_pi_mulEquiv_pi`).
* `Circle.im_coe_eq_zero_iff`: the real points of the circle are `1` and `-1`.
* `Circle.upperSemicircle`: the parametrization `x ↦ x + √(1 - x²) I` of the upper semicircle by
  `[-1, 1]`; with its inverse it covers the circle (`Circle.exists_upperSemicircle_eq_or_inv_eq`),
  meeting the lower semicircle only at `±1` (`Circle.upperSemicircle_eq_inv_iff`).
* `Circle.sq_exp_mul_inv`: the square of the quotient of `exp(jθ)` by `exp(kθ)` is the power
  `exp(2θ)^(j - k)`.
* `Circle.sq_mul_inv_ne_one`: `(d e⁻¹)² ≠ 1` for unit directions `d` and `e` that are not
  parallel.
* `Circle.isCyclic_of_finite`: every finite subgroup of the circle is cyclic.
* `Circle.mem_iff_pow_natCard_eq_one`: a finite subgroup of the circle with `N` elements is the
  group of `N`-th roots of unity.
* `Circle.continuousOn_coe_inv`, `Circle.differentiableAt_coe_inv` and `Circle.contDiff_coe_inv`:
  the pointwise inverse of a continuous, differentiable, respectively `Cⁿ`, circle-valued map is
  continuous, differentiable, respectively `Cⁿ`.
* `Circle.contDiff_coe_of_mul_eq_norm`: a circle-valued map `u` with `u h = |h|` for a
  nowhere-vanishing `h` is `|h| / h`, so it is as regular as `h`.
* `Circle.coe_mem_unitary` and `TauCeti.circleEquivUnitary`: inclusion of `Circle` into
  `unitary ℂ` and the topological group isomorphism `Circle ≃ₜ* unitary ℂ`.
* `Circle.continuous_toUnits`: the inclusion `Circle →* ℂˣ` is continuous.
* `TauCeti.hasDerivAt_coe_circleExp`: the velocity of `t ↦ exp (t i)` at `t` is `i exp (t i)`.
* `TauCeti.hasFDerivAt_circleExp_mul_ofReal` and `TauCeti.fderiv_circleExp_mul_ofReal_apply`: the
  differential of a map `e^{iθ} r` in polar form, with real-valued angle `θ` and radius `r`, is
  `e^{iθ} (dr + i r dθ)`.
-/

public section

noncomputable section

open Metric
open scoped ComplexConjugate

namespace Complex

/-- A complex number `Q ≠ ±1` of modulus one is `exp (± 2 φ i)` with `0 < φ < π / 2`. -/
theorem exists_eq_exp_two_mul_I_of_norm_eq_one {Q : ℂ} (hQ : ‖Q‖ = 1)
    (hQ₁ : Q ≠ 1) (hQ₂ : Q ≠ -1) :
    ∃ φ θ : ℝ, 0 < φ ∧ φ < Real.pi / 2 ∧ (θ = φ ∨ θ = -φ) ∧
      Q = Complex.exp (2 * Complex.I * θ) := by
  have hexp : Complex.exp (Q.arg * Complex.I) = Q := by
    simpa [hQ] using Complex.norm_mul_exp_arg_mul_I Q
  have h₀ : Q.arg ≠ 0 := fun h ↦ hQ₁ (by rw [← hexp, h]; simp)
  have hπ : Q.arg ≠ Real.pi := fun h ↦ hQ₂ (by rw [← hexp, h, Complex.exp_pi_mul_I])
  refine ⟨|Q.arg / 2|, Q.arg / 2, abs_pos.2 (by simpa using h₀), ?_, ?_, ?_⟩
  · have h₁ := (Complex.arg_le_pi Q).lt_of_ne hπ
    have h₂ := Complex.neg_pi_lt_arg Q
    rw [abs_lt]
    constructor <;> linarith
  · rcases abs_choice (Q.arg / 2) with h | h
    · exact .inl h.symm
    · exact .inr (by rw [h, neg_neg])
  · push_cast
    rw [show 2 * Complex.I * (Q.arg / 2 : ℂ) = Q.arg * Complex.I by ring, hexp]

end Complex

namespace Circle

/-- For nonzero `r` with `‖r‖ ≠ 1`, the product `z * r ^ k` determines both the point
`z` on the unit circle and the integer `k`. -/
theorem coe_mul_zpow_injective {r : ℂ} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1) :
    Function.Injective (fun p : Circle × ℤ => (p.1 : ℂ) * r ^ p.2) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hij := congrArg norm h
  simp only [norm_mul, Circle.norm_coe, one_mul, norm_zpow,
    (zpow_right_injective₀ (norm_pos_iff.mpr hr) hu).eq_iff] at hij
  subst j
  exact Prod.ext (Circle.coe_injective (mul_right_cancel₀ (zpow_ne_zero i hr) h)) rfl

/-- The unit circle `Circle` is homeomorphic to the unit sphere `sphere (0 : ℂ) 1`, by the identity
on underlying complex numbers. -/
def homeomorphSphere : Circle ≃ₜ sphere (0 : ℂ) 1 :=
  Homeomorph.refl _

@[simp]
theorem coe_homeomorphSphere_apply (z : Circle) : (homeomorphSphere z : ℂ) = z :=
  (rfl)

@[simp]
theorem coe_homeomorphSphere_symm_apply (z : sphere (0 : ℂ) 1) :
    (homeomorphSphere.symm z : ℂ) = z :=
  (rfl)

/-- `Circle.homeomorphSphere` sends `1` to the point `1` of the unit sphere of `ℂ`. -/
@[simp]
theorem homeomorphSphere_one : homeomorphSphere 1 = 1 :=
  Subtype.ext coe_one

/-- The unit sphere `sphere (0 : ℂ) 1` is path-connected, being homeomorphic to `Circle`. -/
instance pathConnectedSpace_sphere : PathConnectedSpace (sphere (0 : ℂ) 1) :=
  homeomorphSphere.surjective.pathConnectedSpace homeomorphSphere.continuous

/-- The real part of `exp (i x)`, read on the unit sphere of `ℂ`, is `cos x`. -/
theorem coe_homeomorphSphere_exp_re (x : ℝ) : (homeomorphSphere (exp x) : ℂ).re = Real.cos x := by
  rw [coe_homeomorphSphere_apply, coe_exp]
  exact Complex.exp_ofReal_mul_I_re x

/-- The imaginary part of `exp (i x)`, read on the unit sphere of `ℂ`, is `sin x`. -/
theorem coe_homeomorphSphere_exp_im (x : ℝ) : (homeomorphSphere (exp x) : ℂ).im = Real.sin x := by
  rw [coe_homeomorphSphere_apply, coe_exp]
  exact Complex.exp_ofReal_mul_I_im x

/-- The real and imaginary parts of a point of the circle satisfy `Re z ^ 2 + Im z ^ 2 = 1`. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using normSq_coe z

/-- A point of the circle times its conjugate is `1`. -/
@[simp]
theorem coe_mul_conj (z : Circle) : (z : ℂ) * conj (z : ℂ) = 1 := by
  rw [Complex.mul_conj, normSq_coe, Complex.ofReal_one]

/-- The real and imaginary parts of a point of the unit sphere of `ℂ` satisfy
`Re z ^ 2 + Im z ^ 2 = 1`. -/
theorem _root_.Complex.re_sq_add_im_sq_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa using re_sq_add_im_sq (homeomorphSphere.symm ⟨z, hz⟩)

/-- On the unit sphere of `ℂ`, conjugation inverts integer powers:
`z ^ k * conj (z ^ m) = z ^ (k - m)`. -/
theorem _root_.Complex.zpow_mul_conj_zpow_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (k m : ℤ) : z ^ k * conj (z ^ m) = z ^ (k - m) := by
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
  rw [map_zpow₀, ← Complex.inv_eq_conj hz1, inv_zpow', ← zpow_add₀ hz0, sub_eq_add_neg]

/-- On the unit sphere of `ℂ`, `z ^ k * conj a - a` is fixed by `b ↦ -(z ^ k * conj b)`: at
`z = e^{iθ}` it lies on the line `i e^{ikθ/2} ℝ`. -/
theorem _root_.Complex.zpow_mul_conj_sub_eq_neg_of_mem_sphere {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (k : ℤ) (a : ℂ) :
    z ^ k * conj a - a = -(z ^ k * conj (z ^ k * conj a - a)) := by
  rw [map_sub, map_mul, Complex.conj_conj, mul_sub, ← mul_assoc,
    Complex.zpow_mul_conj_zpow_of_mem_sphere hz, sub_self, zpow_zero]
  ring

/-- For a point of the circle, `z + z⁻¹ = 2 Re z`. -/
theorem coe_add_inv_coe (z : Circle) : (z : ℂ) + (z : ℂ)⁻¹ = 2 * (z : ℂ).re := by
  rw [← coe_inv, coe_inv_eq_conj, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- A point `z` of the unit circle differs from every `w` off the circle: `z - w ≠ 0`. -/
theorem coe_sub_ne_zero {w : ℂ} (hw : ‖w‖ ≠ 1) (z : Circle) : (z : ℂ) - w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  exact hw z.norm_coe

/-- For `z` on the unit circle and `w` off it, `1 - w z⁻¹ ≠ 0`. -/
theorem one_sub_mul_inv_coe_ne_zero {w : ℂ} (hw : ‖w‖ ≠ 1) (z : Circle) :
    1 - w * (z : ℂ)⁻¹ ≠ 0 := by
  rw [← div_eq_mul_inv, one_sub_div z.coe_ne_zero]
  exact div_ne_zero (coe_sub_ne_zero hw z) z.coe_ne_zero

/-- Rotating both factors of the Hermitian product `conj z * w` by a point `a` of the circle does
not change it. In particular the cross product `Im (conj z * w)` is invariant under rotations. -/
theorem conj_coe_mul_mul_coe_mul (a : Circle) (z w : ℂ) :
    conj ((a : ℂ) * z) * ((a : ℂ) * w) = conj z * w := by
  rw [map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, normSq_coe,
    Complex.ofReal_one, one_mul]

/-- Raising `exp (π * I / d)` to a nonzero natural power `d` gives `-1`. -/
theorem exp_pow_eq_neg_one (d : ℕ) (hd : d ≠ 0) :
    (Circle.exp (Real.pi / d) : ℂ) ^ d = -1 := by
  rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
  have hmul : (d : ℂ) * (↑(Real.pi / d) * Complex.I) = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [hmul, Complex.exp_pi_mul_I]

/-- For distinct natural powers, rotation by `exp (π * I / |p - q|)` negates their mixed
  power. -/
theorem mixed_power_rotation_factor {p q : ℕ} (hpq : p ≠ q) :
    (Circle.exp (Real.pi / (if p < q then q - p else p - q)) : ℂ) ^ p *
      conj (Circle.exp (Real.pi / (if p < q then q - p else p - q)) : ℂ) ^ q = -1 := by
  let d := if p < q then q - p else p - q
  have hd : d ≠ 0 := by
    dsimp [d]
    split_ifs with h
    · exact Nat.sub_ne_zero_of_lt h
    · exact Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hpq))
  have hcases : p < q ∨ q < p := lt_or_gt_of_ne hpq
  let u : Circle := Circle.exp (Real.pi / d)
  have huk : (u : ℂ) ^ d = -1 := by
    simpa [u] using exp_pow_eq_neg_one d hd
  have hconj : conj (u : ℂ) = (u : ℂ)⁻¹ := (Circle.coe_inv_eq_conj u).symm
  have hfactor : (u : ℂ) ^ p * conj (u : ℂ) ^ q = -1 := by
    rcases hcases with hpq' | hqp'
    · have hq : q = p + d := by
        simpa [d, hpq', Nat.add_comm] using (Nat.sub_add_cancel (Nat.le_of_lt hpq')).symm
      rw [hconj, hq, pow_add, inv_pow, inv_pow]
      calc
        (u : ℂ) ^ p * (((u : ℂ) ^ p)⁻¹ * ((u : ℂ) ^ d)⁻¹) =
            ((u : ℂ) ^ p * ((u : ℂ) ^ p)⁻¹) * ((u : ℂ) ^ d)⁻¹ := by rw [← mul_assoc]
        _ = ((u : ℂ) ^ d)⁻¹ := by field_simp
        _ = -1 := by rw [huk]; norm_num
    · have hp : p = q + d := by
        simpa [d, not_lt_of_ge (le_of_lt hqp'), Nat.add_comm] using
          (Nat.sub_add_cancel (Nat.le_of_lt hqp')).symm
      rw [hconj, hp, pow_add, inv_pow]
      calc
        ((u : ℂ) ^ q * (u : ℂ) ^ d) * ((u : ℂ) ^ q)⁻¹ = (u : ℂ) ^ d := by field_simp
        _ = -1 := huk
  simpa only [u, d] using hfactor

/-- Every point of the circle has an `n`-th root on the circle, for `n ≠ 0`: `exp (i arg z / n)`.
-/
theorem exists_pow_nat_eq (z : Circle) {n : ℕ} (hn : n ≠ 0) : ∃ y : Circle, y ^ n = z :=
  ⟨exp (Complex.arg z / n), by
    rw [← exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), exp_arg]⟩

/-- Every element of the complex unit circle has a root of each positive integral degree. -/
instance instIsRootableByNat : IsRootableBy Circle ℕ :=
  ⟨fun z _ hn ↦ z.exists_pow_nat_eq hn⟩

/-- **The `n`-th roots of unity among the exponentials.** For `n ≠ 0`, `exp (i θ) ^ n = 1` exactly
when `θ` is an integer multiple of `2π / n`. -/
theorem exp_pow_eq_one_iff {n : ℕ} (hn : n ≠ 0) {θ : ℝ} :
    exp θ ^ n = 1 ↔ ∃ m : ℤ, θ = m * (2 * Real.pi / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← exp_natCast_mul, exp_eq_one]
  refine exists_congr fun m ↦ ?_
  rw [mul_div_assoc', eq_div_iff hn', mul_comm θ]

/-- The parametrization `t ↦ exp (i c t)` of the circle with angular velocity `c ≠ 0` takes equal
values exactly at parameters that differ by an integer multiple of the signed period `2π / c`. One
turn takes the time `2π / |c|`. -/
theorem exp_mul_eq_exp_mul_iff {c : ℝ} (hc : c ≠ 0) {s t : ℝ} :
    exp (c * s) = exp (c * t) ↔ ∃ n : ℤ, t - s = n * (2 * Real.pi / c) := by
  rw [eq_comm, exp_eq_exp]
  refine exists_congr fun n ↦ ?_
  rw [mul_div_assoc', eq_div_iff hc, sub_mul, sub_eq_iff_eq_add', mul_comm c, mul_comm c]

/-- **Rational rotations.** `exp (2π i x)` has finite order in the circle group exactly when `x` is
rational. -/
theorem isOfFinOrder_exp_two_pi_mul_iff {x : ℝ} :
    IsOfFinOrder (exp (2 * Real.pi * x)) ↔ ¬Irrational x := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  rw [isOfFinOrder_iff_pow_eq_one, Irrational, not_not]
  constructor
  · rintro ⟨n, hn, hpow⟩
    obtain ⟨m, hm⟩ := (exp_pow_eq_one_iff hn.ne').1 hpow
    refine ⟨m / n, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [mul_div_assoc', eq_div_iff hn'] at hm
    push_cast
    rw [div_eq_iff hn']
    exact mul_left_cancel₀ hπ (by linear_combination -hm)
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, (exp_pow_eq_one_iff q.den_ne_zero).2 ⟨q.num, ?_⟩⟩
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [Rat.cast_def]
    field_simp

/-- The circle group has a point of infinite order, for instance `exp (2π i √2)`. -/
theorem exists_not_isOfFinOrder : ∃ c : Circle, ¬IsOfFinOrder c :=
  ⟨exp (2 * Real.pi * √2), isOfFinOrder_exp_two_pi_mul_iff.not.2 (not_not.2 irrational_sqrt_two)⟩

/-- **Irrational rotations have dense orbits.** The integer powers of a point of the circle of
infinite order are dense in the circle. -/
theorem denseRange_zpow_of_not_isOfFinOrder {c : Circle} (hc : ¬IsOfFinOrder c) :
    DenseRange (c ^ · : ℤ → Circle) := by
  set x := Complex.arg c / (2 * Real.pi)
  have hcx : exp (2 * Real.pi * x) = c := by
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), exp_arg]
  have hx : Irrational x := by
    by_contra h
    exact hc (hcx ▸ isOfFinOrder_exp_two_pi_mul_iff.2 h)
  have hd : DenseRange (· • (x : AddCircle (1 : ℝ)) : ℤ → AddCircle (1 : ℝ)) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using hx)
  have hsurj : Function.Surjective (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by
    simpa only [← funext (AddCircle.homeomorphCircle_apply one_ne_zero)] using
      (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective
  convert hsurj.denseRange.comp hd AddCircle.continuous_toCircle using 1
  funext k
  simp [AddCircle.toCircle_zsmul, AddCircle.toCircle_apply_mk, hcx]

/-- Rotating a complex number by minus its argument puts it on the nonnegative real axis. -/
theorem exp_neg_arg_mul_self (x : ℂ) : (exp (-Complex.arg x) : ℂ) * x = ‖x‖ := by
  rw [coe_exp]
  nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I x]
  rw [mul_left_comm, ← Complex.exp_add]
  push_cast
  rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Away from `0`, the phase `exp (-i arg x)` is `‖x‖ / x`. -/
theorem coe_exp_neg_arg {x : ℂ} (hx : x ≠ 0) : (exp (-Complex.arg x) : ℂ) = ‖x‖ / x :=
  (eq_div_iff hx).2 (exp_neg_arg_mul_self x)

/-- Rotating `z` by the opposite of the argument of `conj a * z` gives a point at distance
`|‖z‖ - ‖a‖|` from `a`. -/
theorem norm_exp_neg_arg_conj_mul_mul_sub (a z : ℂ) :
    ‖(exp (-(conj a * z).arg) : ℂ) * z - a‖ = |‖z‖ - ‖a‖| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha' : (‖a‖ : ℂ) ≠ 0 := by simpa using ha
  have h₁ := exp_neg_arg_mul_self (conj a * z)
  rw [norm_mul, Complex.norm_conj, Complex.ofReal_mul] at h₁
  set e : ℂ := ((exp (-(conj a * z).arg) : Circle) : ℂ)
  -- The rotated point is the nonnegative multiple `(‖z‖ / ‖a‖) a` of `a`.
  have h₂ : e * z = ((‖z‖ / ‖a‖ : ℝ) : ℂ) * a := by
    refine mul_left_cancel₀ (pow_ne_zero 2 ha') ?_
    have h₃ : (‖a‖ : ℂ) ^ 2 * (e * z) = ‖a‖ * ‖z‖ * a := by
      linear_combination a * h₁ - e * z * Complex.mul_conj' a
    rw [h₃]
    push_cast
    field_simp
  have h₄ : SameRay ℝ (e * z) a := by
    rw [h₂, ← Complex.real_smul]
    exact SameRay.sameRay_nonneg_smul_left a (by positivity)
  rw [h₄.norm_sub, norm_mul, Circle.norm_coe, one_mul]

/-- The phase `x ↦ exp (-i arg x)` is continuous away from `0`. -/
theorem continuousAt_exp_neg_arg {x : ℂ} (hx : x ≠ 0) :
    ContinuousAt (fun c : ℂ => exp (-Complex.arg c)) x := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 <|
    ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.div continuousAt_id hx).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with c hc
  exact (coe_exp_neg_arg hc).symm

/-- The phase `x ↦ exp (-i arg x)` is continuous on the punctured plane. -/
theorem continuousOn_exp_neg_arg : ContinuousOn (fun c : ℂ => exp (-Complex.arg c)) {0}ᶜ :=
  fun _ hx => (continuousAt_exp_neg_arg hx).continuousWithinAt

/-- Every complex number in the closed unit disc is the midpoint of two points of the unit
circle. -/
theorem _root_.Complex.exists_circle_eq_add_div_two {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ u v : Circle, c = ((u : ℂ) + v) / 2 := by
  set φ := Real.arccos ‖c‖
  refine ⟨exp (c.arg + φ), exp (c.arg - φ), ?_⟩
  have hcos : Complex.cos φ = ‖c‖ := by
    rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [norm_nonneg c]) hc]
  have hexp := Complex.two_cos (φ : ℂ)
  rw [neg_mul, Complex.exp_neg] at hexp
  have hnorm :
      (‖c‖ : ℂ) = (Complex.exp (φ * Complex.I) + (Complex.exp (φ * Complex.I))⁻¹) / 2 := by
    rw [← hcos]
    linear_combination hexp / 2
  rw [coe_exp, coe_exp, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
    Complex.exp_add, Complex.exp_sub]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c, hnorm]
  ring

/-- Every point of the circle is a square on the circle. -/
theorem isSquare (z : Circle) : IsSquare z :=
  (z.exists_pow_nat_eq two_ne_zero).imp fun y hy ↦ by rw [← hy, sq]

/-- For unit complex numbers, `a⁻¹ b - 1 = a⁻¹ (b - a)`. -/
theorem coe_inv_mul_sub_one (a b : Circle) :
    ((a⁻¹ * b : Circle) : ℂ) - 1 = ((a⁻¹ : Circle) : ℂ) * ((b : ℂ) - a) := by
  rw [mul_sub, ← coe_mul, ← coe_mul, inv_mul_cancel, coe_one]

/-- The conjugate of a point of the unit circle times the point is `1`. -/
theorem conj_coe_mul_self (z : Circle) : conj (z : ℂ) * z = 1 := by
  rw [mul_comm, coe_mul_conj]

/-- A complex number of norm `1` is the inverse of its conjugate. -/
theorem _root_.Complex.inv_conj_eq_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) :
    (conj z)⁻¹ = z := by
  rw [← map_inv₀, Complex.inv_eq_conj h, Complex.conj_conj]

/-- A point of the unit circle is the inverse of its conjugate. -/
@[simp]
theorem inv_conj_coe (z : Circle) : (conj (z : ℂ))⁻¹ = z :=
  Complex.inv_conj_eq_self_of_norm_eq_one (norm_coe z)

/-- For a point `u` of the unit circle, `p + t u = u (conj u · p + t)`: the point `p + t u` of the
line through `p` with direction `u`, in coordinates rotated by `u`. -/
theorem add_mul_coe_eq_coe_mul_conj_mul_add (u : Circle) (p t : ℂ) :
    p + t * u = u * (conj (u : ℂ) * p + t) := by
  linear_combination (-p) * conj_coe_mul_self u

/-- The line `t ↦ p + t · u` avoids `0` exactly when `conj u · p` is not real. -/
theorem im_conj_mul_ne_zero_iff (u : Circle) (p : ℂ) :
    (conj (u : ℂ) * p).im ≠ 0 ↔ ∀ t : ℝ, p + t * u ≠ 0 := by
  simp only [add_mul_coe_eq_coe_mul_conj_mul_add, ne_eq, mul_eq_zero, coe_ne_zero, false_or]
  constructor
  · intro h t ht
    apply h
    simpa using congrArg Complex.im ht
  · intro h him
    apply h (-(conj (u : ℂ) * p).re)
    apply Complex.ext <;> simp [him]

/-- Moving along the direction `e` does not change `Im (conj e · z)`. -/
theorem im_conj_mul_add_smul (e : Circle) (z : ℂ) (t : ℝ) :
    (conj (e : ℂ) * (z + t • (e : ℂ))).im = (conj (e : ℂ) * z).im := by
  simp [Complex.real_smul, mul_add, mul_left_comm, conj_coe_mul_self]

/-- The point `r i e` satisfies `Im (conj e · r i e) = r`. -/
theorem im_conj_mul_smul_I_mul (e : Circle) (r : ℝ) :
    (conj (e : ℂ) * (r • (Complex.I * e))).im = r := by
  simp [Complex.real_smul, mul_left_comm, conj_coe_mul_self]

/-- The pointwise inverse of a circle-valued map that is continuous on `s`, as a map into `ℂ`, is
continuous on `s`. -/
theorem continuousOn_coe_inv {E : Type*} [TopologicalSpace E] {u : E → Circle} {s : Set E}
    (hu : ContinuousOn (fun w ↦ (u w : ℂ)) s) :
    ContinuousOn (fun w ↦ ((u⁻¹ w : Circle) : ℂ)) s := by
  simp only [Pi.inv_apply, coe_inv]
  exact hu.inv₀ fun w _ ↦ coe_ne_zero _

/-- The pointwise inverse of a circle-valued map that is differentiable at `z`, as a map into `ℂ`,
is differentiable at `z`. -/
theorem differentiableAt_coe_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Circle} {z : E} (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) :
    DifferentiableAt ℝ (fun w ↦ ((u⁻¹ w : Circle) : ℂ)) z := by
  simpa only [Pi.inv_apply, coe_inv_eq_conj, Function.comp_def, Complex.conjCLE_apply] using
    Complex.conjCLE.differentiableAt.comp z hu

/-- The pointwise inverse of a `Cⁿ` circle-valued map, as a map into `ℂ`, is `Cⁿ`. -/
theorem contDiff_coe_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : E → Circle} (hu : ContDiff ℝ n fun w ↦ (u w : ℂ)) :
    ContDiff ℝ n fun w ↦ ((u⁻¹ w : Circle) : ℂ) := by
  simpa only [Pi.inv_apply, coe_inv_eq_conj, Function.comp_def, Complex.conjCLE_apply] using
    Complex.conjCLE.contDiff.comp hu

/-- The pointwise inverse of a circle-valued map that is `Cⁿ` at `z`, as a map into `ℂ`, is `Cⁿ`
at `z`. -/
theorem contDiffAt_coe_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : E → Circle} {z : E} (hu : ContDiffAt ℝ n (fun w ↦ (u w : ℂ)) z) :
    ContDiffAt ℝ n (fun w ↦ ((u⁻¹ w : Circle) : ℂ)) z := by
  simpa only [Pi.inv_apply, coe_inv_eq_conj, Function.comp_def, Complex.conjCLE_apply] using
    Complex.conjCLE.contDiff.contDiffAt.comp z hu

/-- A circle-valued map `u` with `u h = |h|` for a nowhere-vanishing `h : E → ℂ` is `|h| / h`, so it
is as regular as `h`. -/
theorem contDiff_coe_of_mul_eq_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {h : E → ℂ} {u : E → Circle} (hh : ContDiff ℝ n h) (hh₀ : ∀ z, h z ≠ 0)
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) :
    ContDiff ℝ n fun z ↦ (u z : ℂ) := by
  have : (fun z ↦ (u z : ℂ)) = fun z ↦ (‖h z‖ : ℂ) * (h z)⁻¹ :=
    funext fun z ↦ by rw [← hu z, mul_inv_cancel_right₀ (hh₀ z)]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (hh.norm ℝ hh₀)).mul (hh.inv hh₀)

/-- The map `t ↦ exp (i t)` from the real line to the circle, as a continuous homomorphism
from `Multiplicative ℝ`. -/
def expContinuousMonoidHom : ContinuousMonoidHom (Multiplicative ℝ) Circle where
  toFun t := Circle.exp t.toAdd
  map_one' := Circle.exp_zero
  map_mul' _ _ := Circle.exp_add _ _
  continuous_toFun := Circle.exp.continuous.comp continuous_toAdd

@[simp]
theorem expContinuousMonoidHom_apply (t : Multiplicative ℝ) :
    expContinuousMonoidHom t = Circle.exp t.toAdd :=
  (rfl)

/-- The coordinate function `z ↦ z` on the circle. -/
def coordinate : C(Circle, ℂ) :=
  ⟨(↑), by fun_prop⟩

@[simp]
theorem coordinate_apply (z : Circle) : coordinate z = z :=
  (rfl)

@[simp]
theorem star_coordinate_mul : star coordinate * coordinate = 1 := by
  ext z
  simp [Complex.conj_mul']

@[simp]
theorem coordinate_mul_star : coordinate * star coordinate = 1 := by
  rw [mul_comm, star_coordinate_mul]

/-- The coordinate function is a unitary element of `C(S¹, ℂ)`. -/
theorem coordinate_mem_unitary : coordinate ∈ unitary C(Circle, ℂ) :=
  ⟨star_coordinate_mul, coordinate_mul_star⟩

/-- A point of the circle is its own inverse exactly when it is `1` or `-1`. -/
theorem inv_eq_self_iff (v : Circle) : v⁻¹ = v ↔ v = 1 ∨ v = -1 := by
  simp [inv_eq_iff_mul_eq_one, ← Circle.coe_inj, mul_self_eq_one_iff]

/-- The square roots of unity on the circle are `1` and `-1`. -/
@[simp]
theorem sq_eq_one_iff (v : Circle) : v ^ 2 = 1 ↔ v = 1 ∨ v = -1 := by
  rw [← inv_eq_self_iff, inv_eq_iff_mul_eq_one, sq]

/-- A point of the circle is real exactly when it is `1` or `-1`. -/
theorem im_coe_eq_zero_iff (v : Circle) : (v : ℂ).im = 0 ↔ v = 1 ∨ v = -1 := by
  -- Being real means being fixed by conjugation, which on the circle is inversion.
  rw [← inv_eq_self_iff, ← coe_inj, coe_inv_eq_conj, Complex.conj_eq_iff_im]

/-! ### The upper semicircle -/

/-- The point `x + √(1 - x²) I` of the upper unit semicircle, for `-1 ≤ x ≤ 1`. Together with
its inverse, the point `x - √(1 - x²) I` of the lower semicircle, it parametrizes the circle by
its real part. -/
def upperSemicircle (x : Set.Icc (-1 : ℝ) 1) : Circle :=
  ⟨(x : ℝ) + √(1 - (x : ℝ) ^ 2) * Complex.I, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_add_mul_I, Real.sq_sqrt (by nlinarith [x.property.1, x.property.2]),
        add_sub_cancel,
      Real.sqrt_one])⟩

theorem coe_upperSemicircle (x : Set.Icc (-1 : ℝ) 1) :
    (upperSemicircle x : ℂ) = (x : ℝ) + √(1 - (x : ℝ) ^ 2) * Complex.I :=
  (rfl)

@[simp]
theorem re_upperSemicircle (x : Set.Icc (-1 : ℝ) 1) : (upperSemicircle x : ℂ).re = x := by
  simp [coe_upperSemicircle]

@[simp]
theorem im_upperSemicircle (x : Set.Icc (-1 : ℝ) 1) :
    (upperSemicircle x : ℂ).im = √(1 - (x : ℝ) ^ 2) := by
  simp [coe_upperSemicircle]

@[fun_prop]
theorem continuous_upperSemicircle : Continuous upperSemicircle :=
  Continuous.subtype_mk (by fun_prop) _

theorem upperSemicircle_injective : Function.Injective upperSemicircle := fun x y h ↦
  Subtype.ext (by rw [← re_upperSemicircle x, ← re_upperSemicircle y, h])

/-- The endpoints `±1` of the upper semicircle are their own inverses. -/
theorem inv_upperSemicircle_of_sq_eq_one {x : Set.Icc (-1 : ℝ) 1} (hx : (x : ℝ) ^ 2 = 1) :
    (upperSemicircle x)⁻¹ = upperSemicircle x :=
  Circle.ext (by rw [coe_inv_eq_conj]; simp [coe_upperSemicircle, hx])

/-- The upper semicircle meets the lower one only at its endpoints `±1`. -/
theorem upperSemicircle_eq_inv_iff {x y : Set.Icc (-1 : ℝ) 1} :
    upperSemicircle x = (upperSemicircle y)⁻¹ ↔ x = y ∧ (x : ℝ) ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hre := congrArg (fun v : Circle ↦ (v : ℂ).re) h
    have him := congrArg (fun v : Circle ↦ (v : ℂ).im) h
    simp only [coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, re_upperSemicircle,
      im_upperSemicircle] at hre him
    obtain rfl : x = y := Subtype.ext hre
    refine ⟨rfl, ?_⟩
    have h0 : √(1 - (x : ℝ) ^ 2) = 0 := by linarith [Real.sqrt_nonneg (1 - (x : ℝ) ^ 2)]
    nlinarith [Real.sqrt_eq_zero'.1 h0, x.property.1, x.property.2]
  · rintro ⟨rfl, hx⟩
    exact (inv_upperSemicircle_of_sq_eq_one hx).symm

/-- Every point of the circle lies on the upper semicircle or on its inverse, the lower one. -/
theorem exists_upperSemicircle_eq_or_inv_eq (v : Circle) :
    ∃ x : Set.Icc (-1 : ℝ) 1, upperSemicircle x = v ∨ (upperSemicircle x)⁻¹ = v := by
  have hre : (v : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (by
    simpa using Complex.abs_re_le_norm (v : ℂ))
  have hsqrt : √(1 - (v : ℂ).re ^ 2) = |(v : ℂ).im| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith [re_sq_add_im_sq v]
  refine ⟨⟨(v : ℂ).re, hre⟩, ?_⟩
  rcases le_or_gt 0 (v : ℂ).im with him | him
  · left
    apply Circle.ext
    apply Complex.ext
    · simp
    · simp [hsqrt, abs_of_nonneg him]
  · right
    apply Circle.ext
    apply Complex.ext
    · simp
    · simp [hsqrt, abs_of_neg him]

/-- Every point of `Circle` belongs to `unitary ℂ`. -/
theorem coe_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ := by
  simp [Unitary.mem_iff_self_mul_star, RCLike.star_def, RCLike.mul_conj]

/-- The inclusion `Circle →* ℂˣ` is continuous for the topology of the unit group. -/
@[fun_prop]
theorem continuous_toUnits : Continuous toUnits := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
    simp only [Function.comp_def, toUnits_apply, Units.val_mk0]
  · exact continuous_subtypeVal
  · exact continuous_subtypeVal.comp (continuous_inv (G := Circle))

/-- The circle has no small subgroups, since it embeds continuously into the complex units. -/
theorem hasNoSmallSubgroups : TauCeti.HasNoSmallSubgroups Circle :=
  (TauCeti.hasNoSmallSubgroups_units ℂ).of_injective toUnits continuous_toUnits.continuousAt
    unitSphereToUnits_injective

/-! ### Elements of order two in powers of the circle -/

/-- In a finite power of the circle only finitely many elements square to `1`: each of their
coordinates is `1` or `-1`. -/
theorem finite_setOf_sq_eq_one_pi {κ : Type*} [Finite κ] :
    {g : κ → Circle | g ^ 2 = 1}.Finite := by
  refine (Set.Finite.pi (t := fun _ ↦ ({1, -1} : Set Circle)) fun _ ↦ Set.toFinite _).subset ?_
  intro g hg i _
  simpa using congrFun hg i

/-- In an infinite power of the circle infinitely many elements square to `1`, for instance all
the elements whose coordinates are `1` or `-1`. -/
theorem infinite_setOf_sq_eq_one_pi {ι : Type*} [Infinite ι] :
    {g : ι → Circle | g ^ 2 = 1}.Infinite := by
  have hne : (-1 : Circle) ≠ 1 := by
    simpa [← coe_inj] using (by norm_num : (-1 : ℂ) ≠ 1)
  have hinj : Function.Injective fun c : Bool ↦ if c then (-1 : Circle) else 1 := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, (hne h.symm).elim, (hne h).elim, rfl]
  refine Set.infinite_of_injective_forall_mem (f := ((fun c : Bool ↦
    if c then (-1 : Circle) else 1) ∘ ·)) (hinj.comp_left (α := ι)) fun b ↦ ?_
  funext i
  rw [Pi.pow_apply, Pi.one_apply, Function.comp_apply]
  split_ifs <;> simp

/-- The square of the quotient of `exp(jθ)` by `exp(kθ)` is the power `exp(2θ)^(j - k)`. -/
theorem sq_exp_mul_inv (θ : ℝ) (j k : ℤ) :
    (Circle.exp (j * θ) * (Circle.exp (k * θ))⁻¹) ^ 2 = Circle.exp (2 * θ) ^ (j - k) := by
  rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_natCast_mul, ← Circle.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- The rotation by `(d e⁻¹)²` is not the identity when the directions `d` and `e` are not
parallel. -/
theorem sq_mul_inv_ne_one {d e : Circle} (hde : d ≠ e) (hde' : d ≠ -e) : (d * e⁻¹) ^ 2 ≠ 1 := by
  rw [Ne, sq_eq_one_iff]
  rintro (h | h)
  · exact hde (mul_inv_eq_one.1 h)
  · exact hde' (by rw [mul_inv_eq_iff_eq_mul.1 h, neg_one_mul])

/-- The circle is infinite: `AddCircle (2π)` embeds in it by `AddCircle.toCircle`. -/
instance instInfinite : Infinite Circle :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  .of_injective _ (AddCircle.injective_toCircle Real.two_pi_pos.ne')

/-- Every finite subgroup of the circle is cyclic: it is a finite group of units of `ℂ`. -/
instance isCyclic_of_finite (H : Subgroup Circle) [Finite H] : IsCyclic H :=
  isCyclic_of_injective_ringHom (coeHom.comp H.subtype) fun _ _ h => Subtype.ext (coe_injective h)

/-- **A finite subgroup of the circle consists of roots of unity.** For a finite subgroup `H` of
`Circle` with `N` elements, `x ∈ H` exactly when `x ^ N = 1`: `H` is the group of `N`-th roots of
unity. This is `Subgroup.eq_rootsOfUnity_natCard` for the image of `H` in `ℂˣ`. -/
theorem mem_iff_pow_natCard_eq_one (H : Subgroup Circle) [Finite H] {x : Circle} :
    x ∈ H ↔ x ^ Nat.card H = 1 := by
  have hinj : Function.Injective toUnits := unitSphereToUnits_injective
  have : Finite (H.map toUnits) := .of_equiv H (H.equivMapOfInjective _ hinj)
  rw [← Subgroup.mem_map_iff_mem hinj, (H.map toUnits).eq_rootsOfUnity_natCard,
    Subgroup.card_map_of_injective hinj, mem_rootsOfUnity, ← map_pow, map_eq_one_iff _ hinj]

end Circle

namespace AddCircle

variable {T : ℝ}

/-- For a nonzero period `T`, the additive circle `AddCircle T` is homeomorphic to the unit sphere
of `ℂ` by `[s] ↦ e^{2πis/T}`: `AddCircle.homeomorphCircle` followed by `Circle.homeomorphSphere`. -/
def homeomorphUnitSphere (hT : T ≠ 0) : AddCircle T ≃ₜ sphere (0 : ℂ) 1 :=
  (homeomorphCircle hT).trans Circle.homeomorphSphere

@[simp]
theorem coe_homeomorphUnitSphere_apply (hT : T ≠ 0) (θ : AddCircle T) :
    (homeomorphUnitSphere hT θ : ℂ) = toCircle θ := by
  simp [homeomorphUnitSphere, homeomorphCircle_apply]

/-- `AddCircle.homeomorphUnitSphere` sends `0` to the point `1` of the unit sphere of `ℂ`. -/
@[simp]
theorem homeomorphUnitSphere_zero (hT : T ≠ 0) : homeomorphUnitSphere hT 0 = 1 :=
  Subtype.ext (by simp [Metric.unitSphere.coe_one])

/-- `AddCircle.homeomorphUnitSphere` sends the half-period `T / 2` to the point `-1` of the unit
sphere of `ℂ`. -/
theorem homeomorphUnitSphere_half (hT : T ≠ 0) :
    homeomorphUnitSphere hT ((T / 2 : ℝ) : AddCircle T) = -1 :=
  Subtype.ext (by
    rw [coe_homeomorphUnitSphere_apply, toCircle_apply_mk, Circle.coe_exp,
      show ((2 * Real.pi / T * (T / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        rw [show 2 * Real.pi / T * (T / 2) = Real.pi by field_simp],
      Complex.exp_pi_mul_I]
    simp [Metric.unitSphere.coe_one])

end AddCircle

/-- **An infinite power of the circle does not embed in a finite one**: no homomorphism
`(ι → S¹) → (κ → S¹)` with `ι` infinite and `κ` finite is injective, since it would map the
infinitely many elements of the source that square to `1` injectively to elements of the target
that square to `1`, of which there are finitely many. -/
theorem MonoidHom.not_injective_pi_circle {ι κ : Type*} [Infinite ι] [Finite κ]
    (f : (ι → Circle) →* (κ → Circle)) : ¬ Function.Injective f := fun hf ↦
  Set.infinite_of_injOn_mapsTo (s := {g | g ^ 2 = 1}) (t := {g | g ^ 2 = 1}) hf.injOn
    (fun g (hg : g ^ 2 = 1) ↦ (by rw [← map_pow, hg, map_one] : f g ^ 2 = 1))
    Circle.infinite_setOf_sq_eq_one_pi Circle.finite_setOf_sq_eq_one_pi

/-- An infinite power of the circle is not isomorphic, even as an abstract group, to a finite
one: it has infinitely many elements of order at most two, and a finite power has finitely many
(`MonoidHom.not_injective_pi_circle`). -/
theorem Circle.isEmpty_pi_mulEquiv_pi {ι κ : Type*} [Infinite ι] [Finite κ] :
    IsEmpty ((ι → Circle) ≃* (κ → Circle)) :=
  ⟨fun e ↦ e.toMonoidHom.not_injective_pi_circle e.injective⟩

namespace TauCeti

open Complex

/-- The unit circle `Circle` in `ℂ` is topologically isomorphic as a group to `unitary ℂ`. -/
def circleEquivUnitary : Circle ≃ₜ* unitary ℂ where
  toFun z := ⟨(z : ℂ), z.coe_mem_unitary⟩
  invFun u := ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 <| CStarRing.norm_of_mem_unitary u.property⟩
  left_inv _ := Circle.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtypeVal : Continuous ((↑) : Circle → ℂ)) Circle.coe_mem_unitary
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _

@[simp]
theorem coe_circleEquivUnitary (z : Circle) : (circleEquivUnitary z : ℂ) = z :=
  (rfl)

@[simp]
theorem coe_circleEquivUnitary_symm (u : unitary ℂ) : (circleEquivUnitary.symm u : ℂ) = u :=
  (rfl)

/-- Read in `ℂ`, the circle exponential `t ↦ exp (t i)` has velocity `i exp (t i)`. -/
theorem hasDerivAt_coe_circleExp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Circle.exp s : Circle) : ℂ)) (I * Circle.exp t) t := by
  simp only [Circle.coe_exp]
  simpa [mul_comm] using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ r : E → ℝ}
  {θ' r' : E →L[ℝ] ℝ} {x : E}

/-- **The differential of a map in polar form.** If the angle `θ` and the radius `r` are
differentiable at `x`, then `f = e^{iθ} r` is differentiable at `x`, with differential
`df_x v = dr_x v • e^{iθ(x)} + dθ_x v • (r(x) i e^{iθ(x)})`. -/
theorem hasFDerivAt_circleExp_mul_ofReal (hθ : HasFDerivAt θ θ' x) (hr : HasFDerivAt r r' x) :
    HasFDerivAt (fun y ↦ (Circle.exp (θ y) : ℂ) * (r y : ℂ))
      (r'.smulRight (Circle.exp (θ x) : ℂ) +
        θ'.smulRight ((r x : ℂ) * I * Circle.exp (θ x))) x := by
  refine ((((ofRealCLM.hasFDerivAt.comp x hθ).mul_const' I).cexp.mul
      (ofRealCLM.hasFDerivAt.comp x hr)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Circle.coe_exp])).congr_fderiv ?_
  ext v
  simp [Circle.coe_exp]
  ring

/-- The value of the differential of a map `e^{iθ} r` in polar form:
`df_x v = e^{iθ(x)} (dr_x v + i r(x) dθ_x v)`. -/
theorem fderiv_circleExp_mul_ofReal_apply (hθ : HasFDerivAt θ θ' x) (hr : HasFDerivAt r r' x)
    (v : E) :
    fderiv ℝ (fun y ↦ (Circle.exp (θ y) : ℂ) * (r y : ℂ)) x v =
      (Circle.exp (θ x) : ℂ) * ((r' v : ℂ) + (r x * θ' v : ℝ) * I) := by
  rw [(hasFDerivAt_circleExp_mul_ofReal hθ hr).fderiv]
  simp
  ring

end TauCeti
