/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.SymmetricPower.Pair
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Holomorphic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.IndexOne
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.HolomorphicFunctions.Root
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Field.SquareRoot
import TauCeti.Analysis.Polynomial.SimpleRoots.Sheets
import TauCeti.Data.Sym.Pair
import TauCeti.RingTheory.Polynomial.SymmetricPower.Pair
import TauCeti.Topology.Sym.Configuration

/-!
# Regularity of holomorphic rectangles in the symmetric square of `ℂ`

Let `u` be a double cover of the strip by an embedded rectangle in `ℂ`, branched at one point. Its
unordered fibre `v(z) = u⁻¹(z)` is a holomorphic map from the open strip to `Sym² ℂ`, whose
boundary lines run along the tori of the pairs with one point on each of two opposite sides, and
which converges at the two ends to the two pairs of opposite corners. In Heegaard Floer homology
these are the discs of the empty embedded rectangles of a nice diagram.

This file proves regularity for the maps `v` which satisfy the hypotheses collected in
`TauCeti.StripSobolev.IsHolomorphicRectangle`: `v` is holomorphic on a slightly wider strip, meets
the diagonal at one parameter `ζ` with `0 < Im ζ < 1` only, is transverse to the divisor `V_x` of
the pairs containing `x` for every `x`, and near each end consists of two holomorphic sheets which
stay apart and whose derivatives decay exponentially with rates in `(0, π)`. For a sheet which runs
into an analytic corner, the rate is the opening of the corner. The fibre maps above have these
properties when the rectangle has analytic sides and analytic corners of openings in `(0, π)`, as
shown in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Embedded.Rectangle`. The two points of the
pair are not holomorphic functions on the strip: they are exchanged around `ζ`.

For such a map, in the elementary symmetric coordinates `{a, b} ↦ (a b, -(a + b))`, which identify
`Sym² ℂ` with `ℂ²` as a complex manifold, the linearization of the Cauchy–Riemann equation at `v`
is the operator `ξ ↦ ∂s ξ + i ∂t ξ` on sections with values in `ℂ²` whose boundary values are
tangent to the two tori. It is onto from `W^{1,2}` to `L²`, and its kernel is the line spanned by
`v'`, the tangent of the translations of the strip: `v` is *regular*, and the standard complex
structure needs no perturbation at it.

**The proof.** We construct a holomorphic corner frame with two members, and apply
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Holomorphic`. Write `a` and `b` for the
two points of `v`, and `∂a`, `∂b` for the coordinate vectors of `ℂ²` in these points. The first
member is `v' = a' ∂a + b' ∂b`. The function `a' ∂a - b' ∂b` changes sign when `a` and `b` are
exchanged, but `N = (a - b) (a' ∂a - b' ∂b)` is polynomial in the coordinates and their derivatives.
The second member is `g N - k v'`, with the following `g` and `k`.

* With `X = exp (π z)` and `X₀ = exp (π ζ)`, the function `q = (X - X₀) (X - conj X₀) / |X₀|²` is
  positive on the two boundary lines, and its only zero in the strip is a simple zero at `ζ`, as for
  the discriminant `(a - b)²`. So `q = g² (a - b)²` for a holomorphic function `g` without zeros.
  Then `g (a - b)` is real on the boundary lines, and the frame spans there the same real plane as
  `a' ∂a` and `b' ∂b`, the tangent space of the torus.
* The function `g (a - b)` tends to `± 1` at `-∞`, and `g (a - b) / X` tends to `± |X₀|⁻¹` at `∞`.
  With `a` the sheet with the smaller rate at the given end, or either sheet if the rates are equal,
  these are real constants `κ` and `κ'`, and `k = κ + κ' X` cancels the leading term of
  `g (a - b) a' ∂a` at both ends.

If the sheets have the rates `θ₀ ≤ θ₁` at `-∞` and `φ₀ ≤ φ₁` at `∞`, the first member has the rates
`θ₀` and `-φ₀`, and the second the rates `θ₁` and `π - φ₁`. The determinant of the frame is
`2 g ∏ (w₁' x + w₀')` over the points `x` of the pair, where `(w₀, w₁)` are the coordinates of `v`;
it has no zeros because `v` is transverse to the divisors `V_x`.

## Main definitions

In the namespace `TauCeti.StripSobolev`:

* `IsCornerEnd v H p θ`: on the end `H` of the strip, `v` consists of the sheets `p 0` and `p 1`,
  which stay apart and whose derivatives decay with the rates `θ 0` and `θ 1`.
* `IsHolomorphicRectangle v ε ζ`: the map `v` is a holomorphic rectangle with branch parameter `ζ`.

The tangent space of the torus of two curves is `TauCeti.torusTangentSpace ![x, y] ![v, w]`, which
`TauCeti.torusTangentSpace_pair` computes in terms of the points and the velocities.

## Main results

In the namespace `TauCeti.StripSobolev.IsHolomorphicRectangle`:

* `exists_differentiable_eq_pair`: on a horizontal line which misses the branch parameter, a
  holomorphic rectangle is the pair of two differentiable curves.
* `exists_hasIndexOneFrame`: its index-one frame along its boundary curves.
* `hasIndexOneFrame`: the corner frame of a holomorphic rectangle, as an index-one frame.
* `surjective_movingCauchyRiemann`: the linearization at a holomorphic rectangle is onto.
* `finrank_ker_movingCauchyRiemann`: its kernel has dimension one.
* `exists_ker_movingCauchyRiemann_eq_span`: its kernel is spanned by `v'`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §3.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10** (2006),
  955–1097, §13.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3 (embedded rectangles).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Polynomial Topology ComplexConjugate

namespace TauCeti.StripSobolev

/-- The open strip `-ε < Im z < 1 + ε`. -/
local notation "𝕊" ε:max => Complex.im ⁻¹' Ioo (-ε) (1 + ε)

/-- The derivative of the elementary symmetric coordinates of `v : ℂ → Sym ℂ 2`. -/
local notation:max "𝒟" v:max z:max => deriv (fun t ↦ Sym.coeffEquiv ℂ 2 (v t)) z

/-- The vectors `u` and `w` are at most of the sizes `E` and `E'`, and the inverse of their
determinant is at most of the size `(E E')⁻¹`, up to the constant `C`. So a nonzero determinant is
at least of the size `E E'`; a zero determinant is not excluded, as its inverse is zero by
convention. -/
private abbrev FrameBounds (u w : Fin 2 → ℂ) (C E E' : ℝ) : Prop :=
  ‖u‖ ≤ C * E ∧ ‖w‖ ≤ C * E' ∧ ‖(Matrix.of ![u, w]).det⁻¹‖ ≤ C * (E * E')⁻¹

/-! ### The strip -/

/-- The strip is convex. -/
private theorem convex_strip (ε : ℝ) : Convex ℝ (𝕊 ε) :=
  (convex_Ioo _ _).linear_preimage Complex.imLm

/-- A strip contains the narrower ones. -/
private theorem strip_subset {ε ε' : ℝ} (h : ε' ≤ ε) : 𝕊 ε' ⊆ 𝕊 ε :=
  preimage_mono (Ioo_subset_Ioo (neg_le_neg h) (by linarith))

/-! ### Bounds by exponentials -/

/-- Let `m > 0`, and let `f` be continuous on a preconnected set `H`, with
`‖f z ^ 2 - m ^ 2‖ ≤ K exp (-π |Re z|)` on `H`, where this bound is at most `m ^ 2 / 2` everywhere
on `H`. Then there is a real constant `κ` with `‖f z - κ‖ ≤ K / m * exp (-π |Re z|)` and
`m / 2 ≤ ‖f z‖` on `H`. In the proof the constant is one of `±m`, which the statement does not
record. -/
private theorem exists_forall_norm_sub_le_of_sq {f : ℂ → ℂ} {H : Set ℂ} {m K : ℝ} (hm : 0 < m)
    (hH : IsPreconnected H) (hf : ContinuousOn f H)
    (h : ∀ z ∈ H, ‖f z ^ 2 - (m : ℂ) ^ 2‖ ≤ K * rexp (-(π * |z.re|)))
    (hK : ∀ z ∈ H, K * rexp (-(π * |z.re|)) ≤ m ^ 2 / 2) :
    ∃ κ : ℝ, ∀ z ∈ H, ‖f z - κ‖ ≤ K / m * rexp (-(π * |z.re|)) ∧ m / 2 ≤ ‖f z‖ := by
  have hm' : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real, norm_of_nonneg hm.le]
  obtain ⟨κ, hκ, hle⟩ := hH.exists_forall_norm_sub_mul_norm_le hf (m := (m : ℂ)) fun z hz ↦ by
    rw [hm']
    linarith [h z hz, hK z hz, pow_pos hm 2]
  obtain ⟨κ, rfl, hκm⟩ : ∃ κ' : ℝ, (κ' : ℂ) = κ ∧ |κ'| = m := by
    rcases hκ with rfl | rfl
    · exact ⟨m, rfl, abs_of_pos hm⟩
    · exact ⟨-m, Complex.ofReal_neg m, by rw [abs_neg, abs_of_pos hm]⟩
  refine ⟨κ, fun z hz ↦ ?_⟩
  have h₁ := (hle z hz).trans (h z hz)
  rw [hm'] at h₁
  refine ⟨by rwa [div_mul_eq_mul_div, le_div_iff₀ hm], ?_⟩
  have h₂ : ‖f z - κ‖ ≤ m / 2 := by nlinarith [hK z hz]
  have h₃ := norm_sub_norm_le (κ : ℂ) (κ - f z)
  rw [sub_sub_cancel, Complex.norm_real, norm_eq_abs, hκm, norm_sub_rev] at h₃
  linarith

/-! ### The model function `q` -/

/-- The function `(X - X₀) (X - conj X₀) / |X₀|²`, for `X = exp (π z)` and `X₀ = exp (π ζ)`. It is
real on the lines `Im z = 0` and `Im z = 1`, and for `0 < Im ζ < 1` it has a simple zero at `ζ`. -/
private def modelSq (ζ z : ℂ) : ℂ :=
  (Complex.exp (π * z) - Complex.exp (π * ζ)) * (Complex.exp (π * z) - conj (Complex.exp (π * ζ))) /
    (‖Complex.exp (π * ζ)‖ : ℂ) ^ 2

/-- The number `|X₀|²` is not zero. -/
private theorem norm_exp_sq_ne_zero (ζ : ℂ) : (‖Complex.exp (π * ζ)‖ : ℂ) ^ 2 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)))

/-- The model function is entire. -/
private theorem differentiable_modelSq (ζ : ℂ) : Differentiable ℂ (modelSq ζ) := by
  unfold modelSq
  fun_prop

/-- The zeros of the model function in a strip around `0 ≤ Im z ≤ 1`. -/
private theorem modelSq_eq_zero_iff {ζ z : ℂ} {ε : ℝ} (hε : ε ≤ ζ.im) (hε' : ε ≤ 1 - ζ.im)
    (hz : z ∈ 𝕊 ε) : modelSq ζ z = 0 ↔ z = ζ := by
  -- Two points with the same exponential differ by a multiple of `2 i`.
  have hexp {ξ : ℂ} (h : Complex.exp (π * z) = Complex.exp (π * ξ)) :
      ∃ n : ℤ, z = ξ + n * (2 * Complex.I) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 pi_ne_zero) (hn.trans ?_)⟩
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, modelSq]⟩
  rw [modelSq, div_eq_zero_iff, or_iff_left (norm_exp_sq_ne_zero ζ), mul_eq_zero, sub_eq_zero,
    sub_eq_zero, ← Complex.exp_conj, map_mul, Complex.conj_ofReal] at h
  rcases h with h | h <;> obtain ⟨n, hn⟩ := hexp h
  · have him : z.im = ζ.im + n * 2 := by simp [hn]
    have h₁ : n < 1 := by exact_mod_cast (by linarith [hz.2] : (n : ℝ) < 1)
    have h₂ : -1 < n := by exact_mod_cast (by linarith [hz.1] : (-1 : ℝ) < n)
    simpa [show n = 0 by omega] using hn
  · exfalso
    have him : z.im = -ζ.im + n * 2 := by simp [hn]
    have h₁ : n < 1 := by exact_mod_cast (by linarith [hz.2] : (n : ℝ) < 1)
    have h₂ : 0 < n := by exact_mod_cast (by linarith [hz.1] : (0 : ℝ) < n)
    omega

/-- The zero of the model function at `ζ` is simple. -/
private theorem deriv_modelSq_ne_zero {ζ : ℂ} (hζ : ζ.im ∈ Ioo 0 1) : deriv (modelSq ζ) ζ ≠ 0 := by
  have h₁ : HasDerivAt (fun z : ℂ ↦ Complex.exp (π * z)) (Complex.exp (π * ζ) * π) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (π : ℂ)).cexp
  have h : HasDerivAt (modelSq ζ) (Complex.exp (π * ζ) * π *
      (Complex.exp (π * ζ) - conj (Complex.exp (π * ζ))) / (‖Complex.exp (π * ζ)‖ : ℂ) ^ 2) ζ := by
    refine (((h₁.sub_const _).mul (h₁.sub_const _)).div_const _).congr_deriv ?_
    ring
  rw [h.deriv]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.2 pi_ne_zero)) fun h₀ ↦ ?_) (norm_exp_sq_ne_zero ζ)
  have him := Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h₀).symm
  rw [Complex.exp_im] at him
  have hs : 0 < Real.sin (π * ζ).im := by
    rw [Complex.im_ofReal_mul]
    exact sin_pos_of_mem_Ioo ⟨mul_pos pi_pos hζ.1, mul_lt_of_lt_one_right pi_pos hζ.2⟩
  exact (mul_pos (Real.exp_pos _) hs).ne' him

/-- Where `exp (π z)` is real, the model function is a nonnegative real number. -/
private theorem modelSq_eq_ofReal {ζ z : ℂ} {X : ℝ} (hX : Complex.exp (π * z) = X) :
    modelSq ζ z = ((‖(X : ℂ) - Complex.exp (π * ζ)‖ / ‖Complex.exp (π * ζ)‖) ^ 2 : ℝ) := by
  have h : ((X : ℂ) - conj (Complex.exp (π * ζ))) = conj ((X : ℂ) - Complex.exp (π * ζ)) := by
    rw [map_sub, Complex.conj_ofReal]
  rw [modelSq, hX, h, Complex.mul_conj']
  push_cast
  ring

/-- Expansion of the model function in `X = exp (π z)`. -/
private theorem modelSq_mul_eq (ζ z : ℂ) : modelSq ζ z * (‖Complex.exp (π * ζ)‖ : ℂ) ^ 2 =
    Complex.exp (π * z) ^ 2 - (Complex.exp (π * ζ) + conj (Complex.exp (π * ζ))) *
      Complex.exp (π * z) + (‖Complex.exp (π * ζ)‖ : ℂ) ^ 2 := by
  rw [modelSq, div_mul_cancel₀ _ (norm_exp_sq_ne_zero ζ), ← Complex.mul_conj']
  ring

/-- The norm of `exp (π z)`. -/
private theorem norm_exp_pi_mul (z : ℂ) : ‖Complex.exp (π * z)‖ = rexp (π * z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

/-- The bound for a remainder `D` with `D |X₀|² = Y (T - (X₀ + conj X₀))`. -/
private theorem norm_le_of_mul_norm_sq_eq {D Y T X₀ : ℂ} {A : ℝ} (hX₀ : X₀ ≠ 0) (hT : ‖T‖ ≤ A)
    (h : D * (‖X₀‖ : ℂ) ^ 2 = Y * (T - (X₀ + conj X₀))) :
    ‖D‖ ≤ (A + 2 * ‖X₀‖) / ‖X₀‖ ^ 2 * ‖Y‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖D‖ * ‖X₀‖ ^ 2 = ‖D * (‖X₀‖ : ℂ) ^ 2‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    _ ≤ ‖Y‖ * (A + (‖X₀‖ + ‖X₀‖)) := by
        rw [h, norm_mul]
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add hT ((norm_add_le _ _).trans_eq ?_))
        rw [Complex.norm_conj]
    _ = _ := by ring

/-- The number `exp (-π |t|)` is at most `1`. -/
private theorem exp_neg_pi_mul_abs_le_one (t : ℝ) : rexp (-(π * |t|)) ≤ 1 := by
  rw [exp_le_one_iff, neg_nonpos]
  positivity

/-- The model function tends to `1` at `-∞`, exponentially. -/
private theorem exists_norm_modelSq_sub_one_le (ζ : ℂ) :
    ∃ K, ∀ z : ℂ, z.re ≤ 0 → ‖modelSq ζ z - 1‖ ≤ K * rexp (-(π * |z.re|)) := by
  refine ⟨(1 + 2 * ‖Complex.exp (π * ζ)‖) / ‖Complex.exp (π * ζ)‖ ^ 2, fun z hz ↦ ?_⟩
  have hX : ‖Complex.exp (π * z)‖ = rexp (-(π * |z.re|)) := by
    rw [norm_exp_pi_mul, abs_of_nonpos hz, mul_neg, neg_neg]
  rw [← hX]
  refine norm_le_of_mul_norm_sq_eq (Complex.exp_ne_zero (π * ζ))
    (hX.trans_le (exp_neg_pi_mul_abs_le_one _)) ?_
  rw [sub_mul, modelSq_mul_eq]
  ring

/-- The model function divided by `exp (π z)²` tends to `|X₀|⁻²` at `∞`, exponentially. -/
private theorem exists_norm_modelSq_mul_sub_le (ζ : ℂ) :
    ∃ K, ∀ z : ℂ, 0 ≤ z.re → ‖modelSq ζ z * Complex.exp (-(π * z)) ^ 2 -
      ((‖Complex.exp (π * ζ)‖⁻¹ : ℝ) : ℂ) ^ 2‖ ≤ K * rexp (-(π * |z.re|)) := by
  set n := ‖Complex.exp (π * ζ)‖
  have hn : 0 < n := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hnc : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  refine ⟨(n ^ 2 + 2 * n) / n ^ 2, fun z hz ↦ ?_⟩
  set Y := Complex.exp (-(π * z))
  have hXY : Complex.exp (π * z) * Y = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hY : ‖Y‖ = rexp (-(π * |z.re|)) := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, abs_of_nonneg hz]
  have hT : ‖(n : ℂ) ^ 2 * Y‖ ≤ n ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg hn.le, hY]
    exact mul_le_of_le_one_right (by positivity) (exp_neg_pi_mul_abs_le_one _)
  rw [← hY]
  refine norm_le_of_mul_norm_sq_eq (Complex.exp_ne_zero (π * ζ)) hT ?_
  have h₁ : ((n⁻¹ : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ 2 = 1 := by
    push_cast
    field_simp
  linear_combination Y ^ 2 * modelSq_mul_eq ζ z - h₁ + (Complex.exp (π * z) * Y + 1 -
    (Complex.exp (π * ζ) + conj (Complex.exp (π * ζ))) * Y) * hXY

/-! ### Unordered pairs in elementary symmetric coordinates -/

/-- The derivative of the elementary symmetric coordinates `(x y, -(x + y))` of an unordered pair in
`x`, at a pair with other point `y`. -/
private def pairVec (y : ℂ) : Fin 2 → ℂ := ![y, -1]

/-- For a curve in `ℂ²` with derivative `w'` at `w`, the vector which reads
`(a - b) (a' ∂a - b' ∂b)` in terms of the roots `a`, `b` of `x² + w₁ x + w₀`, while
`w' = a' ∂a + b' ∂b`. -/
private def rootShift (w w' : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![w 1 * w' 0 - 2 * w 0 * w' 1, 2 * w' 0 - w 1 * w' 1]

/-- The vector `rootShift` in terms of the roots. -/
private theorem rootShift_pair (a b a' b' : ℂ) :
    rootShift ![a * b, -(a + b)] (a' • pairVec b + b' • pairVec a) =
      (a - b) • (a' • pairVec b - b' • pairVec a) := by
  ext i
  fin_cases i
  · simp only [rootShift, pairVec, Fin.zero_eta, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [rootShift, pairVec, Fin.mk_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-! ### Holomorphic rectangles -/

/-- The unordered pairs `v z` have **two corners** at the end `H` of the strip, with decay rates
`θ 0` and `θ 1` in `(0, π)`: on `H` they consist of the values of two sheets `p 0` and `p 1`, which
are bounded, stay apart, and have derivatives comparable to `exp (-θ i |Re z|)`. The derivatives do
not vanish, so the sheets are holomorphic (`TauCeti.StripSobolev.IsCornerEnd.differentiableOn`).
This is how two sheets converge to analytic corners of openings `θ 0` and `θ 1`, but the condition
only bounds the sizes of the derivatives: it does not say that the sheets have tangent directions at
their limits. -/
structure IsCornerEnd (v : ℂ → Sym ℂ 2) (H : Set ℂ) (p : Fin 2 → ℂ → ℂ) (θ : Fin 2 → ℝ) :
    Prop where
  /-- The decay rates lie in `(0, π)`, as the openings of convex corners do. -/
  mem_Ioo (i : Fin 2) : θ i ∈ Ioo 0 π
  /-- The pair consists of the values of the two sheets. -/
  eq_cons (z : ℂ) (hz : z ∈ H) : v z = p 0 z ::ₛ p 1 z ::ₛ .nil
  /-- The sheets are bounded and stay apart, and their derivatives have the given sizes. -/
  exists_bounds : ∃ c > 0, ∃ B : ℝ, ∀ z ∈ H, c ≤ ‖p 0 z - p 1 z‖ ∧ ∀ i, ‖p i z‖ ≤ B ∧
    c * rexp (-(θ i * |z.re|)) ≤ ‖deriv (p i) z‖ ∧ ‖deriv (p i) z‖ ≤ B * rexp (-(θ i * |z.re|))

/-- A map `v` from the strip `-ε < Im z < 1 + ε` to `Sym² ℂ` is a **holomorphic rectangle** with
branch parameter `ζ`, where `0 < Im ζ < 1`, when it is holomorphic in the elementary symmetric
coordinates, meets the diagonal only at `ζ`, is transverse to the divisor `V_x` of the pairs
containing `x` for every `x`, and has two corners with decay rates in `(0, π)` at each end, in the
sense of `TauCeti.StripSobolev.IsCornerEnd`. The model is the unordered fibre `z ↦ u⁻¹(z)` of a
double cover `u` of the strip by an embedded rectangle with analytic sides and analytic corners of
openings in `(0, π)` (`exists_isHolomorphicRectangle_of_isJordanCurve_frontier`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Embedded.Rectangle`). -/
structure IsHolomorphicRectangle (v : ℂ → Sym ℂ 2) (ε : ℝ) (ζ : ℂ) : Prop where
  /-- The strip contains a neighbourhood of `0 ≤ Im z ≤ 1`. -/
  pos : 0 < ε
  /-- The map is holomorphic in elementary symmetric coordinates. -/
  differentiableOn : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ 2 (v z))
    (Complex.im ⁻¹' Ioo (-ε) (1 + ε))
  /-- The branch parameter is inside the strip `0 ≤ Im z ≤ 1`. -/
  branch_mem : ζ.im ∈ Ioo 0 1
  /-- The map meets the diagonal at the branch parameter only. -/
  nodup_iff (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
    (v z : Multiset ℂ).Nodup ↔ z ≠ ζ
  /-- The map is transverse to the divisor `V_x` wherever it meets it. -/
  transverse (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) (x : ℂ) (hx : x ∈ v z) :
    deriv (fun t ↦ (Sym.toMonic (v t) : ℂ[X]).eval x) z ≠ 0
  /-- The map has two corners with decay rates in `(0, π)` at `-∞`. -/
  atBot : ∃ R p θ, IsCornerEnd v {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | z.re < -R} p θ
  /-- The map has two corners with decay rates in `(0, π)` at `∞`. -/
  atTop : ∃ R p θ, IsCornerEnd v {z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) | R < z.re} p θ

/-- The sheets of an end are holomorphic. -/
theorem IsCornerEnd.differentiableOn {v : ℂ → Sym ℂ 2} {H : Set ℂ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) (i : Fin 2) : DifferentiableOn ℂ (p i) H := by
  obtain ⟨c, hc, B, hb⟩ := h.exists_bounds
  exact fun z hz ↦ (differentiableAt_of_deriv_ne_zero (norm_pos_iff.1
    ((mul_pos hc (exp_pos _)).trans_le ((hb z hz).2 i).2.1))).differentiableWithinAt

/-- The two sheets of an end can be exchanged. -/
theorem IsCornerEnd.swap {v : ℂ → Sym ℂ 2} {H : Set ℂ} {p : Fin 2 → ℂ → ℂ} {θ : Fin 2 → ℝ}
    (h : IsCornerEnd v H p θ) : IsCornerEnd v H (fun i ↦ p (1 - i)) (fun i ↦ θ (1 - i)) := by
  obtain ⟨c, hc, B, hb⟩ := h.exists_bounds
  exact ⟨fun i ↦ h.mem_Ioo _, fun z hz ↦ (h.eq_cons z hz).trans (Sym.cons_swap _ _ _), c, hc, B,
    fun z hz ↦ ⟨(hb z hz).1.trans_eq (norm_sub_rev _ _), fun i ↦ (hb z hz).2 _⟩⟩

/-- The sheets at an end can be labelled so that the rate of the first one is at most that of the
second. -/
private theorem IsCornerEnd.exists_le {v : ℂ → Sym ℂ 2} {H : Set ℂ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) :
    ∃ p' θ', IsCornerEnd v H p' θ' ∧ θ' 0 ≤ θ' 1 := by
  rcases le_total (θ 0) (θ 1) with hθ | hθ
  · exact ⟨p, θ, h, hθ⟩
  · exact ⟨_, _, h.swap, hθ⟩

/-- An end can be shortened. -/
theorem IsCornerEnd.mono {v : ℂ → Sym ℂ 2} {H H' : Set ℂ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) (hH : H' ⊆ H) : IsCornerEnd v H' p θ := by
  obtain ⟨c, hc, B, hb⟩ := h.exists_bounds
  exact ⟨h.mem_Ioo, fun z hz ↦ h.eq_cons z (hH hz), c, hc, B, fun z hz ↦ hb z (hH hz)⟩

/-! ### The frame -/

/-- The second member of the frame. -/
private def shiftFrame (v : ℂ → Sym ℂ 2) (g k : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  g z • rootShift (Sym.coeffEquiv ℂ 2 (v z)) (𝒟 v z) - k z • 𝒟 v z

/-- The second member of the frame in terms of the two points of the pair. -/
private theorem shiftFrame_eq {v : ℂ → Sym ℂ 2} {g k : ℂ → ℂ} {z a b a' b' : ℂ}
    (hv : v z = a ::ₛ b ::ₛ .nil)
    (hw : 𝒟 v z = a' • pairVec b + b' • pairVec a) :
    shiftFrame v g k z = (g z * (a - b) - k z) • a' • pairVec b -
      (g z * (a - b) + k z) • b' • pairVec a := by
  rw [shiftFrame, hw, hv, Sym.coeffEquiv_pair, rootShift_pair]
  module

/-- The norm of `pairVec x`. -/
private theorem norm_pairVec_le {x : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) : ‖pairVec x‖ ≤ 1 + B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa [pairVec] using hx.trans (by linarith)
  · simpa [pairVec] using hB

/-- The derivative of the coordinates at an end, in terms of the sheets. -/
private theorem IsCornerEnd.deriv_eq {v : ℂ → Sym ℂ 2} {H : Set ℂ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) (hH : IsOpen H) {z : ℂ} (hz : z ∈ H) :
    𝒟 v z = deriv (p 0) z • pairVec (p 1 z) + deriv (p 1) z • pairVec (p 0 z) := by
  have hd (i : Fin 2) := ((h.differentiableOn i).differentiableAt (hH.mem_nhds hz)).hasDerivAt
  refine ((Sym.hasDerivAt_coeffEquiv_pair (hd 0) (hd 1)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hH.mem_nhds hz] with t ht
  rw [h.eq_cons t ht]

/-- The inverse of the determinant of the frame at an end is at most a multiple of the inverse of
`exp (-θ 0 |Re z|) · L exp (-θ 1 |Re z|)`, if `g (p 0 - p 1)` is at least a multiple of `L > 0`.
There is no condition on `k`, on which the determinant does not depend. -/
private theorem IsCornerEnd.exists_norm_det_inv_le {v : ℂ → Sym ℂ 2} {H : Set ℂ}
    {p : Fin 2 → ℂ → ℂ} {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) (hH : IsOpen H) {g k : ℂ → ℂ}
    {L : ℂ → ℝ} {c : ℝ} (hc : 0 < c) (hL : ∀ z ∈ H, c * L z ≤ ‖g z * (p 0 z - p 1 z)‖)
    (hL₀ : ∀ z ∈ H, 0 < L z) :
    ∃ C, ∀ z ∈ H, ‖(Matrix.of ![𝒟 v z, shiftFrame v g k z]).det⁻¹‖ ≤
      C * (rexp (-(θ 0 * |z.re|)) * (L z * rexp (-(θ 1 * |z.re|))))⁻¹ := by
  obtain ⟨c', hc', B, hb⟩ := h.exists_bounds
  refine ⟨(2 * c * c' ^ 3)⁻¹, fun z hz ↦ ?_⟩
  obtain ⟨hsep, hbi⟩ := hb z hz
  have hLz := hL₀ z hz
  have hw := h.deriv_eq hH hz
  have hdet : (Matrix.of ![𝒟 v z, shiftFrame v g k z]).det =
      2 * (g z * (p 0 z - p 1 z)) * (p 1 z - p 0 z) * (deriv (p 0) z * deriv (p 1) z) := by
    rw [shiftFrame_eq (h.eq_cons z hz) hw, hw]
    simp only [pairVec, Matrix.det_fin_two, Matrix.of_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hdet, norm_inv, ← mul_inv]
  gcongr
  rw [norm_mul, norm_mul, norm_mul, norm_mul (deriv _ _), Complex.norm_ofNat,
    norm_sub_rev (p 1 z)]
  calc _ = 2 * (c * L z) * c' *
        ((c' * rexp (-(θ 0 * |z.re|))) * (c' * rexp (-(θ 1 * |z.re|)))) := by ring
    _ ≤ _ := by
      gcongr
      exacts [hL z hz, (hbi 0).2.1, (hbi 1).2.1]

/-- A bound by `K L exp (-π |t|)` on `x - k` and a bound by `K L` on `k` give the bound `3 K L` on
`x + k = (x - k) + 2 k`. -/
private theorem norm_add_le_of_norm_sub_le {x k : ℂ} {K L t : ℝ}
    (h₁ : ‖x - k‖ ≤ K * (L * rexp (-(π * |t|)))) (hk : ‖k‖ ≤ K * L) : ‖x + k‖ ≤ 3 * K * L := by
  have hKL : 0 ≤ K * L := (norm_nonneg k).trans hk
  have he := exp_neg_pi_mul_abs_le_one t
  calc ‖x + k‖ = ‖(x - k) + 2 * k‖ := by congr 1; ring
    _ ≤ K * (L * rexp (-(π * |t|))) + 2 * (K * L) := by
        refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
        rw [norm_mul, Complex.norm_ofNat]
        gcongr
    _ ≤ 3 * K * L := by nlinarith

/-- **The frame at an end.** Let the end `H` be open and let `θ 0 ≤ θ 1`. Suppose that on `H` the
norm of `g (p 0 - p 1)` is at least a positive multiple of a function `L > 0`, that `g (p 0 - p 1)`
differs from `k` by at most a multiple of `L exp (-π |Re z|)`, and that `k` is at most a multiple of
`L`. Then the derivative of the rectangle is at most a multiple of `exp (-θ 0 |Re z|)`, the second
member of the frame is at most a multiple of `L exp (-θ 1 |Re z|)`, and the inverse of the
determinant of the two is at most a multiple of the inverse of the product of these sizes. -/
private theorem IsCornerEnd.exists_frame_bounds {v : ℂ → Sym ℂ 2} {H : Set ℂ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v H p θ) (hθ : θ 0 ≤ θ 1) (hH : IsOpen H) {g k : ℂ → ℂ}
    {L : ℂ → ℝ} {c K : ℝ} (hc : 0 < c) (hL : ∀ z ∈ H, c * L z ≤ ‖g z * (p 0 z - p 1 z)‖)
    (hL₀ : ∀ z ∈ H, 0 < L z)
    (h₁ : ∀ z ∈ H, ‖g z * (p 0 z - p 1 z) - k z‖ ≤ K * (L z * rexp (-(π * |z.re|))))
    (hk : ∀ z ∈ H, ‖k z‖ ≤ K * L z) :
    ∃ C, ∀ z ∈ H, FrameBounds (𝒟 v z) (shiftFrame v g k z) C (rexp (-(θ 0 * |z.re|)))
      (L z * rexp (-(θ 1 * |z.re|))) := by
  obtain ⟨c', _, B, hb⟩ := h.exists_bounds
  rcases H.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz ↦ hz.elim⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hb z₀ hz₀).2 0).1
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hk z₀ hz₀)) (hL₀ z₀ hz₀)
  have h₂ (z : ℂ) (hz : z ∈ H) : ‖g z * (p 0 z - p 1 z) + k z‖ ≤ 3 * K * L z :=
    norm_add_le_of_norm_sub_le (h₁ z hz) (hk z hz)
  obtain ⟨C, hD⟩ := h.exists_norm_det_inv_le hH (k := k) hc hL hL₀
  refine ⟨max (max (2 * (B * (1 + B))) (2 * (3 * K * (B * (1 + B))))) C, fun z hz ↦ ?_⟩
  have hbi := (hb z hz).2
  have hLz := hL₀ z hz
  have hw := h.deriv_eq hH hz
  have hs := shiftFrame_eq (g := g) (k := k) (h.eq_cons z hz) hw
  set E₀ := rexp (-(θ 0 * |z.re|))
  set E₁ := rexp (-(θ 1 * |z.re|))
  have hE : E₁ ≤ E₀ := by simp only [E₀, E₁]; gcongr
  have hE' : rexp (-(π * |z.re|)) * E₀ ≤ E₁ := by
    simp only [E₀, E₁]
    rw [← exp_add, exp_le_exp]
    nlinarith [abs_nonneg z.re, (h.mem_Ioo 1).2, (h.mem_Ioo 0).1]
  have hv₀ : ‖deriv (p 0) z • pairVec (p 1 z)‖ ≤ B * E₀ * (1 + B) := by
    rw [norm_smul]
    exact mul_le_mul (hbi 0).2.2 (norm_pairVec_le (hbi 1).1) (norm_nonneg _) (by positivity)
  have hv₁ : ‖deriv (p 1) z • pairVec (p 0 z)‖ ≤ B * E₁ * (1 + B) := by
    rw [norm_smul]
    exact mul_le_mul (hbi 1).2.2 (norm_pairVec_le (hbi 0).1) (norm_nonneg _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ B * E₀ * (1 + B) + B * E₁ * (1 + B) := by
          rw [hw]
          exact (norm_add_le _ _).trans (add_le_add hv₀ hv₁)
      _ ≤ B * E₀ * (1 + B) + B * E₀ * (1 + B) := by gcongr
      _ = 2 * (B * (1 + B)) * E₀ := by ring
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  · have h₁' : ‖g z * (p 0 z - p 1 z) - k z‖ ≤ 3 * K * (L z * rexp (-(π * |z.re|))) :=
      (h₁ z hz).trans (by gcongr; linarith)
    calc _ ≤ 3 * K * (L z * rexp (-(π * |z.re|))) * (B * E₀ * (1 + B)) +
            3 * K * L z * (B * E₁ * (1 + B)) := by
          rw [hs]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
          · exact mul_le_mul h₁' hv₀ (norm_nonneg _) (by positivity)
          · exact mul_le_mul (h₂ z hz) hv₁ (norm_nonneg _) (by positivity)
      _ = 3 * K * L z * (B * (1 + B)) * (rexp (-(π * |z.re|)) * E₀) +
            3 * K * L z * (B * (1 + B)) * E₁ := by ring
      _ ≤ 3 * K * L z * (B * (1 + B)) * E₁ + 3 * K * L z * (B * (1 + B)) * E₁ := by gcongr
      _ = 2 * (3 * K * (B * (1 + B))) * (L z * E₁) := by ring
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (hD z hz).trans (by gcongr; exact le_max_right _ _)

/-! ### The square root of the discriminant -/

/-- The number `exp (-π |t|)` is as small as desired for `|t|` large. -/
private theorem exists_mul_exp_neg_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, 0 ≤ R ∧ ∀ t : ℝ, R < |t| → K * rexp (-(π * |t|)) ≤ δ := by
  refine ⟨|K| / δ, by positivity, fun t ht ↦ ?_⟩
  have h : |K| / δ ≤ rexp (π * |t|) := by
    nlinarith [add_one_le_exp (π * |t|), two_le_pi, abs_nonneg t]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact (le_abs_self K).trans ((div_le_iff₀' hδ).1 h)

namespace IsHolomorphicRectangle

variable {v : ℂ → Sym ℂ 2} {ε : ℝ} {ζ : ℂ} (h : IsHolomorphicRectangle v ε ζ)
include h

/-- The derivative of the elementary symmetric coordinates. -/
private theorem hasDerivAt {z : ℂ} (hz : z ∈ 𝕊 ε) :
    HasDerivAt (fun t ↦ Sym.coeffEquiv ℂ 2 (v t)) (𝒟 v z) z :=
  (h.differentiableOn.differentiableAt
    ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt

/-- Transversality in elementary symmetric coordinates. -/
private theorem transverse_coeffEquiv {z : ℂ} (hz : z ∈ 𝕊 ε) {x : ℂ} (hx : x ∈ v z) :
    𝒟 v z 1 * x + 𝒟 v z 0 ≠ 0 := by
  have hd := hasDerivAt_pi.1 (h.hasDerivAt hz)
  have h₁ := (((hd 1).mul_const x).const_add (x ^ 2)).fun_add (hd 0)
  have h₂ := h.transverse z hz x hx
  simp only [Sym.eval_toMonic_two] at h₂
  rwa [h₁.deriv] at h₂

/-- **The square root.** On a smaller strip there is a holomorphic function `g` without zeros such
that `(g (x - y))²` is the model function, where `x` and `y` are the points of the pair `v z`. -/
private theorem exists_root : ∃ ε₁ > 0, ε₁ ≤ ε ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (𝕊 ε₁) ∧
    ∀ z ∈ 𝕊 ε₁, g z ≠ 0 ∧ (modelSq ζ z = 0 ↔ z = ζ) ∧
      ∀ x y, v z = x ::ₛ y ::ₛ .nil → (g z * (x - y)) ^ 2 = modelSq ζ z := by
  set ε₁ := min ε (min ζ.im (1 - ζ.im))
  have hε₁ : 0 < ε₁ := lt_min h.pos (lt_min h.branch_mem.1 (sub_pos.2 h.branch_mem.2))
  have hsub : 𝕊 ε₁ ⊆ 𝕊 ε := strip_subset (min_le_left _ _)
  have hζ : ζ ∈ 𝕊 ε₁ := ⟨by linarith [h.branch_mem.1], by linarith [h.branch_mem.2]⟩
  have hq₀ (z : ℂ) (hz : z ∈ 𝕊 ε₁) : modelSq ζ z = 0 ↔ z = ζ :=
    modelSq_eq_zero_iff ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) hz
  let disc (z : ℂ) : ℂ := Sym.coeffEquiv ℂ 2 (v z) 1 ^ 2 - 4 * Sym.coeffEquiv ℂ 2 (v z) 0
  have hdisc {z x y : ℂ} (hv : v z = x ::ₛ y ::ₛ .nil) : disc z = (x - y) ^ 2 := by
    simp only [disc, hv, Sym.coeffEquiv_pair, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd {z : ℂ} (hz : z ∈ 𝕊 ε) := hasDerivAt_pi.1 (h.hasDerivAt hz)
  have hdd {z : ℂ} (hz : z ∈ 𝕊 ε) :
      HasDerivAt disc (2 * Sym.coeffEquiv ℂ 2 (v z) 1 * 𝒟 v z 1 - 4 * 𝒟 v z 0) z :=
    (((hd hz 1).fun_pow 2).fun_sub ((hd hz 0).const_mul 4)).congr_deriv (by simp)
  have hf₀ (z : ℂ) (hz : z ∈ 𝕊 ε₁) : disc z = 0 ↔ z = ζ := by
    obtain ⟨x, y, hxy⟩ := Sym.exists_eq_pair (v z)
    rw [hdisc hxy, sq_eq_zero_iff, sub_eq_zero, ← not_iff_not, ← ne_eq z, ← h.nodup_iff z (hsub hz),
      hxy]
    simp [Sym.coe_cons]
  have hf' : deriv disc ζ ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := Sym.exists_eq_pair (v ζ)
    obtain rfl : x = y := by
      rw [← sub_eq_zero, ← sq_eq_zero_iff, ← hdisc hxy]
      exact (hf₀ ζ hζ).2 rfl
    have ht := h.transverse_coeffEquiv (hsub hζ) (x := x) (by simp [hxy])
    have h₁ : Sym.coeffEquiv ℂ 2 (v ζ) 1 = -(x + x) := by
      simp only [hxy, Sym.coeffEquiv_pair, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [(hdd (hsub hζ)).deriv, h₁]
    intro h₀
    exact ht (by linear_combination -h₀ / 4)
  obtain ⟨g, hg, hgq⟩ := exists_differentiableOn_pow_mul_eq
    ((convex_strip ε₁).isSimplyConnected ⟨ζ, hζ⟩) (isOpen_Ioo.preimage Complex.continuous_im)
    (fun z hz ↦ (hdd (hsub hz)).differentiableAt.differentiableWithinAt)
    (differentiable_modelSq ζ).differentiableOn hζ hf₀ hq₀ hf' (deriv_modelSq_ne_zero h.branch_mem)
    two_ne_zero
  refine ⟨ε₁, hε₁, min_le_left _ _, g, hg, fun z hz ↦ ⟨(hgq z hz).1, hq₀ z hz, fun x y hxy ↦ ?_⟩⟩
  rw [mul_pow, ← hdisc hxy]
  exact (hgq z hz).2

/-- The determinant of the frame does not vanish. -/
private theorem det_ne_zero {z : ℂ} (hz : z ∈ 𝕊 ε) {g k : ℂ → ℂ} (hg : g z ≠ 0) :
    (Matrix.of ![𝒟 v z, shiftFrame v g k z]).det ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := Sym.exists_eq_pair (v z)
  have hx := h.transverse_coeffEquiv hz (x := x) (by simp [hxy])
  have hy := h.transverse_coeffEquiv hz (x := y) (by simp [hxy])
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (mul_ne_zero two_ne_zero hg) (mul_ne_zero hx hy))
  rw [Matrix.det_fin_two, shiftFrame, hxy, Sym.coeffEquiv_pair]
  simp only [rootShift, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The second member of the frame is holomorphic. -/
private theorem differentiableOn_shiftFrame {ε₁ : ℝ} (hε₁ : ε₁ ≤ ε) {g k : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (𝕊 ε₁)) (hk : Differentiable ℂ k) :
    DifferentiableOn ℂ (shiftFrame v g k) (𝕊 ε₁) := by
  have hsub : 𝕊 ε₁ ⊆ 𝕊 ε := strip_subset hε₁
  have hw := differentiableOn_pi.1 (h.differentiableOn.mono hsub)
  have hw' := (h.differentiableOn.deriv (isOpen_Ioo.preimage Complex.continuous_im)).mono hsub
  have hw'i := differentiableOn_pi.1 hw'
  refine (hg.smul (differentiableOn_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))).sub
    (hk.differentiableOn.smul hw')
  · exact ((hw 1).mul (hw'i 0)).sub (((hw 0).const_mul 2).mul (hw'i 1))
  · exact ((hw'i 0).const_mul 2).sub ((hw 1).mul (hw'i 1))

end IsHolomorphicRectangle

/-! ### The frame near the ends -/

/-- **The frame near `-∞`.** Let `θ 0 ≤ θ 1`, and let `g` be continuous on the strip with
`(g (x - y))²` equal to the model function, where `x` and `y` are the points of the pair. Then there
are `R'` and a real number `κ` such that, for every real constant `κ'` in `k = κ + κ' exp (π z)`,
the frame has the expected size on the part of the strip with `Re z < -R'`. In the proof `κ` is the
limit of `g (p 0 - p 1)`; the statement only gives the bounds. -/
private theorem IsCornerEnd.exists_frame_bounds_atBot {v : ℂ → Sym ℂ 2} {ε R : ℝ}
    {p : Fin 2 → ℂ → ℂ} {θ : Fin 2 → ℝ} (h : IsCornerEnd v {z ∈ 𝕊 ε | z.re < -R} p θ)
    (hθ : θ 0 ≤ θ 1) {g : ℂ → ℂ} {ζ : ℂ} (hg : ContinuousOn g (𝕊 ε))
    (hsq : ∀ z ∈ 𝕊 ε, ∀ x y, v z = x ::ₛ y ::ₛ .nil → (g z * (x - y)) ^ 2 = modelSq ζ z) :
    ∃ R' κ : ℝ, 0 ≤ R' ∧ ∀ κ' : ℝ, ∃ C, ∀ z ∈ {z ∈ 𝕊 ε | z.re < -R'},
      FrameBounds (𝒟 v z) (shiftFrame v g (fun z ↦ κ + κ' * Complex.exp (π * z)) z) C
        (rexp (-(θ 0 * |z.re|))) (1 * rexp (-(θ 1 * |z.re|))) := by
  obtain ⟨K, hK⟩ := exists_norm_modelSq_sub_one_le ζ
  obtain ⟨R₀, hR₀, hKR⟩ := exists_mul_exp_neg_le K (δ := 1 ^ 2 / 2) (by norm_num)
  set H := {z ∈ 𝕊 ε | z.re < -max R R₀}
  have hre {z : ℂ} (hz : z ∈ H) : z.re < -R ∧ z.re < -R₀ :=
    ⟨hz.2.trans_le (neg_le_neg (le_max_left _ _)), hz.2.trans_le (neg_le_neg (le_max_right _ _))⟩
  have h' := h.mono (H' := H) fun z hz ↦ ⟨hz.1, (hre hz).1⟩
  have hHo : IsOpen H :=
    (isOpen_Ioo.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_re)
  have hHc : Convex ℝ H :=
    (convex_strip ε).inter ((convex_Iio _).linear_preimage Complex.reLm)
  obtain ⟨κ, hκ⟩ := exists_forall_norm_sub_le_of_sq (f := fun z ↦ g z * (p 0 z - p 1 z)) (K := K)
    one_pos hHc.isPreconnected ((hg.mono fun z (hz : z ∈ H) ↦ hz.1).mul
      ((h'.differentiableOn 0).continuousOn.sub (h'.differentiableOn 1).continuousOn))
    (fun z hz ↦ by
      rw [hsq z hz.1 _ _ (h'.eq_cons z hz), Complex.ofReal_one, one_pow]
      exact hK z (by linarith [(hre hz).2]))
    fun z hz ↦ hKR _ (by rw [abs_of_neg (by linarith [(hre hz).2])]; linarith [(hre hz).2])
  refine ⟨max R R₀, κ, hR₀.trans (le_max_right _ _), fun κ' ↦ ?_⟩
  have hX {z : ℂ} (hz : z ∈ H) : ‖Complex.exp (π * z)‖ = rexp (-(π * |z.re|)) := by
    rw [norm_exp_pi_mul, abs_of_neg (by linarith [(hre hz).2]), mul_neg, neg_neg]
  have h₁ {z : ℂ} (hz : z ∈ H) : ‖g z * (p 0 z - p 1 z) - (κ + κ' * Complex.exp (π * z))‖ ≤
      (|K| + |κ'|) * rexp (-(π * |z.re|)) := by
    rw [← sub_sub, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((hκ z hz).1.trans ?_) ?_)
    · rw [div_one]
      gcongr
      exact le_abs_self K
    · rw [norm_mul, hX hz, Complex.norm_real, norm_eq_abs]
  have hk {z : ℂ} (hz : z ∈ H) : ‖(κ + κ' * Complex.exp (π * z) : ℂ)‖ ≤ |κ| + |κ'| := by
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_mul, hX hz, Complex.norm_real, norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_neg_pi_mul_abs_le_one _)
  refine h'.exists_frame_bounds hθ hHo (L := fun _ ↦ 1) (c := 1 / 2)
    (K := |K| + |κ| + |κ'|) (by norm_num)
    (fun z hz ↦ by simpa using (hκ z hz).2) (fun _ _ ↦ one_pos) (fun z hz ↦ ?_)
    fun z hz ↦ (hk hz).trans (by linarith [abs_nonneg K])
  rw [one_mul]
  refine (h₁ hz).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg κ]) (exp_pos _).le

/-- **The limit at `∞`.** The function `g (p 0 - p 1) exp (-π z)`, whose square is the model
function divided by `exp (π z)²`, tends to a real number `κ'`, exponentially. -/
private theorem IsCornerEnd.exists_limit_atTop {v : ℂ → Sym ℂ 2} {ε R : ℝ} {p : Fin 2 → ℂ → ℂ}
    {θ : Fin 2 → ℝ} (h : IsCornerEnd v {z ∈ 𝕊 ε | R < z.re} p θ) {g : ℂ → ℂ} {ζ : ℂ}
    (hg : ContinuousOn g (𝕊 ε))
    (hsq : ∀ z ∈ 𝕊 ε, ∀ x y, v z = x ::ₛ y ::ₛ .nil → (g z * (x - y)) ^ 2 = modelSq ζ z) :
    ∃ R' κ' K c : ℝ, R ≤ R' ∧ 0 ≤ R' ∧ 0 < c ∧ ∀ z ∈ {z ∈ 𝕊 ε | R' < z.re},
      ‖g z * (p 0 z - p 1 z) - κ' * Complex.exp (π * z)‖ ≤ K ∧
        c * rexp (π * |z.re|) ≤ ‖g z * (p 0 z - p 1 z)‖ := by
  obtain ⟨K, hK⟩ := exists_norm_modelSq_mul_sub_le ζ
  set m := ‖Complex.exp (π * ζ)‖⁻¹
  have hm : 0 < m := inv_pos.2 (norm_pos_iff.2 (Complex.exp_ne_zero _))
  obtain ⟨R₀, hR₀, hKR⟩ := exists_mul_exp_neg_le K (δ := m ^ 2 / 2) (by positivity)
  set H := {z ∈ 𝕊 ε | max R R₀ < z.re}
  have hre {z : ℂ} (hz : z ∈ H) : R < z.re ∧ R₀ < z.re := max_lt_iff.1 hz.2
  have h' := h.mono (H' := H) fun z hz ↦ ⟨hz.1, (hre hz).1⟩
  have hHc : Convex ℝ H :=
    (convex_strip ε).inter ((convex_Ioi _).linear_preimage Complex.reLm)
  have habs {z : ℂ} (hz : z ∈ H) : |z.re| = z.re := abs_of_pos (hR₀.trans_lt (hre hz).2)
  obtain ⟨κ', hκ'⟩ := exists_forall_norm_sub_le_of_sq (K := K)
    (f := fun z ↦ g z * (p 0 z - p 1 z) * Complex.exp (-(π * z))) hm hHc.isPreconnected
    (((hg.mono fun z (hz : z ∈ H) ↦ hz.1).mul ((h'.differentiableOn 0).continuousOn.sub
      (h'.differentiableOn 1).continuousOn)).mul (by fun_prop))
    (fun z hz ↦ by
      rw [mul_pow, hsq z hz.1 _ _ (h'.eq_cons z hz)]
      exact hK z (hR₀.trans (hre hz).2.le))
    fun z hz ↦ hKR _ ((hre hz).2.trans_eq (habs hz).symm)
  refine ⟨max R R₀, κ', K / m, m / 2, le_max_left _ _, hR₀.trans (le_max_right _ _), half_pos hm,
    fun z hz ↦ ?_⟩
  have hX : ‖Complex.exp (π * z)‖ = rexp (π * |z.re|) := by rw [norm_exp_pi_mul, habs hz]
  have hy : g z * (p 0 z - p 1 z) =
      Complex.exp (π * z) * (g z * (p 0 z - p 1 z) * Complex.exp (-(π * z))) := by
    have : Complex.exp (π * z) * Complex.exp (-(π * z)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -(g z * (p 0 z - p 1 z)) * this
  constructor
  · calc _ = ‖Complex.exp (π * z) * (g z * (p 0 z - p 1 z) * Complex.exp (-(π * z)) - κ')‖ := by
          congr 1
          linear_combination hy
      _ ≤ rexp (π * |z.re|) * (K / m * rexp (-(π * |z.re|))) := by
          rw [norm_mul, hX]
          gcongr
          exact (hκ' z hz).1
      _ = _ := by rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  · rw [hy, norm_mul, hX, mul_comm]
    gcongr
    exact (hκ' z hz).2

/-- **The frame near `∞`.** Let `θ 0 ≤ θ 1`, and let `g` be continuous on the strip with
`(g (x - y))²` equal to the model function, where `x` and `y` are the points of the pair. Then there
are `R'` and a real number `κ'` such that, for every real constant `κ` in `k = κ + κ' exp (π z)`,
the frame has the expected size on the part of the strip with `R' < Re z`. In the proof `κ'` is the
limit of `g (p 0 - p 1) exp (-π z)` from `TauCeti.StripSobolev.IsCornerEnd.exists_limit_atTop`; the
statement only gives the bounds. -/
private theorem IsCornerEnd.exists_frame_bounds_atTop {v : ℂ → Sym ℂ 2} {ε R : ℝ}
    {p : Fin 2 → ℂ → ℂ} {θ : Fin 2 → ℝ} (h : IsCornerEnd v {z ∈ 𝕊 ε | R < z.re} p θ)
    (hθ : θ 0 ≤ θ 1) {g : ℂ → ℂ} {ζ : ℂ} (hg : ContinuousOn g (𝕊 ε))
    (hsq : ∀ z ∈ 𝕊 ε, ∀ x y, v z = x ::ₛ y ::ₛ .nil → (g z * (x - y)) ^ 2 = modelSq ζ z) :
    ∃ R' κ' : ℝ, ∀ κ : ℝ, ∃ C, ∀ z ∈ {z ∈ 𝕊 ε | R' < z.re},
      FrameBounds (𝒟 v z) (shiftFrame v g (fun z ↦ κ + κ' * Complex.exp (π * z)) z) C
        (rexp (-(θ 0 * |z.re|))) (rexp (π * |z.re|) * rexp (-(θ 1 * |z.re|))) := by
  obtain ⟨R', κ', K, c, hRR', hR', hc, hb⟩ := h.exists_limit_atTop hg hsq
  set H := {z ∈ 𝕊 ε | R' < z.re}
  have hHo : IsOpen H :=
    (isOpen_Ioo.preimage Complex.continuous_im).inter (isOpen_Ioi.preimage Complex.continuous_re)
  refine ⟨R', κ', fun κ ↦ ?_⟩
  have hX {z : ℂ} (hz : z ∈ H) : ‖Complex.exp (π * z)‖ = rexp (π * |z.re|) := by
    rw [norm_exp_pi_mul, abs_of_pos (hR'.trans_lt hz.2)]
  have hL (z : ℂ) : 1 ≤ rexp (π * |z.re|) := one_le_exp (by positivity)
  have hκ : ‖(κ : ℂ)‖ = |κ| := by rw [Complex.norm_real, norm_eq_abs]
  have hκ' : ‖(κ' : ℂ)‖ = |κ'| := by rw [Complex.norm_real, norm_eq_abs]
  have h₁ {z : ℂ} (hz : z ∈ H) :
      ‖g z * (p 0 z - p 1 z) - (κ + κ' * Complex.exp (π * z))‖ ≤ |K| + |κ| := by
    rw [add_comm, ← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add ((hb z hz).1.trans (le_abs_self K)) hκ.le)
  have hk {z : ℂ} (hz : z ∈ H) : ‖(κ + κ' * Complex.exp (π * z) : ℂ)‖ ≤
      (|K| + |κ| + |κ'|) * rexp (π * |z.re|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hX hz, hκ, hκ']
    nlinarith [abs_nonneg K, abs_nonneg κ, abs_nonneg κ', hL z]
  refine (h.mono (H' := H) fun z hz ↦ ⟨hz.1, hRR'.trans_lt hz.2⟩).exists_frame_bounds hθ hHo
    (L := fun z ↦ rexp (π * |z.re|)) (K := |K| + |κ| + |κ'|) hc (fun z hz ↦ (hb z hz).2)
    (fun _ _ ↦ exp_pos _) (fun z hz ↦ ?_) fun z hz ↦ hk hz
  rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
  linarith [h₁ hz, abs_nonneg κ, abs_nonneg κ']

/-- A bound of the inverse determinant by `exp (-S)`, where `S` is the sum of two corner exponents,
bounds the product of the two weights by the determinant. -/
private theorem exp_mul_exp_le_of_norm_det_inv_le {u w : Fin 2 → ℂ} {α β α' β' C s : ℝ}
    (h₀ : (Matrix.of ![u, w]).det ≠ 0)
    (h : ‖(Matrix.of ![u, w]).det⁻¹‖ ≤ C * rexp (cornerExponent (-(α + α')) (-(β + β')) s)) :
    rexp (cornerExponent α β s) * rexp (cornerExponent α' β' s) ≤
      C * ‖(Matrix.of ![u, w]).det‖ := by
  have hS : cornerExponent (-(α + α')) (-(β + β')) s =
      -(cornerExponent α β s + cornerExponent α' β' s) := by
    simp only [cornerExponent_eq_add_abs]
    ring
  rwa [hS, exp_neg, ← div_eq_mul_inv, norm_inv, le_div_iff₀ (exp_pos _),
    inv_mul_le_iff₀ (norm_pos_iff.2 h₀), mul_comm _ C, exp_add] at h

/-- Two holomorphic functions with the sizes found at the ends of a holomorphic rectangle, and with
nonvanishing determinant, form a holomorphic corner frame on a smaller strip. -/
private theorem isHolomorphicCornerFrame_of_ends {a₀ a₁ : ℂ → Fin 2 → ℂ} {θ φ : Fin 2 → ℝ}
    {ε R C C' : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (h₀ : DifferentiableOn ℂ a₀ (𝕊 ε))
    (h₁ : DifferentiableOn ℂ a₁ (𝕊 ε)) (hdet : ∀ z ∈ 𝕊 ε, (Matrix.of ![a₀ z, a₁ z]).det ≠ 0)
    (hbot : ∀ z ∈ 𝕊 ε, z.re < -R → FrameBounds (a₀ z) (a₁ z) C (rexp (-(θ 0 * |z.re|)))
      (1 * rexp (-(θ 1 * |z.re|))))
    (htop : ∀ z ∈ 𝕊 ε, R < z.re → FrameBounds (a₀ z) (a₁ z) C' (rexp (-(φ 0 * |z.re|)))
      (rexp (π * |z.re|) * rexp (-(φ 1 * |z.re|)))) :
    IsHolomorphicCornerFrame ![a₀, a₁] θ ![-φ 0, π - φ 1] (ε / 2) := by
  have hsub : 𝕊 (ε / 2) ⊆ 𝕊 ε := strip_subset (half_le_self hε.le)
  have hsub' : Complex.im ⁻¹' Icc (-(ε / 2)) (1 + ε / 2) ⊆ 𝕊 ε :=
    preimage_mono (Icc_subset_Ioo (by linarith) (by linarith))
  -- The bounds at the ends in terms of the corner exponent.
  have hb (α β : ℝ) {s : ℝ} (hs : s < -R) : cornerExponent α β s = -(α * |s|) := by
    rw [cornerExponent_of_nonpos (by linarith), abs_of_neg (by linarith)]
    ring
  have ht (α β : ℝ) {s : ℝ} (hs : R < s) : cornerExponent α β s = β * |s| := by
    rw [cornerExponent_of_nonneg (by linarith), abs_of_pos (by linarith)]
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_mul_exp_cornerExponent (C₂ := C') (α := θ 0)
    (β := -φ 0) (h₀.continuousOn.mono hsub')
    (fun z hz hzR ↦ (hb _ _ hzR).symm ▸ (hbot z (hsub' hz) hzR).1)
    fun z hz hzR ↦ (htop z (hsub' hz) hzR).1.trans_eq (by rw [ht _ _ hzR, neg_mul])
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_mul_exp_cornerExponent (C₂ := C') (α := θ 1)
    (β := π - φ 1) (h₁.continuousOn.mono hsub')
    (fun z hz hzR ↦ by
      rw [hb _ _ hzR]
      simpa only [one_mul] using (hbot z (hsub' hz) hzR).2.1)
    fun z hz hzR ↦ (htop z (hsub' hz) hzR).2.1.trans_eq (by
      rw [ht _ _ hzR, sub_mul, sub_eq_add_neg, exp_add])
  have hdc : ContinuousOn (fun z ↦ (Matrix.of ![a₀ z, a₁ z]).det⁻¹) (𝕊 ε) := by
    have h₀' := continuousOn_pi.1 h₀.continuousOn
    have h₁' := continuousOn_pi.1 h₁.continuousOn
    refine ContinuousOn.inv₀ ?_ hdet
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((h₀' 0).mul (h₁' 1)).sub ((h₀' 1).mul (h₁' 0))
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_mul_exp_cornerExponent (α := -(θ 0 + θ 1))
    (β := -(-φ 0 + (π - φ 1))) (hdc.mono hsub')
    (fun z hz hzR ↦ (hbot z (hsub' hz) hzR).2.2.trans_eq (by
      rw [hb _ _ hzR, one_mul, ← exp_add, ← exp_neg]
      ring_nf))
    fun z hz hzR ↦ (htop z (hsub' hz) hzR).2.2.trans_eq (by
      rw [ht _ _ hzR, ← exp_add, ← exp_add, ← exp_neg]
      ring_nf)
  refine isHolomorphicCornerFrame_of_det (C := max C₀ C₁) (C' := C₂) (half_pos hε)
    (Fin.forall_fin_two.2 ⟨h₀.mono hsub, h₁.mono hsub⟩)
    (fun z hz ↦ Fin.forall_fin_two.2 ⟨(hC₀ z (Ioo_subset_Icc_self hz)).trans ?_,
      (hC₁ z (Ioo_subset_Icc_self hz)).trans ?_⟩) fun z hz ↦ ?_
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  · have hrows : (fun j ↦ (![a₀, a₁] : Fin 2 → ℂ → Fin 2 → ℂ) j z) = ![a₀ z, a₁ z] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [Fin.prod_univ_two, hrows]
    exact exp_mul_exp_le_of_norm_det_inv_le (hdet z (hsub hz)) (hC₂ z (Ioo_subset_Icc_self hz))

/-! ### The boundary -/

/-- The real span of `U + V` and `(r - k) U - (r + k) V` is that of `U` and `V`, for `r ≠ 0`. -/
private theorem span_range_eq_span_pair {a : Fin 2 → Fin 2 → ℂ} {U V : Fin 2 → ℂ} {r k : ℝ}
    (hr : r ≠ 0) (h₀ : a 0 = U + V) (h₁ : a 1 = (r - k) • U - (r + k) • V) :
    Submodule.span ℝ (range a) = Submodule.span ℝ {U, V} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    refine Submodule.mem_span_pair.2 ?_
    fin_cases i
    · exact ⟨1, 1, by simp [h₀]⟩
    · exact ⟨r - k, -(r + k), by simp only [Fin.mk_one, h₁]; module⟩
  · have hmem (x : Fin 2 → ℂ) (c d : ℝ) (h : (2 * r) • x = c • a 0 + d • a 1) :
        x ∈ Submodule.span ℝ (range a) := by
      rw [← inv_smul_smul₀ (mul_ne_zero two_ne_zero hr) x, h]
      exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    rintro x (rfl | rfl)
    · exact hmem _ (r + k) 1 (by rw [h₀, h₁]; module)
    · exact hmem _ (r - k) (-1) (by rw [h₀, h₁]; module)

/-! ### Regularity -/

namespace IsHolomorphicRectangle

variable {v : ℂ → Sym ℂ 2} {ε : ℝ} {ζ : ℂ} (h : IsHolomorphicRectangle v ε ζ)
include h

/-- The frame of a holomorphic rectangle on a smaller strip. Where `exp (π z)` is real, it spans the
tangent space of the torus of the two points of the pair. -/
private theorem exists_frame : ∃ (ε₁ : ℝ) (a : Fin 2 → ℂ → Fin 2 → ℂ) (α β : Fin 2 → ℝ),
    IsHolomorphicCornerFrame a α β ε₁ ∧ ε₁ ≤ ε ∧ (∀ z, a 0 z = 𝒟 v z) ∧ (∀ i, α i ∈ Ioo 0 π) ∧
      β 0 ∈ Ioo (-π) 0 ∧ β 1 ∈ Ioo 0 π ∧
      ∀ z ∈ 𝕊 ε₁, z ≠ ζ → ∀ X : ℝ, Complex.exp (π * z) = X → ∀ x y x' y' : ℂ,
        v z = x ::ₛ y ::ₛ .nil → 𝒟 v z = x' • pairVec y + y' • pairVec x →
        Submodule.span ℝ (range fun i ↦ a i z) =
          Submodule.span ℝ {x' • pairVec y, y' • pairVec x} := by
  obtain ⟨ε₁, hε₁, hle, g, hg, hgq⟩ := h.exists_root
  have hsub : 𝕊 ε₁ ⊆ 𝕊 ε := strip_subset hle
  have hsub' : 𝕊 (ε₁ / 2) ⊆ 𝕊 ε₁ := strip_subset (half_le_self hε₁.le)
  have hsq := fun z hz ↦ (hgq z hz).2.2
  obtain ⟨R₀, p, θ₀, h₀⟩ := h.atBot
  obtain ⟨p, θ, hp, hθ⟩ := (h₀.mono (H' := {z ∈ 𝕊 ε₁ | z.re < -R₀})
    fun z hz ↦ ⟨hsub hz.1, hz.2⟩).exists_le
  obtain ⟨R₁, p₁, θ₁, h₁⟩ := h.atTop
  obtain ⟨q, φ, hq, hφ⟩ := (h₁.mono (H' := {z ∈ 𝕊 ε₁ | R₁ < z.re})
    fun z hz ↦ ⟨hsub hz.1, hz.2⟩).exists_le
  obtain ⟨R, κ, hR, hC⟩ := hp.exists_frame_bounds_atBot hθ hg.continuousOn hsq
  obtain ⟨R', κ', hC'⟩ := hq.exists_frame_bounds_atTop hφ hg.continuousOn hsq
  obtain ⟨C, hC⟩ := hC κ'
  obtain ⟨C', hC'⟩ := hC' κ
  set k : ℂ → ℂ := fun z ↦ κ + κ' * Complex.exp (π * z)
  have hf := isHolomorphicCornerFrame_of_ends (θ := θ) (φ := φ) hε₁ (hR.trans (le_max_left R R'))
    ((h.differentiableOn.deriv (isOpen_Ioo.preimage Complex.continuous_im)).mono hsub)
    (h.differentiableOn_shiftFrame hle hg (k := k) (by fun_prop))
    (fun z hz ↦ h.det_ne_zero (hsub hz) (hgq z hz).1)
    (fun z hz hzR ↦ hC z ⟨hz, hzR.trans_le (neg_le_neg (le_max_left _ _))⟩)
    fun z hz hzR ↦ hC' z ⟨hz, (le_max_right _ _).trans_lt hzR⟩
  refine ⟨ε₁ / 2, _, θ, _, hf, by linarith, fun z ↦ rfl, hp.mem_Ioo,
    ⟨neg_lt_neg (hq.mem_Ioo 0).2, neg_lt_zero.2 (hq.mem_Ioo 0).1⟩,
    ⟨sub_pos.2 (hq.mem_Ioo 1).2, sub_lt_self _ (hq.mem_Ioo 1).1⟩,
    fun z hz hzζ X hX x y x' y' hv hw ↦ ?_⟩
  -- `g (x - y)` is a real number `r`, because its square is a nonnegative real number.
  have hq₀ : modelSq ζ z ≠ 0 := fun h₀ ↦ hzζ ((hgq z (hsub' hz)).2.1.1 h₀)
  have hr := hsq z (hsub' hz) x y hv
  obtain ⟨r, hr₀⟩ : ∃ r : ℝ, g z * (x - y) = r := by
    rw [modelSq_eq_ofReal hX, Complex.ofReal_pow, sq_eq_sq_iff_eq_or_eq_neg] at hr
    exact hr.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨-_, h.trans (Complex.ofReal_neg _).symm⟩
  refine span_range_eq_span_pair (r := r) (k := κ + κ' * X) (fun h₀ ↦ hq₀ ?_) hw ?_
  · rw [← hr, hr₀, h₀, Complex.ofReal_zero, zero_pow two_ne_zero]
  · refine (shiftFrame_eq hv hw).trans ?_
    rw [hr₀]
    simp only [k, hX, ← Complex.coe_smul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]

omit h in
/-- The derivative of the elementary symmetric coordinates along a horizontal line, in terms of the
two curves formed by the points of the pair. -/
private theorem deriv_eq_of_boundary {a b : ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hv : ∀ s : ℝ, v (s + c) = a s ::ₛ b s ::ₛ .nil) (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s)
    (hd : HasDerivAt (fun t ↦ Sym.coeffEquiv ℂ 2 (v t)) (𝒟 v (s + c)) (s + c)) :
    𝒟 v (s + c) = deriv a s • pairVec (b s) + deriv b s • pairVec (a s) := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + c) 1 s :=
    (Complex.ofRealCLM.hasDerivAt.congr_deriv Complex.ofReal_one).add_const c
  have h₂ := hd.scomp s h₁
  rw [one_smul] at h₂
  refine h₂.unique ?_
  simp only [comp_def, hv]
  exact Sym.hasDerivAt_coeffEquiv_pair ha.hasDerivAt hb.hasDerivAt

/-- **The frame of a holomorphic rectangle.** Let `v` be a holomorphic rectangle in `Sym² ℂ`, whose
boundary runs along the torus of the differentiable curves `a₀`, `b₀` on the line `Im z = 0` and
along the torus of the differentiable curves `a₁`, `b₁` on the line `Im z = 1`. Then `v` has an
index-one frame for the tangent spaces of the two tori: a holomorphic corner frame with two members,
the first of which is the derivative of `v` in elementary symmetric coordinates. -/
theorem hasIndexOneFrame {a₀ b₀ a₁ b₁ : ℝ → ℂ} (ha₀ : Differentiable ℝ a₀)
    (hb₀ : Differentiable ℝ b₀) (ha₁ : Differentiable ℝ a₁) (hb₁ : Differentiable ℝ b₁)
    (hv₀ : ∀ s : ℝ, v s = a₀ s ::ₛ b₀ s ::ₛ .nil)
    (hv₁ : ∀ s : ℝ, v (s + Complex.I) = a₁ s ::ₛ b₁ s ::ₛ .nil) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ 2 (v z))
      (fun s ↦ torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
      fun s ↦ torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s] := by
  obtain ⟨ε₁, a, α, β, ha, hle, ha0, hα, hβ₀, hβ₁, hspan⟩ := h.exists_frame
  have hsub : 𝕊 ε₁ ⊆ 𝕊 ε := strip_subset hle
  refine ⟨2, ε₁, a, α, β, 0, ha, h.differentiableOn.mono hsub, fun z _ ↦ ha0 z, hα, hβ₀,
    fun i hi ↦ by rwa [Fin.eq_one_of_ne_zero i hi], fun s ↦ ?_, fun s ↦ ?_⟩
  · have hs : (s : ℂ) ∈ 𝕊 ε₁ := by constructor <;> simp <;> linarith [ha.pos]
    have hv₀' (s : ℝ) : v (s + 0) = a₀ s ::ₛ b₀ s ::ₛ .nil := by rw [add_zero, hv₀]
    have hw := deriv_eq_of_boundary hv₀' (ha₀ s) (hb₀ s)
      (h.hasDerivAt (hsub (by rwa [add_zero])))
    rw [add_zero] at hw
    rw [torusTangentSpace_pair]
    exact hspan s hs (fun hζ ↦ by simpa [← hζ] using h.branch_mem.1) (rexp (π * s))
      (by rw [Complex.ofReal_exp, Complex.ofReal_mul]) _ _ _ _ (hv₀ s) hw
  · have hs : (s + Complex.I : ℂ) ∈ 𝕊 ε₁ := by constructor <;> simp <;> linarith [ha.pos]
    rw [torusTangentSpace_pair]
    refine hspan _ hs (fun hζ ↦ by simpa [← hζ] using h.branch_mem.2) (-rexp (π * s)) ?_ _ _ _ _
      (hv₁ s) (deriv_eq_of_boundary hv₁ (ha₁ s) (hb₁ s) (h.hasDerivAt (hsub hs)))
    rw [mul_add, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring

/-- **The boundary curves of a holomorphic rectangle.** On a horizontal line of the strip which does
not contain the branch parameter, a holomorphic rectangle is the pair of two differentiable
curves. -/
theorem exists_differentiable_eq_pair {c : ℝ} (hc : c ∈ Ioo (-ε) (1 + ε)) (hcζ : c ≠ ζ.im) :
    ∃ a b : ℝ → ℂ, Differentiable ℝ a ∧ Differentiable ℝ b ∧
      ∀ s : ℝ, v (s + c * Complex.I) = a s ::ₛ b s ::ₛ .nil := by
  have hs (s : ℝ) : (s + c * Complex.I : ℂ) ∈ 𝕊 ε := by simpa using hc
  have hd : Differentiable ℝ fun s : ℝ ↦ Sym.coeffEquiv ℂ 2 (v (s + c * Complex.I)) := fun s ↦ by
    have hl : DifferentiableAt ℝ (fun s : ℝ ↦ (s + c * Complex.I : ℂ)) s :=
      Complex.ofRealCLM.differentiableAt.add_const _
    have hv : DifferentiableAt ℝ (fun t ↦ Sym.coeffEquiv ℂ 2 (v t)) (s + c * Complex.I) :=
      (h.hasDerivAt (hs s)).differentiableAt.restrictScalars ℝ
    exact hv.comp (f := fun s : ℝ ↦ (s + c * Complex.I : ℂ)) (g := fun t ↦ _) s hl
  have hvc : Continuous fun s : ℝ ↦ v (s + c * Complex.I) := by
    simpa [comp_def] using (Sym.continuous_coeffEquiv_symm (K := ℂ) (n := 2)).comp hd.continuous
  have : SimplyConnectedSpace ℝ := .ofContractible ℝ
  obtain ⟨p, hp, hvp⟩ := Sym.exists_continuous_eq_ofFn hvc fun s ↦ (h.nodup_iff _ (hs s)).2 fun hζ ↦
    hcζ (by simp [← hζ])
  have hpd : Differentiable ℝ p := fun s ↦ by
    refine Sym.differentiableAt_of_coeffEquiv_ofFn hp.continuousAt ?_
      (by simpa only [hvp] using hd s)
    rw [← Sym.nodup_coe_ofFn_iff, ← hvp, h.nodup_iff _ (hs s)]
    exact fun hζ ↦ hcζ (by simp [← hζ])
  refine ⟨fun s ↦ p s 0, fun s ↦ p s 1, fun s ↦ differentiableAt_pi.1 (hpd s) 0,
    fun s ↦ differentiableAt_pi.1 (hpd s) 1, fun s ↦ ?_⟩
  rw [hvp, Sym.ofFn_two]

/-- **The frame of a holomorphic rectangle along its boundary curves.** On the lines `Im z = 0` and
`Im z = 1` a holomorphic rectangle `v` is given by pairs `a₀`, `b₀` and `a₁`, `b₁` of differentiable
curves, and it has an index-one frame for the tangent spaces of the two tori of these curves. So the
linearization of the Cauchy–Riemann equation at `v` is onto, and its kernel is the line spanned by
the derivative of `v`, by `TauCeti.StripSobolev.HasIndexOneFrame.surjective_movingCauchyRiemann` and
its companions. -/
theorem exists_hasIndexOneFrame :
    ∃ a₀ b₀ a₁ b₁ : ℝ → ℂ, Differentiable ℝ a₀ ∧ Differentiable ℝ b₀ ∧ Differentiable ℝ a₁ ∧
      Differentiable ℝ b₁ ∧ (∀ s : ℝ, v s = a₀ s ::ₛ b₀ s ::ₛ .nil) ∧
      (∀ s : ℝ, v (s + Complex.I) = a₁ s ::ₛ b₁ s ::ₛ .nil) ∧
      HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ 2 (v z))
        (fun s ↦ torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
        fun s ↦ torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s] := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hv₀⟩ := h.exists_differentiable_eq_pair (c := 0)
    ⟨by linarith [h.pos], by linarith [h.pos]⟩ h.branch_mem.1.ne
  obtain ⟨a₁, b₁, ha₁, hb₁, hv₁⟩ := h.exists_differentiable_eq_pair (c := 1)
    ⟨by linarith [h.pos], by linarith [h.pos]⟩ h.branch_mem.2.ne'
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hv₀
  simp only [Complex.ofReal_one, one_mul] at hv₁
  exact ⟨a₀, b₀, a₁, b₁, ha₀, hb₀, ha₁, hb₁, hv₀, hv₁,
    h.hasIndexOneFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁⟩

variable {a₀ b₀ a₁ b₁ : ℝ → ℂ} (ha₀ : Differentiable ℝ a₀) (hb₀ : Differentiable ℝ b₀)
  (ha₁ : Differentiable ℝ a₁) (hb₁ : Differentiable ℝ b₁)
  (hv₀ : ∀ s : ℝ, v s = a₀ s ::ₛ b₀ s ::ₛ .nil)
  (hv₁ : ∀ s : ℝ, v (s + Complex.I) = a₁ s ::ₛ b₁ s ::ₛ .nil)
include ha₀ hb₀ ha₁ hb₁ hv₀ hv₁

/-- **Holomorphic rectangles are regular.** Let `v` be a holomorphic rectangle in `Sym² ℂ`, whose
boundary runs along the torus of the differentiable curves `a₀`, `b₀` on the line `Im z = 0` and
along the torus of the differentiable curves `a₁`, `b₁` on the line `Im z = 1`. Then the
linearization `∂s + i ∂t` of the Cauchy–Riemann equation at `v`, on `W^{1,2}` sections of
`0 ≤ Im z ≤ 1` in elementary symmetric coordinates with boundary values tangent to the two tori, is
onto `L²`. -/
theorem surjective_movingCauchyRiemann :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin 2 → ℂ))
      (fun s ↦ torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
      fun s ↦ torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s]) :=
  (h.hasIndexOneFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁).surjective_movingCauchyRiemann

/-- **The kernel of the linearization at a holomorphic rectangle is spanned by the derivative of the
rectangle**, the tangent of the translations of the strip, under the hypotheses of
`TauCeti.StripSobolev.IsHolomorphicRectangle.surjective_movingCauchyRiemann`. -/
theorem exists_ker_movingCauchyRiemann_eq_span :
    ∃ x : jetClosure 2 (movingTestSection
        (fun s ↦ torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
        fun s ↦ torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s]),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin 2 → ℂ)) _ _).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp ((Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ)) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z ↦
          deriv (fun t ↦ Sym.coeffEquiv ℂ 2 (v t)) (z.1 + z.2 * Complex.I) :=
  (h.hasIndexOneFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁).exists_ker_movingCauchyRiemann_eq_span

/-- **The linearization at a holomorphic rectangle has a one-dimensional kernel**, under the
hypotheses of `TauCeti.StripSobolev.IsHolomorphicRectangle.surjective_movingCauchyRiemann`. Since
the operator is onto, its index is `1`. -/
theorem finrank_ker_movingCauchyRiemann :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin 2 → ℂ))
      (fun s ↦ torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
      fun s ↦ torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s]).ker = 1 :=
  (h.hasIndexOneFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁).finrank_ker_movingCauchyRiemann

end IsHolomorphicRectangle

end TauCeti.StripSobolev
