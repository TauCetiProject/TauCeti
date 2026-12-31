/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Normalized fractions and change of coefficients

A rational function has a unique relatively prime numerator and monic denominator, and every
representation `p / q` of it is a common multiple `(c · num, c · denom)` of that one, with `c` a
nonzero constant when `p` and `q` are relatively prime. Consequently,
an embedding of coefficient fields carries its normalized numerator and denominator to those of
the image. These compatibility results allow invariance of a rational function to be checked on
its polynomial coefficients. Subtracting a constant `c` from `P / Q` gives `(P - c Q) / Q`, again in
lowest terms, so `P - c Q` vanishes only when the rational function is `c`. The inverse `1 / X`
has numerator `1` and denominator `X`. Evaluating a rational
function at a point of its coefficient field divides the values there of its normalized numerator
and denominator, and `p / q` evaluates to `p (a) / q (a)` wherever `q (a) ≠ 0`. If `Q` has a
simple root at `a`, then `P / Q` has a pole at `a`, in the sense that its normalized denominator
vanishes there, exactly when `P` does not vanish at `a`.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*} [Field K]

/-- For relatively prime `p` and monic `q`, the normalized numerator and denominator of a rational
function are `p` and `q` exactly when it equals `p / q`. -/
theorem num_eq_and_denom_eq_iff_eq_div {z : RatFunc K} {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q.Monic) :
    z.num = p ∧ z.denom = q ↔
      z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
  refine ⟨fun ⟨rfl, rfl⟩ ↦ (num_div_denom z).symm, fun hz ↦ ?_⟩
  have hcross := (num_mul_eq_mul_denom_iff hq.ne_zero).2 hz
  have hdenom : z.denom = q := eq_of_monic_of_associated (monic_denom z) hq <|
    associated_of_dvd_dvd ((denom_dvd hq.ne_zero).2 ⟨p, hz⟩)
      (hpq.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q z.num))
  exact ⟨mul_right_cancel₀ hq.ne_zero (hdenom ▸ hcross), hdenom⟩

end TauCeti.RatFunc

namespace RatFunc

open TauCeti.RatFunc

variable {F K : Type*} [Field F] [Field K]

/-- Subtracting the constant `c` from `z = P / Q` gives `(P - c Q) / Q`. -/
private theorem sub_C_eq_div (z : RatFunc K) (c : K) :
    z - RatFunc.C c = algebraMap K[X] (RatFunc K) (z.num - Polynomial.C c * z.denom) /
      algebraMap K[X] (RatFunc K) z.denom := by
  have hQ := algebraMap_ne_zero z.denom_ne_zero
  conv_lhs => rw [← num_div_denom z]
  rw [map_sub, map_mul, algebraMap_C]
  field_simp

/-- Subtracting a constant `c` from a rational function `P / Q` in lowest terms gives
`(P - c Q) / Q`, again in lowest terms, so its normalized numerator is `P - c Q`. -/
@[simp]
theorem num_sub_C (z : RatFunc K) (c : K) :
    (z - RatFunc.C c).num = z.num - Polynomial.C c * z.denom :=
  ((num_eq_and_denom_eq_iff_eq_div (IsCoprime.sub_mul_right_left_iff.2 z.isCoprime_num_denom)
    (monic_denom z)).2 (sub_C_eq_div z c)).1

/-- Subtracting a constant from a rational function does not change its normalized
denominator. -/
@[simp]
theorem denom_sub_C (z : RatFunc K) (c : K) : (z - RatFunc.C c).denom = z.denom :=
  ((num_eq_and_denom_eq_iff_eq_div (IsCoprime.sub_mul_right_left_iff.2 z.isCoprime_num_denom)
    (monic_denom z)).2 (sub_C_eq_div z c)).2

/-- Embedding the coefficient field commutes with taking the normalized numerator. -/
@[simp]
theorem num_mapRingHom (f : F →+* K)
    (h : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) (z : RatFunc F) :
    (mapRingHom (Polynomial.mapRingHom f) h z).num = z.num.map f := by
  refine ((num_eq_and_denom_eq_iff_eq_div ((isCoprime_num_denom z).map (Polynomial.mapRingHom f))
    ((monic_denom z).map f)).2 ?_).1
  rw [coe_mapRingHom_eq_coe_map, map_apply, Polynomial.coe_mapRingHom]

/-- Embedding the coefficient field commutes with taking the monic denominator. -/
@[simp]
theorem denom_mapRingHom (f : F →+* K)
    (h : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) (z : RatFunc F) :
    (mapRingHom (Polynomial.mapRingHom f) h z).denom = z.denom.map f := by
  refine ((num_eq_and_denom_eq_iff_eq_div ((isCoprime_num_denom z).map (Polynomial.mapRingHom f))
    ((monic_denom z).map f)).2 ?_).2
  rw [coe_mapRingHom_eq_coe_map, map_apply, Polynomial.coe_mapRingHom]

/-- The rational function `X⁻¹` has normalized numerator `1`. -/
@[simp]
theorem num_X_inv : (RatFunc.X⁻¹ : RatFunc K).num = 1 :=
  ((num_eq_and_denom_eq_iff_eq_div isCoprime_one_left Polynomial.monic_X).2
    (by rw [map_one, algebraMap_X, one_div])).1

/-- The rational function `X⁻¹` has normalized denominator `X`. -/
@[simp]
theorem denom_X_inv : (RatFunc.X⁻¹ : RatFunc K).denom = Polynomial.X :=
  ((num_eq_and_denom_eq_iff_eq_div isCoprime_one_left Polynomial.monic_X).2
    (by rw [map_one, algebraMap_X, one_div])).2

/-- Evaluating a rational function over `K` at `t ∈ K` divides the values at `t` of its reduced
numerator and denominator. -/
theorem eval_id_eq_div (t : K) (z : RatFunc K) :
    eval (RingHom.id K) t z = z.num.eval t / z.denom.eval t := by
  rw [eval, eval₂_id, eval₂_id]

/-- Evaluating a rational function over `F` at a point `a` of an extension field of `F` divides the
values at `a` of its reduced numerator and denominator. -/
theorem eval_algebraMap_eq_div [Algebra F K] (a : K) (z : RatFunc F) :
    eval (algebraMap F K) a z = aeval a z.num / aeval a z.denom := by
  rw [eval, aeval_def, aeval_def]

/-- If `q` has a simple root at `a`, then `p / q` has a pole at `a`, that is, its normalized
denominator vanishes at `a`, exactly when `p` does not vanish at `a`. -/
theorem isRoot_denom_div_iff {p q u : K[X]} {a : K} (hq : q = (Polynomial.X - Polynomial.C a) * u)
    (hu : ¬u.IsRoot a) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.IsRoot a ↔
      ¬p.IsRoot a := by
  classical
  have hu₀ : u ≠ 0 := by rintro rfl; simp at hu
  have hq₀ : q ≠ 0 := hq ▸ mul_ne_zero (X_sub_C_ne_zero a) hu₀
  -- Write `q = g r` with `g = gcd p q`; the normalized denominator is a unit multiple of `r`.
  obtain ⟨r, hgr⟩ := gcd_dvd_right p q
  have hr : q / gcd p q = r := by
    nth_rw 1 [hgr]
    exact mul_div_cancel_left₀ _ (gcd_ne_zero_of_right hq₀)
  rw [denom_div p hq₀, hr, IsRoot, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
    or_iff_right (inv_ne_zero (leadingCoeff_ne_zero.2 (hr ▸ right_div_gcd_ne_zero hq₀)))]
  constructor
  · -- If `p (a) = 0`, the factor `X - a` divides `g`, so `r` divides `u`, which is nonzero at `a`.
    intro hra hp
    obtain ⟨g', hg'⟩ : Polynomial.X - Polynomial.C a ∣ gcd p q :=
      dvd_gcd (dvd_iff_isRoot.2 hp) (hq ▸ dvd_mul_right _ _)
    have hu' : u = g' * r :=
      mul_left_cancel₀ (X_sub_C_ne_zero a) (by rw [← hq, hgr, hg', mul_assoc])
    exact hu (by rw [IsRoot, hu', Polynomial.eval_mul, hra, mul_zero])
  · -- If `p (a) ≠ 0`, then `g (a) ≠ 0` because `g` divides `p`, so `r (a) = 0` because `q (a) = 0`.
    intro hp
    have hg : Polynomial.eval a (gcd p q) ≠ 0 := fun h ↦ hp <| by
      obtain ⟨s, hs⟩ := gcd_dvd_left p q
      rw [IsRoot, hs, Polynomial.eval_mul, h, zero_mul]
    have hqa : Polynomial.eval a q = 0 := by simp [hq]
    rw [hgr, Polynomial.eval_mul] at hqa
    exact (mul_eq_zero.1 hqa).resolve_left hg

end RatFunc

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*} [Field K]

/-- For `z = P / Q` in lowest terms, `P - c Q` vanishes only when `z` is the constant `c`. -/
theorem num_sub_C_mul_denom_ne_zero {z : RatFunc K} {c : K} (h : z ≠ RatFunc.C c) :
    z.num - Polynomial.C c * z.denom ≠ 0 := by
  rw [← num_sub_C]
  exact num_ne_zero (sub_ne_zero.2 h)

/-- Every representation `z = p / q` with `q ≠ 0` is a common multiple of the normalized one:
`p = c · num z` and `q = c · denom z` for a polynomial `c`. -/
theorem exists_eq_mul_num_and_eq_mul_denom {z : RatFunc K} {p q : K[X]} (hq : q ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    ∃ c : K[X], p = c * z.num ∧ q = c * z.denom := by
  obtain ⟨c, hc⟩ := (denom_dvd hq).2 ⟨p, hz⟩
  have hcross := (num_mul_eq_mul_denom_iff hq).2 hz
  rw [hc] at hcross
  exact ⟨c, mul_right_cancel₀ (denom_ne_zero z) (by rw [← hcross]; ring), by rw [hc, mul_comm]⟩

/-- A representation `z = p / q` by relatively prime polynomials is a nonzero constant multiple of
the normalized one: `p = c · num z` and `q = c · denom z` for a constant `c ≠ 0`. -/
theorem exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom {z : RatFunc K} {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    ∃ c : K, c ≠ 0 ∧ p = Polynomial.C c * z.num ∧ q = Polynomial.C c * z.denom := by
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_num_and_eq_mul_denom hq hz
  obtain ⟨r, hr, rfl⟩ :=
    Polynomial.isUnit_iff.1 (hpq.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _))
  exact ⟨r, hr.ne_zero, rfl, rfl⟩

/-- Where `q` does not vanish, the rational function `p / q` evaluates to the quotient of the values
of `p` and `q`. -/
theorem _root_.RingHom.eval_algebraMap_div_algebraMap {L : Type*} [Field L] (f : K →+* L)
    {a : L} {p q : K[X]} (hq : q.eval₂ f a ≠ 0) :
    RatFunc.eval f a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval₂ f a / q.eval₂ f a := by
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact hq (eval₂_zero f a)
  generalize hz : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q = z
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_num_and_eq_mul_denom hq₀ hz.symm
  rw [eval₂_mul] at hq
  rw [RatFunc.eval, eval₂_mul, eval₂_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul hq)]

end TauCeti.RatFunc

end
