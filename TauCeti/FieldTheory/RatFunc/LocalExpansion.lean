/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Derivation
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# First-order expansions of rational functions

Formal differentiation preserves regularity of rational functions at a point. If a rational
function is a + b (T - t) + (T - t)² h with h regular at t, then its value at t is a and the
value of its formal derivative at t is b.
-/

public section

open Polynomial

namespace TauCeti.RationalSpecialization

variable {K : Type*} [Field K]

/-- Formal differentiation preserves regularity of a rational function at a point. -/
theorem ratFuncD_mem_regularSubring {t : K} {f : RatFunc K} (hf : f ∈ regularSubring t) :
    ratFuncD K f ∈ regularSubring t := by
  rw [RatFunc.ratFuncD_eq_div]
  apply div_mem_regularSubring (algebraMap_mem_regularSubring t _)
  have ht := mem_regularSubring_iff.mp hf
  have he : RatFunc.eval (RingHom.id K) t (algebraMap K[X] (RatFunc K) (f.denom ^ 2)) =
      f.denom.eval t ^ 2 := by
    rw [RatFunc.eval_algebraMap]
    simp
  rw [he]
  exact pow_ne_zero 2 ht

variable {f h : RatFunc K} {a b t : K}

private theorem X_sub_C_mem_regularSubring :
    (RatFunc.X - RatFunc.C t : RatFunc K) ∈ regularSubring t := by
  have hx : (RatFunc.X : RatFunc K) ∈ regularSubring t := by
    simpa only [RatFunc.algebraMap_X] using algebraMap_mem_regularSubring t (X : K[X])
  exact sub_mem hx (C_mem_regularSubring t t)

-- Adding a regular multiple of `T - t` does not change the value at `t`.
private theorem eval_add_X_sub_C_mul {p g : RatFunc K} (hp : p ∈ regularSubring t)
    (hg : g ∈ regularSubring t) :
    RatFunc.eval (RingHom.id K) t (p + (RatFunc.X - RatFunc.C t) * g) =
      RatFunc.eval (RingHom.id K) t p := by
  have hx := X_sub_C_mem_regularSubring (t := t)
  have hd : ∀ {z : RatFunc K}, z ∈ regularSubring t →
      Polynomial.eval₂ (RingHom.id K) t z.denom ≠ 0 := fun hz ↦ by
    simpa only [Polynomial.eval₂_id] using mem_regularSubring_iff.mp hz
  have hxv : RatFunc.eval (RingHom.id K) t (RatFunc.X - RatFunc.C t : RatFunc K) = 0 := by
    have he : (RatFunc.X - RatFunc.C t : RatFunc K) =
        algebraMap K[X] (RatFunc K) (X - Polynomial.C t) := by
      simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [he, RatFunc.eval_algebraMap]
    simp
  rw [RatFunc.eval_add _ _ (hd hp) (hd (mul_mem hx hg)),
    RatFunc.eval_mul _ _ (hd hx) (hd hg), hxv, zero_mul, add_zero]

/-- A rational function whose remainder after its first-order terms at `t` is regular at `t`
is itself regular at `t`. -/
theorem mem_regularSubring_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring t)
    (hf : f = RatFunc.C a + RatFunc.C b * (RatFunc.X - RatFunc.C t) +
      (RatFunc.X - RatFunc.C t) ^ 2 * h) :
    f ∈ regularSubring t := by
  have hx := X_sub_C_mem_regularSubring (t := t)
  rw [hf]
  exact add_mem (add_mem (C_mem_regularSubring t a)
    (mul_mem (C_mem_regularSubring t b) hx))
    (mul_mem (pow_mem hx 2) hh)

/-- If `f = a + b (T - t) + (T - t)² h` with `h` regular at `t`, then `f` takes the value `a`
at `t`. -/
theorem eval_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring t)
    (hf : f = RatFunc.C a + RatFunc.C b * (RatFunc.X - RatFunc.C t) +
      (RatFunc.X - RatFunc.C t) ^ 2 * h) :
    RatFunc.eval (RingHom.id K) t f = a := by
  rw [hf, show RatFunc.C a + RatFunc.C b * (RatFunc.X - RatFunc.C t) +
      (RatFunc.X - RatFunc.C t) ^ 2 * h =
      RatFunc.C a + (RatFunc.X - RatFunc.C t) *
        (RatFunc.C b + (RatFunc.X - RatFunc.C t) * h) by ring]
  rw [eval_add_X_sub_C_mul (C_mem_regularSubring t a)
    (add_mem (C_mem_regularSubring t b) (mul_mem X_sub_C_mem_regularSubring hh))]
  simp

/-- If `f = a + b (T - t) + (T - t)² h` with `h` regular at `t`, then the formal derivative of
`f` takes the value `b` at `t`. -/
theorem eval_ratFuncD_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring t)
    (hf : f = RatFunc.C a + RatFunc.C b * (RatFunc.X - RatFunc.C t) +
      (RatFunc.X - RatFunc.C t) ^ 2 * h) :
    RatFunc.eval (RingHom.id K) t (ratFuncD K f) = b := by
  have hdh := ratFuncD_mem_regularSubring hh
  have hder : ratFuncD K f =
      RatFunc.C b + (RatFunc.X - RatFunc.C t) *
        (2 * h + (RatFunc.X - RatFunc.C t) * ratFuncD K h) := by
    rw [hf]
    simp only [Derivation.map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, ratFuncD_C,
      ratFuncD_X, smul_eq_mul, mul_zero, add_zero, sub_zero, mul_one, nsmul_eq_mul]
    norm_num
    ring
  rw [hder, eval_add_X_sub_C_mul (C_mem_regularSubring t b)
    (add_mem (mul_mem (ofNat_mem _ 2) hh) (mul_mem X_sub_C_mem_regularSubring hdh))]
  simp

end TauCeti.RationalSpecialization
