/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Derivation
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.FieldTheory.RatFunc.RegularAlgebra

/-!
# First-order expansions of rational functions at zero

Formal differentiation preserves regularity of rational functions at a point. If a rational
function is a + b T + T² h with h regular at zero, then its value at zero is a and the
value of its formal derivative at zero is b.
-/

public section

open Polynomial

namespace TauCeti.RationalSpecialization

variable {K : Type*} [Field K]

/-- Formal differentiation preserves regularity of a rational function at a point. -/
theorem ratFuncD_mem_regularSubring {t : K} {f : RatFunc K} (hf : f ∈ regularSubring t) :
    ratFuncD K f ∈ regularSubring t := by
  rw [ratFuncD_eq_div]
  apply div_mem_regularSubring (algebraMap_mem_regularSubring t _)
  have ht := mem_regularSubring_iff.mp hf
  have he : RatFunc.eval (RingHom.id K) t (algebraMap K[X] (RatFunc K) (f.denom ^ 2)) =
      f.denom.eval t ^ 2 := by
    rw [RatFunc.eval_algebraMap]
    simp
  rw [he]
  exact pow_ne_zero 2 ht

private theorem C_mem_regularSubring_zero (c : K) : RatFunc.C c ∈ regularSubring (0 : K) := by
  simpa only [RatFunc.algebraMap_C] using algebraMap_mem_regularSubring (0 : K) (Polynomial.C c)

variable {f h : RatFunc K} {a b : K}

/-- A rational function whose remainder after its first-order terms at zero is regular at zero
is itself regular at zero. -/
theorem mem_regularSubring_zero_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring 0)
    (hf : f = RatFunc.C a + RatFunc.C b * RatFunc.X + RatFunc.X ^ 2 * h) :
    f ∈ regularSubring 0 := by
  rw [hf]
  exact add_mem (add_mem (C_mem_regularSubring_zero a)
    (mul_mem (C_mem_regularSubring_zero b) X_mem_regularSubring_zero))
    (mul_mem (pow_mem X_mem_regularSubring_zero 2) hh)

/-- If `f = a + b T + T² h` with `h` regular at zero, then `f` takes the value `a` at zero. -/
theorem eval_zero_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring 0)
    (hf : f = RatFunc.C a + RatFunc.C b * RatFunc.X + RatFunc.X ^ 2 * h) :
    RatFunc.eval (RingHom.id K) 0 f = a := by
  let x : regularSubring (0 : K) := ⟨RatFunc.X, X_mem_regularSubring_zero⟩
  let A : regularSubring (0 : K) := ⟨RatFunc.C a, C_mem_regularSubring_zero a⟩
  let B : regularSubring (0 : K) := ⟨RatFunc.C b, C_mem_regularSubring_zero b⟩
  let H : regularSubring (0 : K) := ⟨h, hh⟩
  have e : (⟨f, mem_regularSubring_zero_of_eq_add_mul_X_add_X_sq_mul hh hf⟩ :
      regularSubring (0 : K)) = A + B * x + x ^ 2 * H :=
    Subtype.ext hf
  calc
    RatFunc.eval (RingHom.id K) 0 f = regularEval 0 (A + B * x + x ^ 2 * H) :=
      (regularEval_apply (0 : K) _).symm.trans
        (congrArg (regularEval (0 : K)) e)
    _ = a := by
      simp only [map_add, map_mul, map_pow]
      simp [A, B, x]

/-- If `f = a + b T + T² h` with `h` regular at zero, then the formal derivative of `f` takes
the value `b` at zero. -/
theorem eval_ratFuncD_zero_of_eq_add_mul_X_add_X_sq_mul (hh : h ∈ regularSubring 0)
    (hf : f = RatFunc.C a + RatFunc.C b * RatFunc.X + RatFunc.X ^ 2 * h) :
    RatFunc.eval (RingHom.id K) 0 (ratFuncD K f) = b := by
  have hdh := ratFuncD_mem_regularSubring hh
  have hder : ratFuncD K f =
      RatFunc.C b + 2 * RatFunc.X * h + RatFunc.X ^ 2 * ratFuncD K h := by
    rw [hf]
    simp only [Derivation.map_add, Derivation.leibniz, Derivation.leibniz_pow, ratFuncD_C,
      ratFuncD_X, smul_eq_mul, mul_zero, add_zero, mul_one, nsmul_eq_mul]
    norm_num
    ring
  let x : regularSubring (0 : K) := ⟨RatFunc.X, X_mem_regularSubring_zero⟩
  let B : regularSubring (0 : K) := ⟨RatFunc.C b, C_mem_regularSubring_zero b⟩
  let H : regularSubring (0 : K) := ⟨h, hh⟩
  let H' : regularSubring (0 : K) := ⟨ratFuncD K h, hdh⟩
  have hreg := ratFuncD_mem_regularSubring
    (mem_regularSubring_zero_of_eq_add_mul_X_add_X_sq_mul hh hf)
  have e : (⟨ratFuncD K f, hreg⟩ : regularSubring (0 : K)) =
      B + 2 * x * H + x ^ 2 * H' :=
    Subtype.ext hder
  calc
    RatFunc.eval (RingHom.id K) 0 (ratFuncD K f) =
        regularEval 0 (B + 2 * x * H + x ^ 2 * H') :=
      (regularEval_apply (0 : K) _).symm.trans
        (congrArg (regularEval (0 : K)) e)
    _ = b := by
      simp only [map_add, map_mul, map_pow]
      simp [B, x]

end TauCeti.RationalSpecialization
