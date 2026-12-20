/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.Specialization
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.FieldTheory.RatFunc.Basic

/-!
# Evaluation, regularity under rational rescaling

For a field `K` and a unit `q : Kˣ`, the rescaling automorphism `TauCeti.RatFunc.rescale q`
sends a rational function `f(X)` to `f(q X)`. This file records how rescaling interacts with
the regular subrings `TauCeti.RationalSpecialization.regularSubring t` and with Mathlib's total
evaluation `RatFunc.eval (RingHom.id K) t`:

* `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`
  (`RatFunc.rescale_mem_regularSubring_iff`).
* Evaluation satisfies `eval t (rescale q f) = eval (q * t) f` unconditionally, including at
  poles where both sides take the total-evaluation value `0` (`RatFunc.eval_rescale`).
-/

public noncomputable section

open Polynomial TauCeti.RationalSpecialization

namespace TauCeti.RatFunc

variable {K : Type*} [Field K]

/-! ### Rescaling polynomials and rational functions -/

/-- Rescaling a polynomial inside `RatFunc K` substitutes `q * X` for `X`. -/
theorem rescale_algebraMap (q : Kˣ) (p : K[X]) :
    rescale q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (C (q : K) * X)) := by
  rw [algebraMap_comp_eq_aeval, ← _root_.RatFunc.aeval_X_left_eq_algebraMap,
    ← Polynomial.aeval_algHom_apply]
  simp [rescale_X, _root_.RatFunc.algebraMap_X]

private theorem _root_.RatFunc.rescale_eq_div_comp (q : Kˣ) (f : RatFunc K) :
    rescale q f =
      algebraMap K[X] (RatFunc K) (f.num.comp (C (q : K) * X)) /
        algebraMap K[X] (RatFunc K) (f.denom.comp (C (q : K) * X)) := by
  conv_lhs => rw [← _root_.RatFunc.num_div_denom f]
  rw [map_div₀, rescale_algebraMap, rescale_algebraMap]

private theorem _root_.RatFunc.exists_ne_zero_denom_comp_eq (q : Kˣ) (f : RatFunc K) :
    ∃ c : K, c ≠ 0 ∧
      f.denom.comp (C (q : K) * X) = C c * (rescale q f).denom := by
  have hcop : IsCoprime (f.num.comp (C (q : K) * X)) (f.denom.comp (C (q : K) * X)) := by
    exact (_root_.RatFunc.isCoprime_num_denom f).map (Polynomial.compRingHom (C (q : K) * X))
  have hne : f.denom.comp (C (q : K) * X) ≠ 0 :=
    mt (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_of_ne_zero q.ne_zero)).mp f.denom_ne_zero
  obtain ⟨c, hc, -, hd⟩ :=
    exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom hcop hne
      (_root_.RatFunc.rescale_eq_div_comp q f)
  exact ⟨c, hc, hd⟩

/-! ### Regularity and evaluation under rescaling -/

/-- `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`. -/
@[simp↓]
theorem _root_.RatFunc.rescale_mem_regularSubring_iff (q : Kˣ) (t : K) (f : RatFunc K) :
    rescale q f ∈ regularSubring t ↔ f ∈ regularSubring ((q : K) * t) := by
  obtain ⟨c, hc, hd⟩ := _root_.RatFunc.exists_ne_zero_denom_comp_eq q f
  have heval : f.denom.eval ((q : K) * t) = c * (rescale q f).denom.eval t := by
    have := congrArg (Polynomial.eval t) hd
    simpa [Polynomial.eval_comp] using this
  simp [mem_regularSubring_iff, heval, hc]

/-- Total evaluation commutes with rescaling: `eval t (rescale q f) = eval (q * t) f`,
including at poles where both sides are `0`. -/
@[simp]
theorem _root_.RatFunc.eval_rescale (q : Kˣ) (t : K) (f : RatFunc K) :
    _root_.RatFunc.eval (RingHom.id K) t (rescale q f) =
      _root_.RatFunc.eval (RingHom.id K) ((q : K) * t) f := by
  by_cases hf : f ∈ regularSubring ((q : K) * t)
  · have hd : (f.denom.comp (C (q : K) * X)).eval₂ (RingHom.id K) t ≠ 0 := by
      simpa [Polynomial.eval_comp] using mem_regularSubring_iff.mp hf
    rw [_root_.RatFunc.rescale_eq_div_comp,
      RingHom.eval_algebraMap_div_algebraMap (RingHom.id K) hd,
      _root_.RatFunc.eval_id_eq_div]
    simp [Polynomial.eval_comp]
  · have hrf : rescale q f ∉ regularSubring t := by
      rwa [_root_.RatFunc.rescale_mem_regularSubring_iff]
    have h1 : Polynomial.eval₂ (RingHom.id K) t (rescale q f).denom = 0 := by
      rw [Polynomial.eval₂_id]
      exact not_not.mp (mt mem_regularSubring_iff.mpr hrf)
    have h2 : Polynomial.eval₂ (RingHom.id K) ((q : K) * t) f.denom = 0 := by
      rw [Polynomial.eval₂_id]
      exact not_not.mp (mt mem_regularSubring_iff.mpr hf)
    rw [_root_.RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero h1,
      _root_.RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero h2]

end TauCeti.RatFunc
