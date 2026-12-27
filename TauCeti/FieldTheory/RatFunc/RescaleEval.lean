/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Evaluation, regularity and leading terms at infinity under rational rescaling

For a field `K` and a unit `q : Kˣ`, the rescaling automorphism `TauCeti.RatFunc.rescale q`
sends a rational function `f(X)` to `f(q X)`. This file records how rescaling interacts with
the regular subrings `TauCeti.RationalSpecialization.regularSubring t` and with Mathlib's total
evaluation `RatFunc.eval (RingHom.id K) t`. It also computes the degree and leading coefficient
at infinity after rescaling, and the regularity and values of linear fractional transformations.

* `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`
  (`RatFunc.rescale_mem_regularSubring_iff`).
* Evaluation satisfies `eval t (rescale q f) = eval (q * t) f` unconditionally, including at
  poles where both sides take the total-evaluation value `0` (`RatFunc.eval_rescale`).
* The degree at infinity is unchanged (`RatFunc.intDegree_rescale`), and the leading coefficient
  is multiplied by `q ^ f.intDegree` (`RatFunc.leadingCoeffHom_rescale`).
* A linear fractional transformation `(a X + b) / (c X + d)` is regular at every `t` with
  `c t + d ≠ 0`, with value `(a t + b) / (c t + d)` (`TauCeti.RatFunc.mobiusOf_mem_regularSubring`,
  `TauCeti.RatFunc.eval_mobiusOf`).
-/

public noncomputable section

open Polynomial TauCeti.RationalSpecialization

namespace TauCeti.RatFunc

variable {K : Type*} [Field K]

private theorem _root_.RatFunc.exists_ne_zero_num_denom_comp_eq (q : Kˣ) (f : RatFunc K) :
    ∃ c : K, c ≠ 0 ∧
      f.num.comp (C (q : K) * X) = C c * (rescale q f).num ∧
      f.denom.comp (C (q : K) * X) = C c * (rescale q f).denom := by
  have hcop : IsCoprime (f.num.comp (C (q : K) * X)) (f.denom.comp (C (q : K) * X)) := by
    exact (_root_.RatFunc.isCoprime_num_denom f).map (Polynomial.compRingHom (C (q : K) * X))
  have hne : f.denom.comp (C (q : K) * X) ≠ 0 :=
    mt (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_of_ne_zero q.ne_zero)).mp f.denom_ne_zero
  exact exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom hcop hne (f.rescale_eq_div_comp q)

/-! ### Regularity and evaluation under rescaling -/

/-- `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`. -/
@[simp↓]
theorem _root_.RatFunc.rescale_mem_regularSubring_iff (f : RatFunc K) (q : Kˣ) (t : K) :
    rescale q f ∈ regularSubring t ↔ f ∈ regularSubring ((q : K) * t) := by
  obtain ⟨c, hc, -, hd⟩ := _root_.RatFunc.exists_ne_zero_num_denom_comp_eq q f
  have heval : f.denom.eval ((q : K) * t) = c * (rescale q f).denom.eval t := by
    have := congrArg (Polynomial.eval t) hd
    simpa [Polynomial.eval_comp] using this
  simp [mem_regularSubring_iff, heval, hc]

/-- Total evaluation commutes with rescaling: `eval t (rescale q f) = eval (q * t) f`,
including at poles where both sides are `0`. -/
@[simp]
theorem _root_.RatFunc.eval_rescale (f : RatFunc K) (q : Kˣ) (t : K) :
    _root_.RatFunc.eval (RingHom.id K) t (rescale q f) =
      _root_.RatFunc.eval (RingHom.id K) ((q : K) * t) f := by
  obtain ⟨c, hc, hn, hd⟩ := _root_.RatFunc.exists_ne_zero_num_denom_comp_eq q f
  have eval_num : f.num.eval ((q : K) * t) = c * (rescale q f).num.eval t := by
    simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval t) hn
  have eval_denom : f.denom.eval ((q : K) * t) = c * (rescale q f).denom.eval t := by
    simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval t) hd
  rw [_root_.RatFunc.eval_id_eq_div, _root_.RatFunc.eval_id_eq_div, eval_num, eval_denom,
    mul_div_mul_left _ _ hc]

/-- Composition with rational rescaling moves the evaluation point by `q`. -/
@[simp]
theorem eval_comp_rescale (q : Kˣ) (t : K) :
    _root_.RatFunc.eval (RingHom.id K) t ∘ rescale q =
      _root_.RatFunc.eval (RingHom.id K) ((q : K) * t) :=
  funext fun f ↦ f.eval_rescale q t

/-! ### Regularity and evaluation of linear fractional transformations -/

/-- The linear fractional transformation `(a X + b) / (c X + d)` as a quotient of polynomials. -/
private theorem mobiusOf_eq_div (a b c d : K) : mobiusOf a b c d =
    algebraMap K[X] (_root_.RatFunc K) (Polynomial.C a * X + Polynomial.C b) /
      algebraMap K[X] (_root_.RatFunc K) (Polynomial.C c * X + Polynomial.C d) := by
  simp [mobiusOf_def, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_X]

private theorem eval_algebraMap_mul_X_add_C (a b t : K) :
    _root_.RatFunc.eval (RingHom.id K) t
      (algebraMap K[X] (_root_.RatFunc K) (Polynomial.C a * X + Polynomial.C b)) = a * t + b := by
  rw [_root_.RatFunc.eval_algebraMap]
  simp

/-- `(a X + b) / (c X + d)` is regular at every `t` with `c t + d ≠ 0`. -/
theorem mobiusOf_mem_regularSubring {a b c d t : K} (h : c * t + d ≠ 0) :
    mobiusOf a b c d ∈ regularSubring t := by
  rw [mobiusOf_eq_div]
  exact div_mem_regularSubring (algebraMap_mem_regularSubring _ _)
    (by rwa [eval_algebraMap_mul_X_add_C])

/-- The value of `(a X + b) / (c X + d)` at a point `t` with `c t + d ≠ 0` is
`(a t + b) / (c t + d)`. -/
theorem eval_mobiusOf {a b c d t : K} (h : c * t + d ≠ 0) :
    _root_.RatFunc.eval (RingHom.id K) t (mobiusOf a b c d) = (a * t + b) / (c * t + d) := by
  rw [mobiusOf_eq_div, eval_div_of_eval_ne_zero (by rwa [eval_algebraMap_mul_X_add_C]),
    eval_algebraMap_mul_X_add_C, eval_algebraMap_mul_X_add_C]

end TauCeti.RatFunc

namespace RatFunc

open TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- At infinity the exponent of the rescaling factor is the degree difference. -/
@[simp] theorem leadingCoeffHom_rescale (q : Kˣ) (f : RatFunc K) :
    leadingCoeffHom (rescale q f) = ↑(q ^ f.intDegree) * leadingCoeffHom f := by
  have hd : (Polynomial.C (q : K) * Polynomial.X).natDegree ≠ 0 := by simp
  rw [f.rescale_eq_div_comp, leadingCoeffHom_div_algebraMap, Polynomial.leadingCoeff_comp hd,
    Polynomial.leadingCoeff_comp hd, leadingCoeffHom_apply, intDegree, zpow_sub]
  simp [Polynomial.leadingCoeff_mul, (monic_denom f).leadingCoeff]
  ring

/-- Rescaling preserves the pole order at infinity. -/
@[simp] theorem intDegree_rescale (q : Kˣ) (f : RatFunc K) :
    (rescale q f).intDegree = f.intDegree := by
  by_cases hf : f = 0
  · simp [hf]
  have hn := (map_ne_zero (rescale q)).mpr hf
  rw [f.rescale_eq_div_comp] at hn ⊢
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hn
  rw [intDegree_div hp hq, intDegree_polynomial, intDegree_polynomial]
  simp [Polynomial.natDegree_comp, intDegree]

end RatFunc
