/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Changing the period and exponent of a Laurent expansion

For a component with translation multiplier `exp (2πi r)` at width `h`, remove the
exponential factor to obtain a periodic function. At width `t * h` the multiplier
is raised to the power `t`. Choosing a logarithm `s` of this new multiplier in units
of `2πi` gives an integer `d = t * r - s`.

`laurentQExpansion_pnat_mul_gauge` applies
`laurentQExpansion_qParam_zpow_mul_pnat_mul` to the two gauges of the same function.
The old coefficient at `n` moves to `t * n + d`, preserving the actual exponent
`(n + r) / h`. The support theorem rules out all other indices.
-/

public section

open UpperHalfPlane Complex Real Function

namespace TauCeti.UpperHalfPlane

variable {h : ℝ} {r s : ℂ} {t : ℕ+} {d : ℤ} {f : ℍ → ℂ}

local notation "gauge" w:max a:max => (fun τ : ℍ ↦
  Complex.exp (-(2 * π * I * a * τ / (↑(w : ℝ) : ℂ))) * f τ)

/-- The Laurent series after changing width and exponent is obtained by substitution
`X ↦ X ^ t` followed by multiplication by `X ^ d`. -/
theorem laurentQExpansion_pnat_mul_gauge (hh : 0 < h)
    (hp : Periodic ((gauge h r) ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (gauge h r)) 0) (hd : (t : ℂ) * r - s = d) :
    laurentQExpansion ((t : ℕ) * h) (gauge ((t : ℕ) * h) s) =
      HahnSeries.single d 1 * LaurentSeries.expand ℂ t (laurentQExpansion h (gauge h r)) := by
  rw [← laurentQExpansion_qParam_zpow_mul_pnat_mul hh hp hm]
  apply congrArg (laurentQExpansion _)
  funext τ
  rw [← mul_assoc, TauCeti.Periodic.qParam_zpow, ← Complex.exp_add, ← hd]
  apply congrArg (· * f τ)
  apply congrArg Complex.exp
  push_cast
  have ht : (t : ℂ) ≠ 0 := by positivity
  rw [← mul_div_mul_left (2 * π * I * r * τ) (h : ℂ) ht]
  ring

/-- Given only matching translation multipliers, recover the integer shift and the
coefficient at every index of the enlarged period, including the forced zeros. -/
theorem exists_int_laurentQExpansion_coeff_pnat_mul_gauge (hh : 0 < h)
    (hp : Periodic ((gauge h r) ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (gauge h r)) 0)
    (hs : exp (2 * π * I * r) ^ (t : ℕ) = exp (2 * π * I * s)) :
    ∃ d : ℤ, (t : ℂ) * r - s = d ∧ ∀ l : ℤ,
      (laurentQExpansion ((t : ℕ) * h) (gauge ((t : ℕ) * h) s)).coeff l =
        if (t : ℤ) ∣ l - d then (laurentQExpansion h (gauge h r)).coeff ((l - d) / t)
        else 0 := by
  rw [exp_two_pi_mul_I_mul_pow, mul_assoc (2 * π * I),
    exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff] at hs
  obtain ⟨d, hd⟩ := hs
  have he : (t : ℂ) * r - s = d := by rw [hd, add_sub_cancel_left]
  refine ⟨d, he, fun l ↦ ?_⟩
  rw [laurentQExpansion_pnat_mul_gauge hh hp hm he, LaurentSeries.coeff_single_mul_expand]

/-- The nonzero terms, labelled by their actual complex exponents, are unchanged.
In particular the real-part cutoff for a principal part and the actual zero term
are independent of both choices. -/
theorem image_support_laurentQExpansion_pnat_mul_gauge (hh : 0 < h)
    (hp : Periodic ((gauge h r) ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (gauge h r)) 0) (hd : (t : ℂ) * r - s = d) :
    let a := laurentQExpansion h (gauge h r)
    let b := laurentQExpansion ((t : ℕ) * h) (gauge ((t : ℕ) * h) s)
    (fun l : ℤ ↦ (((l : ℂ) + s) / ((t : ℂ) * h), b.coeff l)) '' b.support =
      (fun n : ℤ ↦ (((n : ℂ) + r) / h, a.coeff n)) '' a.support := by
  intro a b
  have hb : b = HahnSeries.single d 1 * LaurentSeries.expand ℂ t a :=
    laurentQExpansion_pnat_mul_gauge hh hp hm hd
  have hs : b.support = (fun n : ℤ ↦ (t : ℤ) * n + d) '' a.support := by
    ext l
    rw [hb, HahnSeries.mem_support, HahnSeries.coeff_single_mul, one_mul,
      ← HahnSeries.mem_support, LaurentSeries.support_expand]
    simp only [Set.mem_image, eq_sub_iff_add_eq]
  rw [hs, Set.image_image]
  apply Set.image_congr
  intro n _
  rw [hb, LaurentSeries.coeff_single_mul_expand_mul_add]
  congr 1
  push_cast
  rw [← hd, ← mul_div_mul_left ((n : ℂ) + r) (h : ℂ) (by positivity : (t : ℂ) ≠ 0)]
  ring

end TauCeti.UpperHalfPlane
