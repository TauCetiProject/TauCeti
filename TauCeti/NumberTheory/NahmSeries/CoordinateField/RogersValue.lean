/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.CoordinateField.BlochClass
public import TauCeti.NumberTheory.NahmSeries.RogersValue
public import TauCeti.RingTheory.BlochGroup.RogersRegulator

/-!
# The Rogers value of a rational matrix and torsion of its Nahm class

Let `A` be a rational matrix, `x` the positive solution of its unsigned Nahm equations, and
`Λ = ∑ i, R(1 - x i)` its Rogers value (`TauCeti.nahmRogersValue`), where `R` is the Rogers
dilogarithm. The number `Λ` is the growth rate of the Nahm sums of `A` at the cusp `0`. This
file identifies `Λ` with a regulator: modulo `π²` it is the Rogers regulator
`TauCeti.preBloch.rogersRegulator` of the Nahm class `∑ i, [x i]` at the distinguished real
embedding of the Nahm field. Over the coherent Nahm field the same holds for the class
`β = ∑ i, [y i ^ d]`.

So a torsion relation for a Nahm class makes `Λ` a rational multiple of `π²`, with a bound for the
denominator. If `r β = 0` in the pre-Bloch group, then `r Λ ∈ π²ℤ`. If `r β = 0` only in the
extended pre-Bloch group of Calegari, Garoufalidis and Zagier, then `r Λ ∈ (π² / 2)ℤ`. The
regulator of the integral class `c_d = d ∑ i, [x i]` is `d Λ`, not `Λ`, so that `r c_d = 0` gives
`r d Λ ∈ π²ℤ`, or `r d Λ ∈ (π² / 2)ℤ` if the relation holds in the extended pre-Bloch group. In
particular, if the rationalised Nahm class of a symmetric matrix vanishes, then `Λ / π²` is
rational. The converse is not claimed.

## Main results

* `TauCeti.rogersRegulator_map_nahmClass`, `TauCeti.rogersRegulator_map_coherentNahmClass`: the
  Rogers regulators of the Nahm classes.
* `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_nahmClass_eq_zero`,
  `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_integralNahmClass_eq_zero`,
  `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_coherentNahmClass_eq_zero`: the multiples of `Λ`
  given by torsion relations in the pre-Bloch group.
* `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_nahmClass_eq_zero`,
  `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_integralNahmClass_eq_zero`,
  `TauCeti.exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_coherentNahmClass_eq_zero`: the
  multiples of `Λ` given by torsion relations in the extended pre-Bloch group.
* `TauCeti.exists_nahmRogersValue_eq_ratCast_mul_of_isOfFinAddOrder`,
  `TauCeti.exists_nahmRogersValue_eq_ratCast_mul_of_rationalNahmClass_eq_zero`: the rationality of
  `Λ / π²`.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §1.A and §3.
-/

public section

open Real

namespace TauCeti

open Polylog

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℚ} {d r : ℕ}

/-! ### The Rogers regulator of the Nahm classes -/

/-- **The Rogers value is the regulator of the Nahm class.** If the unsigned Nahm equations of `A`
have exactly one solution, the Rogers regulator of `∑ i, [x i]` at the distinguished real embedding
of the Nahm field is the class of the Rogers value `Λ` modulo `π²`. -/
theorem rogersRegulator_map_nahmClass (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) :
    preBloch.rogersRegulator (preBloch.map (nahmField.toReal A) (nahmClass A)) =
      (nahmRogersValue (A.map ((↑) : ℚ → ℝ)) : AddCircle (π ^ 2)) := by
  have hx (i : ι) := ((nahmEq_nahmSolution_of_existsUnique h).pos i).ne'
  simp [nahmClass_def, nahmRogersValue_def, hx]

/-- If the unsigned Nahm equations of `A` have exactly one solution and `d ≠ 0`, the Rogers
regulator of `β = ∑ i, [y i ^ d]` at the distinguished real embedding of the coherent Nahm field is
the class of the Rogers value `Λ` modulo `π²`. -/
theorem rogersRegulator_map_coherentNahmClass (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x)
    (hd : d ≠ 0) :
    preBloch.rogersRegulator
        (preBloch.map (coherentNahmField.toReal A d) (coherentNahmClass A d)) =
      (nahmRogersValue (A.map ((↑) : ℚ → ℝ)) : AddCircle (π ^ 2)) := by
  have hcomp : (coherentNahmField.toReal A d).comp
      (IntermediateField.inclusion (nahmField_le_coherentNahmField A hd) :
        nahmField A →+* coherentNahmField A d) = nahmField.toReal A :=
    RingHom.ext fun x ↦ coherentNahmField.toReal_inclusion A hd x
  rw [← rogersRegulator_map_nahmClass h, ← preBloch.map_inclusion_nahmClass hd, ← hcomp,
    preBloch.map_comp, AddMonoidHom.comp_apply]

/-! ### Torsion relations -/

/-- If `r ∑ i, [x i] = 0` in the pre-Bloch group of the Nahm field, then `r Λ` is an integral
multiple of `π²`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_nahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) (hr : r • nahmClass A = 0) :
    ∃ n : ℤ, r * nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = n * π ^ 2 :=
  preBloch.exists_mul_eq_of_nsmul_eq_zero (rogersRegulator_map_nahmClass h) <| by
    rw [← map_nsmul, hr, map_zero]

/-- If `r c_d = 0` for the integral Nahm class `c_d = d ∑ i, [x i]`, then `r d Λ` is an integral
multiple of `π²`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_integralNahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) (hA : A.IsSymm) {M : Matrix ι ι ℤ}
    (hM : M.map ((↑) : ℤ → ℚ) = (d : ℚ) • A) (hr : r • integralNahmClass hA hM = 0) :
    ∃ n : ℤ, r * (d * nahmRogersValue (A.map ((↑) : ℚ → ℝ))) = n * π ^ 2 := by
  have hr' : (r * d) • nahmClass A = 0 := by
    simpa [mul_smul] using congrArg (exteriorBlochGroup (nahmField A)).subtype hr
  simpa [mul_assoc] using exists_mul_nahmRogersValue_eq_of_nsmul_nahmClass_eq_zero h hr'

/-- If `r ∑ i, [x i] = 0` in the extended pre-Bloch group of the Nahm field, then `r Λ` is an
integral multiple of `π² / 2`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_nahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x)
    (hr : r • extendedPreBloch.ofPreBloch _ (nahmClass A) = 0) :
    ∃ n : ℤ, r * nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = n * (π ^ 2 / 2) :=
  extendedPreBloch.exists_mul_eq_of_nsmul_eq_zero
    (extendedPreBloch.rogersRegulator_ofPreBloch (rogersRegulator_map_nahmClass h)) <| by
      rw [← extendedPreBloch.map_ofPreBloch, ← map_nsmul, hr, map_zero]

/-- If `r c_d = 0` in the extended pre-Bloch group of the Nahm field, where `c_d = d ∑ i, [x i]` is
the integral Nahm class, then `r d Λ` is an integral multiple of `π² / 2`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_integralNahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) (hA : A.IsSymm) {M : Matrix ι ι ℤ}
    (hM : M.map ((↑) : ℤ → ℚ) = (d : ℚ) • A)
    (hr : r • extendedPreBloch.ofPreBloch _ (integralNahmClass hA hM : preBloch (nahmField A)) =
      0) :
    ∃ n : ℤ, r * (d * nahmRogersValue (A.map ((↑) : ℚ → ℝ))) = n * (π ^ 2 / 2) := by
  have hr' : (r * d) • extendedPreBloch.ofPreBloch _ (nahmClass A) = 0 := by
    simpa [mul_smul] using hr
  simpa [mul_assoc] using
    exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_nahmClass_eq_zero h hr'

/-- If `r β = 0` in the pre-Bloch group of the coherent Nahm field, where `β = ∑ i, [y i ^ d]` and
`d ≠ 0`, then `r Λ` is an integral multiple of `π²`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_coherentNahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) (hd : d ≠ 0)
    (hr : r • coherentNahmClass A d = 0) :
    ∃ n : ℤ, r * nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = n * π ^ 2 :=
  preBloch.exists_mul_eq_of_nsmul_eq_zero (rogersRegulator_map_coherentNahmClass h hd) <| by
    rw [← map_nsmul, hr, map_zero]

/-- If `r β = 0` in the extended pre-Bloch group of the coherent Nahm field, which contains the
Bloch groups of Calegari, Garoufalidis and Zagier, and if `d ≠ 0`, then `r Λ` is an integral
multiple of `π² / 2`. -/
theorem exists_mul_nahmRogersValue_eq_of_nsmul_ofPreBloch_coherentNahmClass_eq_zero
    (h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x) (hd : d ≠ 0)
    (hr : r • extendedPreBloch.ofPreBloch _ (coherentNahmClass A d) = 0) :
    ∃ n : ℤ, r * nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = n * (π ^ 2 / 2) :=
  extendedPreBloch.exists_mul_eq_of_nsmul_eq_zero
    (extendedPreBloch.rogersRegulator_ofPreBloch (rogersRegulator_map_coherentNahmClass h hd)) <| by
      rw [← extendedPreBloch.map_ofPreBloch, ← map_nsmul, hr, map_zero]

/-! ### Rationality -/

/-- **Torsion implies rationality.** If the Nahm class `∑ i, [x i]` of a rational matrix is a
torsion element of the pre-Bloch group of the Nahm field, then `Λ / π²` is rational. -/
theorem exists_nahmRogersValue_eq_ratCast_mul_of_isOfFinAddOrder
    (hA : IsOfFinAddOrder (nahmClass A)) :
    ∃ q : ℚ, nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = q * π ^ 2 := by
  by_cases h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x
  · obtain ⟨r, hr0, hr⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hA
    obtain ⟨n, hn⟩ := exists_mul_nahmRogersValue_eq_of_nsmul_nahmClass_eq_zero h hr
    refine ⟨n / r, ?_⟩
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
    linarith
  · -- The positive solution is the junk value `0`.
    refine ⟨Fintype.card ι / 6, ?_⟩
    simp [nahmRogersValue_def, nahmSolution_of_not_existsUnique h]
    ring

/-- **Vanishing of the rationalised Nahm class implies rationality.** If the rationalised Nahm class
`ξ_A` of a symmetric rational matrix vanishes, then `Λ / π²` is rational. -/
theorem exists_nahmRogersValue_eq_ratCast_mul_of_rationalNahmClass_eq_zero (hA : A.IsSymm)
    (h : rationalNahmClass A = 0) :
    ∃ q : ℚ, nahmRogersValue (A.map ((↑) : ℚ → ℝ)) = q * π ^ 2 :=
  exists_nahmRogersValue_eq_ratCast_mul_of_isOfFinAddOrder
    ((rationalNahmClass_eq_zero_iff hA).1 h)

end TauCeti
