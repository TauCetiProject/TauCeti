/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.FieldTheory.Trace
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Localization.NumDen
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Basics for quadratic number fields

Shared facts about a quadratic number field `K` presented by an algebraic integer `θ : 𝓞 K` whose
minimal polynomial over `ℤ` is `X² - d`. These feed the prime-splitting law
(`Quadratic/Splitting.lean`), the conjugation automorphism (`Quadratic/Conjugation/Basic.lean`), the
ring-of-integers/discriminant computation (`Quadratic/RingOfIntegers.lean`), and the field-norm
computation (`Quadratic/Norm.lean`).

## Main results

* `NumberField.exists_int_mul_sq_add_mul_add_eq_zero`: every element of a quadratic field is a
  root of an integral quadratic polynomial.
* `NumberField.minpoly_rat_quadratic`: the minimal polynomial of `θ` over `ℚ` is `X² - d`.
* `NumberField.finrank_rat_eq_two`: `K` has degree `2` over `ℚ`.
* `NumberField.finrank_rat_eq_two_of_minpoly_eq_X_sq_sub_X_add`: the same for a field generated
  by a root of a monic quadratic `X² - X + c`, the half-integer presentation.
* `NumberField.gen_sq`: the integral generator squares to the radicand in `𝓞 K`.
* `TauCeti.NumberField.smul_gen_eq_or_eq_neg`: every `ℚ`-automorphism sends `θ` to `±θ`.
* `NumberField.coe_gen_sq`: the generator squares to the radicand, `θ² = d` in `K`.
* `NumberField.coe_gen_sq_ratCast`: the same over `ℚ`, `θ² = (d : ℚ)` in `K`.
* `NumberField.gen_notMem_range`: the generator is not rational, `θ ∉ ℚ`.
* `NumberField.coe_gen_ne_zero`: the generator is nonzero.
* `NumberField.exists_eq_add_mul_gen`: every element of `K` is `b + aθ`.
* `NumberField.not_isSquare_radicand`: the radicand is not a rational square.
* `NumberField.exists_gen_of_sq_eq_intCast`: an irrational square root of an integer presents a
  quadratic field.
* `NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top`: every number field of degree `2`
  over `ℚ` has such a presentation, with squarefree radicand.
* `NumberField.trace_gen_eq_zero`: the trace of the generator is `0`.
* `NumberField.discr_one_gen`: the discriminant of `{1, θ}` over `ℚ` is `4d`.
* `NumberField.discr_one_halfGen`: the discriminant of `{1, (1+θ)/2}` over `ℚ` is `d`.

The trace and discriminant computations reuse the generic quadratic-extension API
`NumberField.trace_eq_zero_of_sq_ratCast` and
`TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap` from `TauCeti.FieldTheory.Trace`.
-/

public section

open Polynomial NumberField Module
open scoped Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- Every element of a quadratic number field is a root of a quadratic polynomial with integer
coefficients and nonzero leading coefficient: clear denominators in its characteristic
polynomial. -/
theorem exists_int_mul_sq_add_mul_add_eq_zero (hK : finrank ℚ K = 2) (x : K) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A : K) * x ^ 2 + B * x + C = 0 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hx := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℚ x
  set t := Algebra.trace ℚ K x
  set n := Algebra.norm ℚ x
  rw [Algebra.smul_def, eq_ratCast, eq_ratCast, Rat.cast_def t, Rat.cast_def n] at hx
  have ht : (t.den : K) ≠ 0 := Nat.cast_ne_zero.2 t.den_ne_zero
  have hn : (n.den : K) ≠ 0 := Nat.cast_ne_zero.2 n.den_ne_zero
  refine ⟨t.den * n.den, -(t.num * n.den), n.num * t.den, by simp, ?_⟩
  push_cast
  rw [hx]
  field_simp
  ring

/-- The minimal polynomial of `θ` over `ℚ` is `X² - d`, obtained from its minimal polynomial over
`ℤ` by base change along `ℤ → ℚ`. -/
theorem minpoly_rat_quadratic (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    minpoly ℚ (θ : K) = X ^ 2 - C ((d : ℤ) : ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (IsIntegralClosure.isIntegral ℤ K θ), hmin]
  simp [Polynomial.map_sub, Polynomial.map_pow]

/-- The quadratic field `K = ℚ(θ)` has degree `2` over `ℚ`: its power basis has dimension
`natDegree (X² - d) = 2`. -/
theorem finrank_rat_eq_two (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : finrank ℚ K = 2 := by
  have hint : IsIntegral ℚ (θ : K) := θ.isIntegral_coe.tower_top
  rw [(PowerBasis.ofAdjoinEqTop' hint hgen).finrank,
    ← (PowerBasis.ofAdjoinEqTop' hint hgen).natDegree_minpoly, PowerBasis.ofAdjoinEqTop'_gen,
    minpoly_rat_quadratic hmin, natDegree_X_pow_sub_C]

/-- The field generated over `ℚ` by an algebraic integer `ω` with minimal polynomial `X² - X + c`
over `ℤ` — the half-integer presentation of a quadratic field — has degree `2` over `ℚ`. -/
theorem finrank_rat_eq_two_of_minpoly_eq_X_sq_sub_X_add {ω : 𝓞 K} {c : ℤ}
    (hmin : minpoly ℤ ω = X ^ 2 - X + C c) (hgen : Algebra.adjoin ℚ {(ω : K)} = ⊤) :
    finrank ℚ K = 2 := by
  have hint : IsIntegral ℚ (ω : K) := ω.isIntegral_coe.tower_top
  rw [(PowerBasis.ofAdjoinEqTop' hint hgen).finrank,
    ← (PowerBasis.ofAdjoinEqTop' hint hgen).natDegree_minpoly, PowerBasis.ofAdjoinEqTop'_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ω.isIntegral_coe, RingOfIntegers.minpoly_coe,
    (minpoly.monic ω.isIntegral).natDegree_map, hmin]
  simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).natDegree_eq

omit [NumberField K] in
/-- The integral generator squares to the radicand: `θ² = d` in `𝓞 K`. -/
@[simp] theorem gen_sq (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    θ ^ 2 = algebraMap ℤ (𝓞 K) d := by
  have hae := minpoly.aeval ℤ θ
  rw [hmin] at hae
  have h2 : θ ^ 2 - algebraMap ℤ (𝓞 K) d = 0 := by
    simpa [map_sub, map_pow, aeval_X, aeval_C] using hae
  linear_combination h2

omit [NumberField K] in
/-- The generator squares to the radicand in `K`: `θ² = d`. -/
@[simp] theorem coe_gen_sq (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ^ 2 = algebraMap ℤ K d := by
  have := congrArg (algebraMap (𝓞 K) K) (gen_sq hmin)
  rwa [map_pow, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] at this

omit [NumberField K] in
/-- The generator squares to the radicand viewed over `ℚ`: `θ² = (d : ℚ)` in `K`. This is
`coe_gen_sq` transported along `ℤ → ℚ → K`, the form fed to the generic square-root-basis API. -/
theorem coe_gen_sq_ratCast [CharZero K] (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := by
  rw [coe_gen_sq hmin, IsScalarTower.algebraMap_apply ℤ ℚ K]; norm_num

/-- The generator is irrational: `θ ∉ ℚ`. -/
theorem gen_notMem_range (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    (θ : K) ∉ (algebraMap ℚ K).range := by
  -- Were `θ = q ∈ ℚ`, its `ℚ`-minimal polynomial would divide `X - q`, so have degree `≤ 1`,
  -- contradicting `minpoly ℚ θ = X² - d`.
  rintro ⟨q, hq⟩
  have hdvd : minpoly ℚ (algebraMap ℚ K q) ∣ (X - C q) := minpoly.dvd ℚ _ (by simp)
  have h1 : (minpoly ℚ (algebraMap ℚ K q)).natDegree ≤ 1 := by
    simpa [natDegree_X_sub_C] using Polynomial.natDegree_le_of_dvd hdvd (X_sub_C_ne_zero q)
  rw [hq, minpoly_rat_quadratic hmin, natDegree_X_pow_sub_C] at h1
  norm_num at h1

omit [NumberField K] in
/-- The generator of a quadratic presentation is **nonzero**. -/
theorem coe_gen_ne_zero (hmin : minpoly ℤ θ = X ^ 2 - C d) : (θ : K) ≠ 0 := fun h0 => by
  -- were `θ = 0`, its minimal polynomial over `ℤ` would have degree at most `1`, not `2`
  have hθ : θ = 0 := Subtype.ext h0
  have := minpoly.min ℤ θ monic_X (by rw [hθ]; simp)
  rw [hmin, degree_X, degree_X_pow_sub_C (by norm_num)] at this
  norm_num at this

/-- **Every element of a quadratic field is `b + aθ`** for rationals `a, b`. -/
theorem exists_eq_add_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : K) :
    ∃ a b : ℚ, x = algebraMap ℚ K b + algebraMap ℚ K a * (θ : K) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  exact Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K
    (gen_notMem_range hmin) x

omit [NumberField K] in
/-- **The radicand of a quadratic presentation is not a rational square.** -/
theorem not_isSquare_radicand (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    ¬ IsSquare (((d : ℤ) : ℚ)) := by
  intro h
  -- were `d = m²`, the factorization `(θ - m)(θ + m) = θ² - d = 0` would force `θ = ±m`, whose
  -- minimal polynomial over `ℤ` has degree `1`, not `2`
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp h
  have hfac : (θ - algebraMap ℤ (𝓞 K) m) * (θ + algebraMap ℤ (𝓞 K) m) = 0 := by
    have hsq := gen_sq hmin
    rw [hm, map_mul] at hsq
    linear_combination hsq
  obtain ⟨c, hc⟩ : ∃ c : ℤ, aeval θ (X - C c) = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨m, by simp; linear_combination h⟩
    · exact ⟨-m, by simp; linear_combination h⟩
  have := minpoly.min ℤ θ (monic_X_sub_C c) hc
  rw [hmin, degree_X_sub_C, degree_X_pow_sub_C (by norm_num)] at this
  norm_num at this

/-- An irrational square root of an integer presents a quadratic field: if `z : K` is irrational
and `z² = n` for an integer `n`, then `z` is an algebraic integer with minimal polynomial `X² - n`
generating `K` over `ℚ`. -/
theorem exists_gen_of_sq_eq_intCast [Algebra.IsQuadraticExtension ℚ K] {z : K} {n : ℤ}
    (hz2 : z ^ 2 = (n : K)) (hzQ : z ∉ Set.range (algebraMap ℚ K)) :
    ∃ θ : 𝓞 K, minpoly ℤ θ = X ^ 2 - C n ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hpz : aeval z (X ^ 2 - C n) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hz2, algebraMap_int_eq, eq_intCast, sub_self]
  have hint : IsIntegral ℤ z := ⟨_, monic_X_pow_sub_C _ two_ne_zero, hpz⟩
  refine ⟨⟨z, hint⟩, ?_, ?_⟩
  · set θ : 𝓞 K := ⟨z, hint⟩
    have hθ : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
    have hpθ : aeval θ (X ^ 2 - C n) = 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        rw [← aeval_algebraMap_apply, map_zero]
        exact hpz
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ)
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.isIntegrallyClosed_dvd hθ hpθ) ?_).symm
    -- The minimal polynomial of the irrational `θ` has degree at least `2`.
    have hrat := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hθ
    have hpos := minpoly.natDegree_pos (hint.tower_top (A := ℚ))
    have hne : (minpoly ℚ z).natDegree ≠ 1 := fun h => hzQ (minpoly.natDegree_eq_one_iff.mp h)
    -- `θ` is the bundled `⟨z, hint⟩`, so its image in `K` is `z` by `RingOfIntegers.map_mk`.
    have hθz : algebraMap (𝓞 K) K θ = z := RingOfIntegers.map_mk z hint
    rw [natDegree_X_pow_sub_C, ← (minpoly.monic hθ).natDegree_map (algebraMap ℤ ℚ), ← hrat, hθz]
    omega
  · rw [eq_top_iff]
    intro w _
    obtain ⟨p, q, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hzQ w
    exact add_mem (Subalgebra.algebraMap_mem _ q)
      (mul_mem (Subalgebra.algebraMap_mem _ p) (Algebra.self_mem_adjoin_singleton ℚ z))

/-- **Every quadratic number field has a quadratic presentation with squarefree radicand.** If
`[K : ℚ] = 2` there is an algebraic integer `θ : 𝓞 K` generating `K` over `ℚ` whose minimal
polynomial over `ℤ` is `X² - d` for a squarefree integer `d`. So any statement proved under the
hypotheses `minpoly ℤ θ = X ^ 2 - C d`, `Algebra.adjoin ℚ {(θ : K)} = ⊤` and `Squarefree d` whose
conclusion does not mention `θ` or `d` holds for every quadratic field.

Take any irrational `x ∈ K` and write `x² = b + ax`; completing the square, `y = 2x - a` squares to
the rational `e = a² + 4b`, which is nonzero because `y` is irrational. Representing the square
class of `e` by a squarefree integer, `e = d · c²` with `c : ℚ` nonzero
(`IsFractionRing.exists_sq_mul_squarefree`), the irrational `y / c` squares to `d`. -/
theorem exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (hK : finrank ℚ K = 2) :
    ∃ (θ : 𝓞 K) (d : ℤ), minpoly ℤ θ = X ^ 2 - C d ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      Squarefree d := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap ℚ K
  obtain ⟨a, b, hab⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hx (x ^ 2)
  set e : ℚ := a ^ 2 + 4 * b with he
  -- Completing the square: `y = 2x - a` squares to the rational `e`.
  set y : K := 2 * x - algebraMap ℚ K a with hy
  have hy2 : y ^ 2 = algebraMap ℚ K e := by
    rw [hy, he, map_add, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hab
  -- `y` is irrational, since `x = (y + a) / 2` is.
  have hyQ : y ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    refine hx ⟨(q + a) / 2, ?_⟩
    rw [map_div₀, map_add, hq, hy, map_ofNat]
    ring
  -- Hence `e ≠ 0`, since `0` has a rational square root.
  have he0 : e ≠ 0 := fun h0 =>
    hyQ ⟨0, by
      rw [map_zero]
      exact ((pow_eq_zero_iff two_ne_zero).mp (by rw [hy2, h0, map_zero])).symm⟩
  -- Represent the square class of `e` by a squarefree integer `d`; the square root shrinks by `c`.
  obtain ⟨c, d, hcd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ e
  have hc0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul (hcd.trans_ne he0))
  have hdc : e = d * c ^ 2 := by rw [← hcd, eq_intCast, mul_comm]
  have hcK : algebraMap ℚ K c ≠ 0 := fun h0 => hc0 ((map_eq_zero _).mp h0)
  have hw2 : (y / algebraMap ℚ K c) ^ 2 = (d : K) := by
    rw [div_pow, hy2, hdc, map_mul, map_pow, mul_div_assoc,
      div_self (pow_ne_zero 2 hcK), mul_one, map_intCast]
  have hwQ : y / algebraMap ℚ K c ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    exact hyQ ⟨q * c, by rw [map_mul, hq, div_mul_cancel₀ _ hcK]⟩
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_of_sq_eq_intCast hw2 hwQ
  exact ⟨θ, d, hmin, hgen, hd⟩

/-- The trace of the generator vanishes: `Tr(θ) = 0`. -/
theorem trace_gen_eq_zero (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    Algebra.trace ℚ K (θ : K) = 0 := by
  -- Specialise the generic `trace_eq_zero_of_sq_ratCast` to `θ² = d` and the irrationality of `θ`.
  have hd' : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
  exact trace_eq_zero_of_sq_ratCast hd' (gen_notMem_range hmin)

/-- The discriminant of the `ℚ`-family `{1, θ}` is `4d`. -/
theorem discr_one_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.discr ℚ ![(1 : K), (θ : K)] = ((4 * d : ℤ) : ℚ) := by
  -- Specialise the generic square-root-basis discriminant `discr_one_elem_eq_of_sq_algebraMap`.
  have hd' : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
  rw [TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap (finrank_rat_eq_two hmin hgen) hd'
    (gen_notMem_range hmin)]
  push_cast; ring

/-- The discriminant of the `ℚ`-family `{1, (1+θ)/2}` is `d`. -/
theorem discr_one_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.discr ℚ ![(1 : K), (1 + (θ : K)) / 2] = ((d : ℤ) : ℚ) := by
  -- Change of basis from `{1, θ}` by `!![1, 0; 1/2, 1/2]` (determinant `1/2`): `(1/2)² · 4d = d`.
  have hP : ![(1 : K), (1 + (θ : K)) / 2]
      = (!![1, 0; 1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ K) *ᵥ
          ![(1 : K), (θ : K)] := by
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hP, Algebra.discr_of_matrix_mulVec, discr_one_gen hmin hgen, Matrix.det_fin_two_of]
  push_cast; ring

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- Every `ℚ`-automorphism of `K` sends `θ` to `θ` or to `-θ`, the two square roots of the
radicand `d`. -/
theorem smul_gen_eq_or_eq_neg (hmin : minpoly ℤ θ = X ^ 2 - C d) (σ : K ≃ₐ[ℚ] K) :
    σ • θ = θ ∨ σ • θ = -θ := by
  have : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun σ n x ↦ map_zsmul (MulSemiringAction.toRingHom _ (𝓞 K) σ) n x⟩
  have hσ : (σ • θ) ^ 2 = θ ^ 2 := by
    rw [← smul_pow', gen_sq hmin, smul_algebraMap]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hσ

end TauCeti.NumberField
