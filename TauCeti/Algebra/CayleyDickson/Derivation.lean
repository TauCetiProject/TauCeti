/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.CayleyDickson.Imaginary
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of the Cayley–Dickson double of the quaternions are skew for the norm

A derivation `D` of `CayleyDickson ℍ[R]` has imaginary values (`trace (D x) = 0`), commutes with
conjugation, and is skew for the symmetric bilinear form of the norm:
`trace (D x * star y) = -trace (x * star (D y))`.

The proof follows the same algebraic route as for the split octonions
(`TauCeti/Algebra/Octonion/Derivation.lean`): applying `D` to the rank-two equation
`x² = trace x • x − normSq x • 1` and combining with the polarization of `self_mul_star` gives
one identity in `CayleyDickson ℍ[R]`,

`trace (D x) • x = trace (x * star (D x)) • 1`,

and everything follows from it. Unlike the split-octonion case, which uses the diagonal idempotent
`⟨1, 0, 0, 0⟩` of the Zorn matrix model, the vanishing-trace argument here uses the second
component of the Cayley–Dickson pair: `(1 : CayleyDickson ℍ[R]).snd = 0`, so the second component
of `trace (D x) • x = c • 1` reads `trace (D x) • x.snd = 0`, which at `x = ⟨0, 1⟩` gives
`trace (D ⟨0, 1⟩) = 0` and by polarization `trace (D x) = 0` for every `x`.

## Main results

* `TauCeti.CayleyDickson.trace_derivation_apply_eq_zero`: a derivation has trace-zero values.
* `TauCeti.CayleyDickson.derivation_apply_mem_imaginary`: its image lies in `imaginary R`.
* `TauCeti.CayleyDickson.derivation_apply_star`: it commutes with conjugation.
* `TauCeti.CayleyDickson.trace_mul_star_derivation_apply_self_eq_zero`:
  the quadratic skewness `trace (x * star (D x)) = 0`.
* `TauCeti.CayleyDickson.trace_derivation_apply_mul_star_eq_neg`:
  the polarized skewness `trace (D x * star y) = −trace (x * star (D y))`.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Ch. III, Lemma 3.4.
-/

public section

namespace TauCeti

namespace CayleyDickson

open scoped Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### Polarization of the norm identity -/

/-- The polarization of `self_mul_star`: `x * star y + y * star x = trace (x * star y) • 1`.
This is the CayleyDickson analogue of `TauCeti.Octonion.mul_conj_add_mul_conj`. -/
theorem mul_star_add_mul_star (x y : CayleyDickson ℍ[R]) :
    x * star y + y * star x = trace (x * star y) • (1 : CayleyDickson ℍ[R]) := by
  ext <;> simp [trace_apply] <;> ring

/-! ### Auxiliary lemmas -/

/-- An element of the base ring that kills `1` as a scalar is zero: `r • 1 = 0 → r = 0`. -/
private theorem eq_zero_of_smul_one_eq_zero {r : R}
    (h : r • (1 : CayleyDickson ℍ[R]) = 0) : r = 0 := by
  have := congrArg (fun z => z.fst.re) h
  simpa using this

/-- A linear functional `f` with `f y • y = c y • 1` for all `y` vanishes on
`CayleyDickson ℍ[R]`. The proof uses the second component of the Cayley–Dickson pair:
`(1 : CayleyDickson ℍ[R]).snd = 0`, so `f y • y.snd = 0`; at `y = ⟨0, 1⟩` this gives
`f ⟨0, 1⟩ = 0`, and polarizing at any `y` and `⟨0, 1⟩` forces `f y = 0`. -/
theorem eq_zero_of_forall_smul_self_eq_smul_one
    {f : CayleyDickson ℍ[R] →ₗ[R] R} {c : CayleyDickson ℍ[R] → R}
    (h : ∀ y, f y • y = c y • (1 : CayleyDickson ℍ[R])) : f = 0 := by
  have hsnd : ∀ y : CayleyDickson ℍ[R], f y • y.snd = 0 := fun y => by
    have := congrArg CayleyDickson.snd (h y)
    simp only [smul_snd, one_snd, smul_zero] at this; exact this
  have hfz : f ⟨0, 1⟩ = 0 := by
    have h₁ := hsnd ⟨0, 1⟩
    have h₂ := congrArg QuaternionAlgebra.re h₁
    simpa using h₂
  ext y
  have hyz := h (y + ⟨0, 1⟩)
  rw [map_add, hfz, add_zero, smul_add] at hyz
  have hy := h y
  have key : f y • (⟨0, 1⟩ : CayleyDickson ℍ[R]) =
      (c (y + ⟨0, 1⟩) - c y) • (1 : CayleyDickson ℍ[R]) := by
    linear_combination (norm := module) hyz - hy
  have h₃ := congrArg (fun z => z.snd.re) key
  simpa using h₃

/-! ### The key identity -/

variable (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))

/-- **A derivation negates conjugated inputs**: `D (star x) = −D x`. -/
theorem derivation_apply_star_eq_neg (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      -(D : Module.End R (CayleyDickson ℍ[R])) x := by
  rw [star_eq_trace_smul_one_sub, map_sub, _root_.map_smul,
    derivationLieAlgebra.apply_one_eq_zero, smul_zero, zero_sub]

/-- The key identity: `trace (D x) • x = trace (x * star (D x)) • 1`.

Applying `D` to the rank-two equation `x² = trace x • x − normSq x • 1` gives
`D x · x + x · D x = trace x · D x`, and the polarization `mul_star_add_mul_star` of the norm at
`x` and `D x` with both conjugates rewritten as reflections in the trace gives the result. -/
private theorem trace_derivation_smul_eq (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) • x =
      trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) •
        (1 : CayleyDickson ℍ[R]) := by
  set d := (D : Module.End R (CayleyDickson ℍ[R])) x with hd
  have h₁ : d * x + x * d = trace x • d := by
    have h := derivationLieAlgebra.leibniz D x x
    rw [mul_self, map_sub, _root_.map_smul, _root_.map_smul,
      derivationLieAlgebra.apply_one_eq_zero, smul_zero, sub_zero, ← hd] at h
    exact h.symm
  have h₂ := mul_star_add_mul_star x d
  conv at h₂ => lhs; rw [star_eq_trace_smul_one_sub d, star_eq_trace_smul_one_sub x]
  rw [mul_sub, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_one] at h₂
  linear_combination (norm := module) h₂ + h₁

/-! ### Derivations are imaginary-valued and skew -/

/-- **A derivation of `CayleyDickson ℍ[R]` has values of trace `0`.**

The key identity `trace (D x) · x = trace (x * star (D x)) · 1` says that `f y • y` is a multiple
of `1` for the linear functional `f = trace ∘ D`, and such a functional vanishes
(`TauCeti.CayleyDickson.eq_zero_of_forall_smul_self_eq_smul_one`). -/
theorem trace_derivation_apply_eq_zero (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) = 0 :=
  LinearMap.congr_fun (eq_zero_of_forall_smul_self_eq_smul_one
    (f := trace ∘ₗ (D : Module.End R (CayleyDickson ℍ[R])))
    (c := fun y => trace (y * star ((D : Module.End R (CayleyDickson ℍ[R])) y)))
    (trace_derivation_smul_eq D)) x

/-- **A derivation takes imaginary values.** -/
theorem derivation_apply_mem_imaginary (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) x ∈ imaginary R :=
  mem_imaginary.mpr (trace_derivation_apply_eq_zero D x)

/-- **A derivation commutes with conjugation.** -/
@[simp]
theorem derivation_apply_star (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      star ((D : Module.End R (CayleyDickson ℍ[R])) x) := by
  rw [derivation_apply_star_eq_neg,
    mem_imaginary_iff_star_eq_neg.mp (derivation_apply_mem_imaginary D x)]

/-- **Quadratic skewness**: `trace (x * star (D x)) = 0`. -/
theorem trace_mul_star_derivation_apply_self_eq_zero (x : CayleyDickson ℍ[R]) :
    trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) = 0 := by
  have h := trace_derivation_smul_eq D x
  rw [trace_derivation_apply_eq_zero, zero_smul] at h
  exact eq_zero_of_smul_one_eq_zero h.symm

@[deprecated (since := "2026-12-10")]
alias trace_mul_star_derivation_eq_zero := trace_mul_star_derivation_apply_self_eq_zero

/-- **Polarized skewness**: `trace (D x * star y) = −trace (x * star (D y))`. -/
theorem trace_derivation_apply_mul_star_eq_neg (x y : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x * star y) =
      -trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) y)) := by
  have h₁ := trace_derivation_apply_eq_zero D (x * star y)
  rw [derivationLieAlgebra.leibniz, derivation_apply_star, map_add] at h₁
  linear_combination h₁

@[deprecated (since := "2026-12-10")]
alias trace_mul_star_derivation_left_eq_neg := trace_derivation_apply_mul_star_eq_neg

end CayleyDickson

end TauCeti
