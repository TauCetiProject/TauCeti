/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Eigenangles of a complex polynomial

The *eigenangles* of a complex polynomial `p` are the arguments of its roots, reduced modulo `2π`
to `[0, 2π)` and counted with multiplicity. A zero root, whose argument is `0` by convention,
contributes the angle `0`. For the characteristic polynomial of a unitary matrix, or the
Frobenius polynomial of an abelian variety over a finite field (whose roots all have the same
absolute value), the eigenangles determine the roots up to that common absolute value; their
spacings are compared with random-matrix predictions through `Multiset.spacingMeasure`.

## Main definitions

* `Polynomial.eigenangles p`: the multiset of eigenangles of `p : ℂ[X]`.

## Main results

* `Polynomial.mem_eigenangles`: the eigenangles are the reduced arguments of the roots.
* `Polynomial.card_eigenangles`: a complex polynomial of degree `n` has `n` eigenangles, counted
  with multiplicity.
* `Polynomial.mem_Ico_of_mem_eigenangles`: every eigenangle lies in `[0, 2π)`.
* `Polynomial.eigenangles_mul`, `Polynomial.eigenangles_pow`, `Polynomial.eigenangles_X_sub_C`:
  the eigenangles of a nonzero product (multiplicities added), of an `n`-th power (multiplicities
  multiplied by `n`) and of a linear factor.
-/

public section

noncomputable section

open Complex Real

namespace Polynomial

/-- The **eigenangles** of a complex polynomial `p`: the arguments of its roots, reduced modulo
`2π` to `[0, 2π)`, counted with multiplicity. A zero root contributes the angle `0`, and the zero
polynomial has no eigenangles. -/
def eigenangles (p : ℂ[X]) : Multiset ℝ :=
  p.roots.map fun z ↦ toIcoMod two_pi_pos 0 (arg z)

theorem eigenangles_def (p : ℂ[X]) :
    p.eigenangles = p.roots.map fun z ↦ toIcoMod two_pi_pos 0 (arg z) :=
  (rfl)

/-- A real number is an eigenangle of `p` exactly when it is the reduced argument of a root of
`p`. -/
@[simp]
theorem mem_eigenangles {p : ℂ[X]} {θ : ℝ} :
    θ ∈ p.eigenangles ↔ ∃ z ∈ p.roots, toIcoMod two_pi_pos 0 (arg z) = θ :=
  Multiset.mem_map

/-- A complex polynomial of degree `n` has `n` eigenangles, counted with multiplicity. -/
@[simp]
theorem card_eigenangles (p : ℂ[X]) : p.eigenangles.card = p.natDegree := by
  rw [eigenangles_def, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]

/-- Every eigenangle lies in `[0, 2π)`. -/
theorem mem_Ico_of_mem_eigenangles {p : ℂ[X]} {θ : ℝ} (hθ : θ ∈ p.eigenangles) :
    θ ∈ Set.Ico 0 (2 * π) := by
  obtain ⟨z, -, rfl⟩ := mem_eigenangles.mp hθ
  simpa using toIcoMod_mem_Ico two_pi_pos 0 (arg z)

/-- Two eigenangles of a complex polynomial are less than `2π` apart. -/
theorem lt_add_two_pi_of_mem_eigenangles {p : ℂ[X]} {θ θ' : ℝ} (hθ : θ ∈ p.eigenangles)
    (hθ' : θ' ∈ p.eigenangles) : θ < θ' + 2 * π := by
  linarith [(mem_Ico_of_mem_eigenangles hθ).2, (mem_Ico_of_mem_eigenangles hθ').1]

@[simp]
theorem eigenangles_zero : (0 : ℂ[X]).eigenangles = 0 := by
  simp [eigenangles_def]

@[simp]
theorem eigenangles_C (a : ℂ) : (C a).eigenangles = 0 := by
  simp [eigenangles_def]

@[simp]
theorem eigenangles_one : (1 : ℂ[X]).eigenangles = 0 := by
  simp [eigenangles_def]

/-- The only eigenangle of `X`, whose root is `0`, is `0`. -/
@[simp]
theorem eigenangles_X : (X : ℂ[X]).eigenangles = {0} := by
  simp [eigenangles_def]

@[simp]
theorem eigenangles_X_sub_C (z : ℂ) :
    (X - C z).eigenangles = {toIcoMod two_pi_pos 0 (arg z)} := by
  simp [eigenangles_def]

/-- The eigenangles of a nonzero product are those of the factors, multiplicities added. -/
theorem eigenangles_mul {p q : ℂ[X]} (hpq : p * q ≠ 0) :
    (p * q).eigenangles = p.eigenangles + q.eigenangles := by
  simp [eigenangles_def, roots_mul hpq]

/-- The eigenangles of `p ^ n` are those of `p`, each with its multiplicity multiplied by `n`. -/
@[simp]
theorem eigenangles_pow (p : ℂ[X]) (n : ℕ) : (p ^ n).eigenangles = n • p.eigenangles := by
  simp [eigenangles_def, roots_pow, Multiset.map_nsmul]

/-- Multiplying by a nonzero constant does not change the eigenangles. -/
@[simp]
theorem eigenangles_C_mul (p : ℂ[X]) {a : ℂ} (ha : a ≠ 0) :
    (C a * p).eigenangles = p.eigenangles := by
  simp [eigenangles_def, roots_C_mul p ha]

end Polynomial
