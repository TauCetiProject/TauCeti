/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Adjoint
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The trace pairing on the Temperley–Lieb diagram algebras

For a commutative ring `R` and a loop value `δ : R`, the diagram algebra `TauCeti.TLAlg R δ n`
carries the bilinear form `⟨x, y⟩ = trace (star x * y)`, the **trace pairing**
`TauCeti.TLAlg.tracePairing R δ n`. Here `trace` is the unnormalized diagrammatic Markov trace
`TauCeti.TLAlg.trace` and `star` is vertical reflection, which is `R`-linear. So the pairing of two
diagrams `x` and `y` reflects `x`, stacks it on `y`, closes all strands and evaluates every circle
at `δ`.

The pairing is symmetric, because the trace is invariant under reflection and reflection reverses
products. It is invariant: multiplication by `a` on either side is adjoint to multiplication by
`star a` on the same side. The tower inclusion is adjoint to the conditional expectation, so the
pairing is multiplied by `δ` when a strand is added to both arguments.

No star structure on `R` is involved. The form that is conjugate-linear in the first variable, over
a commutative star ring, is `LinearMap.traceSesqForm`; see
`TauCeti.TemperleyLieb.IsMarkovTrace.traceSesqForm_eq_trace_adjoint_mul`.

## Main definitions

* `TauCeti.TLAlg.tracePairing`: the bilinear form `⟨x, y⟩ = trace (star x * y)`.

## Main results

* `TauCeti.TLAlg.tracePairing_isSymm`: the trace pairing is symmetric.
* `TauCeti.TLAlg.tracePairing_mul_eq_tracePairing_star_mul`: invariance,
  `⟨a * x, y⟩ = ⟨x, star a * y⟩`.
* `TauCeti.TLAlg.tracePairing_mul_eq_tracePairing_mul_star`: invariance for right multiplication,
  `⟨x * a, y⟩ = ⟨x, y * star a⟩`.
* `TauCeti.TLAlg.tracePairing_star_star`: reflection is an isometry.
* `TauCeti.TLAlg.tracePairing_incl_left`: the tower inclusion is adjoint to the conditional
  expectation.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25, §§3–4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.8.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Definition 2.1.7
  and Lemma 5.1.5.
-/

public section

namespace TauCeti.TLAlg

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

variable (R δ n) in
/-- The **trace pairing** `⟨x, y⟩ = trace (star x * y)` on the diagram algebra on `n` strands:
reflect `x`, stack it on `y`, close all strands and evaluate every circle at `δ`. It is bilinear,
since vertical reflection fixes the coefficients. -/
noncomputable def tracePairing : LinearMap.BilinForm R (TLAlg R δ n) :=
  LinearMap.mk₂ R (fun x y ↦ trace R δ n (star x * y))
    (fun x x' y ↦ by simp [add_mul]) (fun r x y ↦ by simp)
    (fun x y y' ↦ by simp [mul_add]) (fun r x y ↦ by simp)

/-- The defining formula of the trace pairing. -/
theorem tracePairing_apply (x y : TLAlg R δ n) :
    tracePairing R δ n x y = trace R δ n (star x * y) := (rfl)

/-- **The trace pairing is symmetric**: `⟨x, y⟩ = ⟨y, x⟩`. -/
theorem tracePairing_comm (x y : TLAlg R δ n) :
    tracePairing R δ n x y = tracePairing R δ n y x := by
  rw [tracePairing_apply, ← trace_star, star_mul, star_star, tracePairing_apply]

/-- **The trace pairing is symmetric**, as a bilinear form. -/
theorem tracePairing_isSymm : (tracePairing R δ n).IsSymm :=
  ⟨tracePairing_comm⟩

/-- Pairing with the unit on the left is the trace. -/
@[simp]
theorem tracePairing_one_left (x : TLAlg R δ n) : tracePairing R δ n 1 x = trace R δ n x := by
  rw [tracePairing_apply, star_one, one_mul]

/-- Pairing with the unit on the right is the trace. -/
@[simp]
theorem tracePairing_one_right (x : TLAlg R δ n) : tracePairing R δ n x 1 = trace R δ n x := by
  rw [tracePairing_comm, tracePairing_one_left]

/-- **Invariance of the trace pairing**: left multiplication by `a` is adjoint to left
multiplication by `star a`, that is `⟨a * x, y⟩ = ⟨x, star a * y⟩`. -/
theorem tracePairing_mul_eq_tracePairing_star_mul (a x y : TLAlg R δ n) :
    tracePairing R δ n (a * x) y = tracePairing R δ n x (star a * y) := by
  rw [tracePairing_apply, star_mul, mul_assoc, tracePairing_apply]

/-- Right multiplication by `a` is adjoint to right multiplication by `star a`, that is
`⟨x * a, y⟩ = ⟨x, y * star a⟩`. -/
theorem tracePairing_mul_eq_tracePairing_mul_star (a x y : TLAlg R δ n) :
    tracePairing R δ n (x * a) y = tracePairing R δ n x (y * star a) := by
  rw [tracePairing_apply, star_mul, mul_assoc, trace_mul_comm, mul_assoc, tracePairing_apply]

/-- Vertical reflection preserves the trace pairing: `⟨star x, star y⟩ = ⟨x, y⟩`. -/
@[simp]
theorem tracePairing_star_star (x y : TLAlg R δ n) :
    tracePairing R δ n (star x) (star y) = tracePairing R δ n x y := by
  rw [tracePairing_apply, star_star, trace_mul_comm, ← tracePairing_apply, tracePairing_comm]

/-- **The tower inclusion is adjoint to the conditional expectation**:
`⟨incl x, y⟩ = ⟨x, condExp y⟩`. -/
theorem tracePairing_incl_left (x : TLAlg R δ n) (y : TLAlg R δ (n + 1)) :
    tracePairing R δ (n + 1) (incl R δ n x) y = tracePairing R δ n x (condExp R δ n y) := by
  rw [tracePairing_apply, ← incl_star, ← trace_condExp, condExp_incl_mul, tracePairing_apply]

/-- The conditional expectation is adjoint to the tower inclusion:
`⟨x, incl y⟩ = ⟨condExp x, y⟩`. -/
theorem tracePairing_incl_right (x : TLAlg R δ (n + 1)) (y : TLAlg R δ n) :
    tracePairing R δ (n + 1) x (incl R δ n y) = tracePairing R δ n (condExp R δ n x) y := by
  rw [tracePairing_comm, tracePairing_incl_left, tracePairing_comm]

/-- Adding a strand to both arguments multiplies the trace pairing by `δ`. -/
@[simp]
theorem tracePairing_incl_incl (x y : TLAlg R δ n) :
    tracePairing R δ (n + 1) (incl R δ n x) (incl R δ n y) = δ * tracePairing R δ n x y := by
  rw [tracePairing_incl_left, condExp_incl, map_smul, smul_eq_mul]

/-! ### The pairing on two strands

In the basis `1, e` of the algebra on two strands the pairing has Gram matrix
`!![δ ^ 2, δ; δ, δ ^ 2]`. -/

example : tracePairing R δ 2 1 1 = δ ^ 2 := by simp

example : tracePairing R δ 2 1 (e R δ (Fin.last 0)) = δ := by
  simpa using trace_incl_mul_e_last (δ := δ) (n := 0) 1

example : tracePairing R δ 2 (e R δ (Fin.last 0)) (e R δ (Fin.last 0)) = δ ^ 2 := by
  have h : trace R δ 2 (e R δ (Fin.last 0)) = δ := by
    simpa using trace_incl_mul_e_last (δ := δ) (n := 0) 1
  rw [tracePairing_apply, star_e, e_mul_self, map_smul, h, smul_eq_mul, sq]

end TauCeti.TLAlg
