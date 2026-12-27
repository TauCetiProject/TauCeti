/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Adjoint

/-!
# The trace pairing of the Temperley–Lieb diagram algebras

For a commutative ring `R` and a loop value `δ : R`, the **trace pairing** on the diagram algebra
`TauCeti.TLAlg R δ n` is the `R`-bilinear form `⟨x, y⟩ = tr̂ (star x * y)`
(`TauCeti.TLAlg.tracePairing`), where `tr̂` is the diagrammatic Markov trace
`TauCeti.TLAlg.trace`, closing every strand, and `star` is vertical reflection, which turns
diagrams upside down. So on two diagrams the pairing stacks the reflection of the first on top of
the second and closes all strands. Vertical reflection fixes the coefficients, so the pairing is
bilinear and no star structure on `R` is involved, unlike the sesquilinear trace form
`LinearMap.traceSesqForm` of a star algebra.

The pairing is **symmetric** (`TauCeti.TLAlg.isSymm_tracePairing`), because the trace is
invariant under vertical reflection, and **invariant**: multiplying one argument on the left by
`a` is multiplying the other on the left by `star a` (`TauCeti.TLAlg.tracePairing_mul_left`), and
the same holds on the right by traciality (`TauCeti.TLAlg.tracePairing_mul_right`). Along the
tower, the conditional expectation `TauCeti.TLAlg.condExp`, which closes the last strand, is the
adjoint of the inclusion `TauCeti.TLAlg.incl`, which adds one
(`TauCeti.TLAlg.isAdjointPair_incl_condExp`); in particular the inclusion multiplies the pairing
by `δ` (`TauCeti.TLAlg.tracePairing_incl_incl`).

## Main definitions

* `TauCeti.TLAlg.tracePairing`: the trace pairing `⟨x, y⟩ = tr̂ (star x * y)`.

## Main results

* `TauCeti.TLAlg.isSymm_tracePairing`: the pairing is symmetric.
* `TauCeti.TLAlg.tracePairing_mul_left`, `TauCeti.TLAlg.tracePairing_mul_right`: invariance,
  `⟨a * x, y⟩ = ⟨x, star a * y⟩` and `⟨x * a, y⟩ = ⟨x, y * star a⟩`.
* `TauCeti.TLAlg.isAdjointPair_incl_condExp`: the conditional expectation is the adjoint of the
  tower inclusion, `⟨incl a, y⟩ = ⟨a, condExp y⟩`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845,
  Definition 2.1.7 and Lemma 5.1.5.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.8.
-/

public section

namespace TauCeti

universe u

namespace TLAlg

variable (R : Type u) [CommRing R] (δ : R) (n : ℕ)

/-- The **trace pairing** `⟨x, y⟩ = tr̂ (star x * y)` on the diagram algebra on `n` strands:
the diagrammatic trace of `y` with the vertical reflection of `x` stacked on top. It is
`R`-bilinear, since vertical reflection fixes the coefficients. -/
noncomputable def tracePairing : LinearMap.BilinForm R (TLAlg R δ n) :=
  LinearMap.mk₂ R (fun x y ↦ trace R δ n (star x * y))
    (fun x x' y ↦ by rw [star_add, add_mul, map_add])
    (fun r x y ↦ by rw [TLCat.star_smul_end, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun x y y' ↦ by rw [mul_add, map_add])
    (fun r x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

variable {R δ n}

/-- The defining formula of the trace pairing. -/
@[simp]
theorem tracePairing_apply (x y : TLAlg R δ n) :
    tracePairing R δ n x y = trace R δ n (star x * y) :=
  (rfl)

/-- The trace pairing is symmetric: `⟨x, y⟩ = ⟨y, x⟩`, because the trace is invariant under
vertical reflection. -/
theorem tracePairing_comm (x y : TLAlg R δ n) :
    tracePairing R δ n x y = tracePairing R δ n y x := by
  rw [tracePairing_apply, tracePairing_apply, ← trace_star, star_mul, star_star]

/-- **The trace pairing is a symmetric bilinear form.** -/
theorem isSymm_tracePairing : (tracePairing R δ n).IsSymm :=
  ⟨tracePairing_comm⟩

/-- **Invariance of the trace pairing** on the left: `⟨a * x, y⟩ = ⟨x, star a * y⟩`. -/
theorem tracePairing_mul_left (a x y : TLAlg R δ n) :
    tracePairing R δ n (a * x) y = tracePairing R δ n x (star a * y) := by
  rw [tracePairing_apply, tracePairing_apply, star_mul, mul_assoc]

/-- **Invariance of the trace pairing** on the right: `⟨x * a, y⟩ = ⟨x, y * star a⟩`, by
traciality. -/
theorem tracePairing_mul_right (a x y : TLAlg R δ n) :
    tracePairing R δ n (x * a) y = tracePairing R δ n x (y * star a) := by
  rw [tracePairing_apply, tracePairing_apply, star_mul, mul_assoc, trace_mul_comm, mul_assoc]

/-- Pairing with the unit on the left is the trace: `⟨1, y⟩ = tr̂ y`. -/
theorem tracePairing_one_left (y : TLAlg R δ n) :
    tracePairing R δ n 1 y = trace R δ n y := by
  rw [tracePairing_apply, star_one, one_mul]

/-- Pairing with the unit on the right is the trace: `⟨x, 1⟩ = tr̂ x`. -/
theorem tracePairing_one_right (x : TLAlg R δ n) :
    tracePairing R δ n x 1 = trace R δ n x := by
  rw [tracePairing_comm, tracePairing_one_left]

/-- Vertical reflection preserves the trace pairing: `⟨star x, star y⟩ = ⟨x, y⟩`. -/
theorem tracePairing_star_star (x y : TLAlg R δ n) :
    tracePairing R δ n (star x) (star y) = tracePairing R δ n x y := by
  rw [tracePairing_apply, star_star, trace_mul_comm, ← tracePairing_apply, tracePairing_comm]

/-! ### The tower -/

/-- **The conditional expectation is the adjoint of the tower inclusion**:
`⟨incl a, y⟩ = ⟨a, condExp y⟩` for `a` on `n` strands and `y` on `n + 1` strands. -/
theorem tracePairing_incl_left (a : TLAlg R δ n) (y : TLAlg R δ (n + 1)) :
    tracePairing R δ (n + 1) (incl R δ n a) y = tracePairing R δ n a (condExp R δ n y) := by
  rw [tracePairing_apply, tracePairing_apply, ← incl_star, ← trace_condExp, condExp_incl_mul]

/-- The mirror form of `TauCeti.TLAlg.tracePairing_incl_left`:
`⟨y, incl a⟩ = ⟨condExp y, a⟩`. -/
theorem tracePairing_incl_right (y : TLAlg R δ (n + 1)) (a : TLAlg R δ n) :
    tracePairing R δ (n + 1) y (incl R δ n a) = tracePairing R δ n (condExp R δ n y) a := by
  rw [tracePairing_comm, tracePairing_incl_left, tracePairing_comm]

/-- The tower inclusion and the conditional expectation are an adjoint pair for the trace
pairings on `n` and on `n + 1` strands. -/
theorem isAdjointPair_incl_condExp :
    LinearMap.IsAdjointPair (tracePairing R δ n) (tracePairing R δ (n + 1)) (incl R δ n)
      (condExp R δ n) :=
  tracePairing_incl_left

/-- Adding a straight strand to both arguments multiplies the trace pairing by `δ`, the value of
the extra closed circle: `⟨incl a, incl b⟩ = δ * ⟨a, b⟩`. -/
theorem tracePairing_incl_incl (a b : TLAlg R δ n) :
    tracePairing R δ (n + 1) (incl R δ n a) (incl R δ n b) = δ * tracePairing R δ n a b := by
  rw [tracePairing_incl_left, condExp_incl, map_smul, smul_eq_mul]

end TLAlg

end TauCeti
