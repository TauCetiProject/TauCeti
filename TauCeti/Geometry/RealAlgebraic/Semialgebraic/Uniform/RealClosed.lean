/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.MvPolynomial.IntegerModel
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Projection

/-!
# The Tarski–Seidenberg theorem over every ordered real closed field

Over every ordered real closed field `R`, the projection of a semialgebraic subset of `R ^ (n + 1)`
that forgets the coordinate `0` is semialgebraic, so `R` has semialgebraic projections
(`TauCeti.HasSemialgebraicProjections R`). With this instance, the theorems of Tau Ceti that
assume projection closure hold over every ordered real closed field.

The proof specializes the uniform projection theorem
`TauCeti.IsUniformlySemialgebraic.exists_optionElim`. A semialgebraic set is a sign condition on
finitely many polynomials with coefficients in `R`. Each of them is the specialization of an
integer polynomial in the point and in extra variables standing for its coefficients
(`MvPolynomial.exists_aeval_X_C_eq`). The uniform elimination of the coordinate `0` gives a
sign condition on integer polynomials in the remaining coordinates and the coefficient variables,
and substituting the coefficients back gives a semialgebraic set.

## Main results

* `TauCeti.isSemialgebraic_image_tail_of_isRealClosed`: **Tarski–Seidenberg** over every ordered
  real closed field.
* `TauCeti.hasSemialgebraicProjections_of_isRealClosed`: the instance
  `TauCeti.HasSemialgebraicProjections R`.

## References

* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Theorem 2.76, p. 68.
* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 2.2.1,
  p. 26.

The argument is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Semialgebraic/Projection.lean`.
-/

public section

namespace TauCeti

open MvPolynomial

universe u

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **The Tarski–Seidenberg theorem** over every ordered real closed field (Basu–Pollack–Roy,
Theorem 2.76; Bochnak–Coste–Roy, Theorem 2.2.1). The projection of a semialgebraic subset of
`R ^ (n + 1)` forgetting the coordinate `0` is semialgebraic. -/
theorem isSemialgebraic_image_tail_of_isRealClosed {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) : IsSemialgebraic (Fin.tail '' s) := by
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  choose p₀ hp₀ using fun i ↦ (p i).exists_aeval_X_C_eq
  -- The variables `Fin (n + 1) ⊕ R` of the integer models, with `0` sent to `none`.
  let g : Fin (n + 1) ⊕ R → Option (Fin n ⊕ R) :=
    Sum.elim (Fin.cases none (some ∘ Sum.inl)) (some ∘ Sum.inr)
  have h := (((isUniformlySemialgebraic_sign.{u} p₀ Φ).comp g).exists_optionElim.isSemialgebraic
    R).preimage_eval (Sum.elim X C : Fin n ⊕ R → MvPolynomial (Fin n) R)
  -- The value of `p i` at `y` is the value of its integer model at `Sum.elim y id`.
  have hval (y : Fin (n + 1) → R) (i : Fin m) :
      aeval (Sum.elim y (RingHom.id R)) (p₀ i) = eval y (p i) := by
    rw [← eval_map_aeval_X_C, hp₀, map_id]
  convert h using 1
  ext x
  have hx : (fun j ↦ eval x (Sum.elim X C j : MvPolynomial (Fin n) R)) =
      Sum.elim x (RingHom.id R) := by
    ext (j | r) <;> simp
  have hg (t : R) : (fun o ↦ o.elim t (Sum.elim x (RingHom.id R))) ∘ g =
      Sum.elim (Fin.cons t x) (RingHom.id R) := by
    ext (j | r)
    · cases j using Fin.cases <;> simp [g]
    · simp [g]
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, hx, hg, hval]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y 0, by rwa [Fin.cons_self_tail]⟩
  · rintro ⟨t, ht⟩
    exact ⟨Fin.cons t x, ht, Fin.tail_cons _ _⟩

/-- Every ordered real closed field has semialgebraic projections, by the Tarski–Seidenberg
theorem `TauCeti.isSemialgebraic_image_tail_of_isRealClosed`. -/
instance hasSemialgebraicProjections_of_isRealClosed : HasSemialgebraicProjections R :=
  ⟨isSemialgebraic_image_tail_of_isRealClosed⟩

end TauCeti
