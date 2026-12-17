/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Algebra.Polynomial.HermiteMatrix
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
import TauCeti.Algebra.QuadraticAlgebra.Roots
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Data.Finset.Card
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Trace.RealAlgebra

/-!
# Inertia and signature of Hermite's matrix over a real closed field

Let `R` be a real closed field, `R[i] = QuadraticAlgebra R (-1) 0` its algebraic closure, and
`f, g ∈ R[X]`. The quadratic form of Hermite's matrix `Her(f, g)` counts roots of `f`
(Hermite's theorem):

* its positive index of inertia is the number of distinct real roots of `f` at which `g` is
  positive plus the number of distinct roots `β ∈ R[i]` of `f` with `Im β > 0` and `g(β) ≠ 0`;
* its negative index of inertia is the same with `g` negative at the real roots;
* its signature is the Tarski query `TaQ(g, f)`, the number of distinct real roots at which `g`
  is positive minus the number at which it is negative.

For `g = 1` this decides real-rootedness: all roots of `f` in `R[i]` are real exactly when
`Her(f, 1)` is positive semidefinite, and `f` has `deg f` distinct real roots exactly when
`Her(f, 1)` is positive definite.

## Main results

* `Polynomial.sigPos_sub_sigNeg_hermiteMatrix`: the signature of `Her(f, g)` is `TaQ(g, f)`.
* `Polynomial.sigPos_sigNeg_hermiteMatrix`: **Hermite's theorem, inertia.**
* `Polynomial.forall_nonneg_toQuadraticForm'_hermiteMatrix_one_iff`: `Her(f, 1)` is positive
  semidefinite exactly when all roots of `f` in `R[i]` are real.
* `Polynomial.forall_nonneg_toQuadraticForm'_hermiteMatrix_one_iff_card_roots`: equivalently,
  exactly when `f` has `deg f` roots in `R`, counted with multiplicity.
* `Polynomial.posDef_toQuadraticForm'_hermiteMatrix_one_iff`: `Her(f, 1)` is positive definite
  exactly when `f` has `deg f` distinct real roots.

## Implementation notes

For `f ≠ 0`, `Her(f, g)` is the Gram matrix of the trace form of `R[X]/(f)` twisted by `g`
(`Polynomial.hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul`), whose signature counts the
`R`-algebra maps `R[X]/(f) → R` by the sign of `g`
(`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`), that is, the real roots of `f`. The sum
of the two indices is the rank of the symmetric matrix `Her(f, g)`
(`Matrix.sigPos_add_sigNeg_toQuadraticForm'`), which Hermite's rank theorem
`Polynomial.rank_hermiteMatrix` computes in the algebraically closed field `R[i]`; the roots of
`f` there are closed under conjugation, so the non-real ones come in pairs. The two indices are then
determined by their sum and their difference. Basu–Pollack–Roy instead diagonalize the form by the
linear forms `v ↦ ∑ vⱼ αʲ` attached to the roots `α`, and apply Sylvester's law of inertia.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), Theorem 4.57 and its proof, pp. 130–131.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Corollary 6.2.7
  and Remark 6.2.9, pp. 109–110.
-/

public section

open QuadraticAlgebra QuadraticMap

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable [IsRealClosed R]

open scoped TauCeti.RealClosure

/-- **The signature of Hermite's matrix** over a real closed field is the Tarski query
`TaQ(g, f)`: the number of distinct roots of `f` in `R` at which `g` is positive minus the number
at which `g` is negative (Basu–Pollack–Roy, Theorem 4.57, p. 130). For `f = 0` both sides are `0`:
the matrix is empty, and Mathlib's `roots 0` is empty. -/
theorem sigPos_sub_sigNeg_hermiteMatrix (f g : R[X]) :
    (sigPos (hermiteMatrix f g).toQuadraticForm' : ℤ) -
        sigNeg (hermiteMatrix f g).toQuadraticForm' = f.tarskiQuery g := by
  rcases eq_or_ne f 0 with rfl | hf
  · have hfin : Module.finrank R (Fin (natDegree (0 : R[X])) → R) = 0 := by
      rw [Module.finrank_fin_fun, natDegree_zero]
    rw [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ hfin,
      QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ hfin, tarskiQuery_zero_left, Nat.cast_zero,
      sub_self]
  have : Module.Finite R (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  -- The power basis is indexed by `Fin (powerBasis hf).dim`, which is `Fin f.natDegree` by
  -- definition, so the Gram matrix lemmas are applied by unification rather than by rewriting.
  set B : LinearMap.BilinForm R (AdjoinRoot f) := (Algebra.traceForm R (AdjoinRoot f)).compl₂
    (Algebra.lmul R (AdjoinRoot f) (AdjoinRoot.mk f g))
  have hpos : sigPos (hermiteMatrix f g).toQuadraticForm' = sigPos B.toQuadraticMap := by
    rw [hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul hf]
    exact LinearMap.BilinForm.sigPos_toMatrix _ B
  have hneg : sigNeg (hermiteMatrix f g).toQuadraticForm' = sigNeg B.toQuadraticMap := by
    rw [hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul hf]
    exact LinearMap.BilinForm.sigNeg_toMatrix _ B
  rw [hpos, hneg, TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul R, tarskiQuery_eq_card_sub_card,
    AdjoinRoot.natCard_algHom_eq_card_filter hf g (0 < ·),
    AdjoinRoot.natCard_algHom_eq_card_filter hf g (· < 0)]

/-- The two indices of inertia of `Her(f, g)` add up to the number of distinct real roots of `f`
at which `g` does not vanish plus twice the number of distinct roots in the upper half plane of
`R[i]` at which `g` does not vanish: this is the rank of `Her(f, g)`. -/
private theorem sigPos_add_sigNeg_hermiteMatrix (f g : R[X]) :
    sigPos (hermiteMatrix f g).toQuadraticForm' + sigNeg (hermiteMatrix f g).toQuadraticForm' =
      (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card +
        2 * ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
          0 < β.im ∧ aeval β g ≠ 0).card := by
  rw [Matrix.sigPos_add_sigNeg_toQuadraticForm' (isSymm_hermiteMatrix f g),
    rank_hermiteMatrix (Or.inl (ringChar.eq_zero (R := R))) (IsAlgClosed.splits
      (f.map (algebraMap R (QuadraticAlgebra R (-1) 0)))) g,
    card_filter_roots_map_quadraticAlgebra]

/-- **Hermite's theorem, inertia** (Basu–Pollack–Roy, Theorem 4.57, p. 130, and its proof,
p. 131). Over a real closed field `R`, the positive index of inertia of Hermite's matrix
`Her(f, g)` is the number of distinct roots `a ∈ R` of `f` with `g(a) > 0` plus the number of
distinct roots `β ∈ R[i]` of `f` with `Im β > 0` and `g(β) ≠ 0`, and its negative index is the
number of distinct roots `a ∈ R` with `g(a) < 0` plus the same number of roots in `R[i]`. For
`f = 0` both indices and all the root counts are `0`: the matrix is empty, and Mathlib's `roots 0`
is empty. -/
theorem sigPos_sigNeg_hermiteMatrix (f g : R[X]) :
    sigPos (hermiteMatrix f g).toQuadraticForm' =
        (f.roots.toFinset.filter fun a ↦ 0 < g.eval a).card +
          ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
            0 < β.im ∧ aeval β g ≠ 0).card ∧
      sigNeg (hermiteMatrix f g).toQuadraticForm' =
        (f.roots.toFinset.filter fun a ↦ g.eval a < 0).card +
          ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
            0 < β.im ∧ aeval β g ≠ 0).card := by
  have hsub := sigPos_sub_sigNeg_hermiteMatrix f g
  have hadd := sigPos_add_sigNeg_hermiteMatrix f g
  rw [tarskiQuery_eq_card_sub_card] at hsub
  -- The real roots at which `g` does not vanish are those where it is positive or negative.
  have hreal := f.roots.toFinset.card_filter_ne_eq_card_filter_lt_add_card_filter_lt
    (fun a ↦ g.eval a) 0
  omega

/-- Hermite's theorem for `g = 1`: the positive index of inertia of `Her(f, 1)` is the number of
distinct roots of `f` in `R` plus the number of distinct roots `β ∈ R[i]` with `Im β > 0`, and its
negative index is the latter number. -/
private theorem sigPos_sigNeg_hermiteMatrix_one (f : R[X]) :
    sigPos (hermiteMatrix f 1).toQuadraticForm' =
        f.roots.toFinset.card +
          ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
            0 < β.im).card ∧
      sigNeg (hermiteMatrix f 1).toQuadraticForm' =
        ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
          0 < β.im).card := by
  simpa [not_lt.2 (zero_le_one (α := R))] using sigPos_sigNeg_hermiteMatrix f 1

/-- **Real-rootedness** (Bochnak–Coste–Roy, Corollary 6.2.7, p. 109). Over a real closed field
`R`, Hermite's matrix `Her(f, 1)` is positive semidefinite exactly when all roots of `f` in
`R[i]` are real. For `f = 0` both sides hold: the matrix is empty, and Mathlib's `roots 0` is
empty. -/
theorem forall_nonneg_toQuadraticForm'_hermiteMatrix_one_iff (f : R[X]) :
    (∀ x, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' x) ↔
      ∀ β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, β.im = 0 := by
  rw [QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero, (sigPos_sigNeg_hermiteMatrix_one f).2,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  -- A root with negative imaginary part has a conjugate root with positive imaginary part.
  refine ⟨fun h β hβ ↦ le_antisymm (not_lt.1 (h (Multiset.mem_toFinset.2 hβ))) ?_,
    fun h β hβ ↦ by simp [h β (Multiset.mem_toFinset.1 hβ)]⟩
  simpa using h (Multiset.mem_toFinset.2 (star_mem_aroots hβ))

/-- **Real-rootedness, counted with multiplicity** (Bochnak–Coste–Roy, Corollary 6.2.7, p. 109).
Over a real closed field `R`, Hermite's matrix `Her(f, 1)` is positive semidefinite exactly when
`f` has `deg f` roots in `R`, counted with multiplicity. For `f = 0` both sides hold: the matrix
is empty, and Mathlib's `roots 0` is empty. -/
theorem forall_nonneg_toQuadraticForm'_hermiteMatrix_one_iff_card_roots (f : R[X]) :
    (∀ x, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' x) ↔ Multiset.card f.roots = f.natDegree := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hinj : Function.Injective ι := algebraMap_injective
  rw [forall_nonneg_toQuadraticForm'_hermiteMatrix_one_iff]
  constructor
  · -- All roots in `R[i]` are real, so they are the images of the roots of `f` in `R`, and
    -- `f.map ι` splits over the algebraically closed field `R[i]`.
    intro h
    have hmap : (f.map ι).roots = f.roots.map ι := by
      rw [← filter_roots_map_range_eq_map_roots hinj, Multiset.filter_eq_self.2 fun β hβ ↦
        ⟨β.re, QuadraticAlgebra.ext (algebraMap_re _) ((algebraMap_im _).trans (h β hβ).symm)⟩]
    rw [← Multiset.card_map ι, ← hmap, ← natDegree_map_eq_of_injective hinj f,
      ← splits_iff_card_roots]
    exact IsAlgClosed.splits _
  · intro h β hβ
    rw [(splits_iff_card_roots.2 h).roots_map_of_injective hinj] at hβ
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hβ
    exact algebraMap_im a

/-- **Distinct real roots** (Bochnak–Coste–Roy, Remark 6.2.9, p. 110). Over a real closed field,
Hermite's matrix `Her(f, 1)` is positive definite exactly when `f` has `deg f` distinct roots in
`R`. For `f = 0` and for constants both sides hold: the matrix is empty and there is no root. -/
theorem posDef_toQuadraticForm'_hermiteMatrix_one_iff (f : R[X]) :
    (hermiteMatrix f 1).toQuadraticForm'.PosDef ↔ f.roots.toFinset.card = f.natDegree := by
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_hermiteMatrix_one f
  have hdim := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (hermiteMatrix f 1).toQuadraticForm')
  rw [Module.finrank_fin_fun] at hdim
  rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, ← Submodule.finrank_eq_zero]
  omega

end Polynomial
