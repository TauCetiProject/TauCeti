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
import TauCeti.Algebra.QuadraticAlgebra.Star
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
* `Polynomial.nonneg_hermiteMatrix_one_iff`: `Her(f, 1)` is positive semidefinite exactly when
  all roots of `f` in `R[i]` are real.
* `Polynomial.posDef_hermiteMatrix_one_iff`: `Her(f, 1)` is positive definite exactly when `f`
  has `deg f` distinct real roots.
* `Polynomial.card_filter_roots_map_quadraticAlgebra`: over any ordered field, the distinct roots
  of `f` in `R[i]` at which `g` does not vanish are the real ones and two for each one in the
  upper half plane.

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

section OrderedField

/-- The real roots of `f` in `R[i]` at which `g` does not vanish are the images of the roots of
`f` in `R` at which `g` does not vanish. -/
private theorem card_filter_roots_map_im_eq_zero (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        aeval β g ≠ 0 ∧ β.im = 0).card =
      (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hι (a : R) (p : R[X]) : aeval (ι a) p = ι (p.eval a) := aeval_algebraMap_apply _ a p
  have hinj : Function.Injective ι := algebraMap_injective
  have hre {β : QuadraticAlgebra R (-1) 0} (h : β.im = 0) : ι β.re = β :=
    QuadraticAlgebra.ext (algebraMap_re _) ((algebraMap_im _).trans h.symm)
  refine Finset.card_nbij' (fun β ↦ β.re) ι (fun β hβ ↦ ?_) (fun a ha ↦ ?_)
    (fun β hβ ↦ hre (Finset.mem_filter.1 hβ).2.2) (fun a _ ↦ algebraMap_re a)
  · simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at hβ ⊢
    obtain ⟨hroot, hg, him⟩ := hβ
    obtain ⟨hf, hfβ⟩ := mem_aroots.1 hroot
    rw [← hre him, hι] at hfβ hg
    exact ⟨mem_roots'.2 ⟨hf, (map_eq_zero_iff ι hinj).1 hfβ⟩, fun h ↦ hg (by rw [h, map_zero])⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at ha ⊢
    obtain ⟨hroot, hg⟩ := ha
    obtain ⟨hf, hfa⟩ := mem_roots'.1 hroot
    refine ⟨mem_aroots.2 ⟨hf, by rw [hι, hfa.eq_zero, map_zero]⟩, ?_, algebraMap_im a⟩
    rwa [hι, ne_eq, map_eq_zero_iff ι hinj]

/-- Conjugation exchanges the roots of `f` in `R[i]` in the lower half plane at which `g` does not
vanish with those in the upper half plane. -/
private theorem card_filter_roots_map_im_neg (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        β.im < 0 ∧ aeval β g ≠ 0).card =
      ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        0 < β.im ∧ aeval β g ≠ 0).card := by
  have hmem {β : QuadraticAlgebra R (-1) 0}
      (hβ : β ∈ ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
        fun β ↦ aeval β g ≠ 0)) :
      star β ∈ ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
        fun β ↦ aeval β g ≠ 0) := by
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hβ ⊢
    rw [aeval_star, ne_eq, star_eq_zero]
    exact ⟨star_mem_aroots hβ.1, hβ.2⟩
  refine Finset.card_nbij' star star (fun β hβ ↦ ?_) (fun β hβ ↦ ?_)
    (fun β _ ↦ star_star β) (fun β _ ↦ star_star β)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hβ ⊢
    obtain ⟨hroot, him, hg⟩ := hβ
    obtain ⟨hroot', hg'⟩ := Finset.mem_filter.1 (hmem (Finset.mem_filter.2 ⟨hroot, hg⟩))
    exact ⟨hroot', by rwa [im_star, neg_pos], hg'⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hβ ⊢
    obtain ⟨hroot, him, hg⟩ := hβ
    obtain ⟨hroot', hg'⟩ := Finset.mem_filter.1 (hmem (Finset.mem_filter.2 ⟨hroot, hg⟩))
    exact ⟨hroot', by rwa [im_star, neg_lt_zero], hg'⟩

/-- **Real and non-real roots.** The distinct roots of `f` in `R[i]` at which `g` does not
vanish are the images of the distinct roots `a` of `f` in `R` with `g(a) ≠ 0`, together with the
roots `β` with `Im β > 0` and `g(β) ≠ 0` and their conjugates. -/
theorem card_filter_roots_map_quadraticAlgebra (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        aeval β g ≠ 0).card =
      (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card +
        2 * ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
          0 < β.im ∧ aeval β g ≠ 0).card := by
  have h₃ := card_filter_roots_map_im_eq_zero f g
  have h₄ := card_filter_roots_map_im_neg f g
  set S := (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset
  -- Split the roots by the sign of the imaginary part.
  have h₁ := (S.filter fun β ↦ aeval β g ≠ 0).card_filter_add_card_filter_not fun β ↦ β.im = 0
  have h₂ := ((S.filter fun β ↦ aeval β g ≠ 0).filter
    fun β ↦ ¬β.im = 0).card_filter_add_card_filter_not fun β ↦ 0 < β.im
  have hpos : (S.filter fun β ↦ (aeval β g ≠ 0 ∧ ¬β.im = 0) ∧ 0 < β.im) =
      S.filter fun β ↦ 0 < β.im ∧ aeval β g ≠ 0 :=
    Finset.filter_congr fun β _ ↦ ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.ne'⟩, h.1⟩⟩
  have hneg : (S.filter fun β ↦ (aeval β g ≠ 0 ∧ ¬β.im = 0) ∧ ¬0 < β.im) =
      S.filter fun β ↦ β.im < 0 ∧ aeval β g ≠ 0 :=
    Finset.filter_congr fun β _ ↦ ⟨fun h ↦ ⟨lt_of_le_of_ne (not_lt.1 h.2) h.1.2, h.1.1⟩,
      fun h ↦ ⟨⟨h.2, h.1.ne⟩, not_lt.2 h.1.le⟩⟩
  simp only [Finset.filter_filter] at h₁ h₂
  rw [hpos, hneg] at h₂
  omega

end OrderedField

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
      QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ hfin, tarskiQuery_zero_left]
    rfl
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
number of distinct roots `a ∈ R` with `g(a) < 0` plus the same number of roots in `R[i]`. -/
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
  have hreal := (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card_filter_add_card_filter_not
    fun a ↦ 0 < g.eval a
  have hpos : ((f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).filter fun a ↦ 0 < g.eval a) =
      f.roots.toFinset.filter fun a ↦ 0 < g.eval a := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun a _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have hneg : ((f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).filter fun a ↦ ¬0 < g.eval a) =
      f.roots.toFinset.filter fun a ↦ g.eval a < 0 := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun a _ ↦
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.1 h.2) h.1, fun h ↦ ⟨h.ne, not_lt.2 h.le⟩⟩
  rw [hpos, hneg] at hreal
  omega

/-- **Real-rootedness** (Bochnak–Coste–Roy, Corollary 6.2.7, p. 109). Over a real closed field
`R`, Hermite's matrix `Her(f, 1)` is positive semidefinite exactly when all roots of `f` in
`R[i]` are real. -/
theorem nonneg_hermiteMatrix_one_iff (f : R[X]) :
    (∀ x, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' x) ↔
      ∀ β ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, β.im = 0 := by
  have hneg : (f.roots.toFinset.filter fun a ↦ (1 : R[X]).eval a < 0) = ∅ :=
    Finset.filter_false_of_mem fun a _ ↦ by simp
  have him : ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
      0 < β.im ∧ aeval β (1 : R[X]) ≠ 0) =
        (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
          0 < β.im :=
    Finset.filter_congr fun β _ ↦ by simp
  rw [QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero, (sigPos_sigNeg_hermiteMatrix f 1).2, hneg,
    him, Finset.card_empty, zero_add, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  -- A root with negative imaginary part has a conjugate root with positive imaginary part.
  refine ⟨fun h β hβ ↦ le_antisymm (not_lt.1 (h (Multiset.mem_toFinset.2 hβ))) ?_,
    fun h β hβ ↦ by simp [h β (Multiset.mem_toFinset.1 hβ)]⟩
  simpa using h (Multiset.mem_toFinset.2 (star_mem_aroots hβ))

/-- **Distinct real roots** (Bochnak–Coste–Roy, Remark 6.2.9, p. 110). Over a real closed field,
Hermite's matrix `Her(f, 1)` is positive definite exactly when `f` has `deg f` distinct roots in
`R`. For `f = 0` and for constants both sides hold: the matrix is empty and there is no root. -/
theorem posDef_hermiteMatrix_one_iff (f : R[X]) :
    (hermiteMatrix f 1).toQuadraticForm'.PosDef ↔ f.roots.toFinset.card = f.natDegree := by
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_hermiteMatrix f 1
  have hdim := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (hermiteMatrix f 1).toQuadraticForm')
  rw [Module.finrank_fin_fun] at hdim
  have hpos' : (f.roots.toFinset.filter fun a ↦ 0 < (1 : R[X]).eval a) = f.roots.toFinset :=
    Finset.filter_true_of_mem fun a _ ↦ by simp
  have hneg' : (f.roots.toFinset.filter fun a ↦ (1 : R[X]).eval a < 0) = ∅ :=
    Finset.filter_false_of_mem fun a _ ↦ by simp
  rw [hpos'] at hpos
  rw [hneg', Finset.card_empty, zero_add] at hneg
  rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, ← Submodule.finrank_eq_zero]
  omega

end Polynomial
