/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.FieldTheory.RealClosure.OddExtension

/-! # Real closed fields are the maximal real fields

A field `R` is real closed exactly when `-1` is not a sum of squares in `R` and `R` has no proper
algebraic extension in which `-1` is not a sum of squares
(`TauCeti.RealClosure.isRealClosed_iff_isSemireal_and_maximal`). This is the definition of real
closed fields used by Artin and Schreier, and by Bochnak–Coste–Roy and Prestel–Delzell; Mathlib's
`IsRealClosed` characterizes real closed fields among semireal fields by squares and roots of
odd-degree polynomials.

For the forward direction (`TauCeti.RealClosure.algebraMap_surjective_of_not_isSquare_neg_one`),
let `L` be an algebraic extension of a real closed field `R` in which `-1` is not a square, for
instance a semireal one. It embeds over `R` into the field `R[i] = QuadraticAlgebra R (-1) 0`,
which is algebraically closed by `TauCeti.RealClosure.isAlgClosed_quadraticAlgebra`. If the image
of some `x` had a nonzero imaginary part `b`, then `x` minus its real part would square to `-b²`,
making `-1` a square in `L`. So every imaginary part vanishes, and the image of `L` lies in `R`.

For the converse (`TauCeti.RealClosure.isRealClosed_of_forall_algebraMap_surjective`), a semireal
field carries a compatible linear order. A nonnegative element `c` which is not a square gives the
proper extension `R(√c) = QuadraticAlgebra R c 0`, ordered compatibly with `R` by
`QuadraticAlgebra.exists_linearOrder`. An irreducible polynomial `q` of odd degree without a root
gives the proper extension `AdjoinRoot q`, ordered compatibly with `R` by
`AdjoinRoot.exists_linearOrder`. Both are therefore semireal, so maximality excludes them.

## Main results

* `TauCeti.RealClosure.algebraMap_surjective_of_not_isSquare_neg_one`: an algebraic extension of
  a real closed field in which `-1` is not a square is the field itself.
* `TauCeti.RealClosure.isRealClosed_of_forall_algebraMap_surjective`: a semireal field without a
  proper semireal finite extension is real closed.
* `TauCeti.RealClosure.isRealClosed_iff_isSemireal_and_maximal`: the Artin–Schreier
  characterization of real closed fields as the maximal real fields.

## References

* E. Artin and O. Schreier, *Algebraische Konstruktion reeller Körper*, Abh. Math. Sem. Univ.
  Hamburg 5 (1927), 85–99.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Theorem 2.11, a ⇔ d.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Definition 1.2.1 and
  Theorem 1.2.2.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Definition 1.2.8 and Theorem 1.2.10.
-/

public section

namespace TauCeti.RealClosure

open Polynomial _root_.QuadraticAlgebra

universe u

variable {R : Type u} [Field R]

/-- An algebraic extension of a real closed field in which `-1` is not a square is the field
itself: the algebra map is surjective. -/
theorem algebraMap_surjective_of_not_isSquare_neg_one [IsRealClosed R] (L : Type*) [Field L]
    [Algebra R L] [Algebra.IsAlgebraic R L] (h : ¬IsSquare (-1 : L)) :
    Function.Surjective (algebraMap R L) := by
  let φ : L →ₐ[R] QuadraticAlgebra R (-1) 0 := IsAlgClosed.lift
  intro x
  set a := (φ x).re
  set b := (φ x).im
  have hφx : φ x = algebraMap R _ a + algebraMap R _ b * ω := by
    simpa only [Algebra.smul_def, mul_one] using (re_smul_add_im_smul (φ x)).symm
  by_cases hb : b = 0
  · refine ⟨a, φ.toRingHom.injective ?_⟩
    simp [hφx, hb]
  · -- `x - a` is sent to `b ω`, whose square is `-b²`.
    have hz : (x - algebraMap R L a) * (x - algebraMap R L a) = -algebraMap R L b ^ 2 := by
      apply φ.toRingHom.injective
      have hω : (ω : QuadraticAlgebra R (-1) 0) * ω = -1 := by
        rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, map_neg, map_one]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_neg, map_pow,
        AlgHom.commutes, hφx]
      linear_combination (algebraMap R (QuadraticAlgebra R (-1) 0) b) ^ 2 * hω
    have hb' : algebraMap R L b ≠ 0 := (_root_.map_ne_zero _).mpr hb
    have hneg : (-1 : L) = (x - algebraMap R L a) / algebraMap R L b *
        ((x - algebraMap R L a) / algebraMap R L b) := by
      rw [div_mul_div_comm, hz]
      field_simp
    exact (h ⟨_, hneg⟩).elim

/-- A field in which `-1` is not a sum of squares, and which has no proper finite extension (in its
own universe) in which `-1` is not a sum of squares, is real closed. -/
theorem isRealClosed_of_forall_algebraMap_surjective [IsSemireal R]
    (h : ∀ (L : Type u) [Field L] [Algebra R L] [FiniteDimensional R L] [IsSemireal L],
      Function.Surjective (algebraMap R L)) :
    IsRealClosed R := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  refine IsRealClosed.of_linearOrderedField (fun {c} hc => ?_) (fun {f} hf => ?_)
  · -- A nonnegative nonsquare `c` would give the proper ordered extension `R(√c)`.
    by_contra hsq
    have : Fact (¬IsSquare c) := ⟨hsq⟩
    obtain ⟨o', ho', -⟩ := QuadraticAlgebra.exists_linearOrder (K := R) hc
    exact QuadraticAlgebra.omega_notMem_range_algebraMap c 0
      (h (QuadraticAlgebra R c 0) ω)
  · -- An odd-degree irreducible factor `q` of `f` has a root in the ordered extension
    -- `AdjoinRoot q`, which maximality brings back to `R`.
    obtain ⟨q, hq, hqodd, hqf⟩ := exists_irreducible_factor_of_odd_natDegree hf
    have : Fact (Irreducible q) := ⟨hq⟩
    obtain ⟨o', ho', -⟩ := AdjoinRoot.exists_linearOrder q hqodd
    have : Module.Finite R (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
    obtain ⟨r, hr⟩ := h (AdjoinRoot q) (AdjoinRoot.root q)
    refine ⟨r, IsRoot.dvd (isRoot_of_aeval_algebraMap_eq_zero (S := AdjoinRoot q) ?_) hqf⟩
    rw [hr, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- **Artin–Schreier.** A field `R` is real closed if and only if `-1` is not a sum of squares in
`R` and every algebraic extension of `R` in which `-1` is not a sum of squares is `R` itself, that
is, `R` is a maximal real field. The extensions range over fields in the universe of `R`. -/
theorem isRealClosed_iff_isSemireal_and_maximal :
    IsRealClosed R ↔ IsSemireal R ∧
      ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → IsSemireal L →
        Function.Surjective (algebraMap R L) :=
  ⟨fun _ => ⟨inferInstance, fun L _ _ _ _ => algebraMap_surjective_of_not_isSquare_neg_one L
      fun ⟨r, hr⟩ => IsSemireal.not_isSumSq_neg_one L (hr ▸ IsSumSq.mul_self r)⟩,
    fun ⟨_, h⟩ => isRealClosed_of_forall_algebraMap_surjective fun L _ _ _ _ =>
      h L (Algebra.IsAlgebraic.of_finite R L) ‹_›⟩

end TauCeti.RealClosure
