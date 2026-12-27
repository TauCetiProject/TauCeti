/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Mathlib.Basic.Finite.Sum
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Transfer

/-! # The Artin–Lang homomorphism theorem

A finite family of elements of a finitely generated algebra over an ordered real closed
field has the same signs at some point over the base field as at a point over an ordered
field extension. In particular, elements positive at an ordering of the fraction field
of a finitely generated domain are positive at some point over the base field.

Relations in a polynomial presentation and signs of lifts of the chosen elements form
one finite system of polynomial sign conditions. The transfer theorem
`TauCeti.exists_sign_eval_map_iff` descends a solution of that system to the base field.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, §4.1.
-/

public section

open MvPolynomial SignType

/-- A point of a finitely generated algebra over a real closed field, valued in an ordered
field extension, has the same signs on a finite family as some point over the base field. -/
theorem AlgHom.exists_sign_eq {R A K ι : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra R K] [_root_.Finite ι]
    (x : A →ₐ[R] K) (a : ι → A) :
    ∃ y : A →ₐ[R] R, ∀ i, sign (y (a i)) = sign (x (a i)) := by
  classical
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A)
  obtain ⟨s, hs⟩ := (RingHom.ker π.toRingHom).fg_of_isNoetherianRing
  choose p hp using fun i => hπ (a i)
  -- A single sign condition combines zero on the kernel generators and the signs on the lifts.
  let q : s ⊕ ι → MvPolynomial (Fin n) R := Sum.elim Subtype.val p
  let signs : s ⊕ ι → SignType := Sum.elim (fun _ => 0) fun i => sign (x (a i))
  have hq : (fun j => sign (x (π (q j)))) = signs := by
    funext j
    cases j with
    | inl z =>
        have hz : π z = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span z.property)
        simp [q, signs, hz]
    | inr i => simp [q, signs, hp]
  obtain ⟨b, hb⟩ := (TauCeti.exists_sign_eval_map_iff (algebraMap R K) q
    (fun t => t = signs)).mp ⟨x.comp π ∘ X, by
      simpa only [← eval₂_eq_eval_map, ← aeval_def, ← aeval_unique (x.comp π),
        AlgHom.comp_apply] using hq⟩
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval b).toRingHom := by
    rw [← hs, Ideal.span_le]
    intro z hz
    exact RingHom.mem_ker.mpr (sign_eq_zero_iff.mp
      (by simpa [q, signs, aeval_eq_eval] using congrFun hb (Sum.inl ⟨z, hz⟩)))
  refine ⟨π.liftOfSurjective hπ (aeval b) hker, fun i => ?_⟩
  rw [← hp i, AlgHom.liftOfSurjective_apply, hp i]
  simpa [q, signs, aeval_eq_eval] using congrFun hb (Sum.inr i)

/-- **Artin–Lang homomorphism theorem.** If the images of a finite family under a point into
a field are strictly positive in a prescribed ordering of that field, then the family is
strictly positive at some point over the real closed base field. For a finitely generated
domain, the point into the field can be the inclusion into its fraction field. -/
theorem TauCeti.OrderingSpace.exists_algHom_pos {R A K ι : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Field K] [Algebra R K] [Finite ι]
    (P : TauCeti.OrderingSpace K) (x : A →ₐ[R] K) (a : ι → A)
    (ha : ∀ i, x (a i) ∈ P.cone ∧ x (a i) ≠ 0) :
    ∃ y : A →ₐ[R] R, ∀ i, 0 < y (a i) := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  obtain ⟨y, hy⟩ := x.exists_sign_eq a
  refine ⟨y, fun i => _root_.sign_eq_one_iff.mp ((hy i).trans (sign_pos ?_))⟩
  exact lt_of_le_of_ne (P.linearOrder_nonneg_iff.mpr (ha i).1)
    (ha i).2.symm
