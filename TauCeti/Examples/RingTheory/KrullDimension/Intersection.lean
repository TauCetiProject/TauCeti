/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Intersection

/-!
# Examples of the affine dimension theorem

Two coordinate planes meet in the expected dimension, while parallel lines can miss
each other. The union of the coordinate axes is reducible, but intersecting it with
the diagonal still gives its sharp dimension bound.
-/

open MvPolynomial

namespace TauCeti.Examples.Intersection

variable (k : Type*) [Field k]

/-- In three-space the planes `x = 0` and `y = 0` intersect in a line. Their dimension
sum attains the upper bound given by the dimension of the line plus three. -/
example :
    let A := MvPolynomial (Fin 3) k
    let I : Ideal A := Ideal.span {X 0}
    let J : Ideal A := Ideal.span {X 1}
    (I ⊔ J).IsPrime ∧ ringKrullDim (A ⧸ (I ⊔ J)) = 1 ∧
      ringKrullDim (A ⧸ I) + ringKrullDim (A ⧸ J) = ringKrullDim (A ⧸ (I ⊔ J)) + 3 := by
  intro A I J
  have hcoord (s : Set (Fin 3)) :
      let L := Ideal.span ((X : Fin 3 → A) '' s)
      L.IsPrime ∧ ringKrullDim (A ⧸ L) = ↑(3 - s.ncard) := by
    intro L
    refine ⟨span_X_image_isPrime _, ?_⟩
    have hcard : Nat.card {i // i ∉ s} = 3 - s.ncard := by
      exact (Nat.card_coe_set_eq sᶜ).trans (by rw [Set.ncard_compl, Nat.card_fin])
    rw [(quotientSpanXImageEquiv k s).toRingEquiv.ringKrullDim,
      ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, hcard]
  have hplane (i : Fin 3) :
      let L : Ideal A := Ideal.span {X i}
      L.IsPrime ∧ ringKrullDim (A ⧸ L) = 2 := by
    rw [← Set.image_singleton (f := (X : Fin 3 → A))]
    simpa only [Set.ncard_singleton, Nat.reduceSub, Nat.cast_ofNat] using hcoord {i}
  have hline : (I ⊔ J).IsPrime ∧ ringKrullDim (A ⧸ (I ⊔ J)) = 1 := by
    have he : I ⊔ J = Ideal.span ((X : Fin 3 → A) '' {0, 1}) := by
      rw [Set.image_insert_eq, Set.image_singleton, ← Set.singleton_union, Ideal.span_union]
    rw [he]
    simpa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)] using hcoord {0, 1}
  have : I.radical.IsPrime := Ideal.isPrime_radical (hplane 0).1.isPrimary
  have : J.radical.IsPrime := Ideal.isPrime_radical (hplane 1).1.isPrimary
  have : (I ⊔ J).IsPrime := hline.1
  refine ⟨hline.1, hline.2, le_antisymm ?_ ?_⟩
  · have hp : I ⊔ J ∈ (I ⊔ J).minimalPrimes := by
      simp [Ideal.minimalPrimes_eq_subsingleton_self]
    simpa using ringKrullDim_quotient_add_le_of_mem_minimalPrimes_sup adjoin_range_X hp
  · rw [hline.2, (hplane 0).2, (hplane 1).2]
    norm_num

/-- The parallel lines `x = 0` and `x = 1` in the affine plane are disjoint. -/
example :
    Disjoint (PrimeSpectrum.zeroLocus {(X 0 : MvPolynomial (Fin 2) k)})
      (PrimeSpectrum.zeroLocus {X 0 - 1}) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h := p.asIdeal.sub_mem (hp (Set.mem_singleton _)) (hq (Set.mem_singleton _))
  exact p.isPrime.one_notMem (by simpa using h)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The diagonal cuts `uv = 0` at the origin. This gives the upper bound of one,
and the lower bound for one equation gives equality. -/
example :
    let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 * X 1}
    ringKrullDim (MvPolynomial (Fin 2) k ⧸ I) = 1 := by
  intro I
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin 2) k) :=
    Ideal.isHomogeneous_span_singleton _ ⟨_, (isHomogeneous_X k 0).mul (isHomogeneous_X k 1)⟩
  apply le_antisymm
  · have hdiag (a : Unit → AlgebraicClosure k)
        (ha : a ∘ (fun _ : Fin 2 ↦ ()) ∈ zeroLocus (AlgebraicClosure k) I) : a = 0 := by
      have hz := ha (X 0 * X 1) (Ideal.subset_span (Set.mem_singleton _))
      funext i
      cases i
      simpa [mul_eq_zero] using hz
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa [one_add_one_eq_two] using
      hI.ringKrullDim_quotient_add_le_of_diagonal (fun _ ↦ ()) hdiag
  · have hle : I ≤ idealOfVars (Fin 2) k := by
      rw [← ker_constantCoeff]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (by simp [RingHom.mem_ker])
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes
      (ne_top_of_le_ne_top (isPrime_idealOfVars _ _).ne_top hle)
    let g : Unit → MvPolynomial (Fin 2) k := fun _ ↦ X 0 * X 1
    have hp : P ∈ (Ideal.span (Set.range g)).minimalPrimes := by
      simpa [g, Set.range_const] using hP
    have hd := natCard_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range hp
    refine le_trans ?_ (ringKrullDim_quotient_le_of_le_radical (hP.le.trans Ideal.le_radical))
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa [one_add_one_eq_two] using hd

end TauCeti.Examples.Intersection
