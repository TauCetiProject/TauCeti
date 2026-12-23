/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# The category of perfect rings of characteristic `p`

Let `p` be a prime. The perfect rings in which `p = 0` form a full subcategory
`TauCeti.isPerfectFpAlgebra p` of commutative rings, which is closed under pushouts because the
tensor product of perfect rings is perfect. The zero ring is included.

## Main declarations

* `TauCeti.isPerfectFpAlgebra p`: the perfect commutative rings in which `p = 0`, including the zero
  ring.
* `TauCeti.isPerfectFpAlgebra.tensorProduct`, `TauCeti.isPerfectFpAlgebra.of_isPushout`: such rings
  are closed under tensor products and pushouts.
* `TauCeti.isPerfectFpAlgebra.of_isLocalization`: they are closed under localization.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace TauCeti

variable (p : ℕ)

/-- The perfect commutative rings in which `p = 0`, that is, `p = 0` and `x ↦ x ^ p` is
bijective. The zero ring is included. -/
def isPerfectFpAlgebra : ObjectProperty CommRingCat.{u} :=
  fun A ↦ PerfectRing A p ∧ (p : A) = 0

variable {p}

/-- Unfolds `TauCeti.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {A : CommRingCat.{u}} :
    isPerfectFpAlgebra p A ↔ PerfectRing A p ∧ (p : A) = 0 :=
  Iff.rfl

/-- The tensor product of two perfect algebras over a perfect ring, with `p = 0`, is perfect. -/
theorem isPerfectFpAlgebra.tensorProduct [Fact p.Prime] {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] (hA : isPerfectFpAlgebra p (.of A))
    (hB : isPerfectFpAlgebra p (.of B)) (hC : isPerfectFpAlgebra p (.of C)) :
    isPerfectFpAlgebra p (.of (B ⊗[A] C)) := by
  have h0 : (p : B ⊗[A] C) = 0 := by
    rw [← map_natCast (algebraMap A (B ⊗[A] C)), show (p : A) = 0 from hA.2, map_zero]
  refine ⟨?_, h0⟩
  rcases subsingleton_or_nontrivial (B ⊗[A] C) with h | h
  · exact ⟨fun _ _ _ ↦ h.elim _ _, fun x ↦ ⟨x, h.elim _ _⟩⟩
  -- `A` maps to the nontrivial ring `B ⊗[A] C`, so it has characteristic `p`.
  have := (algebraMap A (B ⊗[A] C)).domain_nontrivial
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA.2
  have : PerfectRing A p := hA.1
  have : PerfectRing B p := hB.1
  have : PerfectRing C p := hC.1
  exact Algebra.TensorProduct.perfectRing p

/-- A localization of a perfect ring with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.of_isLocalization [Fact p.Prime] {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (hA : isPerfectFpAlgebra p (.of A)) : isPerfectFpAlgebra p (.of B) := by
  have h0 : (p : B) = 0 := by
    rw [← map_natCast (algebraMap A B), show (p : A) = 0 from hA.2, map_zero]
  refine ⟨?_, h0⟩
  rcases subsingleton_or_nontrivial A with h | h
  · have := (algebraMap A B).codomain_trivial
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA.2
  have : PerfectRing A p := hA.1
  exact IsLocalization.perfectRing p M B

instance : (isPerfectFpAlgebra.{u} p).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    have := h.1
    exact ⟨e.commRingCatIsoToRingEquiv.toMulEquiv.perfectRing p,
      by rw [← map_natCast e.hom.hom, h.2, map_zero]⟩

/-- A pushout of perfect rings with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.of_isPushout [Fact p.Prime] {A B C P : CommRingCat.{u}} {f : A ⟶ B}
    {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hA : isPerfectFpAlgebra p A) (hB : isPerfectFpAlgebra p B) (hC : isPerfectFpAlgebra p C) :
    isPerfectFpAlgebra p P := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  exact (isPerfectFpAlgebra p).prop_of_iso
    ((CommRingCat.isPushout_tensorProduct A B C).isoIsPushout _ _ h) (hA.tensorProduct hB hC)

instance [Fact p.Prime] : (isPerfectFpAlgebra.{u} p).IsClosedUnderColimitsOfShape WalkingSpan := by
  refine ⟨fun _ ⟨h⟩ ↦ ?_⟩
  exact .of_isPushout (.of_isColimit_cocone h.isColimit) (h.prop_diag_obj _) (h.prop_diag_obj _)
    (h.prop_diag_obj _)

end TauCeti
