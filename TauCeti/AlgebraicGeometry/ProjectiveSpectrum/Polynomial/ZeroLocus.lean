/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Relations

/-!
# Projective points of tuples and their homogeneous equations

A nonzero tuple over a semiring without zero divisors gives a projective point.
The vanishing ideal of a family of these points is the ideal of homogeneous
relations of the coordinate functions, even for an infinite family.

For a nonzero tuple the homogeneous relations form a relevant prime. The kernel
formula `HomogeneousIdeal.ker_projι` identifies the closed subscheme of the
quotient with the reduced zero locus of this prime.
`isIntegral_subscheme_ker_projι_homogeneousRelations` gives its integrality.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {σ T : Type*}

section

variable (R : Type*) [CommRing R] {A : Type*} [CommSemiring A] [Algebra R A]
  [Nontrivial A] [NoZeroDivisors A]

/-- The projective point of a nonzero coordinate family in a semiring without zero divisors,
viewed over the coefficient ring. -/
noncomputable def projectivePoint (v : σ → A) (hv : v ≠ 0) :
    ProjectiveSpectrum (homogeneousSubmodule σ R) :=
  ⟨homogeneousRelations R v, inferInstance, not_irrelevant_le_homogeneousRelations hv⟩

@[simp]
theorem projectivePoint_asHomogeneousIdeal (v : σ → A) (hv : v ≠ 0) :
    (projectivePoint R v hv).asHomogeneousIdeal = homogeneousRelations R v := (rfl)

/-- The equations of a family of projective points are the homogeneous
relations of the coordinate functions, including for an infinite family. -/
theorem vanishingIdeal_range_projectivePoint (v : T → σ → A) (hv : ∀ t, v t ≠ 0) :
    vanishingIdeal (Set.range fun t ↦ projectivePoint R (v t) (hv t)) =
      homogeneousRelations R (fun i t ↦ v t i) := by
  ext p
  rw [HomogeneousIdeal.mem_iff, mem_vanishingIdeal, Set.forall_mem_range]
  simp only [projectivePoint_asHomogeneousIdeal, ← HomogeneousIdeal.mem_iff,
    mem_homogeneousRelations_iff]
  rw [forall_comm]
  apply forall_congr'
  intro n
  have he (t : T) : aeval (fun i t ↦ v t i) (homogeneousComponent n p) t =
      aeval (v t) (homogeneousComponent n p) :=
    comp_aeval_apply _ (Pi.evalAlgHom R (fun _ : T ↦ A) t) _
  constructor
  · intro h
    funext t
    exact (he t).trans (h t)
  · intro h t
    exact (he t).symm.trans (congrFun h t)

end

variable (σ K : Type u) [CommRing K]

/-- A nonzero tuple in a semiring without zero divisors defines an integral projective
subscheme by its homogeneous relations. -/
theorem isIntegral_subscheme_ker_projι_homogeneousRelations {A : Type*}
    [CommSemiring A] [Algebra K A] [NoZeroDivisors A] {B : σ → A} (hB : B ≠ 0) :
    _root_.AlgebraicGeometry.IsIntegral (homogeneousRelations K B).projι.ker.subscheme := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hB
  have : Nontrivial A := ⟨B i, 0, hi⟩
  rw [HomogeneousIdeal.ker_projι]
  exact isIntegral_subscheme_projectiveVanishingIdeal _ _
    (not_irrelevant_le_homogeneousRelations hB)

end TauCeti.MvPolynomial
