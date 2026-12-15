/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.RingTheory.MvPolynomial.HomogeneousRelations
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# The closed subscheme of a homogeneous quotient

A surjective graded map has projective image the zero locus of its kernel. If the
homogeneous coordinate ring of a quotient is reduced, this identifies the ideal
sheaf of its projective embedding with the vanishing ideal of that closed set.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum

universe u

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ T : Type*}

section

variable (R : Type*) [CommRing R] {A : Type*} [CommSemiring A] [Algebra R A]
  [Nontrivial A] [NoZeroDivisors A]

/-- The projective point of a nonzero coordinate family in a semiring without zero divisors,
viewed over the coefficient ring. -/
noncomputable def projectivePoint (v : σ → A) (hv : v ≠ 0) :
    ProjectiveSpectrum (homogeneousSubmodule σ R) :=
  ⟨homogeneousRelations R v, inferInstance, irrelevant_not_le_homogeneousRelations hv⟩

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

/-- The projective zero locus of the equations in a polynomial ideal. -/
noncomputable abbrev projectiveZeroLocus (I : Ideal (MvPolynomial σ K)) :
    TopologicalSpace.Closeds (Proj (homogeneousSubmodule σ K)) :=
  ⟨zeroLocus (homogeneousSubmodule σ K) I, isClosed_zeroLocus _ _⟩

/-- The reduced ideal sheaf on the projective zero locus. -/
noncomputable abbrev projectiveVanishingIdeal (I : Ideal (MvPolynomial σ K)) :
    (Proj (homogeneousSubmodule σ K)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (projectiveZeroLocus σ K I)

open HomogeneousIdeal
variable (I : HomogeneousIdeal (homogeneousSubmodule σ K))

/-- The projective zero locus of a relevant homogeneous prime is irreducible. -/
theorem isIrreducible_zeroLocus_of_isPrime (σ K : Type*) [CommRing K]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) [I.toIdeal.IsPrime]
    (hI : ¬ irrelevant (homogeneousSubmodule σ K) ≤ I) :
    IsIrreducible (zeroLocus (homogeneousSubmodule σ K) I.toIdeal) := by
  let x : ProjectiveSpectrum (homogeneousSubmodule σ K) := ⟨I, inferInstance, hI⟩
  have hc := (isIrreducible_singleton (x := x)).closure
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton] at hc
  exact hc

/-- The projective zero locus of a relevant homogeneous prime is integral
with its reduced structure. -/
theorem isIntegral_subscheme_projectiveVanishingIdeal [I.toIdeal.IsPrime]
    (hI : ¬ irrelevant (homogeneousSubmodule σ K) ≤ I) :
    AlgebraicGeometry.IsIntegral (projectiveVanishingIdeal σ K I.toIdeal).subscheme :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal
    (isIrreducible_zeroLocus_of_isPrime σ K I hI)

/-- The quotient homomorphism as a graded map. -/
noncomputable def polyQuotientMap :
    homogeneousSubmodule σ K →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem h := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ h

@[simp]
theorem polyQuotientMap_apply (p : MvPolynomial σ K) :
    polyQuotientMap σ K I p = Ideal.Quotient.mk I.toIdeal p := (rfl)

/-- The projective embedding of the homogeneous quotient. -/
noncomputable def polyQuotientι :
    Proj I.quotientGrading ⟶ Proj (homogeneousSubmodule σ K) :=
  Proj.map (polyQuotientMap σ K I)
    (irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective)

instance : IsClosedImmersion (polyQuotientι σ K I) :=
  Proj.isClosedImmersion_map _ _ Ideal.Quotient.mk_surjective

/-- For a reduced homogeneous quotient, the vanishing ideal of its zero locus
is the kernel of the quotient embedding. -/
theorem ker_polyQuotientι [_root_.IsReduced (MvPolynomial σ K ⧸ I.toIdeal)] :
    (polyQuotientι σ K I).ker = projectiveVanishingIdeal σ K I.toIdeal := by
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine congrArg _ (TopologicalSpace.Closeds.ext ?_)
  simp only [TopologicalSpace.Closeds.coe_closure, projectiveZeroLocus]
  rw [(polyQuotientι σ K I).isClosedEmbedding.isClosed_range.closure_eq, polyQuotientι,
    Proj.range_map_of_surjective (polyQuotientMap σ K I) Ideal.Quotient.mk_surjective]
  exact congrArg (fun J : Ideal (MvPolynomial σ K) ↦
    zeroLocus (homogeneousSubmodule σ K) (J : Set _)) (Ideal.mk_ker (I := I.toIdeal))

/-- A nonzero tuple in a semiring without zero divisors defines an integral projective
subscheme by its homogeneous relations. -/
theorem isIntegral_subscheme_homogeneousRelations {A : Type*} [CommSemiring A] [Algebra K A]
    [NoZeroDivisors A] {B : σ → A} (hB : B ≠ 0) :
    AlgebraicGeometry.IsIntegral (polyQuotientι σ K (homogeneousRelations K B)).ker.subscheme := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hB
  have : Nontrivial A := ⟨B i, 0, hi⟩
  rw [ker_polyQuotientι]
  exact isIntegral_subscheme_projectiveVanishingIdeal _ _ _
    (irrelevant_not_le_homogeneousRelations hB)

end MvPolynomial
