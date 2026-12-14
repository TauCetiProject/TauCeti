/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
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

namespace AlgebraicGeometry.Proj

open HomogeneousIdeal
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The projective image of a graded surjection is cut out by its kernel. -/
theorem range_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hs : Function.Surjective f) :
    Set.range (Proj.map f (irrelevant_le_map_of_surjective f hs)) =
      zeroLocus 𝒜 (RingHom.ker f.toRingHom) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ p hp
    change f.toRingHom p ∈ (show ProjectiveSpectrum ℬ from y).asHomogeneousIdeal.toIdeal
    rw [RingHom.mem_ker.mp hp]
    exact Ideal.zero_mem _
  · intro hx
    let x' : ProjectiveSpectrum 𝒜 := x
    have hle : RingHom.ker f.toRingHom ≤ x'.asHomogeneousIdeal.toIdeal := hx
    have he := (Ideal.comap_map_of_surjective f.toRingHom hs x'.asHomogeneousIdeal.toIdeal).trans
      (sup_eq_left.mpr hle)
    have := x'.isPrime
    have hprime := Ideal.map_isPrime_of_surjective hs hle
    have hn : ¬ irrelevant ℬ ≤ x'.asHomogeneousIdeal.map f := by
      intro h
      obtain ⟨i, hi, s, hs, hsx⟩ := x'.exists_le_mem_notMem 1
      refine hsx ?_
      rw [← HomogeneousIdeal.mem_iff, ← he]
      exact h (mem_irrelevant_of_mem ℬ (by omega : 0 < i) (Graded.map_mem f hs))
    refine ⟨⟨x'.asHomogeneousIdeal.map f, hprime, hn⟩, ?_⟩
    exact ProjectiveSpectrum.ext (HomogeneousIdeal.ext he)

end AlgebraicGeometry.Proj

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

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

/-- The projective zero locus of a relevant homogeneous prime is integral
with its reduced structure. The prime itself defines a generic point. -/
theorem isIntegral_subscheme_projectiveVanishingIdeal [I.toIdeal.IsPrime]
    (hI : ¬ irrelevant (homogeneousSubmodule σ K) ≤ I) :
    AlgebraicGeometry.IsIntegral (projectiveVanishingIdeal σ K I.toIdeal).subscheme := by
  let x : ProjectiveSpectrum (homogeneousSubmodule σ K) := ⟨I, inferInstance, hI⟩
  have hc := (isIrreducible_singleton (x := x)).closure
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton] at hc
  exact Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hc

/-- The quotient homomorphism as a graded map. -/
noncomputable def polyQuotientMap :
    homogeneousSubmodule σ K →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem h := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ h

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
  change closure (Set.range (polyQuotientι σ K I)) = zeroLocus _ I.toIdeal
  rw [(polyQuotientι σ K I).isClosedEmbedding.isClosed_range.closure_eq, polyQuotientι,
    Proj.range_map_of_surjective (polyQuotientMap σ K I) Ideal.Quotient.mk_surjective]
  exact congrArg (fun J : Ideal (MvPolynomial σ K) ↦
    zeroLocus (homogeneousSubmodule σ K) (J : Set _)) (Ideal.mk_ker (I := I.toIdeal))

end MvPolynomial
