/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Projective equations in a single degree

For a finitely generated homogeneous ideal in a polynomial ring, its forms of any
sufficiently large single degree define its entire projective zero locus. In particular,
every closed subset of polynomial projective space over a Noetherian ring in finitely many
variables has this description. The degree bound is uniform over all points, including
nonclosed points.

Choose finitely many homogeneous generators. For each coordinate, multiply each generator by a
power of that coordinate to reach the chosen degree. Containment can therefore be checked in
that degree whenever the target ideal allows cancellation of those powers. Relevant homogeneous
primes give the zero locus criterion; contractions of ideals in coordinate localizations give
the scheme-theoretic criterion in `Equations/Recovery.lean`. Over a field in finitely many
variables, the resulting
finite-dimensional space of equations can be used to detect projective transformations
preserving a projective variety. These equations form the submodule
`Set.vanishingForms` of the forms of that degree.

This is the fixed-degree equations step in M. Rosenlicht, *Automorphisms of function
fields*, Trans. Amer. Math. Soc. 79 (1955), Section 2, second lemma.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal

variable {R σ : Type*} [CommRing R]

/-- A finitely generated homogeneous ideal is contained in a relevant homogeneous prime exactly
when all its forms of one sufficiently large degree are contained in that prime. The same
bound works for every prime and every larger degree. -/
theorem exists_forall_le_iff_homogeneous_mem (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (hfg : I.FG) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : ProjectiveSpectrum (homogeneousSubmodule σ R),
      I ≤ x.asHomogeneousIdeal.toIdeal ↔
        ∀ f ∈ I, f.IsHomogeneous n → f ∈ x.asHomogeneousIdeal := by
  obtain ⟨N, hN⟩ := I.exists_forall_le_iff_homogeneous_mem_of_coordinate_power hI hfg
  refine ⟨N, fun n hn x ↦ ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((AlgebraicGeometry.Proj.iSup_basicOpen_eq_top (homogeneousSubmodule σ R) X
      (irrelevant_eq_span_X σ R).le).ge (TopologicalSpace.Opens.mem_top x))
  exact hN n hn i x.asHomogeneousIdeal.toIdeal fun k f hf ↦
    (x.isPrime.mem_or_mem hf).resolve_left fun hp ↦ hi (x.isPrime.mem_of_pow_mem k hp)

/-- In all sufficiently large degrees, the forms of that degree in a finitely generated
homogeneous ideal cut out exactly its projective zero locus. No radicality or saturation
assumption is needed. -/
theorem exists_forall_projectiveSpectrum_zeroLocus_setOf_isHomogeneous_eq
    (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (hfg : I.FG) :
    ∃ N : ℕ, ∀ n ≥ N,
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R)
          {f ∈ I | f.IsHomogeneous n} =
        ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R) I := by
  obtain ⟨N, hN⟩ := I.exists_forall_le_iff_homogeneous_mem hI hfg
  refine ⟨N, fun n hn ↦ Set.ext fun x ↦ ?_⟩
  simp only [ProjectiveSpectrum.mem_zeroLocus, Set.subset_def, Set.mem_ofPred_eq,
    and_imp]
  exact (hN n hn x).symm

end Ideal

/-- Every closed subset of polynomial projective space over a Noetherian ring in finitely many
variables is cut out by the forms of any sufficiently large single degree in its vanishing ideal. -/
theorem IsClosed.exists_forall_projectiveSpectrum_zeroLocus_eq {R σ : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite σ]
    {Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))} (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ n ≥ N,
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R)
        {f ∈ ProjectiveSpectrum.vanishingIdeal Z | f.IsHomogeneous n} = Z := by
  let I := ProjectiveSpectrum.vanishingIdeal Z
  obtain ⟨N, hN⟩ := I.toIdeal.exists_forall_projectiveSpectrum_zeroLocus_setOf_isHomogeneous_eq
    I.isHomogeneous (IsNoetherian.noetherian I.toIdeal)
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  exact (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure _ Z).trans hZ.closure_eq

namespace Set

open ProjectiveSpectrum

variable {R σ : Type*} [CommRing R]

/-- The submodule of degree-`n` forms vanishing on a subset of polynomial projective space. -/
noncomputable def vanishingForms (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ) :
    Submodule R (homogeneousSubmodule σ R n) :=
  ((vanishingIdeal Z).toIdeal.restrictScalars R).submoduleOf (homogeneousSubmodule σ R n)

/-- A form belongs to the equation submodule exactly when it vanishes at every point. -/
@[simp]
theorem mem_vanishingForms (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R)))
    (n : ℕ) (p : homogeneousSubmodule σ R n) :
    p ∈ vanishingForms Z n ↔ (p : MvPolynomial σ R) ∈ vanishingIdeal Z := (Iff.rfl)

/-- The underlying polynomials of the equation submodule are precisely the homogeneous
polynomials of the specified degree in the vanishing ideal. -/
theorem image_subtype_vanishingForms
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ) :
    Subtype.val '' (vanishingForms Z n : Set (homogeneousSubmodule σ R n)) =
      {p ∈ vanishingIdeal Z | p.IsHomogeneous n} := by
  have h := congrArg ((↑) : Submodule R (MvPolynomial σ R) → Set (MvPolynomial σ R))
    (Submodule.map_subtype_submoduleOf
      ((vanishingIdeal Z).toIdeal.restrictScalars R) (homogeneousSubmodule σ R n))
  rw [Submodule.map_coe, Submodule.coe_inf] at h
  exact h

end Set
