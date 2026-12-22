/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Defs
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

Choose finitely many homogeneous generators. On a standard chart, multiply each generator
by a power of the nonvanishing coordinate to reach the chosen degree. Primality then
recovers the original generator. Over a field in finitely many variables, the resulting
finite-dimensional space of equations can be used to detect projective transformations
preserving a projective variety. These equations form the submodule
`ProjectiveSpectrum.vanishingForms` of the forms of that degree.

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
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hI
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp (hS ▸ hfg)
  simp only [Ideal.submodule_span_eq] at hspan
  have hhom : ∀ f ∈ s, ∃ d, f.IsHomogeneous d := by
    intro f hf
    obtain ⟨g, _, rfl⟩ := hs hf
    exact g.property
  choose d hd using hhom
  refine ⟨Finset.univ.sup fun f : s ↦ d f f.property, fun n hn x ↦ ⟨?_, ?_⟩⟩
  · exact fun h f hf _ ↦ h hf
  · intro h
    rw [hS, hspan, Ideal.span_le]
    intro f hf
    have hdn : d f hf ≤ n :=
      (Finset.le_sup (f := fun g : s ↦ d g g.property) (Finset.mem_univ ⟨f, hf⟩)).trans hn
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((AlgebraicGeometry.Proj.iSup_basicOpen_eq_top (homogeneousSubmodule σ R) X
        (irrelevant_eq_span_X σ R).le).ge (TopologicalSpace.Opens.mem_top x))
    have hfI : f ∈ I := by
      rw [hS, hspan]
      exact Ideal.subset_span hf
    have hmul := h (X i ^ (n - d f hf) * f) (I.mul_mem_left _ hfI)
      (by simpa only [one_mul, Nat.sub_add_cancel hdn] using
        (isHomogeneous_X R i).pow (n - d f hf) |>.mul (hd f hf))
    exact (x.isPrime.mem_or_mem hmul).resolve_left fun hp ↦
      hi (x.isPrime.mem_of_pow_mem _ hp)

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

namespace ProjectiveSpectrum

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

end ProjectiveSpectrum
