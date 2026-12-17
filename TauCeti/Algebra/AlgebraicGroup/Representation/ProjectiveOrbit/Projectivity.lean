/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

/-!
# Proper homogeneous quotients are projective

A scheme representing the fppf quotient of a reduced affine group of finite type by a closed
subgroup over an algebraically closed field is projective if and only if it is proper.
The quotient has a realization as a locally closed orbit in a projective space. Properness
makes this immersion closed, giving a projective embedding of every representing scheme.
The subgroup need not be reduced or smooth.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace CommHopfAlgCat

open TauCeti TauCeti.Comodule

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k H] [IsReduced H] (I : HopfIdeal k H)
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf (X.asOver (Spec (.of k))))

include H I e

/-- A proper scheme representing a homogeneous quotient of a reduced finite-type affine group
over an algebraically closed field is projective. This holds for non-smooth closed subgroups
as well: it is the properness of the quotient that makes its orbit immersion closed. -/
theorem isProjectiveOver_of_isProper_of_fppfHomogeneousQuotient_iso
    [IsProper (X ↘ Spec (.of k))] : X.IsProjectiveOver k := by
  have hX : IsProper (X ↘ Spec (.of k)) := inferInstance
  obtain ⟨M, _, _, _, _, m, hm, ⟨e'⟩⟩ :=
    TauCeti.HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints I
  let φ := representedQuotientIso H I e
    (e' ≪≫ eqToIso (projectiveOrbitPointsSheaf_eq m hm))
  have : IsIso φ.hom.left := inferInstance
  have : IsProper (projectiveOrbitToSpec (H := H) m hm) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsProper φ.hom.left _).mp
    -- Give the triangle identity its scheme-level type, removing the Over.mk projection.
    rw [show φ.hom.left ≫ projectiveOrbitToSpec (H := H) m hm = X ↘ Spec (.of k)
      from Over.w φ.hom]
    exact hX
  have := isClosedImmersion_projectiveOrbitι_of_isProper (H := H) m hm
  let f := φ.hom.left ≫ projectiveOrbitι (H := H) m hm
  have hf : IsClosedImmersion f := inferInstance
  have hfOver : f.IsOver (Spec (.of k)) := by
    constructor
    rw [SymmetricAlgebra.over_eq_projToSpec, Category.assoc,
      ← projectiveOrbitToSpec_def]
    exact Over.w φ.hom
  exact ⟨⟨Module.Dual k M, inferInstance, inferInstance, inferInstance, f, hf, hfOver⟩⟩

/-- For a scheme representing a homogeneous quotient of a reduced finite-type affine group
over an algebraically closed field, projectivity and properness are equivalent. -/
theorem isProjectiveOver_iff_isProper_of_fppfHomogeneousQuotient_iso :
    X.IsProjectiveOver k ↔ IsProper (X ↘ Spec (.of k)) := by
  constructor
  · intro h
    exact h.isProper
  · intro h
    exact isProjectiveOver_of_isProper_of_fppfHomogeneousQuotient_iso H I e

end CommHopfAlgCat
