/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.AffineBase
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Finite nonsmooth loci on generically smooth curves

On a Noetherian integral scheme of dimension at most one over a base ring (typically a field),
formal smoothness of the function field makes the nonsmooth locus a proper closed subset, hence
a finite set of closed points. Automorphisms over the base preserve this set. In particular
every nonsmooth point has a finite orbit, including on regular curves over imperfect fields
whose nonsmooth locus need not be empty.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 3, p. 5.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [TopologicalSpace.NoetherianSpace X]
  [LocallyOfFinitePresentation (X ↘ Spec (.of k))]
  [Algebra.FormallySmooth k X.functionField]

/-- A generically smooth Noetherian integral curve has only finitely many nonsmooth points.
Neither properness nor regularity of the curve is needed. -/
theorem finite_compl_smoothLocus_of_formallySmooth_functionField
    (hdim : topologicalKrullDim X ≤ 1) :
    (((X ↘ Spec (.of k)).smoothLocus : Set X)ᶜ).Finite := by
  exact finite_of_isClosed_of_genericPoint_notMem hdim
    (X ↘ Spec (.of k)).smoothLocus.isOpen.isClosed_compl
    (not_not.mpr genericPoint_mem_smoothLocus_of_formallySmooth_functionField)

/-- On a generically smooth Noetherian integral curve, the images of a nonsmooth point under
all automorphisms over the base form a finite set. -/
theorem finite_setOf_exists_iso_of_notMem_smoothLocus
    (hdim : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ∉ (X ↘ Spec (.of k)).smoothLocus) :
    {y : X | ∃ e : X ≅ X, e.hom ≫ (X ↘ Spec (.of k)) = (X ↘ Spec (.of k)) ∧
      e.hom x = y}.Finite := by
  refine (finite_compl_smoothLocus_of_formallySmooth_functionField (k := k) hdim).subset ?_
  rintro _ ⟨e, he, rfl⟩ hsm
  have hpre : x ∈ e.hom ⁻¹ᵁ (X ↘ Spec (.of k)).smoothLocus := e.hom.mem_preimage.mpr hsm
  exact hx (by simpa only [Hom.preimage_smoothLocus_eq, he] using hpre)

end TauCeti.AlgebraicGeometry.Scheme
