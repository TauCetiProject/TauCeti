/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Wakamatsu
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Special minimal approximations of finitely generated modules

Over a left Artinian ring, including an Artin algebra, a contravariantly finite resolving
subcategory provides a minimal right approximation of every finitely generated module. This
approximation is an epimorphism, and its kernel lies in the positive right Ext orthogonal of the
subcategory. The dual result gives a monomorphic minimal left approximation whose cokernel lies
in the positive left Ext orthogonal of a covariantly finite coresolving subcategory.

The statements work in any universe in which `Ext` is available. `HasExt.standard` always
supplies such a universe. For an Artin algebra, `IsArtinianRing.of_finite` supplies the left
Artinian ring hypothesis from the base ring.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Sections 1 and 3.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v w

variable {A : Type u} [Ring A] [IsArtinianRing A] [HasExt.{w} (FGModuleCat.{v} A)]
  (P : ObjectProperty (FGModuleCat.{v} A))

/-- A contravariantly finite resolving subcategory admits a minimal right approximation with
short exact kernel sequence and kernel in its positive right Ext orthogonal. -/
theorem exists_isRightApproximation_isRightMinimal_positiveExtRightOrthogonal [P.IsARResolving]
    (hP : P.IsContravariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : X ⟶ M),
      P.IsRightApproximation f ∧ IsRightMinimal f ∧
        (ShortComplex.kernelSequence f).ShortExact ∧
        P.positiveExtRightOrthogonal.{w} (kernel f) := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isContravariantlyFinite_iff.mp hP M
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isRightApproximation_isRightMinimal hf (isFiniteLength_of_finite A X)
  exact ⟨Y, r.i ≫ f, ha, hm, ha.shortExact_kernel_and_positiveExtRightOrthogonal hm⟩

/-- A covariantly finite coresolving subcategory admits a minimal left approximation with
short exact cokernel sequence and cokernel in its positive left Ext orthogonal. -/
theorem exists_isLeftApproximation_isLeftMinimal_positiveExtLeftOrthogonal [P.IsARCoresolving]
    (hP : P.IsCovariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : M ⟶ X),
      P.IsLeftApproximation f ∧ IsLeftMinimal f ∧
        (ShortComplex.cokernelSequence f).ShortExact ∧
        P.positiveExtLeftOrthogonal.{w} (cokernel f) := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isCovariantlyFinite_iff.mp hP M
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isLeftApproximation_isLeftMinimal hf (isFiniteLength_of_finite A X)
  exact ⟨Y, f ≫ r.r, ha, hm, ha.shortExact_cokernel_and_positiveExtLeftOrthogonal hm⟩

end FGModuleCat
