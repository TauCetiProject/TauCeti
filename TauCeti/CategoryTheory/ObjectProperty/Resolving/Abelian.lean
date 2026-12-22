/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Resolving and coresolving subcategories of abelian categories

Auslander–Reiten resolving properties are closed under kernels of epimorphisms between their
objects and thus under syzygies from projective presentations. Coresolving properties are dually
closed under cokernels of monomorphisms and under cosyzygies from injective presentations.

## References

* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3.
* Henning Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  §7.1, Lemma 7.1.12, for the closure properties of a hereditary cotorsion pair.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

variable {P : ObjectProperty C} {X Y : C}

/-- A resolving property is closed under kernels of epimorphisms between its objects. -/
theorem IsARResolving.prop_kernel [P.IsARResolving] (f : X ⟶ Y) [Epi f]
    (hX : P X) (hY : P Y) : P (kernel f) :=
  IsARResolving.prop_X₁_of_shortExact (TauCeti.kernelSequence_shortExact f) hX hY

/-- The kernel of a projective presentation of an object satisfying a resolving property
also satisfies that property. -/
theorem IsARResolving.prop_kernel_projectivePresentation [P.IsARResolving]
    (p : ProjectivePresentation X) (hX : P X) : P (kernel p.f) :=
  IsARResolving.prop_kernel p.f (IsARResolving.contains_projectives p.p) hX

/-- A coresolving property is closed under cokernels of monomorphisms between its objects. -/
theorem IsARCoresolving.prop_cokernel [P.IsARCoresolving] (f : X ⟶ Y) [Mono f]
    (hX : P X) (hY : P Y) : P (cokernel f) :=
  IsARCoresolving.prop_X₃_of_shortExact (TauCeti.cokernelSequence_shortExact f) hX hY

/-- The cokernel of an injective presentation of an object satisfying a coresolving property
also satisfies that property. -/
theorem IsARCoresolving.prop_cokernel_injectivePresentation [P.IsARCoresolving]
    (p : InjectivePresentation Y) (hY : P Y) : P (cokernel p.f) :=
  IsARCoresolving.prop_cokernel p.f hY (IsARCoresolving.contains_injectives p.J)

end CategoryTheory.ObjectProperty
