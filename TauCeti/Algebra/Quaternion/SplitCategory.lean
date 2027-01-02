/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ModuleEquivalence.Basic

import Mathlib.CategoryTheory.Functor.EpiMono
import TauCeti.Algebra.Category.ModuleCat.Semisimple

/-!
# Splittings in the category of quaternionic spaces

The Hamilton equivalence transports splittings of maps of left quaternion modules.
For spaces of any dimension, `TauCeti.QuaternionicSpace.splitMonoCategory` gives
retractions of monomorphisms and `TauCeti.QuaternionicSpace.splitEpiCategory`
gives sections of epimorphisms.
In particular, each inclusion of a stable complex subspace admits a complex-linear
retraction commuting with the conjugate-linear operator.

## References

* `TauCeti.QuaternionicSpace.moduleEquivalence` identifies the two categories.
* Mathlib's `CategoryTheory.Functor.splitEpiCategoryImpOfIsEquivalence` and its dual
  transfer the two splitting properties.
-/

public section

open CategoryTheory

namespace TauCeti.QuaternionicSpace

universe u

/-- Every monomorphism of quaternionic spaces has an equivariant retraction. -/
instance splitMonoCategory : SplitMonoCategory QuaternionicSpace.{u} :=
  restrictHamilton.splitMonoCategoryImpOfIsEquivalence

/-- Every epimorphism of quaternionic spaces has an equivariant section. -/
instance splitEpiCategory : SplitEpiCategory QuaternionicSpace.{u} :=
  restrictHamilton.splitEpiCategoryImpOfIsEquivalence

end TauCeti.QuaternionicSpace
