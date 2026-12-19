/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Morphisms locally of finite presentation

Local finite presentation is multiplicative, so it can be used with the criteria for
restricting a scheme morphism to a principal open.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti

/-- Identity morphisms are locally of finite presentation, as are composites of morphisms
locally of finite presentation. -/
instance : MorphismProperty.IsMultiplicative @LocallyOfFinitePresentation where
  id_mem _ := inferInstance

end TauCeti
