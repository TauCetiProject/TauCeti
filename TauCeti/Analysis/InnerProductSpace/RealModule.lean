/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The real vector space underlying a real inner product

A complex tensor product `V ⊗[ℂ] W` and a space `V →L[ℂ] W` of complex linear maps have real vector
space structures induced by those of `V` and `W`. A real inner product on such a space, for example
the real part of a Hermitian one, comes with a real vector space structure of its own, and the two
agree only propositionally. In statements about the inner product the second structure is the one
needed, but instance search finds the first.

`InnerProductSpace.realModule` and `InnerProductSpace.realSMul` name the structure
underlying a real inner product. The declaration

`attribute [local instance high] InnerProductSpace.realModule InnerProductSpace.realSMul`

makes instance search prefer it.
-/

public section

namespace InnerProductSpace

variable (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The real vector space structure underlying a real inner product. Not a global instance. -/
abbrev realModule : Module ℝ T := InnerProductSpace.toNormedSpace.toModule

/-- The real scalar multiplication underlying a real inner product. Not a global instance. -/
abbrev realSMul : SMul ℝ T := (realModule T).toSMul

end InnerProductSpace
