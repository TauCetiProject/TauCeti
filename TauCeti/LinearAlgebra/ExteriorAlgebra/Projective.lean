/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
public import Mathlib.Algebra.Module.Projective

/-!
# The exterior algebra of a projective module

The exterior algebra of a projective module is projective, hence flat. This extends the free case,
`TauCeti.ExteriorAlgebra.instFree`, and applies for instance to the differentials of a smooth
algebra.
-/

public section

open ExteriorAlgebra (map map_comp_map map_id)

namespace TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior algebra of a projective module is projective: it is a direct summand of the
exterior algebra of a free module. -/
instance instProjective [Module.Projective R M] : Module.Projective R (ExteriorAlgebra R M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R M›
  refine .of_split (map s).toLinearMap (map (Finsupp.linearCombination R id)).toLinearMap ?_
  rw [← AlgHom.comp_toLinearMap, map_comp_map, hs, map_id, AlgHom.toLinearMap_id]

end TauCeti.ExteriorAlgebra
