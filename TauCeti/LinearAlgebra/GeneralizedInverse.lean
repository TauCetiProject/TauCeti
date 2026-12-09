/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Generalized inverses of linear maps

Every linear map `f : V → V'` between vector spaces over a division ring has a **generalized
inverse**: a linear map `g : V' → V` with `f ∘ g ∘ f = f`
(`LinearMap.exists_comp_comp_eq_self`). On the range of `f` it chooses preimages linearly.

## Attribution

Ported from `New.exists_generalized_inverse` in
`src/Lib/General/LinearAlgebra/IntegralLattices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace LinearMap

variable {K V V' : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V']

/-- **Generalized inverses.** Every linear map `f` between vector spaces has a linear map `g` in
the other direction with `f ∘ g ∘ f = f`. -/
theorem exists_comp_comp_eq_self (f : V →ₗ[K] V') : ∃ g : V' →ₗ[K] V, f ∘ₗ g ∘ₗ f = f := by
  -- Extend a right inverse of `f`, read as a map onto its range, from the range to `V'`.
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨g', LinearMap.ext fun x ↦ ?_⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)
  simpa [← hg'] using h

end LinearMap
