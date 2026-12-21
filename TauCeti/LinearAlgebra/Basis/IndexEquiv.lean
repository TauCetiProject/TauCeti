/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Matching the indices of finite bases

For two finite bases over a semiring with invariant basis number,
`Module.Basis.indexEquiv` gives an abstract equivalence of their index types.
If we need a particular matching of the vectors, it suffices to give an injection.
-/

public section

namespace Module.Basis

/-- An injection between the index types of two bases of the same module is bijective
if the first basis is finite and the scalar semiring has invariant basis number. -/
theorem bijective_of_injective {R M ι κ : Type*} [Semiring R] [InvariantBasisNumber R]
    [AddCommMonoid M] [Module R M] [Finite ι] (b : Basis ι R M) (b' : Basis κ R M)
    {f : ι → κ} (hf : Function.Injective f) : Function.Bijective f := by
  let e := b'.indexEquiv b
  exact (Equiv.comp_bijective f e).mp (e.injective.comp hf).bijective_of_finite

end Module.Basis
