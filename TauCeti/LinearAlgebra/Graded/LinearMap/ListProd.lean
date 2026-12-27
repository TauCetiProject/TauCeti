/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Ordered products of homogeneous endomorphisms

The degree of an operator word is the sum of the degrees of its factors. The factors act
by composition in the order given by the endomorphism product.
-/

public section

namespace LinearMap

/-- An ordered product of homogeneous endomorphisms has degree equal to the sum of their degrees. -/
theorem IsHomogeneous.list_prod {R M ι σ κ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid ι] [SetLike σ M] [AddSubmonoidClass σ M]
    {𝒜 : ι → σ} {F : κ → Module.End R M} {d : κ → ι}
    (hF : ∀ k, IsHomogeneous (F k) 𝒜 𝒜 (d k)) (w : List κ) :
    IsHomogeneous (w.map F).prod 𝒜 𝒜 (w.map d).sum := by
  let := AddSubmonoidClass.nsmulMemClass (S := σ)
  exact mem_homogeneousSubmodule.mp <|
    SetLike.list_prod_map_mem_graded (A := homogeneousSubmodule (S := ℕ) 𝒜 𝒜) w d F
      fun k _ => mem_homogeneousSubmodule.mpr (hF k)

end LinearMap
