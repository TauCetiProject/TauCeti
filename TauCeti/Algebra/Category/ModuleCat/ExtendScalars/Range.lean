/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The range of the linearization of a semilinear map

For a ring homomorphism `f : R →+* S`, an `f`-semilinear map `g : M → N` linearizes to the
`S`-linear map `S ⊗_{R,f} M → N`, `s ⊗ m ↦ s • g m`
(`ModuleCat.extendScalarsHomEquivSemilinearMap`). Since the elements `1 ⊗ m` span the extension
of scalars, the range of the linearization is the `S`-span of the image of `g`. For a Frobenius
`φ`, this identifies the cokernel of the linearized Frobenius `1 ⊗ φ : φ^* M → M` with the
quotient of `M` by the span of `φ(M)`.

## Main results

* `ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm`: the range of the linearization of
  `g` is the span of the range of `g`.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

universe u v w

namespace ModuleCat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- The range of the linearization `s ⊗ m ↦ s • g m` of an `f`-semilinear map `g` is the
`S`-span of the range of `g`. -/
theorem range_extendScalarsHomEquivSemilinearMap_symm {M : ModuleCat.{max w v} R}
    {N : ModuleCat.{max w v} S} (g : M →ₛₗ[f] N) :
    LinearMap.range ((extendScalarsHomEquivSemilinearMap f M N).symm g).hom =
      Submodule.span S (Set.range g) := by
  rw [LinearMap.range_eq_map, ← ExtendScalars.span_range_oneTmul f M, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  ext m
  exact extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul f g m

end ModuleCat
