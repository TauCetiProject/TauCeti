/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Internal direct sums of subcomodules

Let `V` be a comodule over a coalgebra that is flat over the base semiring, and let `N` be a family
of subcomodules of `V`. If `V` is the internal direct sum of the submodules underlying `N`, then the
sum map from the direct sum comodule `⨁ᵢ Nᵢ` to `V` is bijective.

## Main results

* `DirectSum.IsInternal.directSumDesc_subtype_bijective`: the sum map is bijective.
-/

public section

open TauCeti

namespace DirectSum.IsInternal

variable {R C V ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Flat R C] [AddCommMonoid V] [Module R V] [Comodule R C V] [DecidableEq ι]
  {N : ι → Subcomodule R C V}

/-- **The sum map of an internal direct sum of subcomodules is bijective**, over a coalgebra that is
flat over the base semiring. The family may be infinite. -/
theorem directSumDesc_subtype_bijective
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) :
    letI := Comodule.directSum (R := R) (C := C) fun i ↦ N i
    Function.Bijective (Comodule.directSumDesc (fun i ↦ N i) fun i ↦ (N i).subtype) := by
  let := Comodule.directSum (R := R) (C := C) fun i ↦ N i
  rw [← Comodule.Hom.coe_toLinearMap, Comodule.directSumDesc_toLinearMap]
  simp only [Subcomodule.subtype_toLinearMap]
  -- `DirectSum.coeLinearMap` is the map of `DirectSum.toModule` for the inclusions.
  exact hN

end DirectSum.IsInternal
