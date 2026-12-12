/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Components of the Galois group as a limit of finite Galois groups

Mathlib identifies the Galois group of a Galois extension `K/k`, with its Krull topology, with the
limit `lim_L Gal(L/k)` of the finite Galois groups over the finite Galois intermediate fields `L`
(`InfiniteGalois.continuousMulEquivToLimit`). This file records that the component at `L` of the
image of `σ` is the restriction of `σ` to `L`, so that components can be computed by rewriting.

## Main results

* `InfiniteGalois.proj_algEquivToLimit`: the component at `L` of `algEquivToLimit k K σ` is the
  restriction of `σ` to `L`.
* `InfiniteGalois.continuousMulEquivToLimit_apply`: `continuousMulEquivToLimit` is
  `algEquivToLimit` as a function.
* `InfiniteGalois.locallyCompactSpace_algEquiv`: the Galois group of a Galois extension is locally
  compact.
* `IntermediateField.compactSpace_fixingSubgroup`: in a Galois extension, the subgroup fixing an
  intermediate field is compact.
-/

public section

namespace InfiniteGalois

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The component at `L` of the point of `lim_L Gal(L/k)` attached to `σ` is the restriction of `σ`
to `L`. -/
theorem proj_algEquivToLimit (σ : Gal(K/k)) (L : FiniteGaloisIntermediateField k K) :
    proj L (algEquivToLimit k K σ) = AlgEquiv.restrictNormalHom L σ :=
  (rfl)

/-- The isomorphism `continuousMulEquivToLimit k K` is `algEquivToLimit k K` as a function. -/
theorem continuousMulEquivToLimit_apply [IsGalois k K] (σ : Gal(K/k)) :
    continuousMulEquivToLimit k K σ = algEquivToLimit k K σ :=
  (rfl)

/-- The Galois group of a Galois extension is locally compact, being a compact Hausdorff group. -/
instance locallyCompactSpace_algEquiv [IsGalois k K] : LocallyCompactSpace Gal(K/k) :=
  -- `krullTopology_t2` is a theorem, not an instance
  have : T2Space Gal(K/k) := krullTopology_t2
  inferInstance

end InfiniteGalois

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- In a Galois extension `K/k`, possibly infinite, the subgroup of `Gal(K/k)` fixing an
intermediate field is compact, being a closed subgroup of the compact group `Gal(K/k)`. -/
instance compactSpace_fixingSubgroup [IsGalois k K] (M : IntermediateField k K) :
    CompactSpace M.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M).isCompact

end IntermediateField
