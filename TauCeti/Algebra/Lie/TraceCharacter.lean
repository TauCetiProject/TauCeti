/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Exchange

/-!
# The trace character of a Lie module

The trace of a commutator vanishes, so for every representation `M` of a Lie algebra `L` the map
`x ↦ tr (x | M)` is a character of `L`. In particular, the normalizer of a Lie subalgebra `T` of `L`
acts on `T` by the adjoint action, and `x ↦ tr (ad x | T)` is a character of it.

## Main definitions

* `LieModule.traceCharacter`: the character `x ↦ tr (x | M)` of `L`.
* `LieSubalgebra.normalizerTraceCharacter`: the character `x ↦ tr (ad x | T)` of the normalizer of
  `T`.

## Main results

* `LieSubalgebra.normalizerTraceCharacter_apply_lieEquiv`: the trace character of the normalizer is
  compatible with equivalences of Lie algebras.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The character `x ↦ tr (x | M)` of a Lie algebra `L` defined by a representation `M`. -/
noncomputable def LieModule.traceCharacter (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieAlgebra.LieCharacter R L :=
  { LinearMap.trace R M ∘ₗ (toEnd R L M : L →ₗ[R] Module.End R M) with
    map_lie' := fun {x y} ↦ by
      rw [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
        LieHom.coe_toLinearMap, LieHom.map_lie, LinearMap.trace_lie,
        LieRing.of_associative_ring_bracket, mul_comm, sub_self] }

@[simp]
theorem LieModule.traceCharacter_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (x : L) :
    traceCharacter R L M x = LinearMap.trace R M (toEnd R L M x) :=
  (rfl)

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The character `x ↦ tr (ad x | T)` of the normalizer of a Lie subalgebra `T`. -/
noncomputable def normalizerTraceCharacter (T : LieSubalgebra R L) :
    LieAlgebra.LieCharacter R T.normalizer :=
  let W : LieSubmodule R T.normalizer L :=
    { T.toSubmodule with lie_mem := fun {x _} hm ↦ ideal_in_normalizer x.property hm }
  LieModule.traceCharacter R T.normalizer W

@[simp]
theorem normalizerTraceCharacter_apply (T : LieSubalgebra R L) (x : T.normalizer) :
    T.normalizerTraceCharacter x = LinearMap.trace R T.toSubmodule
      ((LieModule.toEnd R L L x).restrict fun _ hu ↦ ideal_in_normalizer x.property hu) := by
  rw [normalizerTraceCharacter, LieModule.traceCharacter_apply]
  -- Both sides are traces on the same space: the module in the definition has the underlying
  -- submodule `T.toSubmodule` by construction. So it suffices to compare the endomorphisms.
  refine congrArg (LinearMap.trace R T.toSubmodule) (LinearMap.ext fun u ↦ Subtype.ext ?_)
  exact (LinearMap.coe_restrict_apply (f := LieModule.toEnd R L L x) _ u).symm

/-- Let `e` be an equivalence of Lie algebras which carries `T` onto `T'`. Then the character
`tr (ad · | T')` of the normalizer of `T'` takes the same value at `e x` as `tr (ad · | T)` at
`x`. -/
theorem normalizerTraceCharacter_apply_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {T : LieSubalgebra R L} {T' : LieSubalgebra R L'}
    (h : T.map (e : L →ₗ⁅R⁆ L') = T') (x : T.normalizer) (hx : e x ∈ T'.normalizer) :
    T'.normalizerTraceCharacter ⟨e x, hx⟩ = T.normalizerTraceCharacter x := by
  rw [normalizerTraceCharacter_apply, normalizerTraceCharacter_apply]
  exact LinearMap.trace_restrict_eq_of_linearEquiv e.toLinearEquiv
    (congrArg toSubmodule h) (fun u ↦ e.map_lie x u) _ _

end LieSubalgebra
